/-
  Rhizomatic Formal Kernel — SPEC-21 §3.3 Same-Ingest Ordered Refresh & Selective Set Dispatch
  (SPEC-21 PROPOSAL on PR #205: https://github.com/bombadil-labs/rhizomatic/pull/205,
   `spec/21-local-algebra.PROPOSAL.md:103-111`, §11 open obligation #1)

  Status: models a **PROPOSAL** (`SPEC-21`, PR #205, not yet on `main`). Addresses the first
  remaining proof obligation listed in PR #205 §11:
    "The rule of §3.3: in one ingest, no view is computed with a stale set."

  Scope & model notes:
  - Models a reactor maintaining a materialized `Program` (`sets : List SetDecl`, `body : LocalTerm`,
    from `Rhizomatic.LocalAlgebra`) as `(D, bc, matEnv, matView)`.
  - Part 1 defines exact set-reference analysis (`predUsesSet`, `termUsesSet`) and proves
    environment congruence (`evalLocalTerm_env_congr`): a term's output depends only on the named
    sets it syntactically references.
  - Part 2 proves two positive same-ingest soundness theorems:
    1. Full declared-order refresh (`refreshOrdered` — refresh `prog.sets` left-to-right in declared
       order, then refresh `prog.body`) preserves `MatFresh` and equals cold `evalProgram` on every
       ingest (and extends to `groupHViewAmbient` in `refreshOrderedAmbient_eq_cold`).
    2. Selective dependency-aware dispatch (`refreshSelective` — skipping any set whose source
       closure is unchanged by the ingest AND whose referenced upstream sets did not change,
       assuming distinct declared set names `NoDupSetNames prog.sets`) produces the EXACT SAME
       `SetEnv` and `matView` as full cold evaluation (`refreshSelective_eq_cold`), connected to
       SPEC-21 §3.2's `ScopeOf` via `scope_unchanged_implies_term_eq`.
  - Part 3 proves BOTH halves of SPEC-21 §3.3 are strictly necessary via admissible-delta
    counterexamples (`∀ d, D d → ¬ d.pointers.isEmpty`):
    3. `view_before_sets_leaks_revoked_claim` — refreshing the view before refreshing sets leaks a
       revoked author's claim on the same ingest (the §3.3 conformance vector).
    4. `out_of_order_sets_leaks_revoked_claim` — refreshing a two-set chain `[trusted, endorsed]`
       in reverse order `[endorsed, trusted]` before the view still leaks a revoked author's claim
       through the stale upstream set `"trusted"`.
-/

import Rhizomatic.Core
import Rhizomatic.GovernedNegation
import Rhizomatic.AlgebraL2
import Rhizomatic.LocalAlgebra

namespace Rhizomatic.SameIngest

open Rhizomatic.Core
open Rhizomatic.GovernedNegation
open Rhizomatic.AlgebraL2
open Rhizomatic.LocalAlgebra

/-! ### Part 1: Syntactic Set-Reference Analysis & Environment Congruence -/

/-- Whether `LocalPred` `p` syntactically references named set `name`. -/
def predUsesSet (name : String) : LocalPred → Prop
  | .lpTrue | .lpFalse | .lpAuthorEq _ | .lpTargetsEntity _ | .lpHasRole _ => False
  | .lpAuthorInSet n => n = name
  | .lpIdInSet n => n = name
  | .lpAnd p q => predUsesSet name p ∨ predUsesSet name q
  | .lpOr p q => predUsesSet name p ∨ predUsesSet name q
  | .lpNot p => predUsesSet name p

/-- Whether `LocalTerm` `t` syntactically references named set `name`. -/
def termUsesSet (name : String) : LocalTerm → Prop
  | .ltInput => False
  | .ltSelect p t => predUsesSet name p ∨ termUsesSet name t
  | .ltUnion t₁ t₂ => termUsesSet name t₁ ∨ termUsesSet name t₂
  | .ltInter t₁ t₂ => termUsesSet name t₁ ∨ termUsesSet name t₂
  | .ltMask p t => predUsesSet name p ∨ termUsesSet name t

/-- If `env₁` and `env₂` agree on every set referenced by `p`, they evaluate `p` identically. -/
theorem evalLocalPred_env_congr {env₁ env₂ : SetEnv} :
    ∀ (p : LocalPred), (∀ s, predUsesSet s p → env₁ s = env₂ s) →
      evalLocalPred env₁ p = evalLocalPred env₂ p
  | .lpTrue, _ => rfl
  | .lpFalse, _ => rfl
  | .lpAuthorEq _, _ => rfl
  | .lpTargetsEntity _, _ => rfl
  | .lpHasRole _, _ => rfl
  | .lpAuthorInSet n, h => by
    funext d
    simp only [evalLocalPred]
    rw [h n rfl]
  | .lpIdInSet n, h => by
    funext d
    simp only [evalLocalPred]
    rw [h n rfl]
  | .lpAnd p q, h => by
    have hp := evalLocalPred_env_congr p (fun s hs => h s (Or.inl hs))
    have hq := evalLocalPred_env_congr q (fun s hs => h s (Or.inr hs))
    funext d
    simp only [evalLocalPred]
    rw [hp, hq]
  | .lpOr p q, h => by
    have hp := evalLocalPred_env_congr p (fun s hs => h s (Or.inl hs))
    have hq := evalLocalPred_env_congr q (fun s hs => h s (Or.inr hs))
    funext d
    simp only [evalLocalPred]
    rw [hp, hq]
  | .lpNot p, h => by
    have hp := evalLocalPred_env_congr p h
    funext d
    simp only [evalLocalPred]
    rw [hp]

/-- Helper: `govNegated` depends only on the extensional set `A`, not on the `BoundedCausal` witness. -/
private theorem govNegated_bc_irrel {A : DSet} (bc₁ bc₂ : BoundedCausal A)
    (now : Nat) (win : Delta → ValidityWindow) (rule : Delta → Delta → Prop) (d : Delta) :
    govNegated A bc₁ now win rule d ↔ govNegated A bc₂ now win rule d := by
  let M := max bc₁.bound bc₂.bound
  have h1 : govNegatedFuel A now win rule (bc₁.bound + 1) d ↔
      govNegatedFuel A now win rule (M + 1) d :=
    govNegatedFuel_irrel bc₁ now win rule (bc₁.bound + 1) (M + 1) d
      (Nat.lt_succ_of_le (Nat.sub_le _ _))
      (Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le _ _) (Nat.le_max_left _ _)))
  have h2 : govNegatedFuel A now win rule (bc₂.bound + 1) d ↔
      govNegatedFuel A now win rule (M + 1) d :=
    govNegatedFuel_irrel bc₂ now win rule (bc₂.bound + 1) (M + 1) d
      (Nat.lt_succ_of_le (Nat.sub_le _ _))
      (Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le _ _) (Nat.le_max_right _ _)))
  exact h1.trans h2.symm

/-- Extensionality for `maskPred` across equal sets, equal predicates, and arbitrary `BoundedCausal` witnesses. -/
theorem maskPred_ext {A B : DSet} (bcA : BoundedCausal A) (bcB : BoundedCausal B)
    (hAB : A = B) {p₁ p₂ : Pred} (hP : p₁ = p₂) :
    maskPred A bcA p₁ = maskPred B bcB p₂ := by
  subst hAB
  subst hP
  funext d
  apply propext
  simp only [maskPred]
  rw [govNegated_bc_irrel bcA bcB]

/--
  **Theorem 1 — Environment Congruence (`evalLocalTerm_env_congr`):**
  If `env₁` and `env₂` agree on every named set referenced by `t`, then
  `evalLocalTerm D bc env₁ t = evalLocalTerm D bc env₂ t`.
-/
theorem evalLocalTerm_env_congr (D : DSet) (bc : BoundedCausal D) {env₁ env₂ : SetEnv} :
    ∀ (t : LocalTerm), (∀ s, termUsesSet s t → env₁ s = env₂ s) →
      evalLocalTerm D bc env₁ t = evalLocalTerm D bc env₂ t
  | .ltInput, _ => rfl
  | .ltSelect p t, h => by
    have hp := evalLocalPred_env_congr p (fun s hs => h s (Or.inl hs))
    have ht := evalLocalTerm_env_congr D bc t (fun s hs => h s (Or.inr hs))
    simp only [evalLocalTerm, evalLocalTermSub] at ht ⊢
    rw [hp, ht]
  | .ltUnion t₁ t₂, h => by
    have h1 := evalLocalTerm_env_congr D bc t₁ (fun s hs => h s (Or.inl hs))
    have h2 := evalLocalTerm_env_congr D bc t₂ (fun s hs => h s (Or.inr hs))
    simp only [evalLocalTerm, evalLocalTermSub] at h1 h2 ⊢
    rw [h1, h2]
  | .ltInter t₁ t₂, h => by
    have h1 := evalLocalTerm_env_congr D bc t₁ (fun s hs => h s (Or.inl hs))
    have h2 := evalLocalTerm_env_congr D bc t₂ (fun s hs => h s (Or.inr hs))
    simp only [evalLocalTerm, evalLocalTermSub] at h1 h2 ⊢
    rw [h1, h2]
  | .ltMask p t, h => by
    have hp := evalLocalPred_env_congr p (fun s hs => h s (Or.inl hs))
    have ht := evalLocalTerm_env_congr D bc t (fun s hs => h s (Or.inr hs))
    simp only [evalLocalTerm, evalLocalTermSub] at ht ⊢
    exact maskPred_ext _ _ ht hp

/-! ### Part 2: Stateful Materialized Program, Declared-Order Refresh & Selective Dispatch (SPEC-21 §3.3) -/

/--
  Reactor state for one materialized SPEC-21 `Program`:
  the held store `(D, bc)`, the materialized named-set environment `matEnv`, and the materialized
  view `matView`.
-/
structure MatState where
  D : DSet
  bc : BoundedCausal D
  matEnv : SetEnv
  matView : DSet

/--
  Exact freshness invariant: `matEnv` equals cold `evalSets` in declared order over `(D, bc)` and
  `matView` equals `prog.body` evaluated against `(D, bc, matEnv)`.
-/
def MatFresh (prog : Program) (st : MatState) : Prop :=
  st.matEnv = evalSets st.D st.bc emptyEnv prog.sets ∧
  st.matView = evalLocalTerm st.D st.bc st.matEnv prog.body

/-- Any fresh `MatState` serves the exact same view as cold from-scratch `evalProgram`. -/
theorem fresh_implies_view_eq_cold (prog : Program) (st : MatState) (hFresh : MatFresh prog st) :
    st.matView = evalProgram st.D st.bc prog := by
  unfold evalProgram
  rw [hFresh.2, hFresh.1]

/--
  **SPEC-21 §3.3 Declared-Order One-Ingest Refresh (`refreshOrdered`):**
  On an ingest producing `(D', bc')`, refresh all declared sets left-to-right in declared order,
  then refresh the view against the refreshed environment.
-/
def refreshOrdered (prog : Program) (D' : DSet) (bc' : BoundedCausal D') : MatState :=
  let env' := evalSets D' bc' emptyEnv prog.sets
  let view' := evalLocalTerm D' bc' env' prog.body
  { D := D', bc := bc', matEnv := env', matView := view' }

/-- **Theorem 2 — Declared-Order Refresh Preserves Freshness and Equals Cold `evalProgram`:** -/
theorem refreshOrdered_preserves_fresh (prog : Program) (D' : DSet) (bc' : BoundedCausal D') :
    MatFresh prog (refreshOrdered prog D' bc') :=
  ⟨rfl, rfl⟩

theorem refreshOrdered_eq_cold (prog : Program) (D' : DSet) (bc' : BoundedCausal D') :
    (refreshOrdered prog D' bc').matView = evalProgram D' bc' prog :=
  fresh_implies_view_eq_cold prog (refreshOrdered prog D' bc')
    (refreshOrdered_preserves_fresh prog D' bc')

/--
  Extension to SPEC-21 §4.5 ambient-`about` `group`: refreshing sets in declared order, then
  `body`, then `groupHViewAmbient` over `(D', bc')` matches cold evaluation over `D'`.
-/
theorem refreshOrderedAmbient_eq_cold (prog : Program)
    (key : GroupKey) (root : EntityId) (about : AboutFilter) (k : Nat) (prop : String)
    (D' : DSet) (bc' : BoundedCausal D') :
    groupHViewAmbient key root about (refreshOrdered prog D' bc').matView D' k prop =
      groupHViewAmbient key root about (evalProgram D' bc' prog) D' k prop := by
  rw [refreshOrdered_eq_cold]

/-! #### Part 2b: Selective Dependency-Aware Incremental Set Dispatch (SPEC-21 §3.3 Bullet 1) -/

/-- No two `SetDecl`s in `decls` share the same name. -/
def NoDupSetNames : List SetDecl → Prop
  | [] => True
  | d :: rest => (∀ d' ∈ rest, d'.name ≠ d.name) ∧ NoDupSetNames rest

private theorem evalSets_lookup_other (D : DSet) (bc : BoundedCausal D) (name : String) :
    ∀ (decls : List SetDecl) (env : SetEnv),
      (∀ d ∈ decls, d.name ≠ name) →
      evalSets D bc env decls name = env name
  | [], _, _ => rfl
  | decl :: rest, env, hNe => by
    simp only [evalSets]
    rw [evalSets_lookup_other D bc name rest _ (fun d hd => hNe d (List.mem_cons_of_mem decl hd))]
    have hNeDecl : (name == decl.name) = false := beq_false_of_ne (Ne.symm (hNe decl List.mem_cons_self))
    simp [hNeDecl]

/--
  Selective declared-order set refresh: walks `decls` in declared order.
  - If `shouldRefresh decl = true`, recomputes `decl` on `(D', bc', envAcc)`.
  - If `shouldRefresh decl = false`, reuses the cached set `cachedEnv decl.name`.
-/
def refreshSetsSelective (D' : DSet) (bc' : BoundedCausal D') (cachedEnv : SetEnv)
    (shouldRefresh : SetDecl → Bool) (envAcc : SetEnv) : List SetDecl → SetEnv
  | [] => envAcc
  | decl :: rest =>
    let s :=
      if shouldRefresh decl then
        extractSet decl.take (evalLocalTerm D' bc' envAcc decl.fromTerm)
      else
        cachedEnv decl.name
    let envAcc' : SetEnv := fun n => if n == decl.name then s else envAcc n
    refreshSetsSelective D' bc' cachedEnv shouldRefresh envAcc' rest

/--
  Soundness condition for selective dispatch along `decls` from `(D, bc)` to `(D', bc')`:
  whenever a declaration `decl` is skipped (`shouldRefresh decl = false`), BOTH:
  1. The store update `(D → D')` did not change `decl.fromTerm` under the old partial environment, AND
  2. No upstream set referenced by `decl.fromTerm` changed between the old and new environments.
-/
def DispatchSound (D : DSet) (bc : BoundedCausal D) (D' : DSet) (bc' : BoundedCausal D')
    (shouldRefresh : SetDecl → Bool) (envOld envNew : SetEnv) : List SetDecl → Prop
  | [] => True
  | decl :: rest =>
    let sOld := extractSet decl.take (evalLocalTerm D bc envOld decl.fromTerm)
    let envOld' : SetEnv := fun n => if n == decl.name then sOld else envOld n
    let sNew := extractSet decl.take (evalLocalTerm D' bc' envNew decl.fromTerm)
    let envNew' : SetEnv := fun n => if n == decl.name then sNew else envNew n
    (shouldRefresh decl = false →
      evalLocalTerm D' bc' envOld decl.fromTerm = evalLocalTerm D bc envOld decl.fromTerm ∧
      ∀ s, termUsesSet s decl.fromTerm → envNew s = envOld s) ∧
    DispatchSound D bc D' bc' shouldRefresh envOld' envNew' rest

private theorem refreshSetsSelective_eq_evalSets
    (D : DSet) (bc : BoundedCausal D) (D' : DSet) (bc' : BoundedCausal D')
    (shouldRefresh : SetDecl → Bool) :
    ∀ (decls : List SetDecl) (envOld envNew : SetEnv),
      NoDupSetNames decls →
      DispatchSound D bc D' bc' shouldRefresh envOld envNew decls →
      refreshSetsSelective D' bc' (evalSets D bc envOld decls) shouldRefresh envNew decls =
        evalSets D' bc' envNew decls
  | [], _, _, _, _ => rfl
  | decl :: rest, envOld, envNew, ⟨hFreshName, hNoDupRest⟩, ⟨hSkipOk, hRestSound⟩ => by
    simp only [refreshSetsSelective, evalSets]
    let sOld := extractSet decl.take (evalLocalTerm D bc envOld decl.fromTerm)
    let envOld' : SetEnv := fun n => if n == decl.name then sOld else envOld n
    let sNew := extractSet decl.take (evalLocalTerm D' bc' envNew decl.fromTerm)
    let envNew' : SetEnv := fun n => if n == decl.name then sNew else envNew n
    have hCachedEq : evalSets D bc envOld' rest decl.name = sOld := by
      rw [evalSets_lookup_other D bc decl.name rest envOld' hFreshName]
      simp [envOld']
    have hSetEq :
        (if shouldRefresh decl then sNew else evalSets D bc envOld' rest decl.name) = sNew := by
      cases hRef : shouldRefresh decl with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hCachedEq]
        rcases hSkipOk hRef with ⟨hStoreEq, hEnvAgree⟩
        have hCongr : evalLocalTerm D' bc' envNew decl.fromTerm =
            evalLocalTerm D' bc' envOld decl.fromTerm :=
          evalLocalTerm_env_congr D' bc' decl.fromTerm hEnvAgree
        show extractSet decl.take (evalLocalTerm D bc envOld decl.fromTerm) =
          extractSet decl.take (evalLocalTerm D' bc' envNew decl.fromTerm)
        rw [hCongr, hStoreEq]
    change refreshSetsSelective D' bc' (evalSets D bc envOld' rest) shouldRefresh
        (fun n => if n == decl.name then
          (if shouldRefresh decl then sNew else evalSets D bc envOld' rest decl.name)
          else envNew n) rest =
      evalSets D' bc' envNew' rest
    rw [hSetEq]
    exact refreshSetsSelective_eq_evalSets D bc D' bc' shouldRefresh rest envOld' envNew'
      hNoDupRest hRestSound

/-- Selective one-ingest refresh: skips unaffected sets, refreshes affected sets in declared order, then body. -/
def refreshSelective (prog : Program) (st : MatState) (D' : DSet) (bc' : BoundedCausal D')
    (shouldRefresh : SetDecl → Bool) : MatState :=
  let env' := refreshSetsSelective D' bc' st.matEnv shouldRefresh emptyEnv prog.sets
  let view' := evalLocalTerm D' bc' env' prog.body
  { D := D', bc := bc', matEnv := env', matView := view' }

/--
  **Theorem 3 — Selective Dependency-Aware Dispatch Soundness (SPEC-21 §3.3):**
  Starting from any fresh `MatState` `st` for a program with distinct set names (`NoDupSetNames`),
  skipping any unaffected set whose source evaluation and referenced upstream sets did not change
  (`DispatchSound`) yields a `MatFresh` state with the EXACT SAME `matEnv` and `matView` as cold
  `evalProgram D' bc' prog`.
-/
theorem refreshSelective_eq_cold (prog : Program) (st : MatState)
    (hFresh : MatFresh prog st) (hNoDup : NoDupSetNames prog.sets)
    (D' : DSet) (bc' : BoundedCausal D') (shouldRefresh : SetDecl → Bool)
    (hSound : DispatchSound st.D st.bc D' bc' shouldRefresh emptyEnv emptyEnv prog.sets) :
    let st' := refreshSelective prog st D' bc' shouldRefresh
    MatFresh prog st' ∧ st'.matView = evalProgram D' bc' prog := by
  intro st'
  have hEnv : st'.matEnv = evalSets D' bc' emptyEnv prog.sets := by
    simp only [st', refreshSelective, hFresh.1]
    exact refreshSetsSelective_eq_evalSets st.D st.bc D' bc' shouldRefresh prog.sets
      emptyEnv emptyEnv hNoDup hSound
  have hFresh' : MatFresh prog st' := ⟨hEnv, rfl⟩
  exact ⟨hFresh', fresh_implies_view_eq_cold prog st' hFresh'⟩

/--
  **Connecting SPEC-21 §3.2 (`ScopeOf`) to §3.3 Selective Dispatch (`scope_unchanged_implies_term_eq`):**
  If a term `t` is bounded by source predicate `src` (`BoundedBySource t src`) and ingesting new
  deltas (`D → D'`) leaves its negation-closed source slice unchanged (`ScopeOf D' src = ScopeOf D src`),
  then `evalLocalTerm D' bc' env t = evalLocalTerm D bc env t` automatically.
-/
theorem scope_unchanged_implies_term_eq {D D' : DSet} (bc : BoundedCausal D) (bc' : BoundedCausal D')
    (env : SetEnv) (t : LocalTerm) (src : Delta → Prop)
    (hBnd : BoundedBySource t src)
    (hScopeEq : ScopeOf D' src = ScopeOf D src) :
    evalLocalTerm D' bc' env t = evalLocalTerm D bc env t := by
  have hClD := scopeOf_negation_closed D src
  have hClD' := scopeOf_negation_closed D' src
  have hEqD : evalLocalTerm (ScopeOf D src) (boundedCausalOfSubset bc hClD.1) env t =
      evalLocalTerm D bc env t :=
    evalLocalTerm_bounded_source_eq bc hClD env t src hBnd (fun d hD hSrc => ScopeOf.base hD hSrc)
  have hEqD' : evalLocalTerm (ScopeOf D' src) (boundedCausalOfSubset bc' hClD'.1) env t =
      evalLocalTerm D' bc' env t :=
    evalLocalTerm_bounded_source_eq bc' hClD' env t src hBnd (fun d hD' hSrc => ScopeOf.base hD' hSrc)
  rw [← hEqD', ← hEqD]
  have hSubEq : ∀ (A B : DSet) (bcA : BoundedCausal A) (bcB : BoundedCausal B) (hAB : A = B)
      (u : LocalTerm), evalLocalTerm A bcA env u = evalLocalTerm B bcB env u := by
    intro A B bcA bcB hAB u
    subst hAB
    induction u with
    | ltInput => rfl
    | ltSelect p u ih =>
      simp only [evalLocalTerm, evalLocalTermSub] at ih ⊢
      rw [ih]
    | ltUnion u₁ u₂ ih1 ih2 =>
      simp only [evalLocalTerm, evalLocalTermSub] at ih1 ih2 ⊢
      rw [ih1, ih2]
    | ltInter u₁ u₂ ih1 ih2 =>
      simp only [evalLocalTerm, evalLocalTermSub] at ih1 ih2 ⊢
      rw [ih1, ih2]
    | ltMask p u ih =>
      simp only [evalLocalTerm, evalLocalTermSub] at ih ⊢
      exact maskPred_ext _ _ ih rfl
  exact hSubEq _ _ _ _ hScopeEq t

/-! ### Part 3: Necessity Counterexamples — Both Halves of SPEC-21 §3.3 (All Admissible Deltas) -/

/--
  Buggy ingest order #1 (view before sets): refreshes `prog.body` on the new store `(D', bc')`
  against the STALE environment `st.matEnv` before refreshing `prog.sets`.
-/
def refreshViewWithStaleSets (prog : Program) (st : MatState) (D' : DSet) (bc' : BoundedCausal D') : DSet :=
  evalLocalTerm D' bc' st.matEnv prog.body

/--
  **Theorem 4 (Counterexample — SPEC-21 §3.3 Conformance Vector):**
  Revoke a grant in the same ingest, read immediately:
  - All deltas in `D₁` have non-empty `pointers` (SPEC-1 admissible).
  - Before revocation (`D₀ = {grant, claim}`), `claim` is present in `matView₀`.
  - Under SPEC-21 §3.3 declared-order refresh (`refreshOrdered prog D₁ bc₁`), `claim` is
    immediately absent (`¬ matView₁ claim`) — the revocation binds in the same ingest.
  - Under buggy view-before-sets refresh (`refreshViewWithStaleSets prog st₀ D₁ bc₁`), `claim`
    still survives (`staleView claim`), leaking a revoked author's claim!
-/
theorem view_before_sets_leaks_revoked_claim :
    ∃ (prog : Program) (D₀ D₁ : DSet) (bc₀ : BoundedCausal D₀) (bc₁ : BoundedCausal D₁) (claim : Delta),
      (∀ d, D₁ d → ¬ d.pointers.isEmpty) ∧
      (D₀ ⊆ᵣ D₁) ∧
      let st₀ := refreshOrdered prog D₀ bc₀
      let st₁ := refreshOrdered prog D₁ bc₁
      let staleView := refreshViewWithStaleSets prog st₀ D₁ bc₁
      st₀.matView claim ∧
      ¬ st₁.matView claim ∧
      staleView claim ∧
      staleView ≠ evalProgram D₁ bc₁ prog := by
  let grant : Delta := {
    id := 1, author := "bob", timestamp := 10
    pointers := [⟨"role.grant", Target.entity "org:1" (some "grants")⟩]
  }
  let claim : Delta := {
    id := 2, author := "bob", timestamp := 20
    pointers := [⟨"role.note", Target.entity "item:1" (some "notes")⟩]
  }
  let revoke : Delta := {
    id := 3, author := "alice", timestamp := 30
    pointers := [⟨"negates", Target.delta 1⟩]
  }
  let D₀ : DSet := fun d => d = grant ∨ d = claim
  let D₁ : DSet := fun d => d = grant ∨ d = claim ∨ d = revoke
  have bc₀ : BoundedCausal D₀ := {
    bound := 2
    id_le_bound := by intro d h; rcases h with rfl | rfl <;> simp [grant, claim]
    causal_acyclic := by
      intro n _ hn hNeg
      rcases hn with rfl | rfl <;> simp [directNegates, grant, claim] at hNeg
  }
  have bc₁ : BoundedCausal D₁ := {
    bound := 3
    id_le_bound := by intro d h; rcases h with rfl | rfl | rfl <;> simp [grant, claim, revoke]
    causal_acyclic := by
      intro n d hn hNeg
      rcases hn with rfl | rfl | rfl
      · simp [directNegates, grant] at hNeg
      · simp [directNegates, claim] at hNeg
      · simp [directNegates, revoke] at hNeg; rw [hNeg]; simp [revoke]
  }
  let trustedDecl : SetDecl := {
    name := "trusted"
    fromTerm := .ltSelect (.lpHasRole "role.grant") (.ltMask (.lpAuthorEq "alice") .ltInput)
    take := .exAuthor
  }
  let prog : Program := {
    sets := [trustedDecl]
    body := .ltSelect (.lpAnd (.lpHasRole "role.note") (.lpAuthorInSet "trusted")) .ltInput
  }
  refine ⟨prog, D₀, D₁, bc₀, bc₁, claim, ?_, ?_, ?_⟩
  · intro d h; rcases h with rfl | rfl | rfl <;> simp [grant, claim, revoke]
  · intro d h; rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · intro st₀ st₁ staleView
    have hGrantSurv0 : maskPred D₀ bc₀ (evalLocalPred emptyEnv (.lpAuthorEq "alice")) grant := by
      refine ⟨Or.inl rfl, ?_⟩
      rw [govNegated_iff]
      rintro ⟨_, m, hm, ⟨_, _, hDir⟩, _⟩
      rcases hm with rfl | rfl <;> simp [directNegates, grant, claim] at hDir
    have hBobIn0 : st₀.matEnv "trusted" "bob" := by
      simp only [st₀, refreshOrdered, evalSets, prog, trustedDecl, beq_self_eq_true, ↓reduceIte,
        extractSet, evalLocalTerm, evalLocalTermSub, select]
      exact ⟨grant, ⟨hGrantSurv0, ⟨⟨"role.grant", Target.entity "org:1" (some "grants")⟩, by simp [grant], rfl⟩⟩, rfl⟩
    have hNoteClaim : evalLocalPred st₀.matEnv (.lpHasRole "role.note") claim :=
      ⟨⟨"role.note", Target.entity "item:1" (some "notes")⟩, by simp [claim], rfl⟩
    have hIn0 : st₀.matView claim := by
      simp only [st₀, refreshOrdered, prog, evalLocalTerm, evalLocalTermSub, select, evalLocalPred]
      exact ⟨Or.inr rfl, hNoteClaim, hBobIn0⟩
    have hGrantNeg1 : govNegated D₁ bc₁ 0 alwaysValidWin
        (fun n _ => evalLocalPred emptyEnv (.lpAuthorEq "alice") n) grant := by
      rw [govNegated_iff]
      refine ⟨Or.inl rfl, revoke, Or.inr (Or.inr rfl),
        ⟨⟨Nat.zero_le 0, fun u hu => by simp [alwaysValidWin] at hu⟩,
         rfl, by simp [directNegates, revoke, grant]⟩, ?_⟩
      rw [govNegated_iff]
      rintro ⟨_, m, hm, ⟨_, _, hDir⟩, _⟩
      rcases hm with rfl | rfl | rfl <;> simp [directNegates, grant, claim, revoke] at hDir
    have hNotIn1 : ¬ st₁.matView claim := by
      intro hMem
      simp only [st₁, refreshOrdered, prog, evalSets, trustedDecl, beq_self_eq_true, ↓reduceIte,
        extractSet, evalLocalTerm, evalLocalTermSub, select, evalLocalPred] at hMem
      rcases hMem with ⟨_, _, ⟨g, ⟨⟨hDg, hNotNegG⟩, hRoleG⟩, _⟩⟩
      rcases hDg with rfl | rfl | rfl
      · exact hNotNegG hGrantNeg1
      · rcases hRoleG with ⟨ptr, hPtr, hR⟩; simp [claim] at hPtr; rw [hPtr] at hR; simp at hR
      · rcases hRoleG with ⟨ptr, hPtr, hR⟩; simp [revoke] at hPtr; rw [hPtr] at hR; simp at hR
    have hInStale : staleView claim := by
      simp only [staleView, refreshViewWithStaleSets, prog, evalLocalTerm, evalLocalTermSub,
        select, evalLocalPred]
      exact ⟨Or.inr (Or.inl rfl), hNoteClaim, hBobIn0⟩
    refine ⟨hIn0, hNotIn1, hInStale, ?_⟩
    intro hEq
    have hInCold : evalProgram D₁ bc₁ prog claim := hEq ▸ hInStale
    rw [← refreshOrdered_eq_cold prog D₁ bc₁] at hInCold
    exact hNotIn1 hInCold

/--
  Buggy ingest order #2 (out-of-order set refresh): refreshes `prog.sets` in REVERSED order
  starting from the previous environment `st.matEnv`, and only then refreshes `prog.body`.
-/
def refreshReversedSets (prog : Program) (st : MatState) (D' : DSet) (bc' : BoundedCausal D') : DSet :=
  let envBad := evalSets D' bc' st.matEnv prog.sets.reverse
  evalLocalTerm D' bc' envBad prog.body

/--
  **Theorem 5 (Counterexample — Declared-Order Necessity in SPEC-21 §3.3):**
  Even when all sets are refreshed *before* the view, refreshing a two-set chain
  `[trusted, endorsed]` in reversed order `[endorsed, trusted]` against the previous environment
  causes `"endorsed"` to read the stale `"trusted"` set; revoking Bob's grant drops `claim` under
  declared-order `refreshOrdered`, yet `claim` still leaks through `refreshReversedSets`!
-/
theorem out_of_order_sets_leaks_revoked_claim :
    ∃ (prog : Program) (D₀ D₁ : DSet) (bc₀ : BoundedCausal D₀) (bc₁ : BoundedCausal D₁) (claim : Delta),
      (∀ d, D₁ d → ¬ d.pointers.isEmpty) ∧
      (D₀ ⊆ᵣ D₁) ∧
      let st₀ := refreshOrdered prog D₀ bc₀
      let st₁ := refreshOrdered prog D₁ bc₁
      let badView := refreshReversedSets prog st₀ D₁ bc₁
      st₀.matView claim ∧
      ¬ st₁.matView claim ∧
      badView claim ∧
      badView ≠ evalProgram D₁ bc₁ prog := by
  let grant : Delta := {
    id := 1, author := "bob", timestamp := 10
    pointers := [⟨"role.grant", Target.entity "org:1" (some "grants")⟩]
  }
  let endorse : Delta := {
    id := 2, author := "bob", timestamp := 15
    pointers := [⟨"role.endorse", Target.entity "org:1" (some "endorsements")⟩]
  }
  let claim : Delta := {
    id := 3, author := "bob", timestamp := 20
    pointers := [⟨"role.note", Target.entity "item:1" (some "notes")⟩]
  }
  let revoke : Delta := {
    id := 4, author := "alice", timestamp := 30
    pointers := [⟨"negates", Target.delta 1⟩]
  }
  let D₀ : DSet := fun d => d = grant ∨ d = endorse ∨ d = claim
  let D₁ : DSet := fun d => d = grant ∨ d = endorse ∨ d = claim ∨ d = revoke
  have bc₀ : BoundedCausal D₀ := {
    bound := 3
    id_le_bound := by intro d h; rcases h with rfl | rfl | rfl <;> simp [grant, endorse, claim]
    causal_acyclic := by
      intro n _ hn hNeg
      rcases hn with rfl | rfl | rfl <;> simp [directNegates, grant, endorse, claim] at hNeg
  }
  have bc₁ : BoundedCausal D₁ := {
    bound := 4
    id_le_bound := by
      intro d h; rcases h with rfl | rfl | rfl | rfl <;> simp [grant, endorse, claim, revoke]
    causal_acyclic := by
      intro n d hn hNeg
      rcases hn with rfl | rfl | rfl | rfl
      · simp [directNegates, grant] at hNeg
      · simp [directNegates, endorse] at hNeg
      · simp [directNegates, claim] at hNeg
      · simp [directNegates, revoke] at hNeg; rw [hNeg]; simp [revoke]
  }
  let trustedDecl : SetDecl := {
    name := "trusted"
    fromTerm := .ltSelect (.lpHasRole "role.grant") (.ltMask (.lpAuthorEq "alice") .ltInput)
    take := .exAuthor
  }
  let endorsedDecl : SetDecl := {
    name := "endorsed"
    fromTerm := .ltSelect (.lpAnd (.lpHasRole "role.endorse") (.lpAuthorInSet "trusted")) .ltInput
    take := .exAuthor
  }
  let prog : Program := {
    sets := [trustedDecl, endorsedDecl]
    body := .ltSelect (.lpAnd (.lpHasRole "role.note") (.lpAuthorInSet "endorsed")) .ltInput
  }
  refine ⟨prog, D₀, D₁, bc₀, bc₁, claim, ?_, ?_, ?_⟩
  · intro d h; rcases h with rfl | rfl | rfl | rfl <;> simp [grant, endorse, claim, revoke]
  · intro d h; rcases h with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · intro st₀ st₁ badView
    have hGrantSurv0 : maskPred D₀ bc₀ (evalLocalPred emptyEnv (.lpAuthorEq "alice")) grant := by
      refine ⟨Or.inl rfl, ?_⟩
      rw [govNegated_iff]
      rintro ⟨_, m, hm, ⟨_, _, hDir⟩, _⟩
      rcases hm with rfl | rfl | rfl <;> simp [directNegates, grant, endorse, claim] at hDir
    have hTrusted0 : st₀.matEnv "trusted" "bob" := by
      simp only [st₀, refreshOrdered, evalSets, prog, trustedDecl, endorsedDecl,
        extractSet, evalLocalTerm, evalLocalTermSub, select]
      have hNe : ("trusted" == "endorsed") = false := rfl
      simp only [hNe, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      exact ⟨grant, ⟨hGrantSurv0, ⟨⟨"role.grant", Target.entity "org:1" (some "grants")⟩, by simp [grant], rfl⟩⟩, rfl⟩
    have hEndorsed0 : st₀.matEnv "endorsed" "bob" := by
      simp only [st₀, refreshOrdered, evalSets, prog, trustedDecl, endorsedDecl,
        beq_self_eq_true, ↓reduceIte, extractSet, evalLocalTerm, evalLocalTermSub, select, evalLocalPred]
      refine ⟨endorse, ⟨Or.inr (Or.inl rfl),
        ⟨⟨"role.endorse", Target.entity "org:1" (some "endorsements")⟩, by simp [endorse], rfl⟩,
        ?_⟩, rfl⟩
      exact ⟨grant, ⟨hGrantSurv0, ⟨⟨"role.grant", Target.entity "org:1" (some "grants")⟩, by simp [grant], rfl⟩⟩, rfl⟩
    have hIn0 : st₀.matView claim := by
      simp only [st₀, refreshOrdered, prog, evalLocalTerm, evalLocalTermSub, select, evalLocalPred]
      exact ⟨Or.inr (Or.inr rfl),
        ⟨⟨"role.note", Target.entity "item:1" (some "notes")⟩, by simp [claim], rfl⟩, hEndorsed0⟩
    have hGrantNeg1 : govNegated D₁ bc₁ 0 alwaysValidWin
        (fun n _ => evalLocalPred emptyEnv (.lpAuthorEq "alice") n) grant := by
      rw [govNegated_iff]
      refine ⟨Or.inl rfl, revoke, Or.inr (Or.inr (Or.inr rfl)),
        ⟨⟨Nat.zero_le 0, fun u hu => by simp [alwaysValidWin] at hu⟩,
         rfl, by simp [directNegates, revoke, grant]⟩, ?_⟩
      rw [govNegated_iff]
      rintro ⟨_, m, hm, ⟨_, _, hDir⟩, _⟩
      rcases hm with rfl | rfl | rfl | rfl <;> simp [directNegates, grant, endorse, claim, revoke] at hDir
    have hNotIn1 : ¬ st₁.matView claim := by
      intro hMem
      simp only [st₁, refreshOrdered, prog, evalSets, trustedDecl, endorsedDecl,
        beq_self_eq_true, ↓reduceIte, extractSet, evalLocalTerm, evalLocalTermSub, select, evalLocalPred] at hMem
      rcases hMem with ⟨_, _, ⟨e, ⟨_, _, ⟨g, ⟨⟨hDg, hNotNegG⟩, hRoleG⟩, _⟩⟩, _⟩⟩
      rcases hDg with rfl | rfl | rfl | rfl
      · exact hNotNegG hGrantNeg1
      · rcases hRoleG with ⟨ptr, hPtr, hR⟩; simp [endorse] at hPtr; rw [hPtr] at hR; simp at hR
      · rcases hRoleG with ⟨ptr, hPtr, hR⟩; simp [claim] at hPtr; rw [hPtr] at hR; simp at hR
      · rcases hRoleG with ⟨ptr, hPtr, hR⟩; simp [revoke] at hPtr; rw [hPtr] at hR; simp at hR
    have hInBad : badView claim := by
      simp only [badView, refreshReversedSets, prog, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, evalSets, trustedDecl, endorsedDecl,
        evalLocalTerm, evalLocalTermSub, select, evalLocalPred]
      refine ⟨Or.inr (Or.inr (Or.inl rfl)),
        ⟨⟨"role.note", Target.entity "item:1" (some "notes")⟩, by simp [claim], rfl⟩, ?_⟩
      have hNe : ("endorsed" == "trusted") = false := rfl
      simp only [hNe, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, extractSet]
      refine ⟨endorse, ⟨Or.inr (Or.inl rfl),
        ⟨⟨"role.endorse", Target.entity "org:1" (some "endorsements")⟩, by simp [endorse], rfl⟩,
        hTrusted0⟩, rfl⟩
    refine ⟨hIn0, hNotIn1, hInBad, ?_⟩
    intro hEq
    have hInCold : evalProgram D₁ bc₁ prog claim := hEq ▸ hInBad
    rw [← refreshOrdered_eq_cold prog D₁ bc₁] at hInCold
    exact hNotIn1 hInCold

end Rhizomatic.SameIngest
