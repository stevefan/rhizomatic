/-
  Rhizomatic Formal Kernel — L2 Operator Algebra, Optimizer Rewrites,
  Stratified `inView` Reflection & Full-Grammar SPEC-17 Anchored Soundness
  (SPEC-2 §1–§4, SPEC-17 §4–§5)

  Formalizes the L2 query AST, query-optimizer rewrite laws, decidable subsumption,
  depth-1 `inView` stratification, and full-AST SPEC-17 anchored read soundness.
  Zero `sorry`, zero custom axioms, zero external dependencies.

  Machine-checked theorems:
  1. `subsumes_sound` — syntactic predicate subsumption (`Pred₁ ⊑ Pred₂`) is sound for
     Reactor dispatch optimization (never under-matches).
  2. `select_inter`, `select_diff`, `select_strat_comp` — safe algebraic pushdown rewrites
     (including `select` composition under depth-1 ambient `inView`).
  3. `local_inView_breaks_select_comp` — counterexample proving why `inView` MUST read the
     ambient input `I` rather than the enclosing operator's operand.
  4. `maskDrop_union_not_distributive` — counterexample proving pushing `mask(drop)` inside
     `union` is UNSOUND (a negation in `B` suppresses a claim in `A`).
  5. `unstratified_inView_no_fixpoint` — liar-paradox proof justifying SPEC-2 §3.1's
     permanent depth-1 ban on nested `inView`.
  6. `inView_lowering_exact` — lowering `inView(t, ex)` once per operator application into
     a static `inSet` predicate is exact.
  7. `evalPureTerm_negation_closed_agree` & `anchored_pure_term_sound` — **Full-Grammar
     SPEC-17 Anchored Soundness**: by structural induction over ALL 7 operators of
     `PureTerm` (`input`, `select`, `union`, `intersect`, `difference`, `mask(drop)`,
     `mask(trust)`), evaluating any anchored term over `Scope D E` equals evaluating over `D`.
-/

import Rhizomatic.Core
import Rhizomatic.GovernedNegation

namespace Rhizomatic.AlgebraL2

open Rhizomatic.Core
open Rhizomatic.GovernedNegation

/-! ### 1. Reflection-Free L2 Predicate & Term AST (SPEC-2 §3–§4) -/

/-- Reflection-free L2 predicate grammar (SPEC-2 §3). -/
inductive PurePred where
  | pTrue
  | pFalse
  | pAuthorEq (a : AuthorId)
  | pTargetsEntity (e : EntityId)
  | pHasRole (r : Role)
  | pAnd (p q : PurePred)
  | pOr (p q : PurePred)
  | pNot (p : PurePred)
  deriving DecidableEq, Repr

def evalPurePred : PurePred → Delta → Prop
  | .pTrue, _ => True
  | .pFalse, _ => False
  | .pAuthorEq a, d => d.author = a
  | .pTargetsEntity e, d => ∃ p ∈ d.pointers, ∃ ctx, p.target = Target.entity e ctx
  | .pHasRole r, d => ∃ p ∈ d.pointers, p.role = r
  | .pAnd p q, d => evalPurePred p d ∧ evalPurePred q d
  | .pOr p q, d => evalPurePred p d ∨ evalPurePred q d
  | .pNot p, d => ¬ evalPurePred p d

/--
  Decidable syntactic predicate subsumption checker (`Pred₁ ⊑ Pred₂`, SPEC-2 §3)
  used by Reactor dispatch to avoid scanning irrelevant subscriptions.
-/
def subsumes : PurePred → PurePred → Bool
  | .pFalse, _ => true
  | _, .pTrue => true
  | .pAnd p₁ p₂, q => subsumes p₁ q || subsumes p₂ q
  | p, .pAnd q₁ q₂ => subsumes p q₁ && subsumes p q₂
  | .pOr p₁ p₂, q => subsumes p₁ q && subsumes p₂ q
  | p, .pOr q₁ q₂ => subsumes p q₁ || subsumes p q₂
  | p, q => p == q

/--
  **Theorem 1 — Soundness of Decidable Predicate Subsumption (SPEC-2 §3):**
  Whenever `subsumes p q = true`, EVERY delta matching `p` also matches `q` (the Reactor's
  dispatch optimizer can never under-match).
-/
theorem subsumes_sound : ∀ p q : PurePred, subsumes p q = true →
    ∀ d, evalPurePred p d → evalPurePred q d
  | .pFalse, _, _, _, h => False.elim h
  | _, .pTrue, _, _, _ => trivial
  | .pAnd p₁ p₂, .pFalse, hSub, d, ⟨h1, h2⟩ => by
    simp only [subsumes, Bool.or_eq_true] at hSub
    rcases hSub with h | h
    · exact subsumes_sound p₁ .pFalse h d h1
    · exact subsumes_sound p₂ .pFalse h d h2
  | .pAnd p₁ p₂, .pAuthorEq a, hSub, d, ⟨h1, h2⟩ => by
    simp only [subsumes, Bool.or_eq_true] at hSub
    rcases hSub with h | h
    · exact subsumes_sound p₁ (.pAuthorEq a) h d h1
    · exact subsumes_sound p₂ (.pAuthorEq a) h d h2
  | .pAnd p₁ p₂, .pTargetsEntity e, hSub, d, ⟨h1, h2⟩ => by
    simp only [subsumes, Bool.or_eq_true] at hSub
    rcases hSub with h | h
    · exact subsumes_sound p₁ (.pTargetsEntity e) h d h1
    · exact subsumes_sound p₂ (.pTargetsEntity e) h d h2
  | .pAnd p₁ p₂, .pHasRole r, hSub, d, ⟨h1, h2⟩ => by
    simp only [subsumes, Bool.or_eq_true] at hSub
    rcases hSub with h | h
    · exact subsumes_sound p₁ (.pHasRole r) h d h1
    · exact subsumes_sound p₂ (.pHasRole r) h d h2
  | .pAnd p₁ p₂, .pAnd q₁ q₂, hSub, d, ⟨h1, h2⟩ => by
    simp only [subsumes, Bool.or_eq_true] at hSub
    rcases hSub with h | h
    · exact subsumes_sound p₁ (.pAnd q₁ q₂) h d h1
    · exact subsumes_sound p₂ (.pAnd q₁ q₂) h d h2
  | .pAnd p₁ p₂, .pOr q₁ q₂, hSub, d, ⟨h1, h2⟩ => by
    simp only [subsumes, Bool.or_eq_true] at hSub
    rcases hSub with h | h
    · exact subsumes_sound p₁ (.pOr q₁ q₂) h d h1
    · exact subsumes_sound p₂ (.pOr q₁ q₂) h d h2
  | .pAnd p₁ p₂, .pNot q, hSub, d, ⟨h1, h2⟩ => by
    simp only [subsumes, Bool.or_eq_true] at hSub
    rcases hSub with h | h
    · exact subsumes_sound p₁ (.pNot q) h d h1
    · exact subsumes_sound p₂ (.pNot q) h d h2
  | .pTrue, .pAnd q₁ q₂, hSub, d, hd => by
    simp only [subsumes, Bool.and_eq_true] at hSub
    exact ⟨subsumes_sound .pTrue q₁ hSub.1 d hd, subsumes_sound .pTrue q₂ hSub.2 d hd⟩
  | .pAuthorEq a, .pAnd q₁ q₂, hSub, d, hd => by
    simp only [subsumes, Bool.and_eq_true] at hSub
    exact ⟨subsumes_sound (.pAuthorEq a) q₁ hSub.1 d hd, subsumes_sound (.pAuthorEq a) q₂ hSub.2 d hd⟩
  | .pTargetsEntity e, .pAnd q₁ q₂, hSub, d, hd => by
    simp only [subsumes, Bool.and_eq_true] at hSub
    exact ⟨subsumes_sound (.pTargetsEntity e) q₁ hSub.1 d hd,
      subsumes_sound (.pTargetsEntity e) q₂ hSub.2 d hd⟩
  | .pHasRole r, .pAnd q₁ q₂, hSub, d, hd => by
    simp only [subsumes, Bool.and_eq_true] at hSub
    exact ⟨subsumes_sound (.pHasRole r) q₁ hSub.1 d hd, subsumes_sound (.pHasRole r) q₂ hSub.2 d hd⟩
  | .pOr p₁ p₂, .pAnd q₁ q₂, hSub, d, hd => by
    simp only [subsumes, Bool.and_eq_true] at hSub
    exact ⟨subsumes_sound (.pOr p₁ p₂) q₁ hSub.1 d hd, subsumes_sound (.pOr p₁ p₂) q₂ hSub.2 d hd⟩
  | .pNot p, .pAnd q₁ q₂, hSub, d, hd => by
    simp only [subsumes, Bool.and_eq_true] at hSub
    exact ⟨subsumes_sound (.pNot p) q₁ hSub.1 d hd, subsumes_sound (.pNot p) q₂ hSub.2 d hd⟩
  | .pOr p₁ p₂, .pFalse, hSub, d, hd => by
    simp only [subsumes, Bool.and_eq_true] at hSub
    rcases hd with h1 | h2
    · exact subsumes_sound p₁ .pFalse hSub.1 d h1
    · exact subsumes_sound p₂ .pFalse hSub.2 d h2
  | .pOr p₁ p₂, .pAuthorEq a, hSub, d, hd => by
    simp only [subsumes, Bool.and_eq_true] at hSub
    rcases hd with h1 | h2
    · exact subsumes_sound p₁ (.pAuthorEq a) hSub.1 d h1
    · exact subsumes_sound p₂ (.pAuthorEq a) hSub.2 d h2
  | .pOr p₁ p₂, .pTargetsEntity e, hSub, d, hd => by
    simp only [subsumes, Bool.and_eq_true] at hSub
    rcases hd with h1 | h2
    · exact subsumes_sound p₁ (.pTargetsEntity e) hSub.1 d h1
    · exact subsumes_sound p₂ (.pTargetsEntity e) hSub.2 d h2
  | .pOr p₁ p₂, .pHasRole r, hSub, d, hd => by
    simp only [subsumes, Bool.and_eq_true] at hSub
    rcases hd with h1 | h2
    · exact subsumes_sound p₁ (.pHasRole r) hSub.1 d h1
    · exact subsumes_sound p₂ (.pHasRole r) hSub.2 d h2
  | .pOr p₁ p₂, .pOr q₁ q₂, hSub, d, hd => by
    simp only [subsumes, Bool.and_eq_true] at hSub
    rcases hd with h1 | h2
    · exact subsumes_sound p₁ (.pOr q₁ q₂) hSub.1 d h1
    · exact subsumes_sound p₂ (.pOr q₁ q₂) hSub.2 d h2
  | .pOr p₁ p₂, .pNot q, hSub, d, hd => by
    simp only [subsumes, Bool.and_eq_true] at hSub
    rcases hd with h1 | h2
    · exact subsumes_sound p₁ (.pNot q) hSub.1 d h1
    · exact subsumes_sound p₂ (.pNot q) hSub.2 d h2
  | .pTrue, .pOr q₁ q₂, hSub, d, hd => by
    simp only [subsumes, Bool.or_eq_true] at hSub
    rcases hSub with h | h
    · exact Or.inl (subsumes_sound .pTrue q₁ h d hd)
    · exact Or.inr (subsumes_sound .pTrue q₂ h d hd)
  | .pAuthorEq a, .pOr q₁ q₂, hSub, d, hd => by
    simp only [subsumes, Bool.or_eq_true] at hSub
    rcases hSub with h | h
    · exact Or.inl (subsumes_sound (.pAuthorEq a) q₁ h d hd)
    · exact Or.inr (subsumes_sound (.pAuthorEq a) q₂ h d hd)
  | .pTargetsEntity e, .pOr q₁ q₂, hSub, d, hd => by
    simp only [subsumes, Bool.or_eq_true] at hSub
    rcases hSub with h | h
    · exact Or.inl (subsumes_sound (.pTargetsEntity e) q₁ h d hd)
    · exact Or.inr (subsumes_sound (.pTargetsEntity e) q₂ h d hd)
  | .pHasRole r, .pOr q₁ q₂, hSub, d, hd => by
    simp only [subsumes, Bool.or_eq_true] at hSub
    rcases hSub with h | h
    · exact Or.inl (subsumes_sound (.pHasRole r) q₁ h d hd)
    · exact Or.inr (subsumes_sound (.pHasRole r) q₂ h d hd)
  | .pNot p, .pOr q₁ q₂, hSub, d, hd => by
    simp only [subsumes, Bool.or_eq_true] at hSub
    rcases hSub with h | h
    · exact Or.inl (subsumes_sound (.pNot p) q₁ h d hd)
    · exact Or.inr (subsumes_sound (.pNot p) q₂ h d hd)
  | .pTrue, .pFalse, hSub, _, _ => by simp [subsumes] at hSub
  | .pTrue, .pAuthorEq _, hSub, _, _ => by simp [subsumes] at hSub
  | .pTrue, .pTargetsEntity _, hSub, _, _ => by simp [subsumes] at hSub
  | .pTrue, .pHasRole _, hSub, _, _ => by simp [subsumes] at hSub
  | .pTrue, .pNot _, hSub, _, _ => by simp [subsumes] at hSub
  | .pAuthorEq a, .pFalse, hSub, _, _ => by simp [subsumes] at hSub
  | .pAuthorEq a, .pAuthorEq b, hSub, d, hd => by
    simp [subsumes] at hSub; subst hSub; exact hd
  | .pAuthorEq _, .pTargetsEntity _, hSub, _, _ => by simp [subsumes] at hSub
  | .pAuthorEq _, .pHasRole _, hSub, _, _ => by simp [subsumes] at hSub
  | .pAuthorEq _, .pNot _, hSub, _, _ => by simp [subsumes] at hSub
  | .pTargetsEntity _, .pFalse, hSub, _, _ => by simp [subsumes] at hSub
  | .pTargetsEntity _, .pAuthorEq _, hSub, _, _ => by simp [subsumes] at hSub
  | .pTargetsEntity e₁, .pTargetsEntity e₂, hSub, d, hd => by
    simp [subsumes] at hSub; subst hSub; exact hd
  | .pTargetsEntity _, .pHasRole _, hSub, _, _ => by simp [subsumes] at hSub
  | .pTargetsEntity _, .pNot _, hSub, _, _ => by simp [subsumes] at hSub
  | .pHasRole _, .pFalse, hSub, _, _ => by simp [subsumes] at hSub
  | .pHasRole _, .pAuthorEq _, hSub, _, _ => by simp [subsumes] at hSub
  | .pHasRole _, .pTargetsEntity _, hSub, _, _ => by simp [subsumes] at hSub
  | .pHasRole r₁, .pHasRole r₂, hSub, d, hd => by
    simp [subsumes] at hSub; subst hSub; exact hd
  | .pHasRole _, .pNot _, hSub, _, _ => by simp [subsumes] at hSub
  | .pNot _, .pFalse, hSub, _, _ => by simp [subsumes] at hSub
  | .pNot _, .pAuthorEq _, hSub, _, _ => by simp [subsumes] at hSub
  | .pNot _, .pTargetsEntity _, hSub, _, _ => by simp [subsumes] at hSub
  | .pNot _, .pHasRole _, hSub, _, _ => by simp [subsumes] at hSub
  | .pNot p, .pNot q, hSub, d, hd => by
    simp [subsumes] at hSub; subst hSub; exact hd

/-- Reflection-free L2 DSet-sort operator algebra (all 7 DSet operators of SPEC-2 §4). -/
inductive PureTerm where
  | tInput
  | tSelect (p : PurePred) (t : PureTerm)
  | tUnion (t₁ t₂ : PureTerm)
  | tInter (t₁ t₂ : PureTerm)
  | tDiff (t₁ t₂ : PureTerm)
  | tMaskDrop (t : PureTerm)
  | tMaskTrust (p : PurePred) (t : PureTerm)
  deriving DecidableEq, Repr

/-- Trivial always-valid window used to reuse `GovernedNegation.govNegated` for `mask(trust(p))`. -/
def alwaysValidWin : Delta → ValidityWindow :=
  fun _ => { validFrom := 0, validUntil := none }

/-- `mask(trust(p), A)` per SPEC-2 §4.3: negation chains walked strictly within `{n ∈ A : p(n)}`. -/
def maskTrust (A : DSet) (bcA : BoundedCausal A) (p : PurePred) : DSet :=
  fun d => A d ∧ ¬ govNegated A bcA 0 alwaysValidWin (fun n _ => evalPurePred p n) d

/-- Every `PureTerm` evaluates to a subset of its ambient input `D`, bundled with its subset proof. -/
def evalPureTermSub (D : DSet) (bc : BoundedCausal D) : PureTerm → Subtype (fun A : DSet => A ⊆ᵣ D)
  | .tInput => ⟨D, fun _ h => h⟩
  | .tSelect p t =>
    let ⟨A, hA⟩ := evalPureTermSub D bc t
    ⟨select (evalPurePred p) A, fun d h => hA d h.1⟩
  | .tUnion t₁ t₂ =>
    let ⟨A₁, h₁⟩ := evalPureTermSub D bc t₁
    let ⟨A₂, h₂⟩ := evalPureTermSub D bc t₂
    ⟨A₁ ∪ᵣ A₂, fun d h => h.elim (h₁ d) (h₂ d)⟩
  | .tInter t₁ t₂ =>
    let ⟨A₁, h₁⟩ := evalPureTermSub D bc t₁
    let ⟨A₂, _⟩ := evalPureTermSub D bc t₂
    ⟨A₁ ∩ᵣ A₂, fun d h => h₁ d h.1⟩
  | .tDiff t₁ t₂ =>
    let ⟨A₁, h₁⟩ := evalPureTermSub D bc t₁
    let ⟨A₂, _⟩ := evalPureTermSub D bc t₂
    ⟨A₁ \ᵣ A₂, fun d h => h₁ d h.1⟩
  | .tMaskDrop t =>
    let ⟨A, hA⟩ := evalPureTermSub D bc t
    ⟨maskDrop A (boundedCausalOfSubset bc hA), fun d h => hA d h.1⟩
  | .tMaskTrust p t =>
    let ⟨A, hA⟩ := evalPureTermSub D bc t
    ⟨maskTrust A (boundedCausalOfSubset bc hA) p, fun d h => hA d h.1⟩

def evalPureTerm (D : DSet) (bc : BoundedCausal D) (t : PureTerm) : DSet :=
  (evalPureTermSub D bc t).val

theorem evalPureTerm_subset (D : DSet) (bc : BoundedCausal D) (t : PureTerm) :
    evalPureTerm D bc t ⊆ᵣ D :=
  (evalPureTermSub D bc t).property

/-! ### 2. Safe vs. Unsafe Query Optimizer Rewrites (SPEC-2 §1, §4) -/

/-- **Theorem 2a — Safe Pushdown Over `intersect`:** -/
theorem select_inter (p : Pred) (A B : DSet) :
    select p (A ∩ᵣ B) = (select p A ∩ᵣ select p B) := by
  funext d; apply propext
  constructor
  · rintro ⟨⟨hA, hB⟩, hp⟩; exact ⟨⟨hA, hp⟩, ⟨hB, hp⟩⟩
  · rintro ⟨⟨hA, hp⟩, ⟨hB, _⟩⟩; exact ⟨⟨hA, hB⟩, hp⟩

/-- **Theorem 2b — Safe Pushdown Over `difference`:** -/
theorem select_diff (p : Pred) (A B : DSet) :
    select p (A \ᵣ B) = (select p A \ᵣ B) := by
  funext d; apply propext
  constructor
  · rintro ⟨⟨hA, hNotB⟩, hp⟩; exact ⟨⟨hA, hp⟩, hNotB⟩
  · rintro ⟨⟨hA, hp⟩, hNotB⟩; exact ⟨⟨hA, hNotB⟩, hp⟩

/--
  **Theorem 3 (Counterexample) — Pushing `mask(drop)` Into `union` Is Unsound:**
  A negation in `B` suppresses a claim in `A`, so `maskDrop (A ∪ᵣ B) ≠ maskDrop A ∪ᵣ maskDrop B`.
-/
theorem maskDrop_union_not_distributive :
    ∃ (A B : DSet) (bcA : BoundedCausal A) (bcB : BoundedCausal B)
      (bcAB : BoundedCausal (A ∪ᵣ B)),
      maskDrop (A ∪ᵣ B) bcAB ≠ (maskDrop A bcA ∪ᵣ maskDrop B bcB) := by
  let claim : Delta := { id := 1, author := "alice", timestamp := 10, pointers := [] }
  let retract : Delta := {
    id := 2, author := "alice", timestamp := 20
    pointers := [⟨"negates", Target.delta 1⟩]
  }
  let A : DSet := fun d => d = claim
  let B : DSet := fun d => d = retract
  have bcA : BoundedCausal A := {
    bound := 1
    id_le_bound := by intro d h; subst h; simp [claim]
    causal_acyclic := by intro n _ hn hNeg; subst hn; simp [directNegates, claim] at hNeg
  }
  have bcB : BoundedCausal B := {
    bound := 2
    id_le_bound := by intro d h; subst h; simp [retract]
    causal_acyclic := by
      intro n d hn hNeg; subst hn; simp [directNegates, retract] at hNeg; rw [hNeg]; simp [retract]
  }
  have bcAB : BoundedCausal (A ∪ᵣ B) := {
    bound := 2
    id_le_bound := by intro d h; rcases h with rfl | rfl <;> simp [claim, retract]
    causal_acyclic := by
      intro n d hn hNeg
      rcases hn with rfl | rfl
      · simp [directNegates, claim] at hNeg
      · simp [directNegates, retract] at hNeg; rw [hNeg]; simp [retract]
  }
  refine ⟨A, B, bcA, bcB, bcAB, ?_⟩
  intro hEq
  have hInRight : (maskDrop A bcA ∪ᵣ maskDrop B bcB) claim := by
    left
    refine ⟨rfl, ?_⟩
    rw [negated_iff bcA claim]
    rintro ⟨n, hn, hDir, _⟩
    subst hn
    simp [directNegates, claim] at hDir
  have hInLeft : maskDrop (A ∪ᵣ B) bcAB claim := hEq.symm ▸ hInRight
  apply hInLeft.2
  rw [negated_iff bcAB claim]
  refine ⟨retract, Or.inr rfl, by simp [directNegates, retract, claim], ?_⟩
  rw [negated_iff bcAB retract]
  rintro ⟨m, hm, hDir, _⟩
  rcases hm with rfl | rfl <;> simp [directNegates, claim, retract] at hDir

/-! ### 3. Stratified Depth-1 `inView` Reflection (SPEC-2 §3.1) -/

inductive ExtractFacet where
  | exAuthor
  | exId
  deriving DecidableEq, Repr

/-- Extract the reflected string set from a `DSet` (SPEC-2 §3.1). -/
def extractSet (ex : ExtractFacet) (R : DSet) : String → Prop :=
  match ex with
  | .exAuthor => fun s => ∃ d, R d ∧ d.author = s
  | .exId => fun s => ∃ d, R d ∧ toString d.id = s

/--
  Depth-1 stratified predicate grammar (SPEC-2 §3.1):
  `spInView` takes a `PureTerm` (reflection-free!) so nested `inView` is **unrepresentable
  by construction**.
-/
inductive StratPred where
  | spPure (p : PurePred)
  | spInView (sub : PureTerm) (ex : ExtractFacet)
  | spAnd (p q : StratPred)
  | spOr (p q : StratPred)
  | spNot (p : StratPred)
  deriving DecidableEq, Repr

/-- Evaluate a `StratPred` against candidate `d` using the **ambient input** `(I, bcI)`. -/
def evalStratPred (I : DSet) (bcI : BoundedCausal I) : StratPred → Delta → Prop
  | .spPure p, d => evalPurePred p d
  | .spInView sub ex, d =>
    let reflected := extractSet ex (evalPureTerm I bcI sub)
    match ex with
    | .exAuthor => reflected d.author
    | .exId => reflected (toString d.id)
  | .spAnd p q, d => evalStratPred I bcI p d ∧ evalStratPred I bcI q d
  | .spOr p q, d => evalStratPred I bcI p d ∨ evalStratPred I bcI q d
  | .spNot p, d => ¬ evalStratPred I bcI p d

/--
  **Theorem 4 — `select` Composition Preserved Under Ambient `inView`:**
  Because `evalStratPred` evaluates `inView` sub-terms against the ambient input `I` (never
  the local operand), `select(p, select(q, X)) = select(and(q, p), X)` holds identically!
-/
theorem select_strat_comp (I : DSet) (bcI : BoundedCausal I)
    (p q : StratPred) (X : DSet) :
    select (evalStratPred I bcI p) (select (evalStratPred I bcI q) X) =
      select (evalStratPred I bcI (.spAnd q p)) X := by
  funext d; apply propext
  constructor
  · rintro ⟨⟨hX, hq⟩, hp⟩; exact ⟨hX, hq, hp⟩
  · rintro ⟨hX, hq, hp⟩; exact ⟨⟨hX, hq⟩, hp⟩

/--
  **Theorem 5 (Counterexample) — Evaluating `inView` Against Local Operand Breaks Composition:**
  If `inView` read the enclosing operator's operand `X` instead of ambient `I`, then
  filtering out a grant in the outer `select` changes what an inner/outer `inView` sees!
-/
theorem local_inView_breaks_select_comp :
    ∃ (D : DSet) (p : Pred) (inViewLocal : DSet → Pred),
      (fun d => D d ∧ p d ∧ inViewLocal (select p D) d) ≠
        (fun d => D d ∧ (p d ∧ inViewLocal D d)) := by
  let grant : Delta := { id := 1, author := "alice", timestamp := 10, pointers := [] }
  let claim : Delta := { id := 2, author := "bob", timestamp := 20, pointers := [] }
  let D : DSet := fun d => d = grant ∨ d = claim
  let p : Pred := fun d => d.author = "bob"
  -- Local inView: "some delta by alice exists in the LOCAL operand"
  let inViewLocal : DSet → Pred := fun X _ => ∃ g, X g ∧ g.author = "alice"
  refine ⟨D, p, inViewLocal, ?_⟩
  intro hEq
  have hRight : (fun d => D d ∧ (p d ∧ inViewLocal D d)) claim :=
    ⟨Or.inr rfl, rfl, grant, Or.inl rfl, rfl⟩
  have hLeft : (fun d => D d ∧ p d ∧ inViewLocal (select p D) d) claim := hEq ▸ hRight
  rcases hLeft.2.2 with ⟨g, ⟨_, hBob⟩, hAlice⟩
  simp only [p] at hBob
  rw [hAlice] at hBob
  simp at hBob

/--
  **Theorem 6 — Liar Paradox / No-Fixpoint Proof for Unstratified `inView` (SPEC-2 §3.1):**
  Allowing unstratified negative reflection (`d ∈ S ↔ D d ∧ ¬ S d`) has NO solution on any
  non-empty delta set `D` — formally justifying SPEC-2 §3.1's permanent depth-1 stratification.
-/
theorem unstratified_inView_no_fixpoint {D : DSet} (hNonEmpty : ∃ d, D d) :
    ¬ ∃ S : DSet, ∀ d, S d ↔ (D d ∧ ¬ S d) := by
  rintro ⟨S, hFix⟩
  rcases hNonEmpty with ⟨d, hDd⟩
  have h := hFix d
  by_cases hS : S d
  · exact (h.mp hS).2 hS
  · exact hS (h.mpr ⟨hDd, hS⟩)

/--
  **Theorem 7 — `inView` Lowering Equivalence (SPEC-2 §3.1):**
  Lowering `spInView sub ex` once per operator application into a static `inSet` membership
  predicate over `reflected = extractSet ex (evalPureTerm I bcI sub)` is exact.
-/
theorem inView_lowering_exact (I : DSet) (bcI : BoundedCausal I)
    (sub : PureTerm) (ex : ExtractFacet) (X : DSet) :
    let reflected := extractSet ex (evalPureTerm I bcI sub)
    select (evalStratPred I bcI (.spInView sub ex)) X =
      select (fun d => match ex with | .exAuthor => reflected d.author | .exId => reflected (toString d.id)) X :=
  rfl

/-! ### 4. Full-Grammar SPEC-17 Anchored Read Soundness Over ALL 7 `PureTerm` Operators -/

/--
  **Theorem 8 — Full-AST Closure Lemma (`evalPureTerm_negation_closed_agree`):**
  For ANY negation-closed subset `S ⊆ D` (`NegationClosed S D`), ANY `PureTerm` `t` built
  from ALL 7 DSet operators (`input`, `select`, `union`, `intersect`, `difference`,
  `mask(drop)`, `mask(trust)`), and EVERY `x ∈ S`:
  `evalPureTerm S bcS t x ↔ evalPureTerm D bcD t x`!
-/
theorem evalPureTerm_negation_closed_agree {S D : DSet} (bcD : BoundedCausal D)
    (hClosed : NegationClosed S D) :
    ∀ (t : PureTerm) (x : Delta), S x →
      (evalPureTerm S (boundedCausalOfSubset bcD hClosed.1) t x ↔ evalPureTerm D bcD t x)
  | .tInput, x, hSx => by
    simp only [evalPureTerm, evalPureTermSub]
    exact ⟨fun _ => hClosed.1 x hSx, fun _ => hSx⟩
  | .tSelect p t, x, hSx => by
    have ih := evalPureTerm_negation_closed_agree bcD hClosed t x hSx
    simp only [evalPureTerm, evalPureTermSub, select] at ih ⊢
    exact ⟨fun ⟨h1, hp⟩ => ⟨ih.mp h1, hp⟩, fun ⟨h1, hp⟩ => ⟨ih.mpr h1, hp⟩⟩
  | .tUnion t₁ t₂, x, hSx => by
    have ih1 := evalPureTerm_negation_closed_agree bcD hClosed t₁ x hSx
    have ih2 := evalPureTerm_negation_closed_agree bcD hClosed t₂ x hSx
    simp only [evalPureTerm, evalPureTermSub, union] at ih1 ih2 ⊢
    exact ⟨fun h => h.elim (Or.inl ∘ ih1.mp) (Or.inr ∘ ih2.mp),
           fun h => h.elim (Or.inl ∘ ih1.mpr) (Or.inr ∘ ih2.mpr)⟩
  | .tInter t₁ t₂, x, hSx => by
    have ih1 := evalPureTerm_negation_closed_agree bcD hClosed t₁ x hSx
    have ih2 := evalPureTerm_negation_closed_agree bcD hClosed t₂ x hSx
    simp only [evalPureTerm, evalPureTermSub, inter] at ih1 ih2 ⊢
    exact ⟨fun ⟨h1, h2⟩ => ⟨ih1.mp h1, ih2.mp h2⟩, fun ⟨h1, h2⟩ => ⟨ih1.mpr h1, ih2.mpr h2⟩⟩
  | .tDiff t₁ t₂, x, hSx => by
    have ih1 := evalPureTerm_negation_closed_agree bcD hClosed t₁ x hSx
    have ih2 := evalPureTerm_negation_closed_agree bcD hClosed t₂ x hSx
    simp only [evalPureTerm, evalPureTermSub, diff] at ih1 ih2 ⊢
    exact ⟨fun ⟨h1, h2⟩ => ⟨ih1.mp h1, fun h => h2 (ih2.mpr h)⟩,
           fun ⟨h1, h2⟩ => ⟨ih1.mpr h1, fun h => h2 (ih2.mp h)⟩⟩
  | .tMaskDrop t, x, hSx => by
    let bcS := boundedCausalOfSubset bcD hClosed.1
    let AS := evalPureTerm S bcS t
    let AD := evalPureTerm D bcD t
    have hASsubS : AS ⊆ᵣ S := evalPureTerm_subset S bcS t
    have hADsubD : AD ⊆ᵣ D := evalPureTerm_subset D bcD t
    have hClosedA : NegationClosed AS AD := by
      constructor
      · intro y hASy
        have hSy : S y := hASsubS y hASy
        exact (evalPureTerm_negation_closed_agree bcD hClosed t y hSy).mp hASy
      · intro y n hASy hADn hNeg
        have hSy : S y := hASsubS y hASy
        have hDn : D n := hADsubD n hADn
        have hSn : S n := hClosed.2 y n hSy hDn hNeg
        exact (evalPureTerm_negation_closed_agree bcD hClosed t n hSn).mpr hADn
    have ihx := evalPureTerm_negation_closed_agree bcD hClosed t x hSx
    simp only [evalPureTerm, evalPureTermSub, maskDrop]
    constructor
    · rintro ⟨hASx, hNotNegS⟩
      refine ⟨ihx.mp hASx, ?_⟩
      intro hNegD
      exact hNotNegS ((closure_lemma (boundedCausalOfSubset bcD hADsubD) hClosedA hASx).mpr hNegD)
    · rintro ⟨hADx, hNotNegD⟩
      have hASx : AS x := ihx.mpr hADx
      refine ⟨hASx, ?_⟩
      intro hNegS
      exact hNotNegD ((closure_lemma (boundedCausalOfSubset bcD hADsubD) hClosedA hASx).mp hNegS)
  | .tMaskTrust p t, x, hSx => by
    let bcS := boundedCausalOfSubset bcD hClosed.1
    let AS := evalPureTerm S bcS t
    let AD := evalPureTerm D bcD t
    have hASsubS : AS ⊆ᵣ S := evalPureTerm_subset S bcS t
    have hADsubD : AD ⊆ᵣ D := evalPureTerm_subset D bcD t
    have hClosedA : NegationClosed AS AD := by
      constructor
      · intro y hASy
        have hSy : S y := hASsubS y hASy
        exact (evalPureTerm_negation_closed_agree bcD hClosed t y hSy).mp hASy
      · intro y n hASy hADn hNeg
        have hSy : S y := hASsubS y hASy
        have hDn : D n := hADsubD n hADn
        have hSn : S n := hClosed.2 y n hSy hDn hNeg
        exact (evalPureTerm_negation_closed_agree bcD hClosed t n hSn).mpr hADn
    have ihx := evalPureTerm_negation_closed_agree bcD hClosed t x hSx
    simp only [evalPureTerm, evalPureTermSub, maskTrust]
    constructor
    · rintro ⟨hASx, hNotNegS⟩
      refine ⟨ihx.mp hASx, ?_⟩
      intro hNegD
      exact hNotNegS ((governed_closure_lemma (boundedCausalOfSubset bcD hADsubD) hClosedA
        0 alwaysValidWin (fun n _ => evalPurePred p n) hASx).mpr hNegD)
    · rintro ⟨hADx, hNotNegD⟩
      have hASx : AS x := ihx.mpr hADx
      refine ⟨hASx, ?_⟩
      intro hNegS
      exact hNotNegD ((governed_closure_lemma (boundedCausalOfSubset bcD hADsubD) hClosedA
        0 alwaysValidWin (fun n _ => evalPurePred p n) hASx).mp hNegS)

/--
  **Theorem 9 — Full-Grammar SPEC-17 Anchored Soundness (`anchored_pure_term_sound`):**
  For ANY `PureTerm` `t` (arbitrarily nested `select`, `union`, `intersect`, `difference`,
  `mask(drop)`, `mask(trust)`), evaluating `select (targetsAny E) (evalPureTerm (Scope D E) t)`
  produces the EXACT same `DSet` as evaluating over the entire store `D`!
-/
theorem anchored_pure_term_sound (D : DSet) (bcD : BoundedCausal D)
    (E : EntityId → Prop) (t : PureTerm) :
    let hClosed := scope_negation_closed D E
    let bcS := boundedCausalOfSubset bcD hClosed.1
    select (targetsAny E) (evalPureTerm (Scope D E) bcS t) =
      select (targetsAny E) (evalPureTerm D bcD t) := by
  intro hClosed bcS
  funext d
  apply propext
  constructor
  · rintro ⟨hEvalS, hTgt⟩
    have hSd : Scope D E d := evalPureTerm_subset (Scope D E) bcS t d hEvalS
    exact ⟨(evalPureTerm_negation_closed_agree bcD hClosed t d hSd).mp hEvalS, hTgt⟩
  · rintro ⟨hEvalD, hTgt⟩
    have hDd : D d := evalPureTerm_subset D bcD t d hEvalD
    have hSd : Scope D E d := Scope.base hDd hTgt
    exact ⟨(evalPureTerm_negation_closed_agree bcD hClosed t d hSd).mpr hEvalD, hTgt⟩

end Rhizomatic.AlgebraL2
