/-
  Rhizomatic Formal Kernel — Reactor Evidence Semilattice & Incremental Equivalence
  (Issue #190, SPEC-1 §4–§5, SPEC-4 §1–§3)

  Part A — Issue #190 (Signature-Shadowing Bug & Evidence Join-Semilattice):
  Because `Delta.id = hash(claims)` excludes `sig`, both TS and Rust reactors keeping the
  first-arriving copy of an `id` allow a pre-ingested unsigned copy to shadow a later
  verified signed copy — breaking CRDT commutativity and signature verification.
  Proves:
  1. `keepFirst_not_commutative` — formal counterexample reproducing Issue #190.
  2. `mergeSig_comm`, `mergeSig_assoc`, `mergeSig_idem` — upgrading `none ↦ some sig`
     forms a true join-semilattice.
  3. `unsigned_cannot_shadow_signed` — pre-ingesting an unsigned copy before a verified
     signed copy ALWAYS retains the verified signature.

  Part B — SPEC-4 §1 Incremental Reactor Equivalence:
  Models a stateful indexed reactor (`entries`, `targetsIdx`, `negatorsIdx`) with
  idempotent single-delta `ingestOne` and proves:
  4. `emptyReactor_inv`, `ingestOne_preserves_inv`, `ingestList_preserves_inv` — incremental
     `targetsIdx` and `negatorsIdx` ALWAYS match cold batch evaluation over `toDSet r`.
  5. `ingestList_mem_iff`, `ingest_order_independent` — any two delta streams with the same
     elements converge to the exact same `DSet` (and therefore identical `maskDrop`).
  6. `negation_before_target_converges` — ingesting `[retract, claim]` vs. `[claim, retract]`
     yields identical `DSet` and identical index memberships.
-/

import Rhizomatic.Core

namespace Rhizomatic.Reactor

open Rhizomatic.Core

/-! ### Part A: Issue #190 — Evidence Join-Semilattice vs. First-Write-Wins Dedup -/

/-- Abstract verified detached signature over `Delta.id` (e.g., 64-byte Ed25519 signature). -/
abbrev Sig := Nat

/-- First-write-wins dedup (the buggy behavior reported in bombadil-labs/rhizomatic#190). -/
def keepFirst (existing _incoming : Option Sig) : Option Sig :=
  existing

/--
  **Evidence Join-Semilattice (`none ⊔ some s = some s`):**
  Upgrades an unsigned stored delta when a verified signed copy of the same `id` arrives;
  deterministic canonical tie-break (`min`) if two distinct valid signatures ever exist.
-/
def mergeSig : Option Sig → Option Sig → Option Sig
  | none, s => s
  | s, none => s
  | some s₁, some s₂ => some (min s₁ s₂)

/--
  **Theorem 1 (Issue #190 Counterexample) — First-Write-Wins Violates CRDT Commutativity:**
  Ingesting an unsigned copy (`none`) before a signed copy (`some s`) yields `none`,
  whereas the reverse order yields `some s`.
-/
theorem keepFirst_not_commutative :
    ∃ (a b : Option Sig), keepFirst a b ≠ keepFirst b a := by
  refine ⟨none, some 42, ?_⟩
  simp [keepFirst]

/-- **Theorem 2 — Evidence Semilattice Laws (Commutativity, Associativity, Idempotence):** -/
theorem mergeSig_comm (a b : Option Sig) : mergeSig a b = mergeSig b a := by
  cases a <;> cases b <;> simp [mergeSig, Nat.min_comm]

theorem mergeSig_assoc (a b c : Option Sig) :
    mergeSig (mergeSig a b) c = mergeSig a (mergeSig b c) := by
  cases a <;> cases b <;> cases c <;> simp [mergeSig, Nat.min_assoc]

theorem mergeSig_idem (a : Option Sig) : mergeSig a a = a := by
  cases a <;> simp [mergeSig]

/--
  **Theorem 3 (Issue #190 Fix) — Pre-Ingested Unsigned Copy Cannot Shadow a Verified Signature:**
  Regardless of whether the unsigned copy arrives before or after the signed copy `some s`,
  the merged record ALWAYS retains `some s`.
-/
theorem unsigned_cannot_shadow_signed (s : Sig) :
    mergeSig none (some s) = some s ∧ mergeSig (some s) none = some s :=
  ⟨rfl, rfl⟩

/-! ### Part B: SPEC-4 §1 — Incremental Indexed Reactor & Order Independence -/

/-- Declarative entity-targeting predicate (SPEC-17 §3 `targets(e)`). -/
def targetsEntity (e : EntityId) (d : Delta) : Prop :=
  ∃ p ∈ d.pointers, ∃ ctx, p.target = Target.entity e ctx

/-- Decidable check for `targetsEntity`. -/
def ptrTargetsEntity (e : EntityId) (p : Pointer) : Bool :=
  match p.target with
  | Target.entity e' _ => e' == e
  | _ => false

def targetsEntityBool (e : EntityId) (d : Delta) : Bool :=
  d.pointers.any (ptrTargetsEntity e)

private theorem targetsEntityBool_iff (e : EntityId) (d : Delta) :
    targetsEntityBool e d = true ↔ targetsEntity e d := by
  unfold targetsEntityBool targetsEntity
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p, hp, hMatch⟩
    cases hT : p.target with
    | entity e' ctx =>
      simp [ptrTargetsEntity, hT] at hMatch
      exact ⟨p, hp, ctx, by rw [hT, hMatch]⟩
    | delta _ => simp [ptrTargetsEntity, hT] at hMatch
    | prim _ => simp [ptrTargetsEntity, hT] at hMatch
  · rintro ⟨p, hp, ctx, hT⟩
    exact ⟨p, hp, by simp [ptrTargetsEntity, hT]⟩

/-- Decidable check for `{role: "negates", target: DeltaRef(tid)}`. -/
def ptrNegatesId (tid : DeltaId) (p : Pointer) : Bool :=
  p.role == "negates" &&
    match p.target with
    | Target.delta id' => id' == tid
    | _ => false

def directNegatesIdBool (tid : DeltaId) (n : Delta) : Bool :=
  n.pointers.any (ptrNegatesId tid)

private theorem directNegatesIdBool_iff (tid : DeltaId) (n : Delta) :
    directNegatesIdBool tid n = true ↔ ⟨"negates", Target.delta tid⟩ ∈ n.pointers := by
  unfold directNegatesIdBool
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p, hp, hMatch⟩
    cases p with
    | mk role target =>
      cases target with
      | delta id' =>
        simp [ptrNegatesId] at hMatch
        rcases hMatch with ⟨rfl, rfl⟩
        exact hp
      | entity _ _ => simp [ptrNegatesId] at hMatch
      | prim _ => simp [ptrNegatesId] at hMatch
  · intro hp
    exact ⟨⟨"negates", Target.delta tid⟩, hp, by simp [ptrNegatesId]⟩

/-- Stateful indexed Reactor (SPEC-4 §3: log + `targets` index + `negators` index). -/
structure ReactorState where
  entries : List Delta
  targetsIdx : EntityId → List Delta
  negatorsIdx : DeltaId → List Delta

def emptyReactor : ReactorState where
  entries := []
  targetsIdx := fun _ => []
  negatorsIdx := fun _ => []

/-- The extensional `DSet` corresponding to the reactor's accepted log. -/
def toDSet (r : ReactorState) : DSet :=
  fun d => d ∈ r.entries

/-- Idempotent single-delta incremental ingest (SPEC-4 §2). -/
def ingestOne (r : ReactorState) (d : Delta) : ReactorState :=
  if d ∈ r.entries then
    r
  else
    { entries := d :: r.entries
      targetsIdx := fun e =>
        if targetsEntityBool e d then d :: r.targetsIdx e else r.targetsIdx e
      negatorsIdx := fun tid =>
        if directNegatesIdBool tid d then d :: r.negatorsIdx tid else r.negatorsIdx tid }

def ingestList (r : ReactorState) (ds : List Delta) : ReactorState :=
  ds.foldl ingestOne r

/--
  **Incremental Equivalence Invariant (SPEC-4 §1):**
  Both secondary indexes (`targetsIdx` and `negatorsIdx`) contain the EXACT same deltas
  as cold batch queries over `toDSet r`.
-/
def ReactorInv (r : ReactorState) : Prop :=
  (∀ e d, d ∈ r.targetsIdx e ↔ (toDSet r d ∧ targetsEntity e d)) ∧
  (∀ tid n, n ∈ r.negatorsIdx tid ↔ (toDSet r n ∧ ⟨"negates", Target.delta tid⟩ ∈ n.pointers))

theorem emptyReactor_inv : ReactorInv emptyReactor := by
  constructor
  · intro e d; simp [emptyReactor, toDSet]
  · intro tid n; simp [emptyReactor, toDSet]

/-- **Theorem 4 — Incremental Maintenance Preserves Exact Batch Equivalence:** -/
theorem ingestOne_preserves_inv (r : ReactorState) (d : Delta) (hInv : ReactorInv r) :
    ReactorInv (ingestOne r d) := by
  unfold ingestOne
  split
  · exact hInv
  · next hNotIn =>
    constructor
    · intro e x
      simp only [toDSet, List.mem_cons]
      cases hT : targetsEntityBool e d with
      | true =>
        simp only [↓reduceIte, List.mem_cons]
        rw [hInv.1 e x]
        constructor
        · rintro (rfl | ⟨hIn, hTgt⟩)
          · exact ⟨Or.inl rfl, (targetsEntityBool_iff e x).mp hT⟩
          · exact ⟨Or.inr hIn, hTgt⟩
        · rintro ⟨rfl | hIn, hTgt⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hIn, hTgt⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hInv.1 e x]
        constructor
        · rintro ⟨hIn, hTgt⟩
          exact ⟨Or.inr hIn, hTgt⟩
        · rintro ⟨rfl | hIn, hTgt⟩
          · exfalso
            have hTrue := (targetsEntityBool_iff e x).mpr hTgt
            rw [hT] at hTrue
            cases hTrue
          · exact ⟨hIn, hTgt⟩
    · intro tid x
      simp only [toDSet, List.mem_cons]
      cases hN : directNegatesIdBool tid d with
      | true =>
        simp only [↓reduceIte, List.mem_cons]
        rw [hInv.2 tid x]
        constructor
        · rintro (rfl | ⟨hIn, hNeg⟩)
          · exact ⟨Or.inl rfl, (directNegatesIdBool_iff tid x).mp hN⟩
          · exact ⟨Or.inr hIn, hNeg⟩
        · rintro ⟨rfl | hIn, hNeg⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hIn, hNeg⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hInv.2 tid x]
        constructor
        · rintro ⟨hIn, hNeg⟩
          exact ⟨Or.inr hIn, hNeg⟩
        · rintro ⟨rfl | hIn, hNeg⟩
          · exfalso
            have hTrue := (directNegatesIdBool_iff tid x).mpr hNeg
            rw [hN] at hTrue
            cases hTrue
          · exact ⟨hIn, hNeg⟩

theorem ingestList_preserves_inv (r : ReactorState) (ds : List Delta) (hInv : ReactorInv r) :
    ReactorInv (ingestList r ds) := by
  induction ds generalizing r with
  | nil => exact hInv
  | cons d rest ih =>
    exact ih (ingestOne r d) (ingestOne_preserves_inv r d hInv)

private theorem ingestOne_mem_iff (r : ReactorState) (d x : Delta) :
    x ∈ (ingestOne r d).entries ↔ x = d ∨ x ∈ r.entries := by
  unfold ingestOne
  split
  · next hIn =>
    constructor
    · intro hx; exact Or.inr hx
    · rintro (rfl | hx)
      · exact hIn
      · exact hx
  · simp [List.mem_cons]

theorem ingestList_mem_iff (r : ReactorState) (ds : List Delta) (x : Delta) :
    x ∈ (ingestList r ds).entries ↔ x ∈ ds ∨ x ∈ r.entries := by
  induction ds generalizing r with
  | nil => simp [ingestList]
  | cons d rest ih =>
    simp only [ingestList, List.foldl_cons] at ih ⊢
    rw [ih (ingestOne r d), ingestOne_mem_iff]
    simp only [List.mem_cons]
    constructor
    · rintro (hRest | hEq | hIn)
      · exact Or.inl (Or.inr hRest)
      · exact Or.inl (Or.inl hEq)
      · exact Or.inr hIn
    · rintro ((hEq | hRest) | hIn)
      · exact Or.inr (Or.inl hEq)
      · exact Or.inl hRest
      · exact Or.inr (Or.inr hIn)

/--
  **Theorem 5 — Ingestion-Order Independence (SPEC-4 §2):**
  Any two streams `xs` and `ys` containing the same deltas in ANY order (including
  duplicates and negations arriving before their targets) converge to the exact same
  `DSet`, and hence identical `targetsIdx` and `negatorsIdx` memberships.
-/
theorem ingest_order_independent (xs ys : List Delta) (hSame : ∀ d, d ∈ xs ↔ d ∈ ys) :
    toDSet (ingestList emptyReactor xs) = toDSet (ingestList emptyReactor ys) := by
  funext d
  apply propext
  simp only [toDSet]
  rw [ingestList_mem_iff, ingestList_mem_iff]
  simp only [emptyReactor, List.not_mem_nil, or_false]
  exact hSame d

/--
  **Theorem 6 — Negation-Before-Target Convergence:**
  Ingesting `[retract, claim]` vs. `[claim, retract]` yields identical `toDSet` and
  identical `targetsIdx` / `negatorsIdx` memberships.
-/
theorem negation_before_target_converges (claim retract : Delta) :
    let r₁ := ingestList emptyReactor [retract, claim]
    let r₂ := ingestList emptyReactor [claim, retract]
    toDSet r₁ = toDSet r₂ ∧
    (∀ e d, d ∈ r₁.targetsIdx e ↔ d ∈ r₂.targetsIdx e) ∧
    (∀ tid n, n ∈ r₁.negatorsIdx tid ↔ n ∈ r₂.negatorsIdx tid) := by
  intro r₁ r₂
  have hEq : toDSet r₁ = toDSet r₂ := by
    apply ingest_order_independent
    intro d
    simp [List.mem_cons, or_comm]
  have hInv₁ : ReactorInv r₁ := ingestList_preserves_inv emptyReactor _ emptyReactor_inv
  have hInv₂ : ReactorInv r₂ := ingestList_preserves_inv emptyReactor _ emptyReactor_inv
  refine ⟨hEq, ?_, ?_⟩
  · intro e d
    rw [hInv₁.1 e d, hInv₂.1 e d, hEq]
  · intro tid n
    rw [hInv₁.2 tid n, hInv₂.2 tid n, hEq]

end Rhizomatic.Reactor
