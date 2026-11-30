/-
  Rhizomatic Formal Kernel — Core Algebra, Negation & Anchored Scope (SPEC-1, SPEC-2, SPEC-17)

  Proves the load-bearing invariants of the Rhizomatic data model and operator algebra:
  1. Grow-only CRDT union laws (commutativity, associativity, idempotence).
  2. Pointwise selection algebra (distributivity over union, predicate composition).
  3. Well-founded negation semantics — surfacing the exact formal condition missing from
     SPEC-2 §4.3's prose sketch: content-addressed acyclicity ALONE is not enough for forward
     negation recursion; FINITENESS (bounded rank in D) is required so `M - rank x` decreases.
  4. Reinstatement laws (odd-length chains suppress, even-length chains reinstate).
  5. SPEC-17 Closure Lemma: if S ⊆ D is negation-closed, then `negated S x ↔ negated D x`
     for every `x ∈ S`.
  6. SPEC-17 Anchored Read Soundness: `select (targetsEntity E) (maskDrop (scope D E))`
     equals `select (targetsEntity E) (maskDrop D)`.
  7. Counterexample theorem (`naive_entity_lens_unsound`): formally proves that a naive
     entity lens `select (targetsEntity E) D` WITHOUT negation closure silently drops
     retractions and diverges from batch evaluation.
-/

namespace Rhizomatic.Core

abbrev DeltaId := Nat
abbrev EntityId := String
abbrev AuthorId := String
abbrev Role := String
abbrev Context := String

inductive Target where
  | entity (id : EntityId) (ctx : Option Context)
  | delta (ref : DeltaId)
  | prim (val : String)
  deriving DecidableEq, Repr

structure Pointer where
  role : Role
  target : Target
  deriving DecidableEq, Repr

structure Delta where
  id : DeltaId
  author : AuthorId
  timestamp : Nat
  pointers : List Pointer
  deriving DecidableEq, Repr

/-- A delta set represented extensionally as a membership predicate (order-independent by P1). -/
abbrev DSet := Delta → Prop

def emptySet : DSet := fun _ => False
def union (A B : DSet) : DSet := fun d => A d ∨ B d
def inter (A B : DSet) : DSet := fun d => A d ∧ B d
def diff (A B : DSet) : DSet := fun d => A d ∧ ¬ B d
def subset (A B : DSet) : Prop := ∀ d, A d → B d

infixl:65 " ∪ᵣ " => union
infixl:70 " ∩ᵣ " => inter
infixl:65 " \\ᵣ " => diff
infix:50 " ⊆ᵣ " => subset

/-- Pointwise predicate over a single delta (SPEC-2 §3). -/
abbrev Pred := Delta → Prop

def select (p : Pred) (D : DSet) : DSet := fun d => D d ∧ p d

def predAnd (p q : Pred) : Pred := fun d => p d ∧ q d
def predOr (p q : Pred) : Pred := fun d => p d ∨ q d
def predNot (p : Pred) : Pred := fun d => ¬ p d

/-! ### 1. Grow-only Set CRDT Laws (SPEC-1 §8) -/

theorem union_comm (A B : DSet) : (A ∪ᵣ B) = (B ∪ᵣ A) := by
  funext d
  exact propext or_comm

theorem union_assoc (A B C : DSet) : ((A ∪ᵣ B) ∪ᵣ C) = (A ∪ᵣ (B ∪ᵣ C)) := by
  funext d
  exact propext or_assoc

theorem union_idem (A : DSet) : (A ∪ᵣ A) = A := by
  funext d
  exact or_self (A d)

/-! ### 2. Pointwise Selection Laws (SPEC-2 §4.1) -/

theorem select_union (p : Pred) (A B : DSet) :
    select p (A ∪ᵣ B) = (select p A ∪ᵣ select p B) := by
  funext d
  apply propext
  constructor
  · rintro ⟨hA | hB, hp⟩
    · exact Or.inl ⟨hA, hp⟩
    · exact Or.inr ⟨hB, hp⟩
  · rintro (⟨hA, hp⟩ | ⟨hB, hp⟩)
    · exact ⟨Or.inl hA, hp⟩
    · exact ⟨Or.inr hB, hp⟩

theorem select_comp (p q : Pred) (D : DSet) :
    select p (select q D) = select (predAnd q p) D := by
  funext d
  apply propext
  constructor
  · rintro ⟨⟨hD, hq⟩, hp⟩
    exact ⟨hD, hq, hp⟩
  · rintro ⟨hD, hq, hp⟩
    exact ⟨⟨hD, hq⟩, hp⟩

/-! ### 3. Content-Addressed Negation Semantics (SPEC-1 §7, SPEC-2 §4.3) -/

/-- `directNegates n d` holds when delta `n` has a `{role: "negates", target: DeltaRef(d.id)}` pointer. -/
def directNegates (n d : Delta) : Prop :=
  ⟨"negates", Target.delta d.id⟩ ∈ n.pointers

/--
  Causal rank acyclicity (SPEC-1 §4 / SPEC-2 §4.3):
  Because `DeltaRef` is a content address, a delta can only negate strictly earlier deltas.
  Here we use `d.id` itself as a strictly increasing causal rank (`d.id < n.id`).

  Crucial formal-spec finding: acyclicity alone does NOT make forward negation recursion
  well-founded (`d → n` increases `id`!). Well-foundedness ALSO requires `D` to have an
  upper bound `bound` on member IDs (finiteness of `D`), so `bound - d.id` strictly decreases.
-/
structure BoundedCausal (D : DSet) where
  bound : Nat
  id_le_bound : ∀ d, D d → d.id ≤ bound
  causal_acyclic : ∀ n d, D n → directNegates n d → d.id < n.id

/--
  Well-founded negation predicate parameterized by fuel `k` (representing remaining rank slack
  `bound - d.id`).
-/
def negatedFuel (D : DSet) : Nat → Delta → Prop
  | 0, _ => False
  | k + 1, d => ∃ n, D n ∧ directNegates n d ∧ ¬ negatedFuel D k n

/-- Monotonicity/stability: once fuel exceeds `bound - d.id`, adding more fuel never changes truth. -/
theorem negatedFuel_irrel {D : DSet} (bc : BoundedCausal D) :
    ∀ k₁ k₂ d, bc.bound - d.id < k₁ → bc.bound - d.id < k₂ →
      (negatedFuel D k₁ d ↔ negatedFuel D k₂ d) := by
  intro k₁
  induction k₁ with
  | zero =>
    intro _ _ h1
    omega
  | succ k₁ ih =>
    intro k₂ d h1 h2
    cases k₂ with
    | zero => omega
    | succ k₂ =>
      simp only [negatedFuel]
      constructor
      · rintro ⟨n, hDn, hNeg, hNot⟩
        refine ⟨n, hDn, hNeg, ?_⟩
        have hlt : d.id < n.id := bc.causal_acyclic n d hDn hNeg
        have hle : n.id ≤ bc.bound := bc.id_le_bound n hDn
        have hsub : bc.bound - n.id < bc.bound - d.id :=
          Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hlt hle) hlt
        have hk1 : bc.bound - n.id < k₁ := Nat.lt_of_lt_of_le hsub (Nat.lt_succ_iff.mp h1)
        have hk2 : bc.bound - n.id < k₂ := Nat.lt_of_lt_of_le hsub (Nat.lt_succ_iff.mp h2)
        intro hNeg2
        exact hNot ((ih k₂ n hk1 hk2).mpr hNeg2)
      · rintro ⟨n, hDn, hNeg, hNot⟩
        refine ⟨n, hDn, hNeg, ?_⟩
        have hlt : d.id < n.id := bc.causal_acyclic n d hDn hNeg
        have hle : n.id ≤ bc.bound := bc.id_le_bound n hDn
        have hsub : bc.bound - n.id < bc.bound - d.id :=
          Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hlt hle) hlt
        have hk1 : bc.bound - n.id < k₁ := Nat.lt_of_lt_of_le hsub (Nat.lt_succ_iff.mp h1)
        have hk2 : bc.bound - n.id < k₂ := Nat.lt_of_lt_of_le hsub (Nat.lt_succ_iff.mp h2)
        intro hNeg1
        exact hNot ((ih k₂ n hk1 hk2).mp hNeg1)

/-- Canonical well-founded negation over a finite causal delta set `D`. -/
def negated (D : DSet) (bc : BoundedCausal D) (d : Delta) : Prop :=
  negatedFuel D (bc.bound + 1) d

/-- The SPEC-2 §4.3 fixpoint equation holds identically for `negated`. -/
theorem negated_iff {D : DSet} (bc : BoundedCausal D) (d : Delta) :
    negated D bc d ↔ ∃ n, D n ∧ directNegates n d ∧ ¬ negated D bc n := by
  unfold negated
  simp only [negatedFuel]
  constructor
  · rintro ⟨n, hDn, hNeg, hNot⟩
    refine ⟨n, hDn, hNeg, ?_⟩
    have hlt : d.id < n.id := bc.causal_acyclic n d hDn hNeg
    have hle : n.id ≤ bc.bound := bc.id_le_bound n hDn
    have hpos : 0 < n.id := Nat.lt_of_le_of_lt (Nat.zero_le d.id) hlt
    have h1 : bc.bound - n.id < bc.bound := Nat.sub_lt (Nat.lt_of_lt_of_le hpos hle) hpos
    have h2 : bc.bound - n.id < bc.bound + 1 := Nat.lt_succ_of_lt h1
    intro hN
    exact hNot ((negatedFuel_irrel bc bc.bound (bc.bound + 1) n h1 h2).mpr hN)
  · rintro ⟨n, hDn, hNeg, hNot⟩
    refine ⟨n, hDn, hNeg, ?_⟩
    have hlt : d.id < n.id := bc.causal_acyclic n d hDn hNeg
    have hle : n.id ≤ bc.bound := bc.id_le_bound n hDn
    have hpos : 0 < n.id := Nat.lt_of_le_of_lt (Nat.zero_le d.id) hlt
    have h1 : bc.bound - n.id < bc.bound := Nat.sub_lt (Nat.lt_of_lt_of_le hpos hle) hpos
    have h2 : bc.bound - n.id < bc.bound + 1 := Nat.lt_succ_of_lt h1
    intro hN
    exact hNot ((negatedFuel_irrel bc bc.bound (bc.bound + 1) n h1 h2).mp hN)

/-- `mask(drop, D)` keeps exactly the non-negated deltas of `D` (SPEC-2 §4.3). -/
def maskDrop (D : DSet) (bc : BoundedCausal D) : DSet :=
  fun d => D d ∧ ¬ negated D bc d

/--
  Reinstatement (SPEC-2 §4.3): if `n` is the unique negator of `d` in `D`, and `r` is an
  un-negated negator of `n` in `D`, then `d` is NOT negated (even-length chain reinstates).
-/
theorem negated_reinstatement {D : DSet} (bc : BoundedCausal D) {d n r : Delta}
    (hUnique : ∀ m, D m → directNegates m d → m = n)
    (hDr : D r) (hNegRN : directNegates r n) (hNotNegR : ¬ negated D bc r) :
    ¬ negated D bc d := by
  rw [negated_iff bc d]
  rintro ⟨m, hDm, hNegMD, hNotNegM⟩
  have hEq : m = n := hUnique m hDm hNegMD
  subst hEq
  apply hNotNegM
  rw [negated_iff bc m]
  exact ⟨r, hDr, hNegRN, hNotNegR⟩

/-! ### 4. SPEC-17 Closure Lemma & Anchored Read Soundness -/

/-- A subset `S ⊆ D` is negation-closed in `D` iff every negator in `D` of a member of `S` lies in `S`. -/
def NegationClosed (S D : DSet) : Prop :=
  (S ⊆ᵣ D) ∧ ∀ x n, S x → D n → directNegates n x → S n

/-- Any subset `S ⊆ D` inherits `BoundedCausal` from `D`. -/
def boundedCausalOfSubset {S D : DSet} (bc : BoundedCausal D) (hSub : S ⊆ᵣ D) :
    BoundedCausal S where
  bound := bc.bound
  id_le_bound := fun d hSd => bc.id_le_bound d (hSub d hSd)
  causal_acyclic := fun n d hSn hNeg => bc.causal_acyclic n d (hSub n hSn) hNeg

/-- Helper: fuel-indexed equivalence on a negation-closed subset. -/
theorem negatedFuel_closure_eq {S D : DSet} (hClosed : NegationClosed S D) :
    ∀ k x, S x → (negatedFuel S k x ↔ negatedFuel D k x) := by
  intro k
  induction k with
  | zero =>
    intro _ _
    simp [negatedFuel]
  | succ k ih =>
    intro x hSx
    simp only [negatedFuel]
    constructor
    · rintro ⟨n, hSn, hNeg, hNotS⟩
      refine ⟨n, hClosed.1 n hSn, hNeg, ?_⟩
      intro hD
      exact hNotS ((ih n hSn).mpr hD)
    · rintro ⟨n, hDn, hNeg, hNotD⟩
      have hSn : S n := hClosed.2 x n hSx hDn hNeg
      refine ⟨n, hSn, hNeg, ?_⟩
      intro hS
      exact hNotD ((ih n hSn).mp hS)

/--
  **SPEC-17 §4 Closure Lemma (machine-checked):**
  If `S ⊆ D` is negation-closed in `D`, then for every `x ∈ S`,
  `negated S x ↔ negated D x`.
-/
theorem closure_lemma {S D : DSet} (bcD : BoundedCausal D) (hClosed : NegationClosed S D)
    {x : Delta} (hSx : S x) :
    negated S (boundedCausalOfSubset bcD hClosed.1) x ↔ negated D bcD x := by
  unfold negated
  exact negatedFuel_closure_eq hClosed (bcD.bound + 1) x hSx

/-- Does delta `d` point to any entity in `E`? -/
def targetsAny (E : EntityId → Prop) (d : Delta) : Prop :=
  ∃ p ∈ d.pointers, ∃ e ctx, p.target = Target.entity e ctx ∧ E e

/--
  Inductive definition of `scope D E` (SPEC-17 §4's `S(E)`):
  - `S0(E)`: every delta in `D` targeting an entity in `E`
  - `N*(x)`: transitive closure of negators in `D`.
-/
inductive Scope (D : DSet) (E : EntityId → Prop) : Delta → Prop where
  | base {d} : D d → targetsAny E d → Scope D E d
  | neg {x n} : Scope D E x → D n → directNegates n x → Scope D E n

theorem scope_negation_closed (D : DSet) (E : EntityId → Prop) :
    NegationClosed (Scope D E) D := by
  constructor
  · intro d hS
    induction hS with
    | base hD _ => exact hD
    | neg _ hDn _ => exact hDn
  · intro x n hSx hDn hNeg
    exact Scope.neg hSx hDn hNeg

/--
  **SPEC-17 §6 Theorem (Anchored Read Soundness, machine-checked):**
  Evaluating `select (targetsAny E) (maskDrop (Scope D E))` gives the exact same delta set
  as evaluating `select (targetsAny E) (maskDrop D)` over the entire store `D`.
-/
theorem anchored_read_sound (D : DSet) (bcD : BoundedCausal D) (E : EntityId → Prop) :
    let hClosed := scope_negation_closed D E
    let bcS := boundedCausalOfSubset bcD hClosed.1
    select (targetsAny E) (maskDrop (Scope D E) bcS) =
      select (targetsAny E) (maskDrop D bcD) := by
  intro hClosed bcS
  funext d
  apply propext
  constructor
  · rintro ⟨⟨hSd, hNotNegS⟩, hTgt⟩
    refine ⟨⟨hClosed.1 d hSd, ?_⟩, hTgt⟩
    intro hNegD
    exact hNotNegS ((closure_lemma bcD hClosed hSd).mpr hNegD)
  · rintro ⟨⟨hDd, hNotNegD⟩, hTgt⟩
    have hSd : Scope D E d := Scope.base hDd hTgt
    refine ⟨⟨hSd, ?_⟩, hTgt⟩
    intro hNegS
    exact hNotNegD ((closure_lemma bcD hClosed hSd).mp hNegS)

/-! ### 5. Counterexample Theorem: Naive Entity Lenses Silently Drop Retractions -/

/--
  Formally proves the exact failure mode we hit in our 3-host HTTP demo:
  A naive entity-only lens `L = select (targetsAny E) D` (without negation closure!)
  is UNSOUND under `maskDrop`: a valid retraction `n` pointing to `DeltaRef(c.id)` does NOT
  point to entity `E`, so `L` drops `n`, leaving `c` falsely alive in `maskDrop L` while `c`
  is retracted in `maskDrop D`!
-/
theorem naive_entity_lens_unsound :
    ∃ (D : DSet) (bcD : BoundedCausal D) (E : EntityId → Prop) (bcL : BoundedCausal (select (targetsAny E) D)),
      select (targetsAny E) (maskDrop (select (targetsAny E) D) bcL) ≠
        select (targetsAny E) (maskDrop D bcD) := by
  let E : EntityId → Prop := fun e => e = "listing:bike_01"
  let claim : Delta := {
    id := 1
    author := "alice"
    timestamp := 100
    pointers := [⟨"subject", Target.entity "listing:bike_01" (some "reviewScore")⟩]
  }
  let retract : Delta := {
    id := 2
    author := "alice"
    timestamp := 200
    pointers := [⟨"negates", Target.delta 1⟩]
  }
  let D : DSet := fun d => d = claim ∨ d = retract
  have hClaimTgt : targetsAny E claim :=
    ⟨⟨"subject", Target.entity "listing:bike_01" (some "reviewScore")⟩,
      by simp [claim], "listing:bike_01", some "reviewScore", rfl, rfl⟩
  have hRetractNotTgt : ¬ targetsAny E retract := by
    rintro ⟨p, hp, e, ctx, hEq, _⟩
    simp [retract] at hp
    rw [hp] at hEq
    cases hEq
  have hDirNeg : directNegates retract claim := by
    simp [directNegates, retract, claim]
  have bcD : BoundedCausal D := {
    bound := 2
    id_le_bound := by
      intro d hD
      rcases hD with rfl | rfl <;> simp [claim, retract]
    causal_acyclic := by
      intro n d hDn hNeg
      rcases hDn with rfl | rfl
      · simp [directNegates, claim] at hNeg
      · simp [directNegates, retract] at hNeg
        rw [hNeg]
        simp [retract]
  }
  let L : DSet := select (targetsAny E) D
  have hSub : L ⊆ᵣ D := fun _ h => h.1
  let bcL : BoundedCausal L := boundedCausalOfSubset bcD hSub
  refine ⟨D, bcD, E, bcL, ?_⟩
  intro hEq
  -- Evaluate both sides at `claim`:
  have hInLeft : select (targetsAny E) (maskDrop L bcL) claim := by
    refine ⟨⟨⟨Or.inl rfl, hClaimTgt⟩, ?_⟩, hClaimTgt⟩
    rw [negated_iff bcL claim]
    rintro ⟨n, ⟨hDn, hTgtN⟩, hNegNC, _⟩
    rcases hDn with rfl | rfl
    · simp [directNegates, claim] at hNegNC
    · exact hRetractNotTgt hTgtN
  have hInRight : select (targetsAny E) (maskDrop D bcD) claim := by
    rw [← hEq]
    exact hInLeft
  have hNotNegD : ¬ negated D bcD claim := hInRight.1.2
  apply hNotNegD
  rw [negated_iff bcD claim]
  refine ⟨retract, Or.inr rfl, hDirNeg, ?_⟩
  rw [negated_iff bcD retract]
  rintro ⟨m, hDm, hNegMR, _⟩
  rcases hDm with rfl | rfl
  · simp [directNegates, claim] at hNegMR
  · simp [directNegates, retract] at hNegMR

end Rhizomatic.Core
