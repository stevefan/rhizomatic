/-
  Rhizomatic Formal Kernel — Concrete SPEC-5 `resolve` Under SPEC-21 §4.3 `mask` Push-Down
  (SPEC-5 `spec/05-resolution.md:75-115`, SPEC-21 PROPOSAL on PR #205
   `spec/21-local-algebra.PROPOSAL.md:160-210`)

  Closes the gap noted on `LocalAlgebra.policy_gather_pushdown_deltaOnly`: rather than quantifying
  over an abstract `DeltaOnlyPolicy` predicate, this module models the concrete SPEC-5 §3 `Policy`
  grammar (`pick`, `all`, `merge`, `conflicts`, `absentAs`) over finite delta-value lists extracted
  from `HVEntry` sets, proves permutation invariance (using `Resolution.cmpResolved`), and proves
  SPEC-21 §4.3's push-down equation for ALL FIVE concrete SPEC-5 policies.

  Scope & model notes:
  - Operates on flat `HVEntry` collections whose values are extracted per delta via
    `valOf : Delta → Val` (matching SPEC-5 §3 on non-expanded leaves; nested `expand` sub-views
    and `byPred`/`byValidFrom` orders remain outside this model, as documented in `formal/README.md`).
  - Assumes unique `DeltaId` per distinct delta in the input set (`UniqueIds`, matching
    `Resolution.pickBest_perm_invariant`).
  - `all(order, distinct)` models both `distinct = false` and `distinct = true` (first occurrence
    per distinct value in `cmpResolved` order, `spec/05-resolution.md:102-106`).
  - `merge` models `sum`, `count`, `max`, `min` over `Nat` values (closed deterministic folds).

  Machine-checked theorems (zero `sorry`, zero custom axioms):
  1. `sortResolved_perm_eq` — sorting two duplicate-free, unique-ID delta lists with identical
     membership under `Resolution.cmpResolved o` produces the EXACT same sorted list.
  2. `resolvePolicy_eq_of_same_deltas` — every concrete SPEC-5 policy (`pick`, `all`, `merge`,
     `conflicts`, `absentAs`) produces the exact same `ResolvedVal` on any two duplicate-free,
     unique-ID `HVEntry` lists with the same underlying delta set.
  3. `spec5_policy_gather_pushdown` — for every concrete SPEC-5 policy `P` and `about` carrying
     `"negates"`, resolving `keep(not(struck(by: p)), P)` over `group(key, about, D)` equals
     resolving `P` over `group(key, about', mask(p, D))`.
  4. `absentAs_triggers_identically_when_all_struck` — edge case: when every filed delta is struck
     by `p`, both sides yield the exact `absentAs` fallback value.
-/

import Rhizomatic.Core
import Rhizomatic.GovernedNegation
import Rhizomatic.Resolution
import Rhizomatic.LocalAlgebra

namespace Rhizomatic.PolicyPushdown

open Rhizomatic.Core
open Rhizomatic.GovernedNegation
open Rhizomatic.Resolution
open Rhizomatic.LocalAlgebra

/-! ### 1. Concrete SPEC-5 Policy Grammar & Deterministic Sorting (`spec/05-resolution.md:75-115`) -/

/-- Closed merge combiners modelled over `Nat` leaf values (`spec/05-resolution.md:92`). -/
inductive MergeFn where
  | sum
  | count
  | maxVal
  | minVal
  deriving DecidableEq, Repr

/-- Concrete SPEC-5 §3 policy grammar (`spec/05-resolution.md:77-81`). -/
inductive Spec5Policy where
  | pick (o : Order)
  | all (o : Order) (distinct : Bool)
  | merge (fn : MergeFn)
  | conflicts (o : Order)
  | absentAs (fallback : Nat) (inner : Spec5Policy)
  deriving Repr

/-- Resolved output of a `Spec5Policy` over `Nat` leaf values. -/
inductive ResolvedVal where
  | absent
  | single (v : Nat)
  | many (vs : List Nat)
  | conflict (vs : List Nat)
  deriving DecidableEq, Repr

/-- Insert delta `x` into a `cmpResolved o`-sorted list, deduplicating by exact equality. -/
def insertResolved (o : Order) (x : Delta) : List Delta → List Delta
  | [] => [x]
  | y :: ys =>
    if x = y then y :: ys
    else match cmpResolved o x y with
      | .lt => x :: y :: ys
      | .eq => x :: y :: ys
      | .gt => y :: insertResolved o x ys

/-- Canonical insertion sort of deltas by `Resolution.cmpResolved o` (deduplicating exact copies). -/
def sortResolved (o : Order) : List Delta → List Delta
  | [] => []
  | x :: xs => insertResolved o x (sortResolved o xs)

private theorem mem_insertResolved (o : Order) (x z : Delta) :
    ∀ ys, z ∈ insertResolved o x ys ↔ z = x ∨ z ∈ ys
  | [] => by simp [insertResolved]
  | y :: ys => by
    unfold insertResolved
    by_cases hEq : x = y
    · subst hEq
      simp only [↓reduceIte, List.mem_cons]
      constructor
      · intro h; exact Or.inr h
      · rintro (rfl | h)
        · exact Or.inl rfl
        · exact h
    · simp only [hEq, ↓reduceIte]
      cases cmpResolved o x y <;> simp only [List.mem_cons]
      rw [mem_insertResolved o x z ys]
      constructor
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)

theorem mem_sortResolved (o : Order) (xs : List Delta) (z : Delta) :
    z ∈ sortResolved o xs ↔ z ∈ xs := by
  induction xs with
  | nil => simp [sortResolved]
  | cons x rest ih =>
    simp only [sortResolved, List.mem_cons]
    rw [mem_insertResolved, ih]

/-- Strictly ascending under `cmpResolved o`. -/
def StrictlySorted (o : Order) : List Delta → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, cmpResolved o x y = .lt) ∧ StrictlySorted o xs

private theorem cmpResolved_gt_iff_lt (o : Order) (x y : Delta) :
    cmpResolved o x y = .gt ↔ cmpResolved o y x = .lt := by
  have htp := cmpResolved_isTotalPreorder o
  have hSym := htp.swap x y
  cases hxy : cmpResolved o x y <;> cases hyx : cmpResolved o y x <;> simp_all

private theorem insertResolved_sorted (o : Order) (x : Delta) :
    ∀ ys, StrictlySorted o ys →
      (∀ y ∈ ys, y.id = x.id → y = x) →
      StrictlySorted o (insertResolved o x ys)
  | [], _, _ => ⟨(fun _ h => nomatch h), trivial⟩
  | y :: ys, ⟨hYlt, hYsSorted⟩, hUniq => by
    unfold insertResolved
    by_cases hEq : x = y
    · simp only [hEq, ↓reduceIte]
      exact ⟨hYlt, hYsSorted⟩
    · simp only [hEq, ↓reduceIte]
      have hIdNe : x.id ≠ y.id := fun hId => hEq (hUniq y List.mem_cons_self hId.symm).symm
      rcases cmpResolved_trichotomy o hIdNe with hLt | hGt
      · rw [hLt]
        refine ⟨?_, hYlt, hYsSorted⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hZin
        · exact hLt
        · exact cmpResolved_trans o x y z hLt (hYlt z hZin)
      · have hXgt : cmpResolved o x y = .gt := (cmpResolved_gt_iff_lt o x y).mpr hGt
        rw [hXgt]
        refine ⟨?_, insertResolved_sorted o x ys hYsSorted (fun z hz => hUniq z (List.mem_cons_of_mem y hz))⟩
        intro z hz
        rw [mem_insertResolved] at hz
        rcases hz with rfl | hZin
        · exact hGt
        · exact hYlt z hZin

theorem sortResolved_sorted (o : Order) (xs : List Delta)
    (hUniq : ∀ a ∈ xs, ∀ b ∈ xs, a.id = b.id → a = b) :
    StrictlySorted o (sortResolved o xs) := by
  induction xs with
  | nil => trivial
  | cons x rest ih =>
    simp only [sortResolved]
    apply insertResolved_sorted o x (sortResolved o rest)
    · exact ih (fun a ha b hb => hUniq a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))
    · intro y hy hId
      have hyIn : y ∈ rest := (mem_sortResolved o rest y).mp hy
      exact hUniq y (List.mem_cons_of_mem x hyIn) x List.mem_cons_self hId

/-- Two strictly `cmpResolved o`-sorted lists with identical membership are identical. -/
theorem strictlySorted_ext (o : Order) :
    ∀ xs ys, StrictlySorted o xs → StrictlySorted o ys →
      (∀ z, z ∈ xs ↔ z ∈ ys) → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, hMem =>
    False.elim ((List.not_mem_nil) ((hMem y).mpr List.mem_cons_self))
  | x :: _, [], _, _, hMem =>
    False.elim ((List.not_mem_nil) ((hMem x).mp List.mem_cons_self))
  | x :: xs, y :: ys, ⟨hXlt, hXs⟩, ⟨hYlt, hYs⟩, hMem => by
    have hxInY : x ∈ y :: ys := (hMem x).mp List.mem_cons_self
    have hyInX : y ∈ x :: xs := (hMem y).mpr List.mem_cons_self
    rcases List.mem_cons.mp hxInY with rfl | hxTail
    · congr 1
      apply strictlySorted_ext o xs ys hXs hYs
      intro z
      constructor
      · intro hzx
        have hzy : z ∈ x :: ys := (hMem z).mp (List.mem_cons_of_mem x hzx)
        rcases List.mem_cons.mp hzy with rfl | hTail
        · exact False.elim (cmpResolved_irrefl o z (hXlt z hzx))
        · exact hTail
      · intro hzy
        have hzx : z ∈ x :: xs := (hMem z).mpr (List.mem_cons_of_mem x hzy)
        rcases List.mem_cons.mp hzx with rfl | hTail
        · exact False.elim (cmpResolved_irrefl o z (hYlt z hzy))
        · exact hTail
    · rcases List.mem_cons.mp hyInX with hEq | hyTail
      · subst hEq
        exact False.elim (cmpResolved_irrefl o y (hYlt y hxTail))
      · exact False.elim (cmpResolved_antisymm o x y (hXlt y hyTail) (hYlt x hxTail))

/-- **Theorem 1 — Canonical `sortResolved` Is Order- and Duplicate-Invariant on Unique-ID Deltas:** -/
theorem sortResolved_perm_eq (o : Order) (xs ys : List Delta)
    (hUniqX : ∀ a ∈ xs, ∀ b ∈ xs, a.id = b.id → a = b)
    (hUniqY : ∀ a ∈ ys, ∀ b ∈ ys, a.id = b.id → a = b)
    (hSame : ∀ d, d ∈ xs ↔ d ∈ ys) :
    sortResolved o xs = sortResolved o ys := by
  apply strictlySorted_ext o _ _ (sortResolved_sorted o xs hUniqX) (sortResolved_sorted o ys hUniqY)
  intro d
  rw [mem_sortResolved, mem_sortResolved, hSame]

/-! ### 2. Concrete SPEC-5 `resolvePolicy` Over Sorted Canonical Delta Lists -/

private def dedupFirstAux (seen : List Nat) : List Nat → List Nat
  | [] => []
  | v :: vs =>
    if seen.contains v then dedupFirstAux seen vs
    else v :: dedupFirstAux (v :: seen) vs

/-- Keep first occurrence of each distinct value (`spec/05-resolution.md:102-106`). -/
def dedupFirst (vs : List Nat) : List Nat :=
  dedupFirstAux [] vs

def foldMerge : MergeFn → List Nat → ResolvedVal
  | .count, vs => .single vs.length
  | .sum, [] => .absent
  | .sum, v :: vs => .single (vs.foldl (· + ·) v)
  | .maxVal, [] => .absent
  | .maxVal, v :: vs => .single (vs.foldl max v)
  | .minVal, [] => .absent
  | .minVal, v :: vs => .single (vs.foldl min v)

/-- Evaluate a concrete `Spec5Policy` on a list of surviving deltas (using `valOf : Delta → Nat`). -/
def resolvePolicy (valOf : Delta → Nat) : Spec5Policy → List Delta → ResolvedVal
  | .pick o, ds =>
    match sortResolved o ds with
    | [] => .absent
    | d :: _ => .single (valOf d)
  | .all o distinct, ds =>
    let vs := (sortResolved o ds).map valOf
    match vs with
    | [] => .absent
    | _ => .many (if distinct then dedupFirst vs else vs)
  | .merge fn, ds =>
    -- Canonicalize by `lexById` so `count`/`sum`/`max`/`min` depend only on the unique delta set.
    foldMerge fn ((sortResolved .lexById ds).map valOf)
  | .conflicts o, ds =>
    let distinctVs := dedupFirst ((sortResolved o ds).map valOf)
    if distinctVs.length ≥ 2 then .conflict distinctVs else .absent
  | .absentAs fallback inner, ds =>
    match resolvePolicy valOf inner ds with
    | .absent => .single fallback
    | other => other

/--
  **Theorem 2 — Concrete SPEC-5 `resolvePolicy` Depends Only on the Surviving Delta Set:**
  For EVERY concrete SPEC-5 policy (`pick`, `all`, `merge`, `conflicts`, `absentAs`), any two
  unique-ID delta lists with identical membership produce the EXACT same `ResolvedVal`.
-/
theorem resolvePolicy_eq_of_same_deltas (valOf : Delta → Nat)
    (xs ys : List Delta)
    (hUniqX : ∀ a ∈ xs, ∀ b ∈ xs, a.id = b.id → a = b)
    (hUniqY : ∀ a ∈ ys, ∀ b ∈ ys, a.id = b.id → a = b)
    (hSame : ∀ d, d ∈ xs ↔ d ∈ ys) :
    ∀ P : Spec5Policy, resolvePolicy valOf P xs = resolvePolicy valOf P ys
  | .pick o => by
    simp only [resolvePolicy, sortResolved_perm_eq o xs ys hUniqX hUniqY hSame]
  | .all o distinct => by
    simp only [resolvePolicy, sortResolved_perm_eq o xs ys hUniqX hUniqY hSame]
  | .merge fn => by
    simp only [resolvePolicy, sortResolved_perm_eq .lexById xs ys hUniqX hUniqY hSame]
  | .conflicts o => by
    simp only [resolvePolicy, sortResolved_perm_eq o xs ys hUniqX hUniqY hSame]
  | .absentAs fallback inner => by
    simp only [resolvePolicy, resolvePolicy_eq_of_same_deltas valOf xs ys hUniqX hUniqY hSame inner]

/-! ### 3. SPEC-21 §4.3 Push-Down for All Five Concrete SPEC-5 Policies -/

/--
  **Theorem 3 — SPEC-21 §4.3 Policy-vs-Gather `mask` Push-Down for All Five Concrete SPEC-5 Policies:**
  Let `D` be any unique-ID store with `bc : BoundedCausal D`, `about` carry `"negates"`, and let:
  - `lhsDeltas` be any finite enumeration of the surviving deltas of
    `keep(not(struck(by: p)), group(key, about, D))`,
  - `rhsDeltas` be any finite enumeration of the filed deltas of
    `group(key, about', mask(p, D))`.
  Then for EVERY concrete SPEC-5 policy `P` (`pick`, `all`, `merge`, `conflicts`, `absentAs`):
    `resolvePolicy valOf P lhsDeltas = resolvePolicy valOf P rhsDeltas`.
-/
theorem spec5_policy_gather_pushdown (valOf : Delta → Nat)
    (key : GroupKey) (root : EntityId) (prop : String)
    (about : AboutFilter) (hNeg : about "negates") (p : Pred)
    (D : DSet) (bc : BoundedCausal D)
    (hUniqueId : ∀ a b, D a → D b → a.id = b.id → a = b)
    (lhsDeltas rhsDeltas : List Delta)
    (hLhs : ∀ d, d ∈ lhsDeltas ↔
      hviewDeltas (keepHView (fun e => ¬ struck p e)
        (groupHView key root about D (bc.bound + 1) prop)) d)
    (hRhs : ∀ d, d ∈ rhsDeltas ↔
      hviewDeltas (groupHView key root (aboutWithoutNegates about)
        (maskPred D bc p) (bc.bound + 1) prop) d)
    (P : Spec5Policy) :
    resolvePolicy valOf P lhsDeltas = resolvePolicy valOf P rhsDeltas := by
  have hPush := pushdown_survivor_deltas_eq key root prop about hNeg p D bc
  have hSame : ∀ d, d ∈ lhsDeltas ↔ d ∈ rhsDeltas := by
    intro d
    rw [hLhs d, hRhs d, hPush]
  have hLhsSubD : ∀ d ∈ lhsDeltas, D d := by
    intro d hd
    have hIn := (hLhs d).mp hd
    rcases hIn with ⟨e, ⟨⟨d', hFile, rfl⟩, _⟩, hEq⟩
    rw [entryDelta_buildEntry] at hEq
    subst hEq
    cases key <;> exact hFile.1
  have hRhsSubD : ∀ d ∈ rhsDeltas, D d := by
    intro d hd
    exact hLhsSubD d ((hSame d).mpr hd)
  exact resolvePolicy_eq_of_same_deltas valOf lhsDeltas rhsDeltas
    (fun a ha b hb => hUniqueId a b (hLhsSubD a ha) (hLhsSubD b hb))
    (fun a ha b hb => hUniqueId a b (hRhsSubD a ha) (hRhsSubD b hb))
    hSame P

/--
  **Theorem 4 — `absentAs` Edge Case When Every Filed Claim Is Struck:**
  If every delta in `lhsDeltas` is dropped by `keep(not(struck(by: p)))` (so `lhsDeltas = []`),
  then `rhsDeltas = []` as well, and `absentAs fallback (.pick o)` returns `.single fallback` on
  BOTH sides of the §4.3 push-down.
-/
theorem absentAs_triggers_identically_when_all_struck (valOf : Delta → Nat)
    (key : GroupKey) (root : EntityId) (prop : String)
    (about : AboutFilter) (hNeg : about "negates") (p : Pred)
    (D : DSet) (bc : BoundedCausal D)
    (hUniqueId : ∀ a b, D a → D b → a.id = b.id → a = b)
    (lhsDeltas rhsDeltas : List Delta)
    (hLhs : ∀ d, d ∈ lhsDeltas ↔
      hviewDeltas (keepHView (fun e => ¬ struck p e)
        (groupHView key root about D (bc.bound + 1) prop)) d)
    (hRhs : ∀ d, d ∈ rhsDeltas ↔
      hviewDeltas (groupHView key root (aboutWithoutNegates about)
        (maskPred D bc p) (bc.bound + 1) prop) d)
    (hEmpty : lhsDeltas = []) (fallback : Nat) (o : Order) :
    resolvePolicy valOf (.absentAs fallback (.pick o)) lhsDeltas = .single fallback ∧
    resolvePolicy valOf (.absentAs fallback (.pick o)) rhsDeltas = .single fallback := by
  have hEq := spec5_policy_gather_pushdown valOf key root prop about hNeg p D bc hUniqueId
    lhsDeltas rhsDeltas hLhs hRhs (.absentAs fallback (.pick o))
  subst hEmpty
  have hVal : resolvePolicy valOf (.absentAs fallback (.pick o)) [] = .single fallback := rfl
  exact ⟨hVal, hEq.symm.trans hVal⟩

end Rhizomatic.PolicyPushdown
