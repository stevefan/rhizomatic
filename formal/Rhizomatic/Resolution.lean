/-
  Rhizomatic Formal Kernel — SPEC-5 Resolution Total Order & Permutation Invariance

  Formalizes SPEC-5 §3's deterministic resolution contract (`resolve` / `applyPolicy`):
  - Every `Order` (`byTimestampDesc`, `byTimestampAsc`, `byAuthorRank`, `chain`, `lexById`)
    induces a total preorder on deltas.
  - Appending SPEC-5 §3's structural `lexById` tiebreak yields a **strict total order**
    on unique-ID deltas (`cmpResolved_irrefl`, `cmpResolved_antisymm`, `cmpResolved_trans`,
    `cmpResolved_trichotomy`).
  - Therefore `pickBest` selects the unique minimum element and is **100% invariant under
    arbitrary candidate-list permutations** (`pickBest_perm_invariant`), proving P5
    determinism at the L5 resolution boundary.
  - Counterexample (`omitting_lexById_breaks_determinism`): formally proves that omitting
    `lexById` breaks permutation invariance on equal-timestamp claims.
-/

import Rhizomatic.Core

namespace Rhizomatic.Resolution

open Rhizomatic.Core

/-- Rank index of `author` in `ranks` (`ranks.length` if absent — unranked loses to ranked). -/
def authorRankOf (ranks : List AuthorId) (a : AuthorId) : Nat :=
  match ranks with
  | [] => 0
  | r :: rest => if r == a then 0 else 1 + authorRankOf rest a

/-- SPEC-5 §3 Resolution Order grammar. -/
inductive Order where
  | byTimestampDesc
  | byTimestampAsc
  | byAuthorRank (ranks : List AuthorId)
  | chain (orders : List Order)
  | lexById
  deriving Repr

/-- Compare two `Nat` values cleanly to `Ordering`. -/
def cmpNat (a b : Nat) : Ordering :=
  if a < b then .lt else if b < a then .gt else .eq

/-- Compose two `Ordering` comparisons lexicographically. -/
def thenCmp (c₁ c₂ : Ordering) : Ordering :=
  match c₁ with
  | .eq => c₂
  | other => other

/-- Evaluate a SPEC-5 `Order` (before the implicit structural `lexById` tiebreak). -/
def evalOrder : Order → Delta → Delta → Ordering
  | .byTimestampDesc, a, b => cmpNat b.timestamp a.timestamp
  | .byTimestampAsc, a, b => cmpNat a.timestamp b.timestamp
  | .byAuthorRank ranks, a, b => cmpNat (authorRankOf ranks a.author) (authorRankOf ranks b.author)
  | .lexById, a, b => cmpNat a.id b.id
  | .chain os, a, b => evalChain os a b
where
  evalChain : List Order → Delta → Delta → Ordering
  | [], _, _ => .eq
  | o :: rest, a, b => thenCmp (evalOrder o a b) (evalChain rest a b)

/--
  SPEC-5 §3 resolved comparison: every `Order` finishes with an **implicit structural
  `lexById` tiebreak** so determinism never depends on authors remembering to write it.
-/
def cmpResolved (o : Order) (a b : Delta) : Ordering :=
  thenCmp (evalOrder o a b) (cmpNat a.id b.id)

/-! ### 1. Total Preorder Laws for `evalOrder` -/

/-- A binary `Ordering` comparator is a total preorder (strict weak ordering). -/
structure IsTotalPreorder (cmp : Delta → Delta → Ordering) : Prop where
  refl : ∀ a, cmp a a = .eq
  swap : ∀ a b, cmp a b = (cmp b a).swap
  trans_lt_lt : ∀ a b c, cmp a b = .lt → cmp b c = .lt → cmp a c = .lt
  trans_lt_eq : ∀ a b c, cmp a b = .lt → cmp b c = .eq → cmp a c = .lt
  trans_eq_lt : ∀ a b c, cmp a b = .eq → cmp b c = .lt → cmp a c = .lt
  trans_eq_eq : ∀ a b c, cmp a b = .eq → cmp b c = .eq → cmp a c = .eq

private theorem cmpNat_eq_lt (a b : Nat) : cmpNat a b = .lt ↔ a < b := by
  unfold cmpNat
  by_cases h1 : a < b
  · simp [h1]
  · by_cases h2 : b < a <;> simp [h1, h2]

private theorem cmpNat_eq_eq (a b : Nat) : cmpNat a b = .eq ↔ a = b := by
  unfold cmpNat
  by_cases h1 : a < b
  · simp [h1]; omega
  · by_cases h2 : b < a
    · simp [h1, h2]; omega
    · simp [h1, h2]; omega

private theorem isTotalPreorder_key (f : Delta → Nat) :
    IsTotalPreorder (fun a b => cmpNat (f a) (f b)) where
  refl := fun a => by simp [cmpNat]
  swap := fun a b => by
    unfold cmpNat
    by_cases h1 : f a < f b
    · have h2 : ¬ f b < f a := by omega
      simp [h1, h2]
    · by_cases h2 : f b < f a <;> simp [h1, h2]
  trans_lt_lt := fun a b c h1 h2 => by
    rw [cmpNat_eq_lt] at h1 h2 ⊢; omega
  trans_lt_eq := fun a b c h1 h2 => by
    rw [cmpNat_eq_lt] at h1 ⊢; rw [cmpNat_eq_eq] at h2; omega
  trans_eq_lt := fun a b c h1 h2 => by
    rw [cmpNat_eq_eq] at h1; rw [cmpNat_eq_lt] at h2 ⊢; omega
  trans_eq_eq := fun a b c h1 h2 => by
    rw [cmpNat_eq_eq] at h1 h2 ⊢; omega

private theorem isTotalPreorder_revKey (f : Delta → Nat) :
    IsTotalPreorder (fun a b => cmpNat (f b) (f a)) where
  refl := fun a => by simp [cmpNat]
  swap := fun a b => by
    unfold cmpNat
    by_cases h1 : f b < f a
    · have h2 : ¬ f a < f b := by omega
      simp [h1, h2]
    · by_cases h2 : f a < f b <;> simp [h1, h2]
  trans_lt_lt := fun a b c h1 h2 => by
    rw [cmpNat_eq_lt] at h1 h2 ⊢; omega
  trans_lt_eq := fun a b c h1 h2 => by
    rw [cmpNat_eq_lt] at h1 ⊢; rw [cmpNat_eq_eq] at h2; omega
  trans_eq_lt := fun a b c h1 h2 => by
    rw [cmpNat_eq_eq] at h1; rw [cmpNat_eq_lt] at h2 ⊢; omega
  trans_eq_eq := fun a b c h1 h2 => by
    rw [cmpNat_eq_eq] at h1 h2 ⊢; omega

private theorem isTotalPreorder_triv : IsTotalPreorder (fun _ _ => .eq) where
  refl := fun _ => rfl
  swap := fun _ _ => rfl
  trans_lt_lt := fun _ _ _ h _ => by cases h
  trans_lt_eq := fun _ _ _ h _ => by cases h
  trans_eq_lt := fun _ _ _ _ h => by cases h
  trans_eq_eq := fun _ _ _ _ _ => rfl

private theorem isTotalPreorder_then {c₁ c₂ : Delta → Delta → Ordering}
    (h1 : IsTotalPreorder c₁) (h2 : IsTotalPreorder c₂) :
    IsTotalPreorder (fun a b => thenCmp (c₁ a b) (c₂ a b)) where
  refl := fun a => by simp [thenCmp, h1.refl, h2.refl]
  swap := fun a b => by
    have hs1 := h1.swap a b
    have hs2 := h2.swap a b
    simp only [thenCmp]
    cases hba : c₁ b a <;> rw [hba] at hs1 <;> simp [hs1, hs2]
  trans_lt_lt := fun a b c hab hbc => by
    simp only [thenCmp] at hab hbc ⊢
    cases h1ab : c₁ a b <;> rw [h1ab] at hab
    · cases h1bc : c₁ b c <;> rw [h1bc] at hbc
      · rw [h1.trans_lt_lt a b c h1ab h1bc]
      · rw [h1.trans_lt_eq a b c h1ab h1bc]
      · cases hbc
    · cases h1bc : c₁ b c <;> rw [h1bc] at hbc
      · rw [h1.trans_eq_lt a b c h1ab h1bc]
      · rw [h1.trans_eq_eq a b c h1ab h1bc]
        exact h2.trans_lt_lt a b c hab hbc
      · cases hbc
    · cases hab
  trans_lt_eq := fun a b c hab hbc => by
    simp only [thenCmp] at hab hbc ⊢
    cases h1ab : c₁ a b <;> rw [h1ab] at hab
    · cases h1bc : c₁ b c <;> rw [h1bc] at hbc
      · cases hbc
      · rw [h1.trans_lt_eq a b c h1ab h1bc]
      · cases hbc
    · cases h1bc : c₁ b c <;> rw [h1bc] at hbc
      · cases hbc
      · rw [h1.trans_eq_eq a b c h1ab h1bc]
        exact h2.trans_lt_eq a b c hab hbc
      · cases hbc
    · cases hab
  trans_eq_lt := fun a b c hab hbc => by
    simp only [thenCmp] at hab hbc ⊢
    cases h1ab : c₁ a b <;> rw [h1ab] at hab
    · cases hab
    · cases h1bc : c₁ b c <;> rw [h1bc] at hbc
      · rw [h1.trans_eq_lt a b c h1ab h1bc]
      · rw [h1.trans_eq_eq a b c h1ab h1bc]
        exact h2.trans_eq_lt a b c hab hbc
      · cases hbc
    · cases hab
  trans_eq_eq := fun a b c hab hbc => by
    simp only [thenCmp] at hab hbc ⊢
    cases h1ab : c₁ a b <;> rw [h1ab] at hab
    · cases hab
    · cases h1bc : c₁ b c <;> rw [h1bc] at hbc
      · cases hbc
      · rw [h1.trans_eq_eq a b c h1ab h1bc]
        exact h2.trans_eq_eq a b c hab hbc
      · cases hbc
    · cases hab

mutual
  private theorem evalOrder_isTotalPreorder : ∀ o : Order, IsTotalPreorder (evalOrder o)
    | .byTimestampDesc => isTotalPreorder_revKey (·.timestamp)
    | .byTimestampAsc => isTotalPreorder_key (·.timestamp)
    | .byAuthorRank ranks => isTotalPreorder_key (fun d => authorRankOf ranks d.author)
    | .lexById => isTotalPreorder_key (·.id)
    | .chain os => evalChain_isTotalPreorder os

  private theorem evalChain_isTotalPreorder :
      ∀ os : List Order, IsTotalPreorder (evalOrder.evalChain os)
    | [] => isTotalPreorder_triv
    | o :: rest =>
      isTotalPreorder_then (evalOrder_isTotalPreorder o) (evalChain_isTotalPreorder rest)
end

/-! ### 2. Strict Total Order for `cmpResolved` (With Implicit `lexById`) -/

theorem cmpResolved_isTotalPreorder (o : Order) : IsTotalPreorder (cmpResolved o) :=
  isTotalPreorder_then (evalOrder_isTotalPreorder o) (isTotalPreorder_key (·.id))

theorem cmpResolved_irrefl (o : Order) (a : Delta) : cmpResolved o a a ≠ .lt := by
  rw [(cmpResolved_isTotalPreorder o).refl a]
  decide

theorem cmpResolved_antisymm (o : Order) (a b : Delta) (h : cmpResolved o a b = .lt) :
    cmpResolved o b a ≠ .lt := by
  have hSwap := (cmpResolved_isTotalPreorder o).swap b a
  rw [h] at hSwap
  rw [hSwap]
  decide

theorem cmpResolved_trans (o : Order) (a b c : Delta)
    (h1 : cmpResolved o a b = .lt) (h2 : cmpResolved o b c = .lt) :
    cmpResolved o a c = .lt :=
  (cmpResolved_isTotalPreorder o).trans_lt_lt a b c h1 h2

/-- **Theorem 1 — Trichotomy on Unique-ID Deltas:** distinct IDs never tie under `cmpResolved`. -/
theorem cmpResolved_trichotomy (o : Order) {a b : Delta} (hNe : a.id ≠ b.id) :
    cmpResolved o a b = .lt ∨ cmpResolved o b a = .lt := by
  have hSwap := (cmpResolved_isTotalPreorder o).swap a b
  cases hAB : cmpResolved o a b with
  | lt => exact Or.inl rfl
  | gt =>
    right
    cases hBA : cmpResolved o b a with
    | lt => rfl
    | eq => rw [hBA] at hSwap; rw [hAB] at hSwap; cases hSwap
    | gt => rw [hBA] at hSwap; rw [hAB] at hSwap; cases hSwap
  | eq =>
    exfalso
    simp only [cmpResolved, thenCmp] at hAB
    cases hE : evalOrder o a b <;> rw [hE] at hAB
    · cases hAB
    · exact hNe ((cmpNat_eq_eq a.id b.id).mp hAB)
    · cases hAB

/-! ### 3. Permutation Invariance of `pickBest` (SPEC-5 P5 Determinism) -/

def betterOf (o : Order) (a b : Delta) : Delta :=
  if cmpResolved o a b == .lt then a else b

/-- `pickBest o xs` selects the winning candidate of `pick(o, lexById)` over `xs`. -/
def pickBest (o : Order) : List Delta → Option Delta
  | [] => none
  | d :: rest => some (rest.foldl (betterOf o) d)

private theorem foldl_betterOf_spec (o : Order) :
    ∀ (xs : List Delta) (acc : Delta),
      (∀ a b, (a = acc ∨ a ∈ xs) → (b = acc ∨ b ∈ xs) → a.id = b.id → a = b) →
      let w := xs.foldl (betterOf o) acc
      (w = acc ∨ w ∈ xs) ∧ ∀ x, (x = acc ∨ x ∈ xs) → x ≠ w → cmpResolved o w x = .lt
  | [], acc, _ => by
    refine ⟨Or.inl rfl, ?_⟩
    intro x hx hNe
    rcases hx with rfl | hNil
    · exact absurd rfl hNe
    · cases hNil
  | y :: ys, acc, hUniq => by
    let acc' := betterOf o acc y
    have hAcc'_mem : acc' = acc ∨ acc' = y := by
      simp only [acc', betterOf]
      by_cases h : (cmpResolved o acc y == .lt) = true
      · simp [h]
      · simp [h]
    have hSub : ∀ a, (a = acc' ∨ a ∈ ys) → (a = acc ∨ a ∈ y :: ys) := by
      intro a ha
      rcases ha with rfl | hYs
      · rcases hAcc'_mem with hEq | hEq
        · exact Or.inl hEq
        · exact Or.inr (by simp [hEq])
      · exact Or.inr (List.mem_cons_of_mem y hYs)
    have hUniq' : ∀ a b, (a = acc' ∨ a ∈ ys) → (b = acc' ∨ b ∈ ys) → a.id = b.id → a = b :=
      fun a b ha hb hId => hUniq a b (hSub a ha) (hSub b hb) hId
    have hIH := foldl_betterOf_spec o ys acc' hUniq'
    simp only [List.foldl_cons]
    refine ⟨hSub _ hIH.1, ?_⟩
    intro x hx hNe
    have hBeatOther : ∀ z, (z = acc ∨ z = y) → z ≠ acc' → cmpResolved o acc' z = .lt := by
      intro z hz hNeZ
      simp only [acc', betterOf] at hNeZ ⊢
      cases hCmp : cmpResolved o acc y with
      | lt =>
        simp only [hCmp] at hNeZ ⊢
        rcases hz with hEqZ | hEqZ
        · exact absurd hEqZ hNeZ
        · rw [hEqZ]; exact hCmp
      | eq =>
        have hFalse : (Ordering.eq == Ordering.lt) = false := rfl
        simp only [hCmp, hFalse, Bool.false_eq_true, ↓reduceIte] at hNeZ ⊢
        rcases hz with hEqZ | hEqZ
        · exfalso
          have hEqId : acc.id = y.id := by
            by_cases hId : acc.id = y.id
            · exact hId
            · rcases cmpResolved_trichotomy o hId with hL | hR
              · rw [hCmp] at hL; cases hL
              · have hS := (cmpResolved_isTotalPreorder o).swap y acc
                rw [hCmp] at hS; rw [hR] at hS; cases hS
          have hAccY : acc = y := hUniq acc y (Or.inl rfl) (Or.inr List.mem_cons_self) hEqId
          exact hNeZ (hEqZ.trans hAccY)
        · exact absurd hEqZ hNeZ
      | gt =>
        have hFalse : (Ordering.gt == Ordering.lt) = false := rfl
        simp only [hCmp, hFalse, Bool.false_eq_true, ↓reduceIte] at hNeZ ⊢
        rcases hz with hEqZ | hEqZ
        · rw [hEqZ]
          have hS := (cmpResolved_isTotalPreorder o).swap y acc
          rw [hCmp] at hS
          exact hS
        · exact absurd hEqZ hNeZ
    rcases hx with hEqX | hCons
    · rw [hEqX] at hNe ⊢
      by_cases hEqAcc : acc = acc'
      · exact hIH.2 acc (Or.inl hEqAcc) hNe
      · have hLt1 : cmpResolved o acc' acc = .lt := hBeatOther acc (Or.inl rfl) hEqAcc
        by_cases hW : ys.foldl (betterOf o) acc' = acc'
        · rw [hW]; exact hLt1
        · exact cmpResolved_trans o _ acc' acc (hIH.2 acc' (Or.inl rfl) (Ne.symm hW)) hLt1
    · rcases List.mem_cons.mp hCons with hEqX | hYs
      · rw [hEqX] at hNe ⊢
        by_cases hEqY : y = acc'
        · exact hIH.2 y (Or.inl hEqY) hNe
        · have hLt1 : cmpResolved o acc' y = .lt := hBeatOther y (Or.inr rfl) hEqY
          by_cases hW : ys.foldl (betterOf o) acc' = acc'
          · rw [hW]; exact hLt1
          · exact cmpResolved_trans o _ acc' y (hIH.2 acc' (Or.inl rfl) (Ne.symm hW)) hLt1
      · exact hIH.2 x (Or.inr hYs) hNe

/--
  **Theorem 2 — SPEC-5 Permutation Invariance (`pickBest_perm_invariant`):**
  For ANY SPEC-5 `Order` and ANY two candidate lists `xs`, `ys` containing the exact same
  unique-ID deltas in ANY order (including duplicates), `pickBest o xs = pickBest o ys`.
-/
theorem pickBest_perm_invariant (o : Order) (xs ys : List Delta)
    (hSame : ∀ d, d ∈ xs ↔ d ∈ ys)
    (hUniqX : ∀ a ∈ xs, ∀ b ∈ xs, a.id = b.id → a = b) :
    pickBest o xs = pickBest o ys := by
  cases xs with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y _ =>
      have hIn := (hSame y).mpr List.mem_cons_self
      cases hIn
  | cons x xr =>
    cases ys with
    | nil =>
      have hIn := (hSame x).mp List.mem_cons_self
      cases hIn
    | cons y yr =>
      have hUniqY : ∀ a ∈ y :: yr, ∀ b ∈ y :: yr, a.id = b.id → a = b :=
        fun a ha b hb hId => hUniqX a ((hSame a).mpr ha) b ((hSame b).mpr hb) hId
      have hSX := foldl_betterOf_spec o xr x (fun a b ha hb hId =>
        hUniqX a (List.mem_cons.mpr ha) b (List.mem_cons.mpr hb) hId)
      have hSY := foldl_betterOf_spec o yr y (fun a b ha hb hId =>
        hUniqY a (List.mem_cons.mpr ha) b (List.mem_cons.mpr hb) hId)
      let wx := xr.foldl (betterOf o) x
      let wy := yr.foldl (betterOf o) y
      have hWxInX : wx ∈ x :: xr := List.mem_cons.mpr hSX.1
      have hWyInY : wy ∈ y :: yr := List.mem_cons.mpr hSY.1
      have hWyInX : wy ∈ x :: xr := (hSame wy).mpr hWyInY
      have hWxInY : wx ∈ y :: yr := (hSame wx).mp hWxInX
      simp only [pickBest]
      congr 1
      apply Classical.byContradiction
      intro hNe
      have hLt1 : cmpResolved o wx wy = .lt := hSX.2 wy (List.mem_cons.mp hWyInX) (Ne.symm hNe)
      have hLt2 : cmpResolved o wy wx = .lt := hSY.2 wx (List.mem_cons.mp hWxInY) hNe
      exact cmpResolved_antisymm o wx wy hLt1 hLt2

/-! ### 4. Counterexample: Omitting `lexById` Breaks Determinism -/

/-- Buggy `pick` without the structural `lexById` tiebreak (keeps first on ties). -/
def pickNoTiebreak (o : Order) : List Delta → Option Delta
  | [] => none
  | d :: rest => some (rest.foldl (fun a b => if evalOrder o b a == .lt then b else a) d)

/--
  **Theorem 3 (Counterexample) — Omitting `lexById` Breaks Permutation Determinism:**
  Two equal-timestamp deltas with distinct IDs yield DIFFERENT winners on `[d₁, d₂]` vs.
  `[d₂, d₁]` when `lexById` is omitted.
-/
theorem omitting_lexById_breaks_determinism :
    ∃ (d₁ d₂ : Delta), d₁ ≠ d₂ ∧
      pickNoTiebreak .byTimestampDesc [d₁, d₂] ≠ pickNoTiebreak .byTimestampDesc [d₂, d₁] := by
  let d₁ : Delta := { id := 1, author := "alice", timestamp := 100, pointers := [] }
  let d₂ : Delta := { id := 2, author := "bob", timestamp := 100, pointers := [] }
  refine ⟨d₁, d₂, ?_, ?_⟩
  · intro hEq
    have := congrArg Delta.id hEq
    simp [d₁, d₂] at this
  · simp [pickNoTiebreak, evalOrder, cmpNat, d₁, d₂]

end Rhizomatic.Resolution
