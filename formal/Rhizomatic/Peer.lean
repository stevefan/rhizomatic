/-
  Rhizomatic Formal Kernel — Multi-Peer Store, Permanent Refusal & Erasure (SPEC-6 vNext, SPEC-18 §7)

  Models a physical store hosting multiple sovereign peers sharing deduplicated delta bytes,
  and machine-checks the core safety invariants:
  1. `StoreWellFormed` invariant preservation across every action (`admit`, `erase`,
     `negateErasureTestimony`, `deletePeer`).
  2. Permanent refusal monotonicity (`refusal_monotone_trace`): once a delta is refused at
     peer `p`, NO finite sequence of future actions (re-offers, negating the erasure order,
     other peers' writes/erasure) can ever admit it to `p` again.
  3. Peer isolation (`erase_peer_isolation`, `admit_peer_isolation`): erasing or admitting a
     delta at peer `p` never modifies another peer `q ≠ p`'s holdings or refusal set.
  4. Shared-byte refcounting (`erase_frees_bytes_iff_unheld`): physical bytes are removed
     iff no other peer holds the delta.
-/

import Rhizomatic.Core

namespace Rhizomatic.Peer

open Rhizomatic.Core

abbrev PeerId := String

structure PeerState where
  holdings : DeltaId → Prop
  refused : DeltaId → Prop
  /-- Standing testimony of erasure orders (may be negated without undoing `refused`). -/
  erasureTestimony : DeltaId → Prop

structure StoreState where
  /-- Physical byte presence in the deduplicated backing store. -/
  bytes : DeltaId → Prop
  peers : PeerId → PeerState

/-- Well-formedness invariant of a multi-peer store (SPEC-6 vNext §1, SPEC-18 §7). -/
structure StoreWellFormed (S : StoreState) : Prop where
  /-- Every held delta has physical bytes present. -/
  held_implies_bytes : ∀ p d, (S.peers p).holdings d → S.bytes d
  /-- No peer may hold a delta in its permanent refusal set. -/
  held_disjoint_refused : ∀ p d, (S.peers p).holdings d → ¬ (S.peers p).refused d
  /-- No orphan bytes: physical bytes exist only while at least one peer holds the delta. -/
  bytes_implies_held : ∀ d, S.bytes d → ∃ p, (S.peers p).holdings d

def emptyStore : StoreState where
  bytes := fun _ => False
  peers := fun _ => {
    holdings := fun _ => False
    refused := fun _ => False
    erasureTestimony := fun _ => False
  }

theorem emptyStore_wf : StoreWellFormed emptyStore where
  held_implies_bytes := fun _ _ h => False.elim h
  held_disjoint_refused := fun _ _ h => False.elim h
  bytes_implies_held := fun _ h => False.elim h

/-! ### Store Transitions -/

/--
  Admit `d` at peer `p` (SPEC-6 vNext §2 step 1):
  If `d` is already in `p`'s permanent refusal set, admission is a no-op;
  otherwise `d` joins `p`'s holdings and its bytes are present in the store.
-/
def admit (S : StoreState) (p : PeerId) (d : DeltaId) : StoreState where
  bytes := fun x => S.bytes x ∨ (x = d ∧ ¬ (S.peers p).refused d)
  peers := fun q =>
    if q = p then
      { (S.peers p) with
        holdings := fun x => (S.peers p).holdings x ∨ (x = d ∧ ¬ (S.peers p).refused d) }
    else
      S.peers q

/--
  Execute an authorized erasure order for `d` at peer `p` (SPEC-6 vNext §1–2, SPEC-18 §7):
  - Permanently adds `d` to `p`'s `refused` set and records `erasureTestimony`.
  - Removes `d` from `p`'s `holdings`.
  - Removes physical `bytes d` iff NO other peer `q ≠ p` holds `d`.
-/
def erase (S : StoreState) (p : PeerId) (d : DeltaId) : StoreState where
  bytes := fun x =>
    if x = d then
      ∃ q, q ≠ p ∧ (S.peers q).holdings d
    else
      S.bytes x
  peers := fun q =>
    if q = p then
      { holdings := fun x => (S.peers p).holdings x ∧ x ≠ d
        refused := fun x => (S.peers p).refused x ∨ x = d
        erasureTestimony := fun x => (S.peers p).erasureTestimony x ∨ x = d }
    else
      S.peers q

/--
  Negating an erasure order withdraws its standing testimony,
  but NEVER removes `d` from `p`'s permanent refusal set (SPEC-6 vNext §2, docs/vnext-language.md).
-/
def negateErasureTestimony (S : StoreState) (p : PeerId) (d : DeltaId) : StoreState where
  bytes := S.bytes
  peers := fun q =>
    if q = p then
      { (S.peers p) with
        erasureTestimony := fun x => (S.peers p).erasureTestimony x ∧ x ≠ d }
    else
      S.peers q

/--
  Delete peer `p` (`Store.deletePeer`, SPEC-18 §4.1):
  Clears `p`'s holdings and frees physical bytes not held by any remaining peer `q ≠ p`,
  while keeping `p`'s permanent refusal set intact.
-/
def deletePeer (S : StoreState) (p : PeerId) : StoreState where
  bytes := fun x => ∃ q, q ≠ p ∧ (S.peers q).holdings x
  peers := fun q =>
    if q = p then
      { (S.peers p) with holdings := fun _ => False }
    else
      S.peers q

inductive Action where
  | admit (p : PeerId) (d : DeltaId)
  | erase (p : PeerId) (d : DeltaId)
  | negateErasure (p : PeerId) (d : DeltaId)
  | deletePeer (p : PeerId)

def step (S : StoreState) : Action → StoreState
  | .admit p d => admit S p d
  | .erase p d => erase S p d
  | .negateErasure p d => negateErasureTestimony S p d
  | .deletePeer p => deletePeer S p

def runTrace (S : StoreState) : List Action → StoreState
  | [] => S
  | a :: rest => runTrace (step S a) rest

/-! ### 1. Invariant Preservation -/

theorem admit_preserves_wf {S : StoreState} (hwf : StoreWellFormed S) (p : PeerId) (d : DeltaId) :
    StoreWellFormed (admit S p d) where
  held_implies_bytes := by
    intro q x hHold
    simp only [admit] at hHold ⊢
    split at hHold
    · subst_vars
      rcases hHold with hOld | ⟨rfl, hNotRef⟩
      · exact Or.inl (hwf.held_implies_bytes q x hOld)
      · exact Or.inr ⟨rfl, hNotRef⟩
    · exact Or.inl (hwf.held_implies_bytes q x hHold)
  held_disjoint_refused := by
    intro q x hHold hRef
    simp only [admit] at hHold hRef
    split at hHold
    · subst_vars
      simp only [↓reduceIte] at hRef
      rcases hHold with hOld | ⟨rfl, hNotRef⟩
      · exact hwf.held_disjoint_refused q x hOld hRef
      · exact hNotRef hRef
    · rename_i hne
      simp only [hne, ↓reduceIte] at hRef
      exact hwf.held_disjoint_refused q x hHold hRef
  bytes_implies_held := by
    intro x hBytes
    simp only [admit] at hBytes ⊢
    rcases hBytes with hOld | ⟨rfl, hNotRef⟩
    · rcases hwf.bytes_implies_held x hOld with ⟨q, hHold⟩
      refine ⟨q, ?_⟩
      split
      · subst_vars; exact Or.inl hHold
      · exact hHold
    · refine ⟨p, ?_⟩
      simp [hNotRef]

theorem erase_preserves_wf {S : StoreState} (hwf : StoreWellFormed S) (p : PeerId) (d : DeltaId) :
    StoreWellFormed (erase S p d) where
  held_implies_bytes := by
    intro q x hHold
    simp only [erase] at hHold ⊢
    by_cases hxd : x = d
    · subst hxd
      simp only [↓reduceIte]
      split at hHold
      · exact False.elim (hHold.2 rfl)
      · rename_i hqp
        exact ⟨q, hqp, hHold⟩
    · simp only [hxd, ↓reduceIte]
      split at hHold
      · subst_vars; exact hwf.held_implies_bytes q x hHold.1
      · exact hwf.held_implies_bytes q x hHold
  held_disjoint_refused := by
    intro q x hHold hRef
    simp only [erase] at hHold hRef
    by_cases hqp : q = p
    · subst hqp
      simp only [↓reduceIte] at hHold hRef
      rcases hRef with hOldRef | hEq
      · exact hwf.held_disjoint_refused q x hHold.1 hOldRef
      · exact hHold.2 hEq
    · simp only [hqp, ↓reduceIte] at hHold hRef
      exact hwf.held_disjoint_refused q x hHold hRef
  bytes_implies_held := by
    intro x hBytes
    simp only [erase] at hBytes ⊢
    by_cases hxd : x = d
    · subst hxd
      simp only [↓reduceIte] at hBytes
      rcases hBytes with ⟨q, hqp, hHold⟩
      exact ⟨q, by simp [hqp, hHold]⟩
    · simp only [hxd, ↓reduceIte] at hBytes
      rcases hwf.bytes_implies_held x hBytes with ⟨q, hHold⟩
      refine ⟨q, ?_⟩
      by_cases hqp : q = p
      · subst hqp; simp [hHold, hxd]
      · simp [hqp, hHold]

theorem negateErasure_preserves_wf {S : StoreState} (hwf : StoreWellFormed S)
    (p : PeerId) (d : DeltaId) : StoreWellFormed (negateErasureTestimony S p d) where
  held_implies_bytes := by
    intro q x hHold
    simp only [negateErasureTestimony] at hHold ⊢
    split at hHold
    · subst_vars; exact hwf.held_implies_bytes q x hHold
    · exact hwf.held_implies_bytes q x hHold
  held_disjoint_refused := by
    intro q x hHold hRef
    simp only [negateErasureTestimony] at hHold hRef
    by_cases hqp : q = p
    · subst hqp; simp only [↓reduceIte] at hHold hRef
      exact hwf.held_disjoint_refused q x hHold hRef
    · simp only [hqp, ↓reduceIte] at hHold hRef
      exact hwf.held_disjoint_refused q x hHold hRef
  bytes_implies_held := by
    intro x hBytes
    rcases hwf.bytes_implies_held x hBytes with ⟨q, hHold⟩
    refine ⟨q, ?_⟩
    simp only [negateErasureTestimony]
    split
    · subst_vars; exact hHold
    · exact hHold

theorem deletePeer_preserves_wf {S : StoreState} (hwf : StoreWellFormed S) (p : PeerId) :
    StoreWellFormed (deletePeer S p) where
  held_implies_bytes := by
    intro q x hHold
    simp only [deletePeer] at hHold ⊢
    by_cases hqp : q = p
    · subst hqp; simp at hHold
    · simp only [hqp, ↓reduceIte] at hHold
      exact ⟨q, hqp, hHold⟩
  held_disjoint_refused := by
    intro q x hHold hRef
    simp only [deletePeer] at hHold hRef
    by_cases hqp : q = p
    · subst hqp; simp at hHold
    · simp only [hqp, ↓reduceIte] at hHold hRef
      exact hwf.held_disjoint_refused q x hHold hRef
  bytes_implies_held := by
    intro x hBytes
    simp only [deletePeer] at hBytes ⊢
    rcases hBytes with ⟨q, hqp, hHold⟩
    exact ⟨q, by simp [hqp, hHold]⟩

theorem step_preserves_wf {S : StoreState} (hwf : StoreWellFormed S) (a : Action) :
    StoreWellFormed (step S a) := by
  cases a with
  | admit p d => exact admit_preserves_wf hwf p d
  | erase p d => exact erase_preserves_wf hwf p d
  | negateErasure p d => exact negateErasure_preserves_wf hwf p d
  | deletePeer p => exact deletePeer_preserves_wf hwf p

theorem runTrace_preserves_wf {S : StoreState} (hwf : StoreWellFormed S) (trace : List Action) :
    StoreWellFormed (runTrace S trace) := by
  induction trace generalizing S with
  | nil => exact hwf
  | cons a rest ih => exact ih (step_preserves_wf hwf a)

/-! ### 2. Permanent Refusal Monotonicity (SPEC-6 vNext §2) -/

theorem refusal_monotone_step (S : StoreState) (a : Action) (p : PeerId) (d : DeltaId)
    (hRef : (S.peers p).refused d) : ((step S a).peers p).refused d := by
  cases a with
  | admit q x =>
    simp only [step, admit]
    split
    · subst_vars; exact hRef
    · exact hRef
  | erase q x =>
    simp only [step, erase]
    split
    · subst_vars; exact Or.inl hRef
    · exact hRef
  | negateErasure q x =>
    simp only [step, negateErasureTestimony]
    split
    · subst_vars; exact hRef
    · exact hRef
  | deletePeer q =>
    simp only [step, deletePeer]
    split
    · subst_vars; exact hRef
    · exact hRef

theorem refusal_monotone_trace (S : StoreState) (trace : List Action) (p : PeerId) (d : DeltaId)
    (hRef : (S.peers p).refused d) : ((runTrace S trace).peers p).refused d := by
  induction trace generalizing S with
  | nil => exact hRef
  | cons a rest ih => exact ih (step S a) (refusal_monotone_step S a p d hRef)

/--
  **Master Permanent-Refusal Theorem (SPEC-6 vNext §2):**
  Once `d` is erased at peer `p`, NO arbitrary finite sequence of subsequent actions
  (re-admitting `d`, negating the erasure order, other peers admitting/erasing `d`, etc.)
  can EVER cause `p` to hold `d` again.
-/
theorem erased_never_readmitted {S : StoreState} (hwf : StoreWellFormed S)
    (p : PeerId) (d : DeltaId) (trace : List Action) :
    ¬ ((runTrace (erase S p d) trace).peers p).holdings d := by
  have hwf1 : StoreWellFormed (erase S p d) := erase_preserves_wf hwf p d
  have hRef1 : ((erase S p d).peers p).refused d := by
    simp [erase]
  have hwfN : StoreWellFormed (runTrace (erase S p d) trace) := runTrace_preserves_wf hwf1 trace
  have hRefN : ((runTrace (erase S p d) trace).peers p).refused d :=
    refusal_monotone_trace (erase S p d) trace p d hRef1
  intro hHold
  exact hwfN.held_disjoint_refused p d hHold hRefN

/-! ### 3. Peer Isolation & Shared-Byte Erasure (SPEC-6 vNext §1, SPEC-18 §7) -/

theorem erase_peer_isolation (S : StoreState) (p q : PeerId) (d : DeltaId) (hNe : q ≠ p) :
    (erase S p d).peers q = S.peers q := by
  simp [erase, hNe]

theorem admit_peer_isolation (S : StoreState) (p q : PeerId) (d : DeltaId) (hNe : q ≠ p) :
    (admit S p d).peers q = S.peers q := by
  simp [admit, hNe]

/--
  **Shared-Byte Physical Removal Contract (SPEC-18 §7):**
  After peer `p` erases `d`, physical bytes for `d` are absent iff NO other peer `q ≠ p` holds `d`.
-/
theorem erase_frees_bytes_iff_unheld (S : StoreState) (p : PeerId) (d : DeltaId) :
    ¬ (erase S p d).bytes d ↔ ∀ q, q ≠ p → ¬ (S.peers q).holdings d := by
  simp [erase]

end Rhizomatic.Peer
