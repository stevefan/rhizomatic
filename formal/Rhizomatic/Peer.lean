/-
  Rhizomatic Formal Kernel — SPEC-6 vNext Permanent-Refusal Admission Posture & Shared-Byte Store
  (`spec/06-peer-admission.PROPOSAL.md:66-68` [PROPOSAL], `spec/18-store.PROPOSAL.md:850` [PROPOSAL])

  Scope & distinction between layers (see `formal/README.md`):
  - This module models **SPEC-6 vNext's permanent-refusal admission posture**
    (`spec/06-peer-admission.PROPOSAL.md:66-68`), where each peer's admission boundary checks a
    monotonic `refused` set on every entry path before caller guards, so a refused ID cannot
    re-enter even if its erasure testimony is negated.
  - Note on the lower **SPEC-18 store layer** (`spec/18-store.PROPOSAL.md:101,865`): the bare
    store contract itself does NOT enforce permanent refusal — at the store layer, a re-append
    for a peer ends purge debt (`:865`), and `Store.deletePeer` removes the peer record entirely
    (`:101`). Here `retirePeer` models clearing a peer's live holdings while retaining its
    admission-layer refusal log (not `Store.deletePeer`).
  - Omitted from this model: duplicate-erasure outcome classifications (`testimony` / current vs.
    earlier refusal epoch, `spec/06-peer-admission.PROPOSAL.md:69-74`) and store-layer purge debt
    reporting (`spec/18-store.PROPOSAL.md:863-865`).

  Machine-checked theorems (zero `sorry`, zero custom axioms):
  1. `admit_preserves_wf`, `erase_preserves_wf`, `negateErasure_preserves_wf`,
     `retirePeer_preserves_wf`, `runTrace_preserves_wf` — shared-byte well-formedness preservation.
  2. `refusal_monotone_trace`, `erased_never_readmitted`, `negated_erasure_still_refuses_readmit` —
     under SPEC-6 vNext's permanent-refusal posture, once `d` is erased at peer `p`, no finite
     sequence of subsequent actions (including negating the erasure testimony and re-admitting)
     can cause `p` to hold `d` again.
  3. `erase_peer_isolation`, `admit_peer_isolation` — strict isolation across peers sharing one
     physical store.
  4. `erase_frees_bytes_iff_unheld` — physical bytes are absent iff no other peer holds `d`.
-/

import Rhizomatic.Core

namespace Rhizomatic.Peer

open Rhizomatic.Core

abbrev PeerId := String

structure PeerState where
  holdings : DeltaId → Prop
  /-- Admission-layer permanent refusal set (`spec/06-peer-admission.PROPOSAL.md:66-68`). -/
  refused : DeltaId → Prop
  /-- Standing testimony of erasure orders (may be negated without undoing `refused`). -/
  erasureTestimony : DeltaId → Prop

structure StoreState where
  /-- Physical byte presence in the deduplicated backing store. -/
  bytes : DeltaId → Prop
  peers : PeerId → PeerState

/-- Well-formedness invariant of a multi-peer store under SPEC-6 vNext permanent-refusal posture. -/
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

/-! ### Permanent-Refusal Admission Transitions (`spec/06-peer-admission.PROPOSAL.md:66-68`) -/

/--
  Admit `d` at peer `p` under SPEC-6 vNext permanent-refusal posture:
  if `d` is already in `p`'s permanent refusal set, admission is refused (a no-op);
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
  Execute an authorized erasure order for `d` at peer `p`:
  - Permanently adds `d` to `p`'s `refused` set and records `erasureTestimony`.
  - Removes `d` from `p`'s `holdings`.
  - Removes physical `bytes d` iff no other peer `q ≠ p` holds `d`.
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
  but never removes `d` from `p`'s permanent refusal set (`spec/06-peer-admission.PROPOSAL.md:68`).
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
  Retire peer `p`'s live holdings while preserving its admission-layer refusal log and freeing
  physical bytes not held by any remaining peer `q ≠ p`.
  (Distinct from SPEC-18's `Store.deletePeer` at `spec/18-store.PROPOSAL.md:101`, which deletes
  the peer record at the lower store layer.)
-/
def retirePeer (S : StoreState) (p : PeerId) : StoreState where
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
  | retirePeer (p : PeerId)

def step (S : StoreState) : Action → StoreState
  | .admit p d => admit S p d
  | .erase p d => erase S p d
  | .negateErasure p d => negateErasureTestimony S p d
  | .retirePeer p => retirePeer S p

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

theorem retirePeer_preserves_wf {S : StoreState} (hwf : StoreWellFormed S) (p : PeerId) :
    StoreWellFormed (retirePeer S p) where
  held_implies_bytes := by
    intro q x hHold
    simp only [retirePeer] at hHold ⊢
    by_cases hqp : q = p
    · subst hqp; simp at hHold
    · simp only [hqp, ↓reduceIte] at hHold
      exact ⟨q, hqp, hHold⟩
  held_disjoint_refused := by
    intro q x hHold hRef
    simp only [retirePeer] at hHold hRef
    by_cases hqp : q = p
    · subst hqp; simp at hHold
    · simp only [hqp, ↓reduceIte] at hHold hRef
      exact hwf.held_disjoint_refused q x hHold hRef
  bytes_implies_held := by
    intro x hBytes
    simp only [retirePeer] at hBytes ⊢
    rcases hBytes with ⟨q, hqp, hHold⟩
    exact ⟨q, by simp [hqp, hHold]⟩

theorem step_preserves_wf {S : StoreState} (hwf : StoreWellFormed S) (a : Action) :
    StoreWellFormed (step S a) := by
  cases a with
  | admit p d => exact admit_preserves_wf hwf p d
  | erase p d => exact erase_preserves_wf hwf p d
  | negateErasure p d => exact negateErasure_preserves_wf hwf p d
  | retirePeer p => exact retirePeer_preserves_wf hwf p

theorem runTrace_preserves_wf {S : StoreState} (hwf : StoreWellFormed S) (trace : List Action) :
    StoreWellFormed (runTrace S trace) := by
  induction trace generalizing S with
  | nil => exact hwf
  | cons a rest ih => exact ih (step_preserves_wf hwf a)

/-! ### 2. Permanent Refusal Monotonicity (`spec/06-peer-admission.PROPOSAL.md:66-68`) -/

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
  | retirePeer q =>
    simp only [step, retirePeer]
    split
    · subst_vars; exact hRef
    · exact hRef

theorem refusal_monotone_trace (S : StoreState) (trace : List Action) (p : PeerId) (d : DeltaId)
    (hRef : (S.peers p).refused d) : ((runTrace S trace).peers p).refused d := by
  induction trace generalizing S with
  | nil => exact hRef
  | cons a rest ih => exact ih (step S a) (refusal_monotone_step S a p d hRef)

/--
  **Permanent-Refusal Theorem (`spec/06-peer-admission.PROPOSAL.md:66-68`, PROPOSAL):**
  Under SPEC-6 vNext's permanent-refusal posture, once `d` is erased at peer `p`, no finite
  sequence of subsequent admission/erasure/negation/retire actions can cause `p` to hold `d` again.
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

/--
  Concrete corollary (`spec/06-peer-admission.PROPOSAL.md:68`):
  negating an erasure order genuinely withdraws `erasureTestimony d`, yet `refused d` remains
  in force and a subsequent `admit p d` still leaves `d` absent from `p`'s holdings.
-/
theorem negated_erasure_still_refuses_readmit {S : StoreState} (hwf : StoreWellFormed S)
    (p : PeerId) (d : DeltaId) :
    let S' := runTrace (erase S p d) [.negateErasure p d, .admit p d]
    ¬ (S'.peers p).erasureTestimony d ∧ (S'.peers p).refused d ∧ ¬ (S'.peers p).holdings d := by
  intro S'
  refine ⟨?_, ?_, erased_never_readmitted hwf p d [.negateErasure p d, .admit p d]⟩
  · simp [S', runTrace, step, admit, negateErasureTestimony, erase]
  · exact refusal_monotone_trace (erase S p d) [.negateErasure p d, .admit p d] p d (by simp [erase])

/-! ### 3. Peer Isolation & Shared-Byte Erasure -/

theorem erase_peer_isolation (S : StoreState) (p q : PeerId) (d : DeltaId) (hNe : q ≠ p) :
    (erase S p d).peers q = S.peers q := by
  simp [erase, hNe]

theorem admit_peer_isolation (S : StoreState) (p q : PeerId) (d : DeltaId) (hNe : q ≠ p) :
    (admit S p d).peers q = S.peers q := by
  simp [admit, hNe]

/--
  **Shared-Byte Physical Removal Contract:**
  After peer `p` erases `d`, physical bytes for `d` are absent iff no other peer `q ≠ p` holds `d`.
-/
theorem erase_frees_bytes_iff_unheld (S : StoreState) (p : PeerId) (d : DeltaId) :
    ¬ (erase S p d).bytes d ↔ ∀ q, q ≠ p → ¬ (S.peers q).holdings d := by
  simp [erase]

end Rhizomatic.Peer
