/-
  Rhizomatic Formal Kernel — Derived Authors, Proposed Staleness Predicate & Tier-2 Key Destruction
  (SPEC-7 `spec/07-derivation.md:49-73`, SPEC-6 `spec/06-federation.md`,
   SPEC-12 NOTE `spec/12-instances-provenance-privacy.NOTE.md:121-124`)

  Scope & model notes (see `formal/README.md`):
  - **Model input simplification (`ViewHash` vs. `HyperView`):** SPEC-7 §4 (`spec/07-derivation.md:49`)
    specifies that a pure derivation's output is a function of `(fnHash, binding root, input HyperView)`
    and explicitly notes that native functions receive the input HyperView as held by the host
    (which can expose data omitted by canonical bytes, issue #182). Here `PureDerivationSpec`
    abstracts the input view by `ViewHash` as a stronger model simplification; full SPEC-7 §4
    replay also verifies `derived.from`, claim rebuild, content address, and signature.
  - `Fresh` / `Stale` below is a **proposed staleness predicate** over an auxiliary `inputIds`
    dependency list — NOT a normative SPEC-7 §10 rule. SPEC-7 (`:72`) states that retracting an
    input does not auto-invalidate a derived delta, and `rhizomatic.derived.from` (`:58`) carries
    only the input view's content hash (not `inputIds`).
  - `erasure_implies_permanent_staleness` depends on `Rhizomatic.Peer`'s model of SPEC-6 vNext's
    permanent-refusal admission posture (`spec/06-peer-admission.PROPOSAL.md:66-68`).
  - Part 3 models the deferred Tier-2 key-destruction sketch from
    `spec/12-instances-provenance-privacy.NOTE.md:121-124` (a non-normative Note) with both
    `activate` (refusing previously destroyed keys) and `destroy` transitions.

  Machine-checked theorems (zero `sorry`, zero custom axioms):
  1. `binding_root_distinguishes_payload` & `omitting_root_breaks_replay_determinism` — changing
     the binding `root` while holding `(fnHash, author, viewHash)` fixed changes the emitted
     payload whenever `compute` depends on `root` (`spec/07-derivation.md:49,64`, issue #191).
  2. `stale_iff_not_fresh_witness`, `retraction_implies_staleness` — under the proposed `Stale`
     predicate, negating any delta cited in `inputIds` marks the derived claim `Stale`.
  3. `erasure_implies_permanent_staleness` — under SPEC-6 vNext's permanent-refusal posture,
     erasing a cited input at peer `p` marks the derived claim permanently `Stale` across all
     subsequent traces at `p`.
  4. `runKeyTrace_preserves_wf`, `key_destroyed_monotone`, `revoked_blob_permanently_unreadable`,
     `destroy_key_isolates_other_keys` — once a wrapping key is destroyed in `KeyRing`, no
     subsequent sequence of `activate` or `destroy` actions can restore decryption of any blob
     wrapped under that key, while distinct active keys remain unaffected.
-/

import Rhizomatic.Core
import Rhizomatic.Peer

namespace Rhizomatic.Derivation

open Rhizomatic.Core
open Rhizomatic.Peer

abbrev FnHash := String
abbrev ViewHash := String
abbrev KeyId := String

/--
  Provenance commitment for a derived claim:
  - `viewHash`: content hash of the input HyperView carried by `rhizomatic.derived.from`
    (`spec/07-derivation.md:58`).
  - `inputIds`: auxiliary list of input delta IDs (proposed extension — not carried by
    `rhizomatic.derived.from` in SPEC-7).
-/
structure InputCommitment where
  viewHash : ViewHash
  inputIds : List DeltaId
  deriving DecidableEq, Repr

structure DerivedClaim where
  id : DeltaId
  fnHash : FnHash
  author : AuthorId
  root : EntityId
  commitment : InputCommitment
  payload : String
  deriving DecidableEq, Repr

/-! ### 1. Binding Root Load-Bearing in Pure Replay (`spec/07-derivation.md:49,64`) -/

/--
  Model of a pure derived function taking `(binding root, viewHash)` as its inputs
  (a stronger abstraction than SPEC-7 §4 `spec/07-derivation.md:49`, where native functions
  receive the full input `HyperView`).
-/
structure PureDerivationSpec where
  fnHash : FnHash
  compute : EntityId → ViewHash → String
  contentAddress : FnHash → AuthorId → EntityId → InputCommitment → String → DeltaId

def emitPure (spec : PureDerivationSpec) (author : AuthorId) (root : EntityId)
    (c : InputCommitment) : DerivedClaim :=
  let out := spec.compute root c.viewHash
  { id := spec.contentAddress spec.fnHash author root c out
    fnHash := spec.fnHash
    author := author
    root := root
    commitment := c
    payload := out }

/--
  **Theorem 1a — Binding Root Changes Emitted Payload:**
  Even with identical `fnHash`, `author`, and `InputCommitment` (same `viewHash`), changing the
  binding `root` changes the emitted `payload` whenever `compute` distinguishes the two roots.
-/
theorem binding_root_distinguishes_payload (spec : PureDerivationSpec) (author : AuthorId)
    (r₁ r₂ : EntityId) (c : InputCommitment)
    (hDiff : spec.compute r₁ c.viewHash ≠ spec.compute r₂ c.viewHash) :
    (emitPure spec author r₁ c).payload ≠ (emitPure spec author r₂ c).payload :=
  hDiff

/--
  **Theorem 1b (Counterexample, `spec/07-derivation.md:64`, issue #191) —
  `(fnHash, viewHash)` Alone Does Not Determine a Pure Emission's Payload:**
  There exists a `PureDerivationSpec`, an `InputCommitment`, and two distinct roots `r₁ ≠ r₂`
  whose emissions share the exact same `fnHash`, `author`, and `commitment` (hence identical
  `rhizomatic.derived.from` hash) yet produce different `payload`s — demonstrating why replay
  verification cannot omit checking the binding root against the view.
-/
theorem omitting_root_breaks_replay_determinism :
    ∃ (spec : PureDerivationSpec) (author : AuthorId) (r₁ r₂ : EntityId) (c : InputCommitment),
      r₁ ≠ r₂ ∧
      (emitPure spec author r₁ c).fnHash = (emitPure spec author r₂ c).fnHash ∧
      (emitPure spec author r₁ c).commitment = (emitPure spec author r₂ c).commitment ∧
      (emitPure spec author r₁ c).payload ≠ (emitPure spec author r₂ c).payload := by
  let spec : PureDerivationSpec := {
    fnHash := "fn:summary:v1"
    compute := fun root vh => root ++ ":" ++ vh
    contentAddress := fun _ _ _ _ _ => 1
  }
  let c : InputCommitment := { viewHash := "vh:same", inputIds := [1] }
  refine ⟨spec, "derived:bot", "entity:a", "entity:b", c, by decide, rfl, rfl, ?_⟩
  simp [emitPure, spec, c]

/-! ### 2. Proposed Staleness Predicate (Auxiliary `inputIds` Extension) -/

/--
  Proposed predicate: a derived claim is `Fresh` relative to `live` iff every ID in its auxiliary
  `inputIds` list is live; otherwise it is `Stale`.
  (Note: SPEC-7 §5 `:72` does not auto-invalidate derived deltas on retraction and does not
  include `inputIds` in `rhizomatic.derived.from`.)
-/
def Fresh (live : DeltaId → Prop) (dc : DerivedClaim) : Prop :=
  ∀ x ∈ dc.commitment.inputIds, live x

def Stale (live : DeltaId → Prop) (dc : DerivedClaim) : Prop :=
  ∃ x ∈ dc.commitment.inputIds, ¬ live x

theorem stale_iff_not_fresh_witness {live : DeltaId → Prop} {dc : DerivedClaim}
    (hStale : Stale live dc) : ¬ Fresh live dc := by
  intro hFresh
  rcases hStale with ⟨x, hIn, hNotLive⟩
  exact hNotLive (hFresh x hIn)

/-- The live ID set of a `DSet` after `maskDrop`. -/
def liveIds (D : DSet) (bc : BoundedCausal D) : DeltaId → Prop :=
  fun id => ∃ d, maskDrop D bc d ∧ d.id = id

/--
  **Theorem 2 (Proposed Predicate) — Retraction Implies Staleness:**
  Suppose every delta in `D` has a unique ID, `d ∈ D` is cited in `dc.commitment.inputIds`,
  and `d` is negated in `D`. Then `dc` is `Stale` (and not `Fresh`) under `maskDrop D`.
-/
theorem retraction_implies_staleness {D : DSet} (bc : BoundedCausal D)
    (hUniqueId : ∀ a b, D a → D b → a.id = b.id → a = b)
    {dc : DerivedClaim} {d : Delta}
    (hDd : D d) (hIn : d.id ∈ dc.commitment.inputIds) (hNeg : negated D bc d) :
    Stale (liveIds D bc) dc := by
  refine ⟨d.id, hIn, ?_⟩
  rintro ⟨d', ⟨hDd', hNotNeg'⟩, hIdEq⟩
  have hEq : d' = d := hUniqueId d' d hDd' hDd hIdEq
  subst hEq
  exact hNotNeg' hNeg

/--
  **Theorem 3 (Proposed Predicate × SPEC-6 vNext Permanent Refusal) — Erasure Implies Permanent Staleness:**
  Under `Peer`'s model of SPEC-6 vNext's permanent-refusal admission posture
  (`spec/06-peer-admission.PROPOSAL.md:66-68`), erasing a cited input `x ∈ dc.commitment.inputIds`
  at peer `p` marks `dc` permanently `Stale` across all subsequent traces at `p`.
-/
theorem erasure_implies_permanent_staleness {S : StoreState} (hwf : StoreWellFormed S)
    (p : PeerId) {dc : DerivedClaim} {x : DeltaId}
    (hIn : x ∈ dc.commitment.inputIds) (trace : List Action) :
    Stale ((runTrace (erase S p x) trace).peers p).holdings dc := by
  refine ⟨x, hIn, ?_⟩
  exact erased_never_readmitted hwf p x trace

/-! ### 3. Tier-2 Cryptographic Revocation Sketch (`spec/12-instances-provenance-privacy.NOTE.md:121-124`, Deferred NOTE) -/

/--
  Symbolic model of Tier-2 encrypted blob indirection (`spec/12-instances-provenance-privacy.NOTE.md:121-124`):
  sensitive payloads (raw or derived) live as encrypted blobs wrapped under a `KeyId`;
  revocation permanently records the key in `destroyed` and removes it from `active`, so later
  key activations cannot reinstate a destroyed key ID.
-/
structure EncryptedBlob where
  keyId : KeyId
  ciphertext : String
  deriving DecidableEq, Repr

structure KeyRing where
  active : KeyId → Prop
  destroyed : KeyId → Prop

/-- Well-formedness: no key is simultaneously active and destroyed. -/
def KeyRingWF (kr : KeyRing) : Prop :=
  ∀ k, kr.active k → ¬ kr.destroyed k

def canDecrypt (kr : KeyRing) (blob : EncryptedBlob) : Prop :=
  kr.active blob.keyId

/-- Activate a key ID unless it has already been permanently destroyed. -/
def activateKey (kr : KeyRing) (k : KeyId) : KeyRing where
  active := fun j => kr.active j ∨ (j = k ∧ ¬ kr.destroyed k)
  destroyed := kr.destroyed

/-- Permanently destroy a wrapping key `k`. -/
def destroyKey (kr : KeyRing) (k : KeyId) : KeyRing where
  active := fun j => kr.active j ∧ j ≠ k
  destroyed := fun j => kr.destroyed j ∨ j = k

inductive KeyAction where
  | activate (k : KeyId)
  | destroy (k : KeyId)

def stepKey (kr : KeyRing) : KeyAction → KeyRing
  | .activate k => activateKey kr k
  | .destroy k => destroyKey kr k

def runKeyTrace (kr : KeyRing) : List KeyAction → KeyRing
  | [] => kr
  | a :: rest => runKeyTrace (stepKey kr a) rest

theorem stepKey_preserves_wf {kr : KeyRing} (hwf : KeyRingWF kr) (a : KeyAction) :
    KeyRingWF (stepKey kr a) := by
  cases a with
  | activate k =>
    intro j hAct hDest
    rcases hAct with hOld | ⟨rfl, hNotDest⟩
    · exact hwf j hOld hDest
    · exact hNotDest hDest
  | destroy k =>
    intro j hAct hDest
    rcases hDest with hOldDest | hEq
    · exact hwf j hAct.1 hOldDest
    · exact hAct.2 hEq

theorem runKeyTrace_preserves_wf {kr : KeyRing} (hwf : KeyRingWF kr) (trace : List KeyAction) :
    KeyRingWF (runKeyTrace kr trace) := by
  induction trace generalizing kr with
  | nil => exact hwf
  | cons a rest ih => exact ih (stepKey_preserves_wf hwf a)

theorem key_destroyed_monotone (kr : KeyRing) (k : KeyId) (trace : List KeyAction)
    (hDest : kr.destroyed k) : (runKeyTrace kr trace).destroyed k := by
  induction trace generalizing kr with
  | nil => exact hDest
  | cons a rest ih =>
    cases a with
    | activate j => exact ih (activateKey kr j) hDest
    | destroy j => exact ih (destroyKey kr j) (Or.inl hDest)

/--
  **Theorem 4a — Cryptographic Revocation Soundness (Across `activate` and `destroy` Traces):**
  Once key `blob.keyId` is destroyed in a well-formed `KeyRing`, no finite sequence of subsequent
  `activate` or `destroy` actions can restore decryption of `blob`.
-/
theorem revoked_blob_permanently_unreadable {kr : KeyRing} (hwf : KeyRingWF kr)
    (blob : EncryptedBlob) (trace : List KeyAction) :
    ¬ canDecrypt (runKeyTrace (destroyKey kr blob.keyId) trace) blob := by
  have hwf1 : KeyRingWF (destroyKey kr blob.keyId) := stepKey_preserves_wf hwf (.destroy blob.keyId)
  have hwfN : KeyRingWF (runKeyTrace (destroyKey kr blob.keyId) trace) :=
    runKeyTrace_preserves_wf hwf1 trace
  have hDestN : (runKeyTrace (destroyKey kr blob.keyId) trace).destroyed blob.keyId :=
    key_destroyed_monotone (destroyKey kr blob.keyId) blob.keyId trace (Or.inr rfl)
  intro hDec
  exact hwfN blob.keyId hDec hDestN

/--
  **Theorem 4b — Key Destruction Isolates Distinct Active Keys:**
  Destroying key `k` leaves decryption unchanged for any blob wrapped under a different key
  `blob.keyId ≠ k`.
-/
theorem destroy_key_isolates_other_keys (kr : KeyRing) (k : KeyId) (blob : EncryptedBlob)
    (hNe : blob.keyId ≠ k) :
    canDecrypt (destroyKey kr k) blob ↔ canDecrypt kr blob := by
  simp [canDecrypt, destroyKey, hNe]

end Rhizomatic.Derivation
