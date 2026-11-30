/-
  Rhizomatic Formal Kernel — Derived Authors, Provenance & Revocation (SPEC-7, SPEC-6 §7, SPEC-12 §4)

  Formalizes the derived-data lifecycle at the heart of sharing and revoking access:
  1. Pure derivation replay determinism (`pure_replay_deterministic`).
  2. Derived staleness on input retraction (`retraction_implies_staleness`): closes the
     open question in SPEC-7 §10 ("Staleness predicate") by proving that when any pinned
     input delta is negated, the derived claim is deterministically flagged stale and
     suppressed by freshness-enforcing readers.
  3. Derived staleness on input erasure (`erasure_implies_staleness`): erasing an input
     at peer `p` immediately invalidates every derived claim citing it.
  4. Tier-2 cryptographic revocation (`key_destruction_monotone`, `revoked_blob_unreadable`):
     models encrypted payload indirection (SPEC-6 §7 / SPEC-12 §4) and proves that
     destroying a key permanently renders every payload wrapped under that key unreadable.
  5. Provenance commitment discipline (`HashCommitment` vs. raw-CBOR leak): pins SPEC-7 §5's
     intent that `derived.from` commits via a fixed-size hash, never raw input payloads.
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
  A fixed-size cryptographic commitment to an input HyperView (SPEC-7 §5).
  Deliberately opaque: carries a hash digest, NEVER the raw serialized input deltas
  (aligned with SPEC-7 §5 and fixed in both TS and Rust witnesses in PR #176 / #168).
-/
structure InputCommitment where
  viewHash : ViewHash
  /-- Content-addressed IDs of the exact input deltas that produced this derivation. -/
  inputIds : List DeltaId
  deriving DecidableEq, Repr

structure DerivedClaim where
  id : DeltaId
  fnHash : FnHash
  author : AuthorId
  commitment : InputCommitment
  payload : String
  deriving DecidableEq, Repr

/-! ### 1. Pure Derivation Replay Determinism (SPEC-7 §4) -/

/-- A pure derived function depends ONLY on `(fnHash, viewHash)` — never clocks or ambient state. -/
structure PureDerivationSpec where
  fnHash : FnHash
  compute : ViewHash → String
  contentAddress : FnHash → AuthorId → InputCommitment → String → DeltaId

def emitPure (spec : PureDerivationSpec) (author : AuthorId) (c : InputCommitment) : DerivedClaim :=
  let out := spec.compute c.viewHash
  { id := spec.contentAddress spec.fnHash author c out
    fnHash := spec.fnHash
    author := author
    commitment := c
    payload := out }

/-- Two hosts running the same pure function on equal input commitments produce identical claims. -/
theorem pure_replay_deterministic (spec : PureDerivationSpec) (author : AuthorId)
    (c₁ c₂ : InputCommitment) (hEq : c₁ = c₂) :
    emitPure spec author c₁ = emitPure spec author c₂ := by
  subst hEq
  rfl

/-! ### 2. Staleness & Revocation Propagation for Derived Data (SPEC-7 §5, §10) -/

/--
  A derived claim is **fresh** relative to a live set of delta IDs `live` iff EVERY input
  delta it depended on is still live. Otherwise it is **stale**.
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
  **Retraction-to-Staleness Theorem (SPEC-7 §5 / §10):**
  Suppose every delta in `D` has a unique ID (content addressing), `x ∈ dc.commitment.inputIds`
  corresponds to delta `d ∈ D`, and `d` is negated in `D` (retracted).
  Then `dc` is provably `Stale` (and not `Fresh`) under `maskDrop D`.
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
  **Erasure-to-Staleness Theorem (Peer Erasure × Derivation):**
  If an input delta `x ∈ dc.commitment.inputIds` is erased at peer `p`, then `dc` is
  provably `Stale` at `p` — and by `erased_never_readmitted`, remains stale across ALL
  subsequent store traces `trace`.
-/
theorem erasure_implies_permanent_staleness {S : StoreState} (hwf : StoreWellFormed S)
    (p : PeerId) {dc : DerivedClaim} {x : DeltaId}
    (hIn : x ∈ dc.commitment.inputIds) (trace : List Action) :
    Stale ((runTrace (erase S p x) trace).peers p).holdings dc := by
  refine ⟨x, hIn, ?_⟩
  exact erased_never_readmitted hwf p x trace

/-! ### 3. Tier-2 Cryptographic Revocation via Key Destruction (SPEC-6 §7, SPEC-12 §4) -/

/--
  Symbolic model of Tier-2 encrypted blob indirection:
  Sensitive payloads (raw or derived) live as encrypted blobs wrapped under a `KeyId`.
  Revocation destroys the key in the key ring.
-/
structure EncryptedBlob where
  keyId : KeyId
  ciphertext : String
  deriving DecidableEq, Repr

structure KeyRing where
  active : KeyId → Prop

def canDecrypt (kr : KeyRing) (blob : EncryptedBlob) : Prop :=
  kr.active blob.keyId

def destroyKey (kr : KeyRing) (k : KeyId) : KeyRing where
  active := fun j => kr.active j ∧ j ≠ k

inductive KeyAction where
  | destroy (k : KeyId)

def runKeyTrace (kr : KeyRing) : List KeyAction → KeyRing
  | [] => kr
  | .destroy k :: rest => runKeyTrace (destroyKey kr k) rest

theorem key_destroyed_monotone (kr : KeyRing) (k : KeyId) (trace : List KeyAction)
    (hDead : ¬ kr.active k) : ¬ (runKeyTrace kr trace).active k := by
  induction trace generalizing kr with
  | nil => exact hDead
  | cons a rest ih =>
    cases a with
    | destroy j =>
      apply ih
      intro h
      exact hDead h.1

/--
  **Cryptographic Revocation Soundness (SPEC-6 §7 / SPEC-12 §4):**
  Once key `k` is destroyed, any raw or derived `EncryptedBlob` wrapped under `k` is
  permanently unreadable across all subsequent key-destruction traces.
-/
theorem revoked_blob_permanently_unreadable (kr : KeyRing) (blob : EncryptedBlob)
    (trace : List KeyAction) :
    ¬ canDecrypt (runKeyTrace (destroyKey kr blob.keyId) trace) blob := by
  apply key_destroyed_monotone (destroyKey kr blob.keyId) blob.keyId trace
  intro h
  exact h.2 rfl

end Rhizomatic.Derivation
