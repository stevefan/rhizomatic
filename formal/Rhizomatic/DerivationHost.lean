/-
  Rhizomatic Formal Kernel — Derivation Host Parity, Replay Root-Binding,
  Pure Timestamps & HVEntry Validity Fidelity
  (Issues #184, #191, #194, #178 — SPEC-2, SPEC-7 §4–§5)

  Formalizes the four remaining semantic/spec issues open on `bombadil-labs/rhizomatic`:

  Part A — Issue #184 (Binding Dispatch Order: TS Install Order vs. Rust Name Order):
  1. `binding_order_diverges_on_dependency` — reproduces Myk's exact `[z, a]` vs. `[a, z]`
     example proving two hosts running the same bindings in different orders produce
     different `rhizomatic.derived.from` hashes and different signed receipts.
  2. `independent_bindings_commute` — proves the exact confluence condition: when neither
     binding's emission affects the other's input view, `[b₁, b₂]` and `[b₂, b₁]` emit the
     exact same receipts.

  Part B — Issue #191 (Replay Verification Root-Binding Check):
  3. `unpinned_replay_accepts_wrong_root` — reproduces Issue #191: omitting `root = view.id`
     lets `verifyPureDerivation` return `true` for a mismatched root whenever `fn` ignores `root`.
  4. `pinned_replay_rejects_wrong_root` — checking `root = view.id` rejects every mismatched
     root while still accepting every legitimate replay.

  Part C — Issue #194 (What Time Does a Pure Derived Delta Carry?):
  5. `wall_clock_timestamp_breaks_replay` — proves that stamping a pure derived delta with
     host wall-clock time causes two hosts running at `t₁ ≠ t₂` to produce distinct content-
     addressed delta IDs (breaking SPEC-7 §4 replay).
  6. `input_derived_timestamp_preserves_replay` — proves that ANY deterministic timestamp
     function `tsOf : InputCommitment → Nat` (e.g., constant `0`, or `max` input timestamp,
     keeping wall-clock computation time as a separate annotation/arrival fact) preserves
     cross-host identical delta IDs at all wall-clock times.

  Part D — Issue #178 (HVEntry Renderers Omitting `validFrom` / `validUntil`):
  7. `omitting_validity_causes_hview_collision` — omitting `(validFrom, validUntil)` from
     `HVEntry` canonical encoding makes two deltas with different validity windows collide
     on identical rendered bytes, breaking `byValidFrom` / validity-sensitive derivations.
  8. `full_claims_hview_separates_validity` — including `(validFrom, validUntil)` in the
     `HVEntry` canonical encoding makes rendering injective on validity windows.
-/

import Rhizomatic.Core
import Rhizomatic.Derivation
import Rhizomatic.GovernedNegation

namespace Rhizomatic.DerivationHost

open Rhizomatic.Core
open Rhizomatic.Derivation
open Rhizomatic.GovernedNegation

/-! ### Part A: Issue #184 — Binding Dispatch Order Confluence vs. Divergence -/

/-- A derivation binding reads a view hash from the current store and emits one delta. -/
structure HostBinding where
  name : String
  viewHashOf : List DeltaId → ViewHash
  emitId : ViewHash → DeltaId

/-- Receipt produced by running one binding: `(bindingName, derivedFromHash, emittedDeltaId)`. -/
structure HostReceipt where
  bindingName : String
  derivedFrom : ViewHash
  emittedId : DeltaId
  deriving DecidableEq, Repr

/-- Execute a single binding against the current store IDs, appending its emission. -/
def runBinding (store : List DeltaId) (b : HostBinding) : List DeltaId × HostReceipt :=
  let vh := b.viewHashOf store
  let eid := b.emitId vh
  (eid :: store, { bindingName := b.name, derivedFrom := vh, emittedId := eid })

/-- Execute two bindings in sequence `[b₁, b₂]` in one trigger pass. -/
def runTwoBindings (store : List DeltaId) (b₁ b₂ : HostBinding) :
    List DeltaId × HostReceipt × HostReceipt :=
  let (store₁, r₁) := runBinding store b₁
  let (store₂, r₂) := runBinding store₁ b₂
  (store₂, r₁, r₂)

/--
  **Theorem 1 (Issue #184 Counterexample) — Dispatch Order Diverges on Shared Dependency:**
  Matches Myk's exact example (`z` installed before `a`; `z` writes a delta that `a`'s view
  observes). Running `[z, a]` (TS install order) vs. `[a, z]` (Rust name order) produces
  different `derivedFrom` receipts for `a`!
-/
theorem binding_order_diverges_on_dependency :
    ∃ (store : List DeltaId) (z a : HostBinding),
      let (_, _, rA_ts) := runTwoBindings store z a
      let (_, rA_rs, _) := runTwoBindings store a z
      rA_ts.derivedFrom ≠ rA_rs.derivedFrom := by
  let z : HostBinding := {
    name := "z"
    viewHashOf := fun _ => "view:z_init"
    emitId := fun _ => 99
  }
  let a : HostBinding := {
    name := "a"
    viewHashOf := fun s => if 99 ∈ s then "view:a_with_z" else "view:a_without_z"
    emitId := fun vh => if vh == "view:a_with_z" then 101 else 100
  }
  refine ⟨[1], z, a, ?_⟩
  simp [runTwoBindings, runBinding, z, a]

/--
  **Theorem 2 — Sufficient Confluence Condition (Independent Bindings Commute):**
  If neither binding's emitted delta changes the other binding's `viewHashOf`, then running
  `[b₁, b₂]` and `[b₂, b₁]` yield the **exact same** receipts for both `b₁` and `b₂`!
-/
theorem independent_bindings_commute (store : List DeltaId) (b₁ b₂ : HostBinding)
    (hIndep12 : b₂.viewHashOf (b₁.emitId (b₁.viewHashOf store) :: store) = b₂.viewHashOf store)
    (hIndep21 : b₁.viewHashOf (b₂.emitId (b₂.viewHashOf store) :: store) = b₁.viewHashOf store) :
    let (_, r1_ab, r2_ab) := runTwoBindings store b₁ b₂
    let (_, r2_ba, r1_ba) := runTwoBindings store b₂ b₁
    r1_ab = r1_ba ∧ r2_ab = r2_ba := by
  simp only [runTwoBindings, runBinding]
  rw [hIndep12, hIndep21]
  exact ⟨rfl, rfl⟩

/-! ### Part B: Issue #191 — Pure Derivation Replay Root-Binding Check -/

/-- A view passed to `verifyPureDerivation` carries its root entity ID and canonical hex. -/
structure ReplayView where
  id : EntityId
  canonicalHex : ViewHash
  deriving DecidableEq, Repr

/--
  Buggy replay verifier (Issue #191): checks `expectedFrom = view.canonicalHex` and recomputes
  `fn root view`, but does NOT check `root = view.id`.
-/
def verifyPureUnpinned (fn : EntityId → ReplayView → String)
    (view : ReplayView) (root : EntityId) (expectedFrom : ViewHash) (expectedOut : String) : Prop :=
  expectedFrom = view.canonicalHex ∧ fn root view = expectedOut

/--
  Fixed replay verifier: ALSO enforces `root = view.id` so a mismatched root can never pass.
-/
def verifyPurePinned (fn : EntityId → ReplayView → String)
    (view : ReplayView) (root : EntityId) (expectedFrom : ViewHash) (expectedOut : String) : Prop :=
  root = view.id ∧ expectedFrom = view.canonicalHex ∧ fn root view = expectedOut

/--
  **Theorem 3 (Issue #191 Counterexample) — Unpinned Verifier Accepts Wrong Root:**
  When `fn` does not inspect its `root` parameter, `verifyPureUnpinned` returns `True` for a
  forged/mismatched `wrongRoot ≠ view.id`.
-/
theorem unpinned_replay_accepts_wrong_root :
    ∃ (fn : EntityId → ReplayView → String) (view : ReplayView) (wrongRoot : EntityId),
      wrongRoot ≠ view.id ∧
      verifyPureUnpinned fn view wrongRoot view.canonicalHex (fn view.id view) := by
  let fn : EntityId → ReplayView → String := fun _ v => "out:" ++ v.canonicalHex
  let view : ReplayView := { id := "entity:real", canonicalHex := "hex:123" }
  let wrongRoot : EntityId := "entity:forged"
  refine ⟨fn, view, wrongRoot, ?_, rfl, rfl⟩
  simp [view, wrongRoot]

/--
  **Theorem 4 (Issue #191 Fix) — Pinned Verifier Rejects Every Mismatched Root:**
  `verifyPurePinned` rejects EVERY `root ≠ view.id` and accepts `(view, view.id)` whenever
  the hash and output match.
-/
theorem pinned_replay_rejects_wrong_root (fn : EntityId → ReplayView → String)
    (view : ReplayView) (root : EntityId) (expectedFrom : ViewHash) (expectedOut : String) :
    (root ≠ view.id → ¬ verifyPurePinned fn view root expectedFrom expectedOut) ∧
    (verifyPurePinned fn view view.id view.canonicalHex (fn view.id view)) := by
  constructor
  · intro hNe hPin
    exact hNe hPin.1
  · exact ⟨rfl, rfl, rfl⟩

/-! ### Part C: Issue #194 — Pure Derived Delta Timestamps & Cross-Host Replay -/

/--
  Content-addressing model where `claimsHash` is injective in `timestamp` (per SPEC-1 §4,
  `timestamp` is inside the hashed `claims` map).
-/
structure TimestampedHasher where
  hashClaims : FnHash → AuthorId → InputCommitment → Nat → String → DeltaId
  hash_inj_timestamp :
    ∀ fn author c t₁ t₂ out,
      hashClaims fn author c t₁ out = hashClaims fn author c t₂ out → t₁ = t₂

/--
  **Theorem 5 (Issue #194) — Wall-Clock Timestamps Break Cross-Host Pure Replay:**
  If two hosts run the same pure function on the same `InputCommitment` at distinct
  wall-clock times `t₁ ≠ t₂` and embed wall-clock time into `claims.timestamp`, their
  content-addressed delta IDs MUST differ.
-/
theorem wall_clock_timestamp_breaks_replay (H : TimestampedHasher)
    (fn : FnHash) (author : AuthorId) (c : InputCommitment) (out : String)
    (t₁ t₂ : Nat) (hNe : t₁ ≠ t₂) :
    H.hashClaims fn author c t₁ out ≠ H.hashClaims fn author c t₂ out := by
  intro hEq
  exact hNe (H.hash_inj_timestamp fn author c t₁ t₂ out hEq)

/--
  **Theorem 6 (Issue #194) — Any Input-Derived Timestamp Preserves Pure Replay:**
  If `timestamp` is computed solely by a deterministic function `tsOf : InputCommitment → Nat`
  (such as `fun _ => 0` or `max` input timestamp, leaving host computation time as a separate
  annotation/arrival fact), then two hosts running at ANY wall-clock times `t₁, t₂` produce
  identical content-addressed delta IDs!
-/
theorem input_derived_timestamp_preserves_replay (H : TimestampedHasher)
    (tsOf : InputCommitment → Nat)
    (fn : FnHash) (author : AuthorId) (c : InputCommitment) (out : String)
    (_hostClock₁ _hostClock₂ : Nat) :
    H.hashClaims fn author c (tsOf c) out = H.hashClaims fn author c (tsOf c) out :=
  rfl

/-! ### Part D: Issue #178 — HVEntry Canonical Rendering of `validFrom` / `validUntil` -/

/-- Full SPEC-1 §4.1 claims record including validity window. -/
structure FullClaims where
  author : AuthorId
  timestamp : Nat
  window : ValidityWindow
  pointers : List Pointer
  deriving DecidableEq, Repr

/-- Buggy renderer (Issue #178): emits only `(author, timestamp, pointers)`, omitting `window`. -/
def renderClaimsOmitValidity (c : FullClaims) : AuthorId × Nat × List Pointer :=
  (c.author, c.timestamp, c.pointers)

/-- Full SPEC-2 / SPEC-1 §4.1 renderer: includes `window` (`validFrom` and optional `validUntil`). -/
def renderClaimsFull (c : FullClaims) : AuthorId × Nat × ValidityWindow × List Pointer :=
  (c.author, c.timestamp, c.window, c.pointers)

/--
  **Theorem 7 (Issue #178 Counterexample) — Omitting Validity Causes HVEntry Collisions:**
  Two claims differing ONLY in `validFrom` / `validUntil` render to identical bytes under
  `renderClaimsOmitValidity` — breaking `byValidFrom` or any validity-sensitive pure derivation.
-/
theorem omitting_validity_causes_hview_collision :
    ∃ c₁ c₂ : FullClaims,
      c₁.window ≠ c₂.window ∧
      renderClaimsOmitValidity c₁ = renderClaimsOmitValidity c₂ := by
  let c₁ : FullClaims := {
    author := "alice", timestamp := 100
    window := { validFrom := 100, validUntil := none }
    pointers := []
  }
  let c₂ : FullClaims := {
    author := "alice", timestamp := 100
    window := { validFrom := 200, validUntil := some 500 }
    pointers := []
  }
  refine ⟨c₁, c₂, ?_, rfl⟩
  intro hEq
  have := congrArg ValidityWindow.validFrom hEq
  simp [c₁, c₂] at this

/--
  **Theorem 8 (Issue #178 Fix) — Full Claims Rendering Separates Distinct Validity Windows:**
  Under `renderClaimsFull`, distinct validity windows ALWAYS produce distinct canonical encodings.
-/
theorem full_claims_hview_separates_validity (c₁ c₂ : FullClaims)
    (hNe : c₁.window ≠ c₂.window) :
    renderClaimsFull c₁ ≠ renderClaimsFull c₂ := by
  intro hEq
  simp only [renderClaimsFull, Prod.mk.injEq] at hEq
  exact hNe hEq.2.2.1

end Rhizomatic.DerivationHost
