/-
  Rhizomatic Formal Kernel — SPEC-8 Pack Dehydration / Rehydration Model & Lossy-`dt` Gap
  (`spec/08-storage.md:73-114`)

  Scope & model gaps (explicitly naming `spec/08-storage.md:83-93`, open issue #19 F5):
  - `PackDelta` models all member fields of SPEC-8 §3.1: `id`, `author`, `timestamp`, explicit
    `validFrom` (`f`), optional `validUntil` (`u`), verbatim optional `sig`, and `pointers`.
  - **Time domain & exact-integer gap:** Part A models `timestamp`, `validFrom`, `validUntil`, and
    `dt` as exact `Int` (allowing negative integers, without enforcing `validUntil > validFrom`,
    and without IEEE-754 fractional/rounding semantics) and proves `pack_roundtrip_exact_int`.
    Real SPEC-8 encodes `dt` in IEEE-754 `f64`, which is exact only within the safe integer range
    and lossy for pathologically distant timestamps (`spec/08-storage.md:92`).
  - Part B uses an **abstract quantized-difference model** (`encodeDtLossy`) to illustrate how
    lossy `dt` encoding breaks round-trip exactness (`lossy_dt_breaks_roundtrip`), motivating
    SPEC-8 §4's mandatory content-address verification on rehydration (`spec/08-storage.md:108`).
    (It does not formalize IEEE-754 `f64` bit-level rounding.)
  - Part C models SPEC-8 §3.1's "Envelopes win" rule (`spec/08-storage.md:86-91`) for a single
    optional claiming manifest: any delta carrying `{role: "rhizomatic.txn.member", target: DeltaRef(_)}`
    is stored hydrated in `envelopes` and never dehydrated, even if another manifest claims it as
    a member. Multi-manifest lexicographic selection (`spec/08-storage.md:83-85`) is outside this model.

  Machine-checked theorems (zero `sorry`, zero custom axioms):
  1. `pack_roundtrip_exact_int` — under exact integer `dt`, `rehydrate m (dehydrate m d) = d`
     for all manifests `m` and all deltas `d` (including divergent authors, timestamps before or
     after `m.timestamp`, explicit `validFrom`/`validUntil`, and verbatim `sig`).
  2. `pack_preserves_fields` — `validFrom`, `validUntil`, `sig`, and `id` are preserved verbatim.
  3. `lossy_dt_breaks_roundtrip` — counterexample in an abstract quantized-`dt` model illustrating
     `spec/08-storage.md:92` (open issue #19 F5).
  4. `envelope_never_dehydrated`, `prim_member_ptr_not_manifest` — SPEC-8 §3.1 "Envelopes win"
     (`spec/08-storage.md:86-91`): a delta carrying a `DeltaRef` `rhizomatic.txn.member` pointer
     is always stored hydrated, while a primitive target under that role does not qualify.
-/

import Rhizomatic.Core

namespace Rhizomatic.Pack

open Rhizomatic.Core

/-! ### Part A: Full-Field Member Dehydration Under Exact Integer `dt` (`spec/08-storage.md:73-82`) -/

/--
  Full SPEC-8 §3.1 delta record including `validFrom`, `validUntil`, and verbatim `sig`.
  Uses exact `Int` for timestamps/validity (real SPEC-1/SPEC-8 uses finite IEEE-754 `f64` and
  requires `validUntil > validFrom`).
-/
structure PackDelta where
  id : DeltaId
  author : AuthorId
  timestamp : Int
  validFrom : Int
  validUntil : Option Int
  sig : Option String
  pointers : List Pointer
  deriving DecidableEq, Repr

/-- Manifest envelope metadata (`spec/08-storage.md:75`). -/
structure ManifestEnvelope where
  author : AuthorId
  timestamp : Int
  deriving DecidableEq, Repr

/--
  Dehydrated member record (`spec/08-storage.md:77-82`):
  - `authorOverride = none` when member author equals manifest author; `some a` otherwise.
  - `dt` is omitted (`none`) when `0`; otherwise stored as `some (d.timestamp - m.timestamp)`.
    **Model assumption:** exact `Int` arithmetic (real SPEC-8 uses `f64`, which is lossy for
    distant timestamps; see Part B and `spec/08-storage.md:92`).
  - `validFrom` (`f`) is always stored explicitly; `validUntil` (`u`) when present; `sig` verbatim.
-/
structure PackedMember where
  id : DeltaId
  authorOverride : Option AuthorId
  dt : Option Int
  validFrom : Int
  validUntil : Option Int
  sig : Option String
  pointers : List Pointer
  deriving DecidableEq, Repr

def dehydrate (m : ManifestEnvelope) (d : PackDelta) : PackedMember where
  id := d.id
  authorOverride := if d.author == m.author then none else some d.author
  dt :=
    let deltaT : Int := d.timestamp - m.timestamp
    if deltaT == 0 then none else some deltaT
  validFrom := d.validFrom
  validUntil := d.validUntil
  sig := d.sig
  pointers := d.pointers

def rehydrate (m : ManifestEnvelope) (pm : PackedMember) : PackDelta where
  id := pm.id
  author := match pm.authorOverride with | none => m.author | some a => a
  timestamp :=
    let deltaT : Int := match pm.dt with | none => 0 | some x => x
    m.timestamp + deltaT
  validFrom := pm.validFrom
  validUntil := pm.validUntil
  sig := pm.sig
  pointers := pm.pointers

/--
  **Theorem 1 — Exact Integer-`dt` Pack Round-Trip (`spec/08-storage.md:73-82`):**
  Under exact integer `dt` arithmetic (see Part B for the IEEE-754 `f64` caveat at
  `spec/08-storage.md:92`), `rehydrate m (dehydrate m d) = d` for every manifest `m` and
  every delta `d` — including divergent authors, negative or positive timestamps before/equal/after
  `m.timestamp`, arbitrary `validFrom`/`validUntil`, and present or absent `sig`.
-/
theorem pack_roundtrip_exact_int (m : ManifestEnvelope) (d : PackDelta) :
    rehydrate m (dehydrate m d) = d := by
  cases d with
  | mk id author timestamp validFrom validUntil sig pointers =>
    simp only [rehydrate, dehydrate]
    have hTs :
        m.timestamp +
          (match (if (timestamp - m.timestamp == 0) then none
                  else some (timestamp - m.timestamp)) with
           | none => 0
           | some x => x) = timestamp := by
      by_cases hZero : timestamp - m.timestamp = 0
      · have hEqTs : m.timestamp = timestamp := by omega
        simp [hEqTs]
      · have hBeq : ((timestamp - m.timestamp) == 0) = false := beq_false_of_ne hZero
        have hSum : m.timestamp + (timestamp - m.timestamp) = timestamp := by omega
        simp [hBeq, hSum]
    by_cases hEq : author = m.author
    · subst hEq
      simp only [beq_self_eq_true, ↓reduceIte]
      congr 1
    · have hBeq : (author == m.author) = false := beq_false_of_ne hEq
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
      congr 1

/-- **Theorem 2 — Explicit Validity & Verbatim Signature Preservation:** -/
theorem pack_preserves_fields (m : ManifestEnvelope) (d : PackDelta) :
    let d' := rehydrate m (dehydrate m d)
    d'.id = d.id ∧ d'.validFrom = d.validFrom ∧ d'.validUntil = d.validUntil ∧ d'.sig = d.sig := by
  simp [pack_roundtrip_exact_int]

/-! ### Part B: Abstract Quantized-`dt` Counterexample (Illustrating `spec/08-storage.md:92`, Open Issue #19 F5) -/

/--
  Abstract quantized-difference encoding illustrating precision loss on distant timestamps
  (`spec/08-storage.md:92`, not a literal IEEE-754 `f64` bit model): when `|diff| > safeLimit`,
  the encoded difference is rounded down to an even grid (`2 * (diff / 2)`), losing 1 unit of
  precision just as `f64` loses unit precision above `2^53`.
-/
def encodeDtLossy (safeLimit : Int) (memberTs manifestTs : Int) : Int :=
  let diff : Int := memberTs - manifestTs
  if diff ≤ safeLimit ∧ -safeLimit ≤ diff then diff
  else 2 * (diff / 2)

def decodeTsLossy (manifestTs : Int) (dt : Int) : Int :=
  manifestTs + dt

/--
  **Theorem 3 (Counterexample, illustrating `spec/08-storage.md:92`) — Lossy `dt` Breaks Exact Round-Trip:**
  For any `safeLimit : Nat`, choosing a timestamp beyond `safeLimit` with odd difference causes
  `decodeTsLossy mTs (encodeDtLossy safeLimit dTs mTs) ≠ dTs`, motivating SPEC-8 §4's mandatory
  content-address verification on rehydration (`spec/08-storage.md:108`).
-/
theorem lossy_dt_breaks_roundtrip (safeLimit : Nat) :
    ∃ (mTs dTs : Int), decodeTsLossy mTs (encodeDtLossy safeLimit dTs mTs) ≠ dTs := by
  let mTs : Int := 0
  let dTs : Int := 2 * (safeLimit : Int) + 1
  refine ⟨mTs, dTs, ?_⟩
  unfold decodeTsLossy encodeDtLossy
  dsimp only [mTs, dTs]
  split
  · next hIn => omega
  · next _ =>
    have hQ : (2 * (safeLimit : Int) + 1 - 0) / 2 = (safeLimit : Int) := by omega
    rw [hQ]
    omega

/-! ### Part C: SPEC-8 §3.1 "Envelopes Win" Partition Rule (`spec/08-storage.md:86-91`) -/

/--
  A delta qualifies as a manifest envelope iff it carries at least one pointer with role
  `"rhizomatic.txn.member"` AND a `DeltaRef` target (`spec/08-storage.md:86-88`; a primitive
  target under that role does NOT qualify).
-/
def isManifest (d : PackDelta) : Prop :=
  ∃ tid : DeltaId, ⟨"rhizomatic.txn.member", Target.delta tid⟩ ∈ d.pointers

def isMemberDeltaRefPtr (p : Pointer) : Bool :=
  p.role == "rhizomatic.txn.member" &&
    match p.target with
    | Target.delta _ => true
    | _ => false

def isManifestBool (d : PackDelta) : Bool :=
  d.pointers.any isMemberDeltaRefPtr

theorem isManifestBool_iff (d : PackDelta) : isManifestBool d = true ↔ isManifest d := by
  unfold isManifestBool isManifest
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p, hp, hMatch⟩
    cases p with
    | mk role target =>
      cases target with
      | delta tid =>
        simp [isMemberDeltaRefPtr] at hMatch
        subst hMatch
        exact ⟨tid, hp⟩
      | entity _ _ => simp [isMemberDeltaRefPtr] at hMatch
      | prim _ => simp [isMemberDeltaRefPtr] at hMatch
  · rintro ⟨tid, hp⟩
    exact ⟨⟨"rhizomatic.txn.member", Target.delta tid⟩, hp, by simp [isMemberDeltaRefPtr]⟩

inductive PackSection where
  | envelope (d : PackDelta)
  | member (pm : PackedMember)
  | loose (d : PackDelta)
  deriving DecidableEq, Repr

/--
  Partition a delta given a single optional claiming manifest envelope, obeying "Envelopes win"
  (multi-manifest lexicographic selection at `spec/08-storage.md:83-85` is outside this model).
-/
def packPartition (claimingManifest : Option ManifestEnvelope) (d : PackDelta) : PackSection :=
  if isManifestBool d then
    .envelope d
  else
    match claimingManifest with
    | some m => .member (dehydrate m d)
    | none => .loose d

/--
  **Theorem 4 — "Envelopes Win" (`spec/08-storage.md:86-91`):**
  Any delta carrying a `DeltaRef` `"rhizomatic.txn.member"` pointer is stored hydrated in
  `envelopes`, even when another manifest claims it as a member.
-/
theorem envelope_never_dehydrated (m : ManifestEnvelope) (d : PackDelta) (hMan : isManifest d) :
    packPartition (some m) d = .envelope d := by
  have hBool : isManifestBool d = true := (isManifestBool_iff d).mpr hMan
  simp [packPartition, hBool]

/--
  A `"rhizomatic.txn.member"` pointer with a primitive target does NOT qualify as a manifest
  (`spec/08-storage.md:88`), even on an admissible delta with non-empty pointers.
-/
theorem prim_member_ptr_not_manifest :
    ∃ d : PackDelta,
      ¬ d.pointers.isEmpty ∧
      ⟨"rhizomatic.txn.member", Target.prim "not-a-delta-ref"⟩ ∈ d.pointers ∧
      ¬ isManifest d := by
  let d : PackDelta := {
    id := 1, author := "alice", timestamp := 10, validFrom := 10, validUntil := none, sig := none
    pointers := [⟨"rhizomatic.txn.member", Target.prim "not-a-delta-ref"⟩]
  }
  refine ⟨d, by simp [d], by simp [d], ?_⟩
  rintro ⟨tid, hMem⟩
  simp [d] at hMem

end Rhizomatic.Pack
