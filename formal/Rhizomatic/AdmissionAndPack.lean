/-
  Rhizomatic Formal Kernel — Pure-Derivation Non-Interference, Non-Provisional Batch
  Admission, Pack Round-Trip & Keyed Emission Stability
  (Issue #182, SPEC-6 vNext §2, SPEC-8 §2–§3, Issue #186 / SPEC-7 §5)

  Machine-checked theorems (zero `sorry`, zero custom axioms):

  Part A — Issue #182 (Pure-Derivation Non-Interference, SPEC-7 §4):
  1. `replay_sound_iff_noninterfering` — pure derivation replay over `rhizomatic.derived.from`
     succeeds iff the function factors through canonical hashed bytes (`NonInterfering`).
  2. `reading_name_breaks_replay` — formal counterexample reproducing Issue #182: a native
     derivation inspecting `readingName` (excluded from canonical HView bytes) returns two
     different outputs for identical `rhizomatic.derived.from` hashes.

  Part B — SPEC-6 vNext §2 (Non-Provisional Batch Admission):
  3. `nonprovisional_blocks_unadmitted_grant` — evaluating candidate guards strictly against
     `preAdmitted` ensures a grant delta `g` appearing in the same transfer can NEVER
     authorize a dependent delta `d` in that transfer.
  4. `provisional_admission_unsound` — formal counterexample proving provisional batch
     evaluation lets a later-rejected grant authorize a surviving delta.

  Part C — SPEC-8 §2–§3 (Pack Dehydration / Rehydration Round-Trip):
  5. `pack_roundtrip_exact` — `rehydrate m (dehydrate m d) = d` for ALL deltas `d` and
     ALL manifests `m` (including divergent-author and divergent-timestamp members).
  6. `pack_preserves_id` — dehydration/rehydration never alters delta identity.

  Part D — Issue #186 (Keyed Emission Self-Supersession, SPEC-7 §5):
  7. `sequential_keyed_self_negates` — formal counterexample reproducing Issue #186:
     sequentially emitting two same-key claims in one trigger causes claim 2 to immediately
     negate claim 1.
  8. `atomic_keyed_preserves_batch_and_negates_priors` — atomic per-trigger supersession
     negates every prior live emission matching a batch key while keeping every claim emitted
     in the current trigger live.
-/

import Rhizomatic.Core

namespace Rhizomatic.AdmissionAndPack

open Rhizomatic.Core

/-! ### Part A: Issue #182 — Pure-Derivation Non-Interference (SPEC-7 §4) -/

/--
  Host-side representation of an input HyperView passed to a native derivation function:
  carries both the hashed `canonicalBytes` (covered by `rhizomatic.derived.from`) and
  unhashed host metadata (`readingName`, per bombadil-labs/rhizomatic#182).
-/
structure HostView where
  canonicalBytes : String
  readingName : String
  deriving DecidableEq, Repr

/-- The canonical projection hashed into `rhizomatic.derived.from`. -/
def canonicalProj (v : HostView) : String :=
  v.canonicalBytes

/-- A derivation function `fn` is **non-interfering** iff it depends ONLY on `canonicalProj`. -/
def NonInterfering (fn : HostView → String) : Prop :=
  ∀ v₁ v₂, canonicalProj v₁ = canonicalProj v₂ → fn v₁ = fn v₂

/-- `fn` factors through canonical bytes iff there exists `g : String → String` with `fn = g ∘ canonicalProj`. -/
def FactorsThroughCanonical (fn : HostView → String) : Prop :=
  ∃ g : String → String, ∀ v, fn v = g (canonicalProj v)

/--
  **Theorem 1 — Replay Soundness Characterization (SPEC-7 §4):**
  A pure derivation function is deterministically replayable from `rhizomatic.derived.from`
  (`FactorsThroughCanonical fn`) iff it satisfies `NonInterfering fn`.
-/
theorem replay_sound_iff_noninterfering (fn : HostView → String) :
    FactorsThroughCanonical fn ↔ NonInterfering fn := by
  constructor
  · rintro ⟨g, hg⟩ v₁ v₂ hEq
    rw [hg v₁, hg v₂, hEq]
  · intro hNI
    refine ⟨fun bytes => fn { canonicalBytes := bytes, readingName := "" }, ?_⟩
    intro v
    exact hNI v { canonicalBytes := v.canonicalBytes, readingName := "" } rfl

/--
  **Theorem 2 (Issue #182 Counterexample) — Reading Unhashed Metadata Breaks Replay:**
  A native derivation function that inspects `v.readingName` violates `NonInterfering` and
  produces two distinct outputs for two `HostView`s with the exact same `canonicalProj`.
-/
theorem reading_name_breaks_replay :
    ∃ (fn : HostView → String) (v₁ v₂ : HostView),
      canonicalProj v₁ = canonicalProj v₂ ∧ fn v₁ ≠ fn v₂ ∧ ¬ NonInterfering fn := by
  let fn : HostView → String := fun v => "out:" ++ v.readingName
  let v₁ : HostView := { canonicalBytes := "cbor:abc", readingName := "reading_alpha" }
  let v₂ : HostView := { canonicalBytes := "cbor:abc", readingName := "reading_beta" }
  refine ⟨fn, v₁, v₂, rfl, ?_, ?_⟩
  · simp [fn, v₁, v₂]
  · intro hNI
    have hEq := hNI v₁ v₂ rfl
    simp [fn, v₁, v₂] at hEq

/-! ### Part B: SPEC-6 vNext §2 — Non-Provisional Batch Admission -/

/--
  Non-provisional batch admission (SPEC-6 vNext §2):
  Every candidate in `batch` is checked by `guard` against `preAdmitted` ONLY — never
  against other candidates arriving in the same transfer.
-/
def admitBatchNonProvisional (guard : DSet → Delta → Prop) (preAdmitted : DSet)
    (batch : List Delta) : DSet :=
  fun d => preAdmitted d ∨ (d ∈ batch ∧ guard preAdmitted d)

/--
  **Theorem 3 — Non-Provisional Batch Admission Safety (SPEC-6 vNext §2):**
  If a dependent delta `d` requires an admitted grant `g` (`∀ S, guard S d → S g`), and
  `g` is NOT in `preAdmitted`, then `d` is NOT admitted by `admitBatchNonProvisional` —
  even if `g` appears alongside `d` in the same incoming `batch`.
-/
theorem nonprovisional_blocks_unadmitted_grant
    (guard : DSet → Delta → Prop) (preAdmitted : DSet) (batch : List Delta)
    {g d : Delta}
    (hRequiresGrant : ∀ S, guard S d → S g)
    (hNotPreG : ¬ preAdmitted g)
    (hNotPreD : ¬ preAdmitted d) :
    ¬ admitBatchNonProvisional guard preAdmitted batch d := by
  rintro (hPre | ⟨_, hGuard⟩)
  · exact hNotPreD hPre
  · exact hNotPreG (hRequiresGrant preAdmitted hGuard)

/--
  Buggy provisional admission: checks `d` against `preAdmitted ∪ {g}` while `g` is still
  provisional, then later rejects `g` while keeping `d` admitted.
-/
def provisionalAdmitWithLateReject (guard : DSet → Delta → Prop) (preAdmitted : DSet)
    (g d : Delta) : DSet :=
  let provisional : DSet := fun x => preAdmitted x ∨ x = g
  fun x => preAdmitted x ∨ (x = d ∧ guard provisional d)

/--
  **Theorem 4 (Counterexample) — Provisional Batch Evaluation Is Unsound:**
  Evaluating a dependent delta `d` against a provisional grant `g` from the same transfer
  allows `d` to enter the admitted set even though `g` is NOT admitted in the resulting state.
-/
theorem provisional_admission_unsound :
    ∃ (guard : DSet → Delta → Prop) (preAdmitted : DSet) (g d : Delta),
      (∀ S, guard S d → S g) ∧
      let post := provisionalAdmitWithLateReject guard preAdmitted g d
      post d ∧ ¬ post g := by
  let g : Delta := { id := 1, author := "admin", timestamp := 10, pointers := [] }
  let d : Delta := { id := 2, author := "bob", timestamp := 20, pointers := [] }
  let guard : DSet → Delta → Prop := fun S x => x = d → S g
  let preAdmitted : DSet := emptySet
  refine ⟨guard, preAdmitted, g, d, fun S h => h rfl, ?_, ?_⟩
  · exact Or.inr ⟨rfl, fun _ => Or.inr rfl⟩
  · rintro (hEmpty | ⟨hEq, _⟩)
    · exact hEmpty
    · have := congrArg Delta.id hEq
      simp [g, d] at this

/-! ### Part C: SPEC-8 §2–§3 — Pack Dehydration / Rehydration Round-Trip -/

/-- Manifest envelope metadata (SPEC-8 §3.1). -/
structure ManifestEnvelope where
  author : AuthorId
  timestamp : Nat
  deriving DecidableEq, Repr

/--
  Dehydrated member record (SPEC-8 §3.1):
  - `authorOverride = none` when member author equals manifest author; `some a` otherwise.
  - `dt = (member.timestamp : Int) - (manifest.timestamp : Int)`.
  - `id` and `pointers` preserved verbatim (invariant 1: never hash dehydrated bytes).
-/
structure PackedMember where
  id : DeltaId
  authorOverride : Option AuthorId
  dt : Int
  pointers : List Pointer
  deriving DecidableEq, Repr

def dehydrate (m : ManifestEnvelope) (d : Delta) : PackedMember where
  id := d.id
  authorOverride := if d.author == m.author then none else some d.author
  dt := (d.timestamp : Int) - (m.timestamp : Int)
  pointers := d.pointers

def rehydrate (m : ManifestEnvelope) (pm : PackedMember) : Delta where
  id := pm.id
  author := match pm.authorOverride with | none => m.author | some a => a
  timestamp := ((m.timestamp : Int) + pm.dt).toNat
  pointers := pm.pointers

/--
  **Theorem 5 — SPEC-8 Pack Round-Trip Invariant (`pack_roundtrip_exact`):**
  For EVERY manifest envelope `m` and EVERY delta `d` (including divergent-author members
  and members with timestamps before or after `m.timestamp`), rehydrating a dehydrated
  member recovers the exact original delta `d`.
-/
theorem pack_roundtrip_exact (m : ManifestEnvelope) (d : Delta) :
    rehydrate m (dehydrate m d) = d := by
  cases d with
  | mk id author timestamp pointers =>
    simp only [rehydrate, dehydrate]
    have hTs : ((m.timestamp : Int) + ((timestamp : Int) - (m.timestamp : Int))).toNat = timestamp := by
      omega
    by_cases hEq : author = m.author
    · subst hEq
      simp [hTs]
    · have hBeq : (author == m.author) = false := beq_false_of_ne hEq
      simp [hBeq, hTs]

/-- **Theorem 6 — SPEC-8 Identity Invariance:** dehydration/rehydration never alters `d.id`. -/
theorem pack_preserves_id (m : ManifestEnvelope) (d : Delta) :
    (rehydrate m (dehydrate m d)).id = d.id := by
  rw [pack_roundtrip_exact]

/-! ### Part D: Issue #186 — Keyed Emission Self-Supersession Stability (SPEC-7 §5) -/

/-- A keyed emission record: `(id, key)` where `key` is the derived subject key. -/
structure KeyedEmission where
  id : DeltaId
  key : String
  deriving DecidableEq, Repr

/-- State of a keyed-emission binding: all emitted claims + the IDs it has superseded (negated). -/
structure KeyedState where
  emitted : List KeyedEmission
  negatedIds : List DeltaId
  deriving DecidableEq, Repr

def isLiveEmission (st : KeyedState) (e : KeyedEmission) : Prop :=
  e ∈ st.emitted ∧ e.id ∉ st.negatedIds

/--
  Buggy sequential keyed emission (Issue #186): processes each claim in a single trigger's
  output one-by-one, superseding ALL currently live claims with the same key — including
  earlier claims emitted in the SAME trigger!
-/
def emitKeyedOne (st : KeyedState) (e : KeyedEmission) : KeyedState :=
  let toNegate := (st.emitted.filter (fun p => p.key == e.key && !(p.id ∈ st.negatedIds))).map (·.id)
  { emitted := e :: st.emitted
    negatedIds := toNegate ++ st.negatedIds }

def emitKeyedSequential (st : KeyedState) (batch : List KeyedEmission) : KeyedState :=
  batch.foldl emitKeyedOne st

/--
  **Theorem 7 (Issue #186 Counterexample) — Sequential Keyed Emission Self-Negates:**
  When one trigger returns two claims `[c₁, c₂]` with the same key `"movie:matrix#verdict"`,
  sequential keyed emission immediately negates `c₁` inside the same trigger!
-/
theorem sequential_keyed_self_negates :
    ∃ (c₁ c₂ : KeyedEmission),
      c₁.key = c₂.key ∧ c₁.id ≠ c₂.id ∧
      let st := emitKeyedSequential { emitted := [], negatedIds := [] } [c₁, c₂]
      ¬ isLiveEmission st c₁ ∧ isLiveEmission st c₂ := by
  let c₁ : KeyedEmission := { id := 10, key := "movie:matrix#verdict" }
  let c₂ : KeyedEmission := { id := 11, key := "movie:matrix#verdict" }
  refine ⟨c₁, c₂, rfl, by simp [c₁, c₂], ?_, ?_⟩
  · intro hLive
    have hNeg : c₁.id ∈ (emitKeyedSequential { emitted := [], negatedIds := [] } [c₁, c₂]).negatedIds := by
      simp [emitKeyedSequential, emitKeyedOne, c₁, c₂]
    exact hLive.2 hNeg
  · constructor
    · simp [emitKeyedSequential, emitKeyedOne, c₁, c₂]
    · simp [emitKeyedSequential, emitKeyedOne, c₁, c₂]

/--
  Atomic per-trigger keyed emission (SPEC-7 §5 repair):
  Collects all keys present in `batch`, negates ONLY *prior* live emissions in `st.emitted`
  matching any batch key, and appends all claims in `batch` without intra-batch self-negation.
-/
def emitKeyedAtomic (st : KeyedState) (batch : List KeyedEmission) : KeyedState :=
  let batchKeys := batch.map (·.key)
  let priorToNegate :=
    (st.emitted.filter (fun p => p.key ∈ batchKeys && !(p.id ∈ st.negatedIds))).map (·.id)
  { emitted := batch ++ st.emitted
    negatedIds := priorToNegate ++ st.negatedIds }

/--
  **Theorem 8 (Issue #186 Fix) — Atomic Keyed Emission Preserves Batch & Supersedes Priors:**
  Assuming fresh IDs for `batch` (disjoint from `st.emitted` and `st.negatedIds`):
  1. EVERY claim `c ∈ batch` is live after `emitKeyedAtomic st batch` (zero self-negation!), AND
  2. EVERY prior emission `p ∈ st.emitted` whose key appears in `batch` is superseded (not live).
-/
theorem atomic_keyed_preserves_batch_and_negates_priors
    (st : KeyedState) (batch : List KeyedEmission)
    (hFreshEmitted : ∀ c ∈ batch, ∀ p ∈ st.emitted, c.id ≠ p.id)
    (hFreshNeg : ∀ c ∈ batch, c.id ∉ st.negatedIds) :
    let st' := emitKeyedAtomic st batch
    (∀ c ∈ batch, isLiveEmission st' c) ∧
    (∀ p ∈ st.emitted, (∃ c ∈ batch, c.key = p.key) → ¬ isLiveEmission st' p) := by
  intro st'
  constructor
  · intro c hc
    constructor
    · simp only [st', emitKeyedAtomic, List.mem_append]
      exact Or.inl hc
    · simp only [st', emitKeyedAtomic, List.mem_append, List.mem_map, List.mem_filter]
      rintro (⟨p, ⟨hpIn, _⟩, hIdEq⟩ | hOldNeg)
      · exact hFreshEmitted c hc p hpIn hIdEq.symm
      · exact hFreshNeg c hc hOldNeg
  · intro p hpIn ⟨c, hcIn, hKeyEq⟩ hLive
    apply hLive.2
    simp only [st', emitKeyedAtomic, List.mem_append, List.mem_map, List.mem_filter]
    by_cases hOld : p.id ∈ st.negatedIds
    · exact Or.inr hOld
    · left
      refine ⟨p, ⟨hpIn, ?_⟩, rfl⟩
      simp [hOld]
      exact ⟨c, hcIn, hKeyEq⟩

end Rhizomatic.AdmissionAndPack
