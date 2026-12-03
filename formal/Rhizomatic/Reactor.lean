/-
  Rhizomatic Formal Kernel — Reactor Verified-Evidence Model & Secondary-Index Equivalence
  (SPEC-1 `spec/01-delta.md:108,246`, SPEC-4 `spec/04-reactor.md:19-82`,
   SPEC-16 `spec/16-materialization.md:190-191`, supporting issue #190 and SPEC-21 D3)

  Theorems about a simplified model of a reactor holding accepted deltas, per-ID verified signature
  evidence, and two secondary indexes (`targetsIdx`, `negatorsIdx`).

  Scope & model notes:
  - Part A models signature verification via a decidable predicate `verifies : Delta → Sig → Bool`.
    Rather than picking one signature over another (which `spec/16-materialization.md:191` forbids),
    the reactor retains the set of ALL verified signatures seen for each `DeltaId`. Under
    deterministic signing (at most one valid signature per delta), this collapses to "keep the
    verified signed copy over any unsigned copy or invalid signature, in every arrival order"
    (supporting issue #190 / SPEC-21 D3).
  - Part B enforces SPEC-4 §2 (`spec/04-reactor.md:39-41`) rejection: an appearance carrying an
    invalid signature (`sig = some s` with `verifies d s = false`) is rejected outright and leaves
    zero trace in `entries`, `verifiedSigs`, `targetsIdx`, or `negatorsIdx`. Unsigned appearances
    (`sig = none`) remain legal.
  - `entries` deduplicates by whole-record equality while `verifiedSigs` is keyed by `DeltaId`
    (assuming content-addressed unique IDs per distinct delta, as noted in `formal/README.md`).
  - Covers the two secondary indexes (`targetsIdx`, `negatorsIdx`) and verified signature evidence
    (not full SPEC-4 §1 view materialization or `valueIdx`).

  Machine-checked theorems (zero `sorry`, zero custom axioms):
  1. `keepFirst_not_commutative` — counterexample supporting issue #190: first-write-wins dedup
     on `DeltaId` lets an unsigned copy shadow a later verified signed copy.
  2. `evUnion_comm`, `evUnion_assoc`, `evUnion_idem` — union of verified-signature sets forms a
     join-semilattice without choosing a replacement appearance.
  3. `invalid_sig_never_admitted` — an unverified signature (`verifies d s = false`) never enters
     the verified evidence set and cannot displace a valid signature.
  4. `distinct_valid_sigs_both_retained` — any two valid signatures for one delta are both
     retained (`spec/16-materialization.md:190-191`).
  5. `rejected_appearance_leaves_no_trace` — an appearance with a present invalid signature leaves
     `ReactorState` (`entries`, `verifiedSigs`, `targetsIdx`, `negatorsIdx`) unchanged
     (`spec/04-reactor.md:39-41`).
  6. `emptyReactor_inv`, `ingestAppearance_preserves_inv`, `ingestAppearances_preserves_inv` —
     incremental `targetsIdx` and `negatorsIdx` always match cold batch queries over `toDSet r`.
  7. `ingestAppearances_order_independent` — any two streams containing the same appearances in
     any order converge to identical `toDSet`, `targetsIdx`, `negatorsIdx`, and `verifiedSigs`.
  8. `unsigned_cannot_shadow_signed` — ingesting unsigned before signed (or vice versa) converges
     to identical `toDSet`, secondary indexes, and `verifiedSigs`, and retains `s` iff
     `verifies d s = true`.
  9. `negation_before_target_converges` — ingesting valid `[retract, claim]` vs. `[claim, retract]`
     where `directNegates retract.delta claim.delta` converges to identical state and records
     `retract.delta` in `negatorsIdx claim.delta.id` under both orders.
-/

import Rhizomatic.Core

namespace Rhizomatic.Reactor

open Rhizomatic.Core

/-! ### Part A: Verified Signature Evidence (Issue #190, `spec/16-materialization.md:190-191`) -/

/-- Abstract detached signature bytes over `Delta.id` (e.g. 64-byte Ed25519 signature). -/
abbrev Sig := String

/-- An appearance of a delta: its claims plus an optional detached signature (`spec/16-materialization.md:182`). -/
structure Appearance where
  delta : Delta
  sig : Option Sig
  deriving DecidableEq, Repr

/--
  SPEC-4 §2 (`spec/04-reactor.md:39-41`) signature acceptance check:
  unsigned appearances remain legal (`none ↦ true`); a present signature MUST verify.
-/
def appearanceValid (verifies : Delta → Sig → Bool) (app : Appearance) : Bool :=
  match app.sig with
  | none => true
  | some s => verifies app.delta s

/-- First-write-wins dedup on `DeltaId` (reproducing issue #190). -/
def keepFirst (existing _incoming : Option Sig) : Option Sig :=
  existing

/--
  **Theorem 1 (Counterexample, supporting issue #190) — First-Write-Wins Violates Commutativity:**
  Ingesting an unsigned copy (`none`) before a verified signed copy (`some s`) yields `none`,
  whereas the reverse order yields `some s`.
-/
theorem keepFirst_not_commutative :
    ∃ (a b : Option Sig), keepFirst a b ≠ keepFirst b a := by
  refine ⟨none, some "sig:valid", ?_⟩
  simp [keepFirst]

/-- Verified signature evidence set for a delta ID (retains all distinct valid signatures). -/
abbrev VerifiedEv := Sig → Prop

def emptyEv : VerifiedEv := fun _ => False

def evUnion (e₁ e₂ : VerifiedEv) : VerifiedEv :=
  fun s => e₁ s ∨ e₂ s

/-- Evidence contributed by a single incoming appearance under verification predicate `verifies`. -/
def evOfAppearance (verifies : Delta → Sig → Bool) (app : Appearance) : VerifiedEv :=
  fun s => app.sig = some s ∧ verifies app.delta s = true

/-- **Theorem 2 — Verified-Evidence Set Union Forms a Join-Semilattice (No Replacement Choice):** -/
theorem evUnion_comm (e₁ e₂ : VerifiedEv) : evUnion e₁ e₂ = evUnion e₂ e₁ := by
  funext s; exact propext or_comm

theorem evUnion_assoc (e₁ e₂ e₃ : VerifiedEv) :
    evUnion (evUnion e₁ e₂) e₃ = evUnion e₁ (evUnion e₂ e₃) := by
  funext s; exact propext or_assoc

theorem evUnion_idem (e : VerifiedEv) : evUnion e e = e := by
  funext s; exact or_self (e s)

/-- **Theorem 3 — Unverified Signatures Are Never Admitted and Never Displace Valid Evidence:** -/
theorem invalid_sig_never_admitted (verifies : Delta → Sig → Bool)
    (e : VerifiedEv) (d : Delta) (sBad : Sig) (hInvalid : verifies d sBad = false) :
    evUnion e (evOfAppearance verifies { delta := d, sig := some sBad }) = e := by
  funext s
  apply propext
  constructor
  · rintro (hE | ⟨hEq, hVer⟩)
    · exact hE
    · cases hEq
      rw [hInvalid] at hVer
      cases hVer
  · intro hE
    exact Or.inl hE

/--
  **Theorem 4 — Two Valid Signatures Are Both Retained (`spec/16-materialization.md:190-191`):**
  Merging two appearances carrying valid signatures `s₁` and `s₂` preserves both without
  choosing a replacement appearance.
-/
theorem distinct_valid_sigs_both_retained (verifies : Delta → Sig → Bool)
    (d : Delta) (s₁ s₂ : Sig) (hV₁ : verifies d s₁ = true) (hV₂ : verifies d s₂ = true) :
    let e := evUnion (evOfAppearance verifies { delta := d, sig := some s₁ })
                     (evOfAppearance verifies { delta := d, sig := some s₂ })
    e s₁ ∧ e s₂ :=
  ⟨Or.inl ⟨rfl, hV₁⟩, Or.inr ⟨rfl, hV₂⟩⟩

/--
  Under deterministic signing (at most one valid signature per delta), any verified signature in
  the merged evidence set is uniquely that valid signature.
-/
theorem deterministic_sig_unique (verifies : Delta → Sig → Bool) (d : Delta)
    (hDet : ∀ s₁ s₂, verifies d s₁ = true → verifies d s₂ = true → s₁ = s₂)
    (sValid s : Sig) (hValid : verifies d sValid = true)
    (hIn : evUnion (evOfAppearance verifies { delta := d, sig := none })
                   (evOfAppearance verifies { delta := d, sig := some sValid }) s) :
    s = sValid := by
  rcases hIn with ⟨hNone, _⟩ | ⟨hEq, hVer⟩
  · cases hNone
  · exact hDet s sValid hVer hValid

/-! ### Part B: Indexed Reactor State With Verified Signature Evidence (`spec/04-reactor.md:37-82`) -/

/-- Declarative entity-targeting predicate (`spec/17-anchored-reads.PROPOSAL.md:37`). -/
def targetsEntity (e : EntityId) (d : Delta) : Prop :=
  ∃ p ∈ d.pointers, ∃ ctx, p.target = Target.entity e ctx

/-- Decidable check for `targetsEntity`. -/
def ptrTargetsEntity (e : EntityId) (p : Pointer) : Bool :=
  match p.target with
  | Target.entity e' _ => e' == e
  | _ => false

def targetsEntityBool (e : EntityId) (d : Delta) : Bool :=
  d.pointers.any (ptrTargetsEntity e)

private theorem targetsEntityBool_iff (e : EntityId) (d : Delta) :
    targetsEntityBool e d = true ↔ targetsEntity e d := by
  unfold targetsEntityBool targetsEntity
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p, hp, hMatch⟩
    cases hT : p.target with
    | entity e' ctx =>
      simp [ptrTargetsEntity, hT] at hMatch
      exact ⟨p, hp, ctx, by rw [hT, hMatch]⟩
    | delta _ => simp [ptrTargetsEntity, hT] at hMatch
    | prim _ => simp [ptrTargetsEntity, hT] at hMatch
  · rintro ⟨p, hp, ctx, hT⟩
    exact ⟨p, hp, by simp [ptrTargetsEntity, hT]⟩

/-- Decidable check for `{role: "negates", target: DeltaRef(tid)}`. -/
def ptrNegatesId (tid : DeltaId) (p : Pointer) : Bool :=
  p.role == "negates" &&
    match p.target with
    | Target.delta id' => id' == tid
    | _ => false

def directNegatesIdBool (tid : DeltaId) (n : Delta) : Bool :=
  n.pointers.any (ptrNegatesId tid)

private theorem directNegatesIdBool_iff (tid : DeltaId) (n : Delta) :
    directNegatesIdBool tid n = true ↔ ⟨"negates", Target.delta tid⟩ ∈ n.pointers := by
  unfold directNegatesIdBool
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p, hp, hMatch⟩
    cases p with
    | mk role target =>
      cases target with
      | delta id' =>
        simp [ptrNegatesId] at hMatch
        rcases hMatch with ⟨rfl, rfl⟩
        exact hp
      | entity _ _ => simp [ptrNegatesId] at hMatch
      | prim _ => simp [ptrNegatesId] at hMatch
  · intro hp
    exact ⟨⟨"negates", Target.delta tid⟩, hp, by simp [ptrNegatesId]⟩

/--
  Stateful indexed Reactor carrying:
  - `entries`: accepted deltas,
  - `verifiedSigs`: per-`DeltaId` set of verified detached signatures,
  - `targetsIdx`: secondary index from entity ID to targeting deltas,
  - `negatorsIdx`: secondary index from target `DeltaId` to direct negators.
-/
structure ReactorState where
  entries : List Delta
  verifiedSigs : DeltaId → VerifiedEv
  targetsIdx : EntityId → List Delta
  negatorsIdx : DeltaId → List Delta

def emptyReactor : ReactorState where
  entries := []
  verifiedSigs := fun _ => emptyEv
  targetsIdx := fun _ => []
  negatorsIdx := fun _ => []

/-- The extensional `DSet` corresponding to the reactor's accepted deltas. -/
def toDSet (r : ReactorState) : DSet :=
  fun d => d ∈ r.entries

/--
  Ingest a single `Appearance` (`spec/04-reactor.md:37-41`):
  - If `appearanceValid verifies app = false` (a present signature fails verification), reject
    outright and leave `r` completely unchanged ("rejected, never repaired").
  - Otherwise, always merge verified signature evidence for `app.delta.id` (so an already-held
    unsigned copy can NEVER shadow a later verified signed copy), and add `app.delta` to
    `entries`, `targetsIdx`, and `negatorsIdx` if not already held.
-/
def ingestAppearance (verifies : Delta → Sig → Bool) (r : ReactorState) (app : Appearance) :
    ReactorState :=
  if appearanceValid verifies app then
    let d := app.delta
    let nextSigs : DeltaId → VerifiedEv := fun id =>
      if id = d.id then evUnion (r.verifiedSigs id) (evOfAppearance verifies app)
      else r.verifiedSigs id
    if d ∈ r.entries then
      { r with verifiedSigs := nextSigs }
    else
      { entries := d :: r.entries
        verifiedSigs := nextSigs
        targetsIdx := fun e =>
          if targetsEntityBool e d then d :: r.targetsIdx e else r.targetsIdx e
        negatorsIdx := fun tid =>
          if directNegatesIdBool tid d then d :: r.negatorsIdx tid else r.negatorsIdx tid }
  else
    r

def ingestAppearances (verifies : Delta → Sig → Bool) (r : ReactorState)
    (apps : List Appearance) : ReactorState :=
  apps.foldl (ingestAppearance verifies) r

/--
  **Theorem 5 — Rejected Appearances Leave Zero Trace (`spec/04-reactor.md:39-41`):**
  If an appearance carries an invalid signature (`sig = some sBad`, `verifies d sBad = false`),
  `ingestAppearance` returns `r` identically unchanged — leaving no trace in `entries`,
  `verifiedSigs`, `targetsIdx`, or `negatorsIdx`.
-/
theorem rejected_appearance_leaves_no_trace (verifies : Delta → Sig → Bool)
    (r : ReactorState) (d : Delta) (sBad : Sig) (hInvalid : verifies d sBad = false) :
    ingestAppearance verifies r { delta := d, sig := some sBad } = r := by
  simp [ingestAppearance, appearanceValid, hInvalid]

/--
  **Secondary-Index Equivalence Invariant (`spec/04-reactor.md:45-82`):**
  Both secondary indexes (`targetsIdx` and `negatorsIdx`) contain the exact same deltas as
  cold batch queries over `toDSet r`.
-/
def ReactorIndexInv (r : ReactorState) : Prop :=
  (∀ e d, d ∈ r.targetsIdx e ↔ (toDSet r d ∧ targetsEntity e d)) ∧
  (∀ tid n, n ∈ r.negatorsIdx tid ↔ (toDSet r n ∧ ⟨"negates", Target.delta tid⟩ ∈ n.pointers))

theorem emptyReactor_inv : ReactorIndexInv emptyReactor := by
  constructor
  · intro e d; simp [emptyReactor, toDSet]
  · intro tid n; simp [emptyReactor, toDSet]

/-- **Theorem 6 — Incremental Ingest Preserves Exact Batch Equivalence for Both Secondary Indexes:** -/
theorem ingestAppearance_preserves_inv (verifies : Delta → Sig → Bool)
    (r : ReactorState) (app : Appearance) (hInv : ReactorIndexInv r) :
    ReactorIndexInv (ingestAppearance verifies r app) := by
  unfold ingestAppearance
  split
  · dsimp only
    split
    · exact hInv
    · constructor
      · intro e x
        simp only [toDSet, List.mem_cons]
        cases hT : targetsEntityBool e app.delta with
        | true =>
          simp only [↓reduceIte, List.mem_cons]
          rw [hInv.1 e x]
          constructor
          · rintro (rfl | ⟨hIn, hTgt⟩)
            · exact ⟨Or.inl rfl, (targetsEntityBool_iff e app.delta).mp hT⟩
            · exact ⟨Or.inr hIn, hTgt⟩
          · rintro ⟨rfl | hIn, hTgt⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hIn, hTgt⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hInv.1 e x]
          constructor
          · rintro ⟨hIn, hTgt⟩
            exact ⟨Or.inr hIn, hTgt⟩
          · rintro ⟨rfl | hIn, hTgt⟩
            · exfalso
              have hTrue := (targetsEntityBool_iff e app.delta).mpr hTgt
              rw [hT] at hTrue
              cases hTrue
            · exact ⟨hIn, hTgt⟩
      · intro tid x
        simp only [toDSet, List.mem_cons]
        cases hN : directNegatesIdBool tid app.delta with
        | true =>
          simp only [↓reduceIte, List.mem_cons]
          rw [hInv.2 tid x]
          constructor
          · rintro (rfl | ⟨hIn, hNeg⟩)
            · exact ⟨Or.inl rfl, (directNegatesIdBool_iff tid app.delta).mp hN⟩
            · exact ⟨Or.inr hIn, hNeg⟩
          · rintro ⟨rfl | hIn, hNeg⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hIn, hNeg⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hInv.2 tid x]
          constructor
          · rintro ⟨hIn, hNeg⟩
            exact ⟨Or.inr hIn, hNeg⟩
          · rintro ⟨rfl | hIn, hNeg⟩
            · exfalso
              have hTrue := (directNegatesIdBool_iff tid app.delta).mpr hNeg
              rw [hN] at hTrue
              cases hTrue
            · exact ⟨hIn, hNeg⟩
  · exact hInv

theorem ingestAppearances_preserves_inv (verifies : Delta → Sig → Bool)
    (r : ReactorState) (apps : List Appearance) (hInv : ReactorIndexInv r) :
    ReactorIndexInv (ingestAppearances verifies r apps) := by
  induction apps generalizing r with
  | nil => exact hInv
  | cons app rest ih =>
    exact ih (ingestAppearance verifies r app) (ingestAppearance_preserves_inv verifies r app hInv)

private theorem ingestAppearance_mem_iff (verifies : Delta → Sig → Bool)
    (r : ReactorState) (app : Appearance) (x : Delta) :
    x ∈ (ingestAppearance verifies r app).entries ↔
      (appearanceValid verifies app = true ∧ x = app.delta) ∨ x ∈ r.entries := by
  unfold ingestAppearance
  cases hVal : appearanceValid verifies app with
  | true =>
    simp only [↓reduceIte, true_and]
    split
    · next hIn =>
      constructor
      · intro hx; exact Or.inr hx
      · rintro (rfl | hx)
        · exact hIn
        · exact hx
    · simp [List.mem_cons]
  | false =>
    simp

theorem ingestAppearances_mem_iff (verifies : Delta → Sig → Bool)
    (r : ReactorState) (apps : List Appearance) (x : Delta) :
    x ∈ (ingestAppearances verifies r apps).entries ↔
      (∃ app ∈ apps, appearanceValid verifies app = true ∧ app.delta = x) ∨ x ∈ r.entries := by
  induction apps generalizing r with
  | nil => simp [ingestAppearances]
  | cons app rest ih =>
    simp only [ingestAppearances, List.foldl_cons] at ih ⊢
    rw [ih (ingestAppearance verifies r app), ingestAppearance_mem_iff]
    constructor
    · rintro (⟨a, ha, hVal, rfl⟩ | ⟨hVal, rfl⟩ | hIn)
      · exact Or.inl ⟨a, List.mem_cons_of_mem app ha, hVal, rfl⟩
      · exact Or.inl ⟨app, List.mem_cons_self, hVal, rfl⟩
      · exact Or.inr hIn
    · rintro (⟨a, ha, hVal, rfl⟩ | hIn)
      · rcases List.mem_cons.mp ha with rfl | hRest
        · exact Or.inr (Or.inl ⟨hVal, rfl⟩)
        · exact Or.inl ⟨a, hRest, hVal, rfl⟩
      · exact Or.inr (Or.inr hIn)

private theorem ingestAppearance_sig_iff (verifies : Delta → Sig → Bool)
    (r : ReactorState) (app : Appearance) (id : DeltaId) (s : Sig) :
    (ingestAppearance verifies r app).verifiedSigs id s ↔
      r.verifiedSigs id s ∨ (app.delta.id = id ∧ app.sig = some s ∧ verifies app.delta s = true) := by
  unfold ingestAppearance
  cases hVal : appearanceValid verifies app with
  | true =>
    simp only [↓reduceIte]
    split <;>
    · by_cases hId : id = app.delta.id
      · subst hId
        simp [evUnion, evOfAppearance]
      · have hNe : app.delta.id ≠ id := Ne.symm hId
        simp [hId, hNe]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨_, hSig, hVer⟩)
      · exact h
      · simp [appearanceValid, hSig, hVer] at hVal

theorem ingestAppearances_sig_iff (verifies : Delta → Sig → Bool)
    (r : ReactorState) (apps : List Appearance) (id : DeltaId) (s : Sig) :
    (ingestAppearances verifies r apps).verifiedSigs id s ↔
      r.verifiedSigs id s ∨
        ∃ app ∈ apps, app.delta.id = id ∧ app.sig = some s ∧ verifies app.delta s = true := by
  induction apps generalizing r with
  | nil => simp [ingestAppearances]
  | cons app rest ih =>
    simp only [ingestAppearances, List.foldl_cons] at ih ⊢
    rw [ih (ingestAppearance verifies r app), ingestAppearance_sig_iff]
    constructor
    · rintro ((hOld | hCur) | ⟨a, ha, hRest⟩)
      · exact Or.inl hOld
      · exact Or.inr ⟨app, List.mem_cons_self, hCur⟩
      · exact Or.inr ⟨a, List.mem_cons_of_mem app ha, hRest⟩
    · rintro (hOld | ⟨a, ha, hMatch⟩)
      · exact Or.inl (Or.inl hOld)
      · rcases List.mem_cons.mp ha with rfl | hRest
        · exact Or.inl (Or.inr hMatch)
        · exact Or.inr ⟨a, hRest, hMatch⟩

/--
  **Theorem 7 — Reactor Ingestion-Order Independence (Deltas, Secondary Indexes & Verified Signatures):**
  Any two appearance streams `xs`, `ys` containing the same appearances in any order converge to
  identical `toDSet`, identical `targetsIdx` and `negatorsIdx` memberships, and identical
  `verifiedSigs` evidence sets.
-/
theorem ingestAppearances_order_independent (verifies : Delta → Sig → Bool)
    (xs ys : List Appearance) (hSame : ∀ a, a ∈ xs ↔ a ∈ ys) :
    let r₁ := ingestAppearances verifies emptyReactor xs
    let r₂ := ingestAppearances verifies emptyReactor ys
    toDSet r₁ = toDSet r₂ ∧
    r₁.verifiedSigs = r₂.verifiedSigs ∧
    (∀ e d, d ∈ r₁.targetsIdx e ↔ d ∈ r₂.targetsIdx e) ∧
    (∀ tid n, n ∈ r₁.negatorsIdx tid ↔ n ∈ r₂.negatorsIdx tid) := by
  intro r₁ r₂
  have hDSet : toDSet r₁ = toDSet r₂ := by
    funext d
    apply propext
    simp only [r₁, r₂, toDSet]
    rw [ingestAppearances_mem_iff, ingestAppearances_mem_iff]
    simp only [emptyReactor, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨a, ha, hVal, rfl⟩; exact ⟨a, (hSame a).mp ha, hVal, rfl⟩
    · rintro ⟨a, ha, hVal, rfl⟩; exact ⟨a, (hSame a).mpr ha, hVal, rfl⟩
  have hSigs : r₁.verifiedSigs = r₂.verifiedSigs := by
    funext id s
    apply propext
    simp only [r₁, r₂]
    rw [ingestAppearances_sig_iff, ingestAppearances_sig_iff]
    simp only [emptyReactor, emptyEv, false_or]
    constructor
    · rintro ⟨a, ha, hM⟩; exact ⟨a, (hSame a).mp ha, hM⟩
    · rintro ⟨a, ha, hM⟩; exact ⟨a, (hSame a).mpr ha, hM⟩
  have hInv₁ : ReactorIndexInv r₁ := ingestAppearances_preserves_inv verifies emptyReactor xs emptyReactor_inv
  have hInv₂ : ReactorIndexInv r₂ := ingestAppearances_preserves_inv verifies emptyReactor ys emptyReactor_inv
  refine ⟨hDSet, hSigs, ?_, ?_⟩
  · intro e d; rw [hInv₁.1 e d, hInv₂.1 e d, hDSet]
  · intro tid n; rw [hInv₁.2 tid n, hInv₂.2 tid n, hDSet]

/--
  **Theorem 8 (Supporting issue #190 / SPEC-21 D3) — Unsigned Copy Cannot Shadow Verified Signature:**
  Ingesting an unsigned copy before a signed copy (or vice versa) converges to identical
  `toDSet`, secondary indexes, and verified signature evidence; `d` is held in `toDSet`,
  and `s` is retained in `verifiedSigs d.id` iff `verifies d s = true`.
-/
theorem unsigned_cannot_shadow_signed (verifies : Delta → Sig → Bool)
    (d : Delta) (s : Sig) :
    let rUnsignedFirst := ingestAppearances verifies emptyReactor
      [{ delta := d, sig := none }, { delta := d, sig := some s }]
    let rSignedFirst := ingestAppearances verifies emptyReactor
      [{ delta := d, sig := some s }, { delta := d, sig := none }]
    toDSet rUnsignedFirst = toDSet rSignedFirst ∧
    rUnsignedFirst.verifiedSigs = rSignedFirst.verifiedSigs ∧
    toDSet rUnsignedFirst d ∧
    (rUnsignedFirst.verifiedSigs d.id s ↔ verifies d s = true) := by
  intro rUnsignedFirst rSignedFirst
  have hOrd := ingestAppearances_order_independent verifies
    [{ delta := d, sig := none }, { delta := d, sig := some s }]
    [{ delta := d, sig := some s }, { delta := d, sig := none }]
    (by intro a; simp [List.mem_cons, or_comm])
  refine ⟨hOrd.1, hOrd.2.1, ?_, ?_⟩
  · simp only [rUnsignedFirst, toDSet]
    rw [ingestAppearances_mem_iff]
    left
    exact ⟨{ delta := d, sig := none }, by simp, rfl, rfl⟩
  · simp only [rUnsignedFirst]
    rw [ingestAppearances_sig_iff]
    simp only [emptyReactor, emptyEv, false_or]
    constructor
    · rintro ⟨a, ha, _, hSig, hVer⟩
      rcases List.mem_cons.mp ha with rfl | hTail
      · cases hSig
      · rcases List.mem_cons.mp hTail with rfl | hNil
        · exact hVer
        · cases hNil
    · intro hValid
      exact ⟨{ delta := d, sig := some s }, by simp, rfl, rfl, hValid⟩

/--
  **Theorem 9 — Negation-Before-Target Convergence (`spec/04-reactor.md:43`):**
  Ingesting valid `[retract, claim]` vs. `[claim, retract]` where `directNegates retract.delta claim.delta`
  yields identical `toDSet`, secondary indexes, and verified signature evidence, AND records
  `retract.delta` in `negatorsIdx claim.delta.id` under both arrival orders.
-/
theorem negation_before_target_converges (verifies : Delta → Sig → Bool)
    (claim retract : Appearance)
    (hValidRetract : appearanceValid verifies retract = true)
    (hNeg : directNegates retract.delta claim.delta) :
    let r₁ := ingestAppearances verifies emptyReactor [retract, claim]
    let r₂ := ingestAppearances verifies emptyReactor [claim, retract]
    toDSet r₁ = toDSet r₂ ∧
    r₁.verifiedSigs = r₂.verifiedSigs ∧
    (∀ e d, d ∈ r₁.targetsIdx e ↔ d ∈ r₂.targetsIdx e) ∧
    (∀ tid n, n ∈ r₁.negatorsIdx tid ↔ n ∈ r₂.negatorsIdx tid) ∧
    retract.delta ∈ r₁.negatorsIdx claim.delta.id ∧
    retract.delta ∈ r₂.negatorsIdx claim.delta.id := by
  intro r₁ r₂
  have hOrd := ingestAppearances_order_independent verifies [retract, claim] [claim, retract]
    (by intro a; simp [List.mem_cons, or_comm])
  have hInv₁ : ReactorIndexInv r₁ :=
    ingestAppearances_preserves_inv verifies emptyReactor [retract, claim] emptyReactor_inv
  have hIn₁ : retract.delta ∈ r₁.negatorsIdx claim.delta.id := by
    rw [hInv₁.2 claim.delta.id retract.delta]
    refine ⟨?_, hNeg⟩
    simp only [r₁, toDSet]
    rw [ingestAppearances_mem_iff]
    left
    exact ⟨retract, by simp, hValidRetract, rfl⟩
  have hIn₂ : retract.delta ∈ r₂.negatorsIdx claim.delta.id :=
    (hOrd.2.2.2 claim.delta.id retract.delta).mp hIn₁
  exact ⟨hOrd.1, hOrd.2.1, hOrd.2.2.1, hOrd.2.2.2, hIn₁, hIn₂⟩

end Rhizomatic.Reactor
