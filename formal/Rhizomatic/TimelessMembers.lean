/-
  Rhizomatic Formal Kernel — SPEC-21 §6 Timeless Derived Members, Covering Manifests & Decision D4
  (SPEC-21 PROPOSAL on PR #205: https://github.com/bombadil-labs/rhizomatic/pull/205,
   `spec/21-local-algebra.PROPOSAL.md` §6 & §11 open obligation #2, Issue #194)

  Status: models a **PROPOSAL** (`SPEC-21` §6, PR #205, open owner decision on manifest erasure).
  Addresses the second remaining proof obligation listed in PR #205 §11 and surfaces two concrete
  design consequences for SPEC-21 §6 Decision D4:

  1. `timeless_member_id_stable` — omitting `timestamp` and `validFrom` from a derived member's
     claims guarantees two runs at distinct wall-clock times `t₁ ≠ t₂` produce the exact same
     content-addressed member ID while creating distinct covering manifests.
  2. `effectiveTime_perm_invariant` — under Decision D4 (a timeless member is valid while at least
     one valid covering manifest exists, and takes the earliest valid covering manifest's time for
     timestamp ordering), `effectiveTime` is invariant under arbitrary arrival/list permutations.
  3. `earlier_manifest_flips_timestamp_desc` *(Design Finding Surfaced for D4)* — adding a new
     valid covering manifest with an *earlier* timestamp moves `effectiveTime` earlier, which can
     flip the winner of `byTimestampDesc` even though no delta was negated (non-monotonicity of
     `min` under manifest arrival).
  4. `erasure_optionA_vs_optionB_diverge` *(Formalizing the Open §6 Erasure Question)* — compares
     the two erasure options side-by-side when a timeless member `m` is covered by manifests:
     - **Option A (erase manifest only, keep member bytes):** erasing the sole covering manifest
       renders `m` invisible (`¬ isValid`), and a later valid manifest revives `m`; erasing one
       of two manifests leaves `m` valid via the surviving manifest.
     - **Option B (cascade-purge member with manifest):** erasing manifest `man₁` purges `m` even
       when a second independent manifest `man₂` also covers `m`, breaking `man₂`'s coverage!
-/

import Rhizomatic.Core

namespace Rhizomatic.TimelessMembers

open Rhizomatic.Core

/-! ### 1. Timeless Member Claims & Covering Manifests (SPEC-21 §6) -/

/--
  Timeless member claims (`timestamp` and `validFrom` omitted from claims per SPEC-21 §6).
  The `author` remains in the claims so two authors asserting the same pointers produce two deltas.
-/
structure TimelessClaims where
  author : AuthorId
  pointers : List Pointer
  deriving DecidableEq, Repr

/-- A covering manifest carrying call time `timestamp`, validity flag `isValid`, and covered member IDs. -/
structure CoveringManifest where
  id : DeltaId
  author : AuthorId
  timestamp : Int
  isValid : Bool
  covers : List DeltaId
  deriving DecidableEq, Repr

/-- Result of one pure derivation call at wall-clock time `callTime`. -/
structure CallEmission where
  memberClaims : TimelessClaims
  memberId : DeltaId
  manifest : CoveringManifest
  deriving DecidableEq, Repr

/--
  Pure call emission: `memberId` depends ONLY on `memberClaims` (via `hashMember`), never on
  `callTime`; the covering `manifest` carries `callTime` and covers `memberId`.
-/
def emitCall (hashMember : TimelessClaims → DeltaId) (hashManifest : Int → DeltaId → DeltaId)
    (author : AuthorId) (claims : List Pointer) (callTime : Int) : CallEmission :=
  let mc : TimelessClaims := { author := author, pointers := claims }
  let mid := hashMember mc
  { memberClaims := mc
    memberId := mid
    manifest := {
      id := hashManifest callTime mid
      author := author
      timestamp := callTime
      isValid := true
      covers := [mid]
    } }

/--
  **Theorem 1 — Timeless Member ID Stability Across Distinct Call Times (SPEC-21 §6, Issue #194):**
  Running the same pure derivation at two distinct wall-clock times `t₁ ≠ t₂` produces the EXACT
  same `memberId` and `memberClaims`, while recording `t₁` and `t₂` on their covering manifests.
-/
theorem timeless_member_id_stable
    (hashMember : TimelessClaims → DeltaId) (hashManifest : Int → DeltaId → DeltaId)
    (author : AuthorId) (claims : List Pointer) (t₁ t₂ : Int) :
    let e₁ := emitCall hashMember hashManifest author claims t₁
    let e₂ := emitCall hashMember hashManifest author claims t₂
    e₁.memberId = e₂.memberId ∧
    e₁.memberClaims = e₂.memberClaims ∧
    e₁.manifest.timestamp = t₁ ∧
    e₂.manifest.timestamp = t₂ ∧
    e₁.memberId ∈ e₁.manifest.covers ∧
    e₂.memberId ∈ e₂.manifest.covers := by
  simp [emitCall]

/-! ### 2. Decision D4 — Effective Validity & Earliest-Valid-Manifest Timestamp -/

/-- Whether manifest `m` validly covers timeless member `mid`. -/
def validCovers (mid : DeltaId) (m : CoveringManifest) : Bool :=
  m.isValid && m.covers.contains mid

/-- Option `min` on `Int`: `none` is identity; `some a` vs `some b` picks `min a b`. -/
def optMin (a b : Option Int) : Option Int :=
  match a, b with
  | none, y => y
  | x, none => x
  | some x, some y => some (min x y)

private theorem optMin_comm (a b : Option Int) : optMin a b = optMin b a := by
  cases a <;> cases b <;> simp [optMin]
  omega

private theorem optMin_assoc (a b c : Option Int) :
    optMin (optMin a b) c = optMin a (optMin b c) := by
  cases a <;> cases b <;> cases c <;> simp [optMin]

private theorem optMin_idem (a : Option Int) : optMin a a = a := by
  cases a <;> simp [optMin]

/--
  Decision D4 effective timestamp of timeless member `mid` over manifest list `ms`:
  - `none` if no valid manifest in `ms` covers `mid` (member is not valid in this read);
  - `some t` where `t` is the earliest (`min`) timestamp among all valid manifests covering `mid`.
-/
def effectiveTime (mid : DeltaId) : List CoveringManifest → Option Int
  | [] => none
  | m :: ms =>
    let cur := if validCovers mid m then some m.timestamp else none
    optMin cur (effectiveTime mid ms)

/-- Whether `mid` is valid in a read over `ms` (at least one valid covering manifest exists). -/
def memberValidInRead (mid : DeltaId) (ms : List CoveringManifest) : Prop :=
  (effectiveTime mid ms).isSome = true

private theorem effectiveTime_none_iff (mid : DeltaId) :
    ∀ ms, effectiveTime mid ms = none ↔ ∀ m ∈ ms, validCovers mid m = false
  | [] => by simp [effectiveTime]
  | m :: ms => by
    simp only [effectiveTime, List.mem_cons]
    cases hCov : validCovers mid m with
    | true =>
      simp only [↓reduceIte]
      cases hRest : effectiveTime mid ms <;> simp [optMin, hCov]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, optMin]
      rw [effectiveTime_none_iff mid ms]
      constructor
      · rintro hRest x (rfl | hx)
        · exact hCov
        · exact hRest x hx
      · intro hAll x hx
        exact hAll x (Or.inr hx)

private theorem effectiveTime_le_of_mem (mid : DeltaId) :
    ∀ ms (m : CoveringManifest) (t : Int),
      effectiveTime mid ms = some t → m ∈ ms → validCovers mid m = true → t ≤ m.timestamp
  | [], _, _, _, hm, _ => nomatch hm
  | m₀ :: ms, m, t, hEff, hMem, hCov => by
    simp only [effectiveTime] at hEff
    rcases List.mem_cons.mp hMem with rfl | hInTail
    · rw [hCov] at hEff
      simp only [↓reduceIte] at hEff
      cases hRest : effectiveTime mid ms with
      | none =>
        rw [hRest] at hEff; simp [optMin] at hEff; omega
      | some t' =>
        rw [hRest] at hEff; simp [optMin] at hEff; omega
    · cases hCov0 : validCovers mid m₀ with
      | false =>
        rw [hCov0] at hEff
        simp only [Bool.false_eq_true, ↓reduceIte, optMin] at hEff
        exact effectiveTime_le_of_mem mid ms m t hEff hInTail hCov
      | true =>
        rw [hCov0] at hEff
        simp only [↓reduceIte] at hEff
        cases hRest : effectiveTime mid ms with
        | none =>
          have hAllFalse := (effectiveTime_none_iff mid ms).mp hRest m hInTail
          rw [hCov] at hAllFalse; cases hAllFalse
        | some t' =>
          rw [hRest] at hEff; simp [optMin] at hEff
          have hLe : t' ≤ m.timestamp := effectiveTime_le_of_mem mid ms m t' hRest hInTail hCov
          omega

private theorem effectiveTime_exists_attaining (mid : DeltaId) :
    ∀ ms (t : Int), effectiveTime mid ms = some t →
      ∃ m ∈ ms, validCovers mid m = true ∧ m.timestamp = t
  | [], _, h => by simp [effectiveTime] at h
  | m₀ :: ms, t, hEff => by
    simp only [effectiveTime] at hEff
    cases hCov0 : validCovers mid m₀ with
    | false =>
      rw [hCov0] at hEff
      simp only [Bool.false_eq_true, ↓reduceIte, optMin] at hEff
      rcases effectiveTime_exists_attaining mid ms t hEff with ⟨m, hm, hCov, hTs⟩
      exact ⟨m, List.mem_cons_of_mem m₀ hm, hCov, hTs⟩
    | true =>
      rw [hCov0] at hEff
      simp only [↓reduceIte] at hEff
      cases hRest : effectiveTime mid ms with
      | none =>
        rw [hRest] at hEff; simp [optMin] at hEff
        exact ⟨m₀, List.mem_cons_self, hCov0, hEff⟩
      | some t' =>
        rw [hRest] at hEff; simp [optMin] at hEff
        by_cases hLe : m₀.timestamp ≤ t'
        · have hEq : m₀.timestamp = t := by omega
          exact ⟨m₀, List.mem_cons_self, hCov0, hEq⟩
        · have hEq : t' = t := by omega
          rcases effectiveTime_exists_attaining mid ms t' hRest with ⟨m, hm, hCov, hTs⟩
          exact ⟨m, List.mem_cons_of_mem m₀ hm, hCov, hTs.trans hEq⟩

/--
  **Theorem 2 — Decision D4 Permutation Invariance (`effectiveTime_perm_invariant`):**
  For any two manifest lists `ms₁`, `ms₂` containing the same manifests in any order (with any
  duplication), `effectiveTime mid ms₁ = effectiveTime mid ms₂` — hence both validity and the
  earliest valid timestamp are 100% arrival-order independent.
-/
theorem effectiveTime_perm_invariant (mid : DeltaId) (ms₁ ms₂ : List CoveringManifest)
    (hSame : ∀ m, m ∈ ms₁ ↔ m ∈ ms₂) :
    effectiveTime mid ms₁ = effectiveTime mid ms₂ := by
  cases h1 : effectiveTime mid ms₁ with
  | none =>
    symm
    rw [effectiveTime_none_iff]
    intro m hm2
    exact (effectiveTime_none_iff mid ms₁).mp h1 m ((hSame m).mpr hm2)
  | some t₁ =>
    cases h2 : effectiveTime mid ms₂ with
    | none =>
      rcases effectiveTime_exists_attaining mid ms₁ t₁ h1 with ⟨m, hm1, hCov, _⟩
      have hFalse := (effectiveTime_none_iff mid ms₂).mp h2 m ((hSame m).mp hm1)
      rw [hCov] at hFalse; cases hFalse
    | some t₂ =>
      rcases effectiveTime_exists_attaining mid ms₁ t₁ h1 with ⟨m₁, hm1, hCov1, hTs1⟩
      rcases effectiveTime_exists_attaining mid ms₂ t₂ h2 with ⟨m₂, hm2, hCov2, hTs2⟩
      have hLe1 : t₁ ≤ t₂ := by
        rw [← hTs2]
        exact effectiveTime_le_of_mem mid ms₁ m₂ t₁ h1 ((hSame m₂).mpr hm2) hCov2
      have hLe2 : t₂ ≤ t₁ := by
        rw [← hTs1]
        exact effectiveTime_le_of_mem mid ms₂ m₁ t₂ h2 ((hSame m₁).mp hm1) hCov1
      have hEq : t₁ = t₂ := by omega
      rw [hEq]

/-! ### 3. Design Finding Surfaced for Decision D4 — Non-Monotonicity Under Earlier Manifest Arrival -/

/--
  **Theorem 3 (Design Finding for SPEC-21 §6 D4) — Adding an Earlier Valid Manifest Flips `byTimestampDesc`:**
  Suppose timeless member `mid₁` is initially covered only by a manifest at `t = 200`, while
  member `mid₂` is covered by a manifest at `t = 150`.
  - Initially, `mid₁` beats `mid₂` under `byTimestampDesc` (`200 > 150`).
  - After ingesting a second valid manifest covering `mid₁` with earlier time `t = 100` (no
    negation or erasure occurred!), D4's `min` rule moves `effectiveTime mid₁` from `200` down to
    `100`, flipping `byTimestampDesc` so `mid₂` (`150`) now beats `mid₁` (`100`).
-/
theorem earlier_manifest_flips_timestamp_desc :
    ∃ (mid₁ mid₂ : DeltaId) (msBefore msAfter : List CoveringManifest)
      (t1Before t2Before t1After t2After : Int),
      (∀ m ∈ msBefore, m ∈ msAfter) ∧
      effectiveTime mid₁ msBefore = some t1Before ∧
      effectiveTime mid₂ msBefore = some t2Before ∧
      effectiveTime mid₁ msAfter = some t1After ∧
      effectiveTime mid₂ msAfter = some t2After ∧
      t2Before < t1Before ∧
      t1After < t2After := by
  let m1Late : CoveringManifest := { id := 10, author := "bot", timestamp := 200, isValid := true, covers := [1] }
  let m2 : CoveringManifest := { id := 11, author := "bot", timestamp := 150, isValid := true, covers := [2] }
  let m1Early : CoveringManifest := { id := 12, author := "bot", timestamp := 100, isValid := true, covers := [1] }
  let msBefore := [m1Late, m2]
  let msAfter := [m1Early, m1Late, m2]
  refine ⟨1, 2, msBefore, msAfter, 200, 150, 100, 150, ?_, ?_, ?_, ?_, ?_, by omega, by omega⟩
  · intro m hm; exact List.mem_cons_of_mem m1Early hm
  · decide
  · decide
  · decide
  · decide

/-! ### 4. Formalizing the Open §6 Manifest-Erasure Decision (Option A vs. Option B) -/

/-- Simple store state holding timeless member IDs and covering manifests. -/
structure TimelessStore where
  heldMembers : List DeltaId
  manifests : List CoveringManifest
  deriving DecidableEq, Repr

/-- Whether `mid` is held AND valid in `st` (covered by at least one valid manifest in `st`). -/
def memberLive (st : TimelessStore) (mid : DeltaId) : Prop :=
  mid ∈ st.heldMembers ∧ memberValidInRead mid st.manifests

/-- **Option A (erase manifest only, keep member bytes):** removes `manId` from `manifests`. -/
def eraseManifestOptionA (st : TimelessStore) (manId : DeltaId) : TimelessStore :=
  { st with manifests := st.manifests.filter (fun m => m.id != manId) }

/-- **Option B (cascade-purge covered members):** removes `manId` AND every member it covered. -/
def eraseManifestOptionB (st : TimelessStore) (manId : DeltaId) : TimelessStore :=
  let covered := (st.manifests.filter (fun m => m.id == manId)).flatMap (fun m => m.covers)
  { heldMembers := st.heldMembers.filter (fun mid => !covered.contains mid)
    manifests := st.manifests.filter (fun m => m.id != manId) }

/--
  **Theorem 4 (Open §6 Trade-Off) — Option A vs. Option B Diverge Under Multi-Manifest Coverage:**
  When timeless member `mid` is covered by TWO independent valid manifests `man₁` and `man₂`,
  erasing `man₁`:
  - Under **Option A** (manifest-only erasure): `mid` remains live via `man₂`, and its bytes stay held.
  - Under **Option B** (cascade-purge): `mid` is purged and becomes NOT live even though `man₂`
    still survives and covers `mid`!
  Conversely, when `man₁` is the SOLE manifest covering `mid`, Option A makes `mid` invisible
  (`¬ memberLive`) until another valid manifest covers it, while leaving `mid ∈ heldMembers`.
-/
theorem erasure_optionA_vs_optionB_diverge :
    ∃ (stTwo stOne : TimelessStore) (mid man1Id : DeltaId),
      -- Two-manifest case: erasing man1 preserves liveness under Option A, breaks it under Option B
      memberLive (eraseManifestOptionA stTwo man1Id) mid ∧
      ¬ memberLive (eraseManifestOptionB stTwo man1Id) mid ∧
      -- Sole-manifest case: erasing man1 hides mid under Option A while keeping bytes held
      ¬ memberLive (eraseManifestOptionA stOne man1Id) mid ∧
      mid ∈ (eraseManifestOptionA stOne man1Id).heldMembers := by
  let man1 : CoveringManifest := { id := 10, author := "bot", timestamp := 100, isValid := true, covers := [1] }
  let man2 : CoveringManifest := { id := 11, author := "bot", timestamp := 200, isValid := true, covers := [1] }
  let stTwo : TimelessStore := { heldMembers := [1], manifests := [man1, man2] }
  let stOne : TimelessStore := { heldMembers := [1], manifests := [man1] }
  refine ⟨stTwo, stOne, 1, 10, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by unfold memberValidInRead; decide⟩
  · intro hLive
    have hMem : 1 ∈ (eraseManifestOptionB stTwo 10).heldMembers := hLive.1
    simp [eraseManifestOptionB, stTwo, man1, man2] at hMem
  · intro hLive
    have hVal : memberValidInRead 1 (eraseManifestOptionA stOne 10).manifests := hLive.2
    simp [memberValidInRead, eraseManifestOptionA, stOne, man1, effectiveTime] at hVal
  · decide

end Rhizomatic.TimelessMembers
