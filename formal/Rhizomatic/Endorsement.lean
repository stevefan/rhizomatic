/-
  Rhizomatic Formal Kernel — M-of-N Operator Endorsements & Quorum Derivation
  (SPEC-2 §3, SPEC-7 §4–§5, SPEC-17 §4)

  In SPEC-2 §3, cross-delta corroboration ("select only claims endorsed by ≥ M distinct
  operators") is deliberately excluded from the L2 operator algebra and placed at L7 as
  a pure derived author (SPEC-7). This module formalizes M-of-N operator endorsements
  over the Core/Peer/Derivation kernel and proves:

  1. Anti-Sybil & outsider soundness (`sybil_single_operator_cannot_reach_two`,
     `outsiders_cannot_form_quorum`): one operator authoring arbitrarily many endorsement
     deltas can never satisfy M ≥ 2, and non-roster authors never count toward M.
  2. Threshold & roster monotonicity (`quorum_monotone_threshold`, `quorum_monotone_roster`).
  3. CRDT order-independence (`endorsedByM_ext`, `endorsedByM_union_comm`).
  4. SPEC-17 Anchored Endorsement Soundness (`endorsedByM_closure_iff`): evaluating an
     M-of-N quorum over a negation-closed scope containing the target's endorsement deltas
     is provably equivalent to evaluating over the entire store `D`.
  5. Derived Quorum Notary Certificate lifecycle (`quorum_cert_fresh_when_witnessed`,
     `retraction_stales_quorum_cert`, `erasure_permanently_stales_quorum_cert`): connects
     a QuorumWitness directly to `Derivation.DerivedClaim` / `InputCommitment`.
  6. Tight-quorum revocation & double-endorsement subtlety:
     - `tight_quorum_broken_on_full_retraction`: if a finite roster has size M (or a
       currently-live endorser pool has size M) and one operator has no remaining live
       endorsements, no M-quorum can survive.
     - `partial_retraction_stales_cert_but_preserves_quorum`: formally proves the exact
       edge case where an operator holds two live endorsements (`e1`, `e2`) and negates
       only `e1` — the old certificate citing `e1` becomes `Stale`, while a fresh witness
       citing `e2` preserves the M-quorum.
-/

import Rhizomatic.Core
import Rhizomatic.Peer
import Rhizomatic.Derivation

namespace Rhizomatic.Endorsement

open Rhizomatic.Core
open Rhizomatic.Peer
open Rhizomatic.Derivation

/-! ### 1. Endorsement Deltas & M-of-N Quorum Witnesses -/

/--
  `directEndorses e targetId` holds when delta `e` carries an explicit Merkle pointer
  `{role: "endorses", target: DeltaRef(targetId)}`.
-/
def directEndorses (e : Delta) (targetId : DeltaId) : Prop :=
  ⟨"endorses", Target.delta targetId⟩ ∈ e.pointers

/--
  A delta `e` is a **live operator endorsement** of `targetId` in `D` under roster `ops` iff:
  1. `e` survives `maskDrop D bc` (it is in `D` and not negated),
  2. `e.author` belongs to the trusted operator roster `ops`, and
  3. `e` directly endorses `targetId`.
-/
def LiveEndorsement (D : DSet) (bc : BoundedCausal D) (ops : AuthorId → Prop)
    (targetId : DeltaId) (e : Delta) : Prop :=
  maskDrop D bc e ∧ ops e.author ∧ directEndorses e targetId

/--
  An explicit proof-carrying witness that `targetId` has at least `M` **distinct**
  trusted operators with currently live endorsements in `D`.
-/
structure QuorumWitness (D : DSet) (bc : BoundedCausal D) (ops : AuthorId → Prop)
    (M : Nat) (targetId : DeltaId) where
  witnesses : List Delta
  all_live  : ∀ e ∈ witnesses, LiveEndorsement D bc ops targetId e
  nodup_ops : (witnesses.map (·.author)).Nodup
  enough    : M ≤ witnesses.length

/-- Claim `targetId` is M-endorsed under roster `ops` in `D` iff a `QuorumWitness` exists. -/
def EndorsedByM (D : DSet) (bc : BoundedCausal D) (ops : AuthorId → Prop)
    (M : Nat) (targetId : DeltaId) : Prop :=
  Nonempty (QuorumWitness D bc ops M targetId)

/-! ### 2. Anti-Sybil, Outsider & Monotonicity Soundness -/

/--
  **Anti-Sybil Theorem:**
  If every live endorsement of `targetId` in `D` comes from a single author `op`
  (regardless of how many distinct endorsement deltas `op` appends), no quorum of size
  `M ≥ 2` can be formed.
-/
theorem sybil_single_operator_cannot_reach_two {D : DSet} (bc : BoundedCausal D)
    {ops : AuthorId → Prop} {M : Nat} {targetId : DeltaId} {op : AuthorId}
    (hM : 2 ≤ M)
    (hSingle : ∀ e, LiveEndorsement D bc ops targetId e → e.author = op) :
    ¬ EndorsedByM D bc ops M targetId := by
  rintro ⟨w⟩
  cases hW : w.witnesses with
  | nil =>
    have hLen := w.enough
    rw [hW] at hLen
    simp at hLen
    omega
  | cons e₁ rest =>
    cases hR : rest with
    | nil =>
      have hLen := w.enough
      rw [hW, hR] at hLen
      simp at hLen
      omega
    | cons e₂ tail =>
      have hNodup := w.nodup_ops
      rw [hW, hR] at hNodup
      simp only [List.map_cons, List.nodup_cons] at hNodup
      have hNe : e₁.author ≠ e₂.author := fun hEq => hNodup.1 (by simp [hEq])
      have h1 : e₁.author = op := hSingle e₁ (w.all_live e₁ (by rw [hW]; simp))
      have h2 : e₂.author = op := hSingle e₂ (w.all_live e₂ (by rw [hW, hR]; simp))
      exact hNe (h1.trans h2.symm)

/--
  **Outsider Exclusion Theorem:**
  If `M ≥ 1` and no delta in `D` endorsing `targetId` is authored by a member of `ops`,
  then `targetId` cannot reach an M-operator quorum.
-/
theorem outsiders_cannot_form_quorum {D : DSet} (bc : BoundedCausal D)
    {ops : AuthorId → Prop} {M : Nat} {targetId : DeltaId}
    (hM : 1 ≤ M)
    (hNoOps : ∀ e, D e → directEndorses e targetId → ¬ ops e.author) :
    ¬ EndorsedByM D bc ops M targetId := by
  rintro ⟨w⟩
  cases hW : w.witnesses with
  | nil =>
    have hLen := w.enough
    rw [hW] at hLen
    simp at hLen
    omega
  | cons e rest =>
    have hLive := w.all_live e (by rw [hW]; simp)
    exact hNoOps e hLive.1.1 hLive.2.2 hLive.2.1

/-- Lowering the threshold preserves quorum satisfaction. -/
theorem quorum_monotone_threshold {D : DSet} (bc : BoundedCausal D)
    {ops : AuthorId → Prop} {M₁ M₂ : Nat} {targetId : DeltaId}
    (hLe : M₁ ≤ M₂) (hEnd : EndorsedByM D bc ops M₂ targetId) :
    EndorsedByM D bc ops M₁ targetId := by
  rcases hEnd with ⟨w⟩
  exact ⟨{ w with enough := Nat.le_trans hLe w.enough }⟩

/-- Expanding the trusted operator roster preserves quorum satisfaction. -/
theorem quorum_monotone_roster {D : DSet} (bc : BoundedCausal D)
    {ops₁ ops₂ : AuthorId → Prop} {M : Nat} {targetId : DeltaId}
    (hSub : ∀ a, ops₁ a → ops₂ a) (hEnd : EndorsedByM D bc ops₁ M targetId) :
    EndorsedByM D bc ops₂ M targetId := by
  rcases hEnd with ⟨w⟩
  exact ⟨{
    witnesses := w.witnesses
    all_live := fun e he =>
      let h := w.all_live e he
      ⟨h.1, hSub e.author h.2.1, h.2.2⟩
    nodup_ops := w.nodup_ops
    enough := w.enough
  }⟩

/-! ### 3. CRDT Order-Independence & Extensionality -/

/--
  Negation truth depends only on the extensional delta set `D`, not on which
  `BoundedCausal` proof (bound) is supplied.
-/
theorem negated_bc_irrel {D : DSet} (bc₁ bc₂ : BoundedCausal D) (d : Delta) :
    negated D bc₁ d ↔ negated D bc₂ d := by
  unfold negated
  have hMax : ∃ K, bc₁.bound < K ∧ bc₂.bound < K :=
    ⟨max bc₁.bound bc₂.bound + 1, by omega, by omega⟩
  rcases hMax with ⟨K, hK1, hK2⟩
  have h1 : negatedFuel D (bc₁.bound + 1) d ↔ negatedFuel D K d :=
    negatedFuel_irrel bc₁ (bc₁.bound + 1) K d (by omega) (by omega)
  have h2 : negatedFuel D (bc₂.bound + 1) d ↔ negatedFuel D K d :=
    negatedFuel_irrel bc₂ (bc₂.bound + 1) K d (by omega) (by omega)
  exact h1.trans h2.symm

/--
  **Extensionality / Order Independence:**
  Equal delta sets (such as `A ∪ᵣ B` and `B ∪ᵣ A` regardless of arrival order) yield
  identical M-of-N endorsement truth.
-/
theorem endorsedByM_ext {D₁ D₂ : DSet} (bc₁ : BoundedCausal D₁) (bc₂ : BoundedCausal D₂)
    (hEq : D₁ = D₂) (ops : AuthorId → Prop) (M : Nat) (targetId : DeltaId) :
    EndorsedByM D₁ bc₁ ops M targetId ↔ EndorsedByM D₂ bc₂ ops M targetId := by
  subst hEq
  constructor
  · rintro ⟨w⟩
    exact ⟨{
      witnesses := w.witnesses
      all_live := fun e he =>
        let ⟨⟨hDe, hNotNeg⟩, hOp, hEnd⟩ := w.all_live e he
        ⟨⟨hDe, fun h => hNotNeg ((negated_bc_irrel bc₁ bc₂ e).mpr h)⟩, hOp, hEnd⟩
      nodup_ops := w.nodup_ops
      enough := w.enough
    }⟩
  · rintro ⟨w⟩
    exact ⟨{
      witnesses := w.witnesses
      all_live := fun e he =>
        let ⟨⟨hDe, hNotNeg⟩, hOp, hEnd⟩ := w.all_live e he
        ⟨⟨hDe, fun h => hNotNeg ((negated_bc_irrel bc₁ bc₂ e).mp h)⟩, hOp, hEnd⟩
      nodup_ops := w.nodup_ops
      enough := w.enough
    }⟩

/-- CRDT union commutativity for M-operator endorsements. -/
theorem endorsedByM_union_comm {A B : DSet}
    (bcAB : BoundedCausal (A ∪ᵣ B)) (bcBA : BoundedCausal (B ∪ᵣ A))
    (ops : AuthorId → Prop) (M : Nat) (targetId : DeltaId) :
    EndorsedByM (A ∪ᵣ B) bcAB ops M targetId ↔ EndorsedByM (B ∪ᵣ A) bcBA ops M targetId :=
  endorsedByM_ext bcAB bcBA (union_comm A B) ops M targetId

/-! ### 4. SPEC-17 Anchored Endorsement Soundness (Closure Lemma Application) -/

/--
  **Anchored M-of-N Quorum Soundness (SPEC-17 §4 + SPEC-7):**
  If `S ⊆ D` is negation-closed in `D` AND contains every endorsement delta of `targetId`
  present in `D`, then checking `EndorsedByM` over the local scope `S` is provably
  equivalent to checking over the entire store `D`.
-/
theorem endorsedByM_closure_iff {S D : DSet} (bcD : BoundedCausal D)
    (hClosed : NegationClosed S D)
    (ops : AuthorId → Prop) (M : Nat) (targetId : DeltaId)
    (hHasEndorsements : ∀ e, D e → directEndorses e targetId → S e) :
    let bcS := boundedCausalOfSubset bcD hClosed.1
    EndorsedByM S bcS ops M targetId ↔ EndorsedByM D bcD ops M targetId := by
  intro bcS
  constructor
  · rintro ⟨w⟩
    refine ⟨{
      witnesses := w.witnesses
      all_live := fun e he => ?_
      nodup_ops := w.nodup_ops
      enough := w.enough
    }⟩
    rcases w.all_live e he with ⟨⟨hSe, hNotNegS⟩, hOp, hEnd⟩
    refine ⟨⟨hClosed.1 e hSe, ?_⟩, hOp, hEnd⟩
    intro hNegD
    exact hNotNegS ((closure_lemma bcD hClosed hSe).mpr hNegD)
  · rintro ⟨w⟩
    refine ⟨{
      witnesses := w.witnesses
      all_live := fun e he => ?_
      nodup_ops := w.nodup_ops
      enough := w.enough
    }⟩
    rcases w.all_live e he with ⟨⟨hDe, hNotNegD⟩, hOp, hEnd⟩
    have hSe : S e := hHasEndorsements e hDe hEnd
    refine ⟨⟨hSe, ?_⟩, hOp, hEnd⟩
    intro hNegS
    exact hNotNegD ((closure_lemma bcD hClosed hSe).mp hNegS)

/-! ### 5. Derived Quorum Notary Certificate & Staleness on Retraction / Erasure -/

/--
  Construct the L7 pure derived author's `DerivedClaim` (notary certificate) committing
  to the exact delta IDs of a `QuorumWitness`.
-/
def emitQuorumCertificate {D : DSet} {bc : BoundedCausal D} {ops : AuthorId → Prop}
    {M : Nat} {targetId : DeltaId}
    (spec : PureDerivationSpec) (notaryAuthor : AuthorId) (viewHash : ViewHash)
    (w : QuorumWitness D bc ops M targetId) : DerivedClaim :=
  emitPure spec notaryAuthor {
    viewHash := viewHash
    inputIds := w.witnesses.map (·.id)
  }

/--
  A notary certificate emitted from a valid `QuorumWitness` over `D` is immediately `Fresh`
  relative to `liveIds D bc`.
-/
theorem quorum_cert_fresh_when_witnessed {D : DSet} (bc : BoundedCausal D)
    {ops : AuthorId → Prop} {M : Nat} {targetId : DeltaId}
    (spec : PureDerivationSpec) (notaryAuthor : AuthorId) (viewHash : ViewHash)
    (w : QuorumWitness D bc ops M targetId) :
    Fresh (liveIds D bc) (emitQuorumCertificate spec notaryAuthor viewHash w) := by
  intro x hx
  simp only [emitQuorumCertificate, emitPure, List.mem_map] at hx
  rcases hx with ⟨e, he, rfl⟩
  exact ⟨e, (w.all_live e he).1, rfl⟩

/--
  **Retraction-to-Staleness for Quorum Certificates:**
  If any witnessed endorsement `e ∈ w.witnesses` is later negated in an evolved set `D'`,
  the notary certificate is provably `Stale` (and not `Fresh`) in `D'`.
-/
theorem retraction_stales_quorum_cert {D D' : DSet} (bc : BoundedCausal D) (bc' : BoundedCausal D')
    {ops : AuthorId → Prop} {M : Nat} {targetId : DeltaId}
    (spec : PureDerivationSpec) (notaryAuthor : AuthorId) (viewHash : ViewHash)
    (w : QuorumWitness D bc ops M targetId)
    (hUniqueId : ∀ a b, D' a → D' b → a.id = b.id → a = b)
    {e : Delta} (he : e ∈ w.witnesses) (hD'e : D' e) (hNeg : negated D' bc' e) :
    Stale (liveIds D' bc') (emitQuorumCertificate spec notaryAuthor viewHash w) := by
  apply retraction_implies_staleness bc' hUniqueId hD'e _ hNeg
  simp only [emitQuorumCertificate, emitPure, List.mem_map]
  exact ⟨e, he, rfl⟩

/--
  **Erasure-to-Permanent-Staleness for Quorum Certificates:**
  If any witnessed endorsement `e ∈ w.witnesses` is erased at peer `p`, the notary
  certificate is permanently `Stale` at `p` across all subsequent store traces.
-/
theorem erasure_permanently_stales_quorum_cert {D : DSet} (bc : BoundedCausal D)
    {ops : AuthorId → Prop} {M : Nat} {targetId : DeltaId}
    (spec : PureDerivationSpec) (notaryAuthor : AuthorId) (viewHash : ViewHash)
    (w : QuorumWitness D bc ops M targetId)
    {S : StoreState} (hwf : StoreWellFormed S) (p : PeerId)
    {e : Delta} (he : e ∈ w.witnesses) (trace : List Action) :
    Stale ((runTrace (erase S p e.id) trace).peers p).holdings
      (emitQuorumCertificate spec notaryAuthor viewHash w) := by
  apply erasure_implies_permanent_staleness hwf p _ trace
  simp only [emitQuorumCertificate, emitPure, List.mem_map]
  exact ⟨e, he, rfl⟩

/-! ### 6. Tight-Quorum Revocation (Pigeonhole) & Partial-Retraction Subtlety -/

/--
  Pure Lean 4 pigeonhole lemma (no Mathlib): if `L₁` has no duplicates and every element
  of `L₁` lies in `L₂`, then `L₁.length ≤ L₂.length`.
-/
private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (L₁ L₂ : List α), L₁.Nodup → (∀ x ∈ L₁, x ∈ L₂) → L₁.length ≤ L₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: rest, L₂, hNodup, hSub => by
    simp only [List.nodup_cons] at hNodup
    have haIn : a ∈ L₂ := hSub a (by simp)
    have hRestSub : ∀ x ∈ rest, x ∈ L₂.erase a := by
      intro x hx
      have hNe : x ≠ a := fun hEq => hNodup.1 (hEq ▸ hx)
      exact (List.mem_erase_of_ne hNe).mpr (hSub x (by simp [hx]))
    have hIH := nodup_length_le_of_subset rest (L₂.erase a) hNodup.2 hRestSub
    have hEraseLen : (L₂.erase a).length = L₂.length - 1 := List.length_erase_of_mem haIn
    have hPos : 0 < L₂.length := List.length_pos_of_mem haIn
    simp only [List.length_cons]
    omega

/--
  Strict pigeonhole lemma: if `L₁.Nodup`, `L₁ ⊆ L₂`, and some `y ∈ L₂` is absent from `L₁`,
  then `L₁.length < L₂.length`.
-/
private theorem nodup_length_lt_of_subset_missing {α : Type} [DecidableEq α]
    {L₁ L₂ : List α} {y : α}
    (hNodup : L₁.Nodup) (hSub : ∀ x ∈ L₁, x ∈ L₂) (hyIn : y ∈ L₂) (hyNot : y ∉ L₁) :
    L₁.length < L₂.length := by
  have hConsNodup : (y :: L₁).Nodup := List.nodup_cons.mpr ⟨hyNot, hNodup⟩
  have hConsSub : ∀ x ∈ (y :: L₁), x ∈ L₂ := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hyIn
    · exact hSub x hx
  have hLe := nodup_length_le_of_subset (y :: L₁) L₂ hConsNodup hConsSub
  simp only [List.length_cons] at hLe
  omega

/--
  **Tight-Quorum Revocation Theorem:**
  Suppose the trusted operator roster is a finite list `roster` of length `M` (so every
  operator in `roster` is needed for an M-of-M quorum, or `roster` is the exact set of M
  active operators). If a specific operator `op ∈ roster` has NO surviving live endorsement
  of `targetId` in `D'` (for example, after all of `op`'s endorsements are retracted),
  then `targetId` is provably NO LONGER M-endorsed in `D'`.
-/
theorem tight_quorum_broken_on_full_retraction {D' : DSet} (bc' : BoundedCausal D')
    {roster : List AuthorId} {M : Nat} {targetId : DeltaId} {op : AuthorId}
    (hLen : roster.length = M)
    (hOpIn : op ∈ roster)
    (hNoLiveOp : ∀ e, LiveEndorsement D' bc' (fun a => a ∈ roster) targetId e → e.author ≠ op) :
    ¬ EndorsedByM D' bc' (fun a => a ∈ roster) M targetId := by
  rintro ⟨w⟩
  let authors := w.witnesses.map (·.author)
  have hSub : ∀ a ∈ authors, a ∈ roster := by
    intro a ha
    simp only [authors, List.mem_map] at ha
    rcases ha with ⟨e, he, rfl⟩
    exact (w.all_live e he).2.1
  have hOpNotIn : op ∉ authors := by
    intro hIn
    simp only [authors, List.mem_map] at hIn
    rcases hIn with ⟨e, he, hEq⟩
    exact hNoLiveOp e (w.all_live e he) hEq
  have hLt : authors.length < roster.length :=
    nodup_length_lt_of_subset_missing w.nodup_ops hSub hOpIn hOpNotIn
  have hAuthorsLen : authors.length = w.witnesses.length := List.length_map _
  have hEnough := w.enough
  omega

/--
  **Double-Endorsement Subtlety Theorem:**
  If operator `alice` posts TWO endorsements (`e1`, `e2`) of claim `1` alongside `bob` (`e3`),
  and `alice` later negates ONLY `e1` (leaving `e2` live):
  1. The old notary certificate committing to `[e1.id, e3.id]` becomes `Stale`, AND
  2. A 2-of-2 quorum over `["alice", "bob"]` STILL holds in `D'` via the fresh witness `[e2, e3]`.

  This formally demonstrates why dropping a quorum below M requires negating ALL live
  endorsements by the withdrawing operator, not merely the specific delta cited by a
  previous certificate.
-/
theorem partial_retraction_stales_cert_but_preserves_quorum
    (spec : PureDerivationSpec) (notaryAuthor : AuthorId) (viewHash : ViewHash) :
    ∃ (D D' : DSet) (bc : BoundedCausal D) (bc' : BoundedCausal D')
      (wOld : QuorumWitness D bc (fun a => a ∈ (["alice", "bob"] : List AuthorId)) 2 1),
      Stale (liveIds D' bc') (emitQuorumCertificate spec notaryAuthor viewHash wOld) ∧
      EndorsedByM D' bc' (fun a => a ∈ (["alice", "bob"] : List AuthorId)) 2 1 := by
  let ops : AuthorId → Prop := fun a => a ∈ (["alice", "bob"] : List AuthorId)
  let e1 : Delta := {
    id := 2, author := "alice", timestamp := 100
    pointers := [⟨"endorses", Target.delta 1⟩]
  }
  let e2 : Delta := {
    id := 3, author := "alice", timestamp := 110
    pointers := [⟨"endorses", Target.delta 1⟩]
  }
  let e3 : Delta := {
    id := 4, author := "bob", timestamp := 120
    pointers := [⟨"endorses", Target.delta 1⟩]
  }
  let n1 : Delta := {
    id := 5, author := "alice", timestamp := 200
    pointers := [⟨"negates", Target.delta 2⟩]
  }
  let D : DSet := fun d => d = e1 ∨ d = e2 ∨ d = e3
  let D' : DSet := fun d => d = e1 ∨ d = e2 ∨ d = e3 ∨ d = n1
  have bc : BoundedCausal D := {
    bound := 4
    id_le_bound := by
      intro d hD
      rcases hD with rfl | rfl | rfl <;> simp [e1, e2, e3]
    causal_acyclic := by
      intro n d hDn hNeg
      rcases hDn with rfl | rfl | rfl <;> simp [directNegates, e1, e2, e3] at hNeg
  }
  have bc' : BoundedCausal D' := {
    bound := 5
    id_le_bound := by
      intro d hD
      rcases hD with rfl | rfl | rfl | rfl <;> simp [e1, e2, e3, n1]
    causal_acyclic := by
      intro n d hDn hNeg
      rcases hDn with rfl | rfl | rfl | rfl
      · simp [directNegates, e1] at hNeg
      · simp [directNegates, e2] at hNeg
      · simp [directNegates, e3] at hNeg
      · simp [directNegates, n1] at hNeg
        rw [hNeg]
        simp [n1]
  }
  have hNotNegD : ∀ d, ¬ negated D bc d := by
    intro d hNeg
    rw [negated_iff bc d] at hNeg
    rcases hNeg with ⟨n, hDn, hDir, _⟩
    rcases hDn with rfl | rfl | rfl <;> simp [directNegates, e1, e2, e3] at hDir
  let wOld : QuorumWitness D bc ops 2 1 := {
    witnesses := [e1, e3]
    all_live := by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨⟨Or.inl rfl, hNotNegD e1⟩, by simp [ops, e1], by simp [directEndorses, e1]⟩
      · exact ⟨⟨Or.inr (Or.inr rfl), hNotNegD e3⟩, by simp [ops, e3], by simp [directEndorses, e3]⟩
    nodup_ops := by simp [e1, e3]
    enough := by simp
  }
  have hUniqueId' : ∀ a b, D' a → D' b → a.id = b.id → a = b := by
    intro a b hDa hDb hId
    rcases hDa with rfl | rfl | rfl | rfl <;>
    rcases hDb with rfl | rfl | rfl | rfl <;>
    simp [e1, e2, e3, n1] at hId ⊢
  have hNotNegN1 : ¬ negated D' bc' n1 := by
    rw [negated_iff bc' n1]
    rintro ⟨m, hDm, hDir, _⟩
    rcases hDm with rfl | rfl | rfl | rfl <;> simp [directNegates, e1, e2, e3, n1] at hDir
  have hNegE1 : negated D' bc' e1 := by
    rw [negated_iff bc' e1]
    exact ⟨n1, Or.inr (Or.inr (Or.inr rfl)), by simp [directNegates, n1, e1], hNotNegN1⟩
  have hNotNegE2 : ¬ negated D' bc' e2 := by
    rw [negated_iff bc' e2]
    rintro ⟨m, hDm, hDir, _⟩
    rcases hDm with rfl | rfl | rfl | rfl <;> simp [directNegates, e1, e2, e3, n1] at hDir
  have hNotNegE3 : ¬ negated D' bc' e3 := by
    rw [negated_iff bc' e3]
    rintro ⟨m, hDm, hDir, _⟩
    rcases hDm with rfl | rfl | rfl | rfl <;> simp [directNegates, e1, e2, e3, n1] at hDir
  have hStale : Stale (liveIds D' bc') (emitQuorumCertificate spec notaryAuthor viewHash wOld) :=
    retraction_stales_quorum_cert bc bc' spec notaryAuthor viewHash wOld hUniqueId'
      (by simp [wOld]) (Or.inl rfl) hNegE1
  have wNew : QuorumWitness D' bc' ops 2 1 := {
    witnesses := [e2, e3]
    all_live := by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨⟨Or.inr (Or.inl rfl), hNotNegE2⟩, by simp [ops, e2], by simp [directEndorses, e2]⟩
      · exact ⟨⟨Or.inr (Or.inr (Or.inl rfl)), hNotNegE3⟩, by simp [ops, e3], by simp [directEndorses, e3]⟩
    nodup_ops := by simp [e2, e3]
    enough := by simp
  }
  exact ⟨D, D', bc, bc', wOld, hStale, ⟨wNew⟩⟩

end Rhizomatic.Endorsement
