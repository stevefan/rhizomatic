/-
  Rhizomatic Formal Kernel — Per-Entity Causal Merkle DAG Spine, Hash-Consed Timeless Leaves,
  Pocket-World Merging & Optional L5 Clock Anchors (Exploratory Architecture Model)

  Status: exploratory design model (NOT a normative spec or PR #205 requirement). Formalizes the
  architecture discussed around SPEC-21 §6 / D7: separating contentful wall-clock time and
  hash-consed timeless leaf claims from a structural per-entity causal spine (`after : List DeltaId`),
  plus optional L5 external clock anchors modeled as ordinary `about`-style attestations.

  Scope & model notes:
  - `TimelessLeaf` carries `(author, pointers)` with NO `timestamp` and NO `after` pointers, so
    identical facts asserted in divergent causal histories hash-cons to the same `DeltaId`.
  - `SpineEnvelope` carries the causal DAG links (`after : List DeltaId`), entity scope, author,
    covered `leafId`, and optional contentful `clockTime : Option Int`.
  - Acyclicity of `after` pointers is modeled via `BoundedSpine` (`p ∈ e.after → p < e.id`),
    abstracting content-addressed hash acyclicity just as `Core.BoundedCausal` does for `"negates"`.
  - `Frontier E trust` evaluates maximal (un-superseded) envelopes inside the *trusted* sub-DAG
    `E ∩ trust`, so untrusted tips cannot shadow trusted claims and honest concurrency preserves
    multiple tips until an explicit merge envelope supersedes them.

  Machine-checked theorems (zero `sorry`, zero custom axioms):
  1. `leaf_dedup_across_divergent_histories` — identical timeless leaves asserted under different
     causal histories (`after₁ ≠ after₂`) hash-cons to the exact same `leafId`.
  2. `payload_erasure_preserves_spine_order` — erasing private leaf payload bytes while keeping
     the non-private envelope spine leaves `CausalBefore` identically unchanged.
  3. `causalBefore_irrefl`, `causalBefore_trans`, `causalBefore_asymm` — under `BoundedSpine`,
     `CausalBefore` is a strict partial order (no cycles, transitive, asymmetric).
  4. `frontier_union_comm`, `frontier_union_assoc` — merging offline pocket worlds by set union
     produces the exact same trusted frontier regardless of merge order.
  5. `untrusted_tip_cannot_supersede` — adding an untrusted envelope pointing `after` a trusted
     claim leaves the trusted frontier identically unchanged.
  6. `concurrent_pockets_and_merge_resolution` — two offline pocket worlds with no causal link
     both survive in the frontier (honest concurrency, no clock race), and a merge envelope
     pointing at both cleanly supersedes both to a singleton frontier.
  7. `disjoint_entity_pocket_local` — when an entity's spine has no cross-entity `after` edges,
     evaluating `Frontier` on `EntityPocket E ent` equals evaluating over the entire store `E`
     (preserving SPEC-17 O(local) anchored reads).
  8. `bridge_merges_pockets` — a multi-entity bridge envelope pointing at tips of two entities
     stitches both pockets into one causal DAG at the bridge.
  9. `erasing_intermediate_spine_node_resurrects_ancestor` *(Complexity-Shift Counterexample)* —
     erasing an intermediate *spine* node `b` from `c → b → a` breaks `CausalBefore a c` and
     resurrects the superseded ancestor `a` into the frontier!
  10. `optional_clock_anchor_breaks_concurrent_tie` — modeling an external clock as an optional
      L5 attesting author leaves offline readers clock-free while letting anchor-requiring
      policies deterministically break concurrent frontier ties by anchor height.
-/

import Rhizomatic.Core

namespace Rhizomatic.CausalSpine

open Rhizomatic.Core

/-! ### Part 1: Hash-Consed Timeless Leaves vs. Causal Envelope Spine -/

/--
  Timeless, history-free leaf claim: carries no `timestamp` and no `after` pointers so identical
  facts hash-cons to the same content ID across divergent offline pocket worlds.
-/
structure TimelessLeaf where
  author : AuthorId
  pointers : List Pointer
  deriving DecidableEq, Repr

/--
  Causal spine envelope pointing at a hash-consed `leafId` and prior envelope IDs (`after`),
  with an optional contentful `clockTime` (interpreted metadata, never structural order).
-/
structure SpineEnvelope where
  id : DeltaId
  entity : EntityId
  author : AuthorId
  leafId : DeltaId
  after : List DeltaId
  clockTime : Option Int
  deriving DecidableEq, Repr

/-- Extensional set of spine envelopes (a pocket world or merged store). -/
abbrev ESet := SpineEnvelope → Prop

/-- A store separating private/erasable leaf payloads from the structural envelope spine. -/
structure SplitStore where
  heldPayloads : DeltaId → Prop
  envelopes : ESet

/-- Build an envelope wrapping a hash-consed leaf (`hashLeaf` depends ONLY on `TimelessLeaf`). -/
def wrapLeaf (hashLeaf : TimelessLeaf → DeltaId) (envId : DeltaId) (ent : EntityId)
    (leaf : TimelessLeaf) (after : List DeltaId) (clockTime : Option Int) : SpineEnvelope :=
  { id := envId
    entity := ent
    author := leaf.author
    leafId := hashLeaf leaf
    after := after
    clockTime := clockTime }

/--
  **Theorem 1 — Hash-Consing Deduplication Across Divergent Pocket-World Histories:**
  Two offline pocket worlds asserting the exact same timeless leaf under completely different
  causal histories (`after₁ ≠ after₂`) and different wall clocks (`t₁ ≠ t₂`) share the EXACT
  same `leafId`, while remaining distinct causal envelopes.
-/
theorem leaf_dedup_across_divergent_histories (hashLeaf : TimelessLeaf → DeltaId)
    (ent : EntityId) (leaf : TimelessLeaf)
    (id₁ id₂ : DeltaId) (hIdNe : id₁ ≠ id₂)
    (after₁ after₂ : List DeltaId) (t₁ t₂ : Option Int) :
    let e₁ := wrapLeaf hashLeaf id₁ ent leaf after₁ t₁
    let e₂ := wrapLeaf hashLeaf id₂ ent leaf after₂ t₂
    e₁.leafId = e₂.leafId ∧ e₁.id ≠ e₂.id :=
  ⟨rfl, hIdNe⟩

/-! ### Part 2: Causal Partial Order & Trusted Frontier Semantics -/

/--
  Content-addressed acyclicity of `after` pointers inside `E`:
  every `after` reference points strictly backward in topological rank (`p < e.id`).
-/
structure BoundedSpine (E : ESet) where
  bound : Nat
  id_le_bound : ∀ e, E e → e.id ≤ bound
  after_acyclic : ∀ e p, E e → p ∈ e.after → p < e.id

/-- Direct causal edge inside `E`: `a` and `b` are in `E` and `b` explicitly lists `a.id` in `after`. -/
def DirectAfter (E : ESet) (a b : SpineEnvelope) : Prop :=
  E a ∧ E b ∧ a.id ∈ b.after

/-- Transitive causal precedence (`a` happened strictly before `b` inside `E`). -/
inductive CausalBefore (E : ESet) : SpineEnvelope → SpineEnvelope → Prop where
  | step {a b} : DirectAfter E a b → CausalBefore E a b
  | trans {a b c} : CausalBefore E a b → DirectAfter E b c → CausalBefore E a c

private theorem causalBefore_id_lt {E : ESet} (bs : BoundedSpine E) {a b : SpineEnvelope}
    (h : CausalBefore E a b) : a.id < b.id := by
  induction h with
  | step hDir => exact bs.after_acyclic _ _ hDir.2.1 hDir.2.2
  | trans _ hDir ih => exact Nat.lt_trans ih (bs.after_acyclic _ _ hDir.2.1 hDir.2.2)

/-- **Theorem 2 — Payload Erasure Leaves the Non-Private Envelope Spine Order Identical:** -/
def erasePayload (st : SplitStore) (targetLeaf : DeltaId) : SplitStore where
  heldPayloads := fun lid => st.heldPayloads lid ∧ lid ≠ targetLeaf
  envelopes := st.envelopes

theorem payload_erasure_preserves_spine_order (st : SplitStore) (targetLeaf : DeltaId)
    (a b : SpineEnvelope) :
    CausalBefore (erasePayload st targetLeaf).envelopes a b ↔ CausalBefore st.envelopes a b :=
  Iff.rfl

/-- **Theorem 3a — Irreflexivity:** no envelope causally precedes itself under `BoundedSpine`. -/
theorem causalBefore_irrefl {E : ESet} (bs : BoundedSpine E) (a : SpineEnvelope) :
    ¬ CausalBefore E a a := by
  intro h
  exact Nat.lt_irrefl a.id (causalBefore_id_lt bs h)

/-- **Theorem 3b — Transitivity:** `CausalBefore E` is transitive. -/
theorem causalBefore_trans {E : ESet} {a b c : SpineEnvelope}
    (hab : CausalBefore E a b) (hbc : CausalBefore E b c) : CausalBefore E a c := by
  induction hbc with
  | step hDir => exact CausalBefore.trans hab hDir
  | trans _ hDir ih => exact CausalBefore.trans ih hDir

/-- **Theorem 3c — Asymmetry:** if `a` causally precedes `b`, `b` cannot causally precede `a`. -/
theorem causalBefore_asymm {E : ESet} (bs : BoundedSpine E) {a b : SpineEnvelope}
    (hab : CausalBefore E a b) : ¬ CausalBefore E b a := by
  intro hba
  exact causalBefore_irrefl bs a (causalBefore_trans hab hba)

/-- Predicate selecting trusted envelopes (per-reader policy, e.g. trusted authors). -/
abbrev EnvelopeTrust := SpineEnvelope → Prop

/-- Restricted sub-DAG of envelopes satisfying `trust`. -/
def trustedSub (E : ESet) (trust : EnvelopeTrust) : ESet :=
  fun e => E e ∧ trust e

/--
  **Trusted Frontier (`Frontier E trust`):**
  Maximal (un-superseded) envelopes inside the trusted sub-DAG `E ∩ trust`.
  Concurrent edits from distinct offline pockets remain together in `Frontier` until a later
  trusted merge envelope causally succeeds them.
-/
def Frontier (E : ESet) (trust : EnvelopeTrust) : ESet :=
  fun e => trustedSub E trust e ∧ ¬ ∃ e', CausalBefore (trustedSub E trust) e e'

/-- Set union of two pocket worlds. -/
def eUnion (E₁ E₂ : ESet) : ESet :=
  fun e => E₁ e ∨ E₂ e

private theorem frontier_ext {A B : ESet} (hEq : A = B) (trust : EnvelopeTrust) :
    Frontier A trust = Frontier B trust := by
  subst hEq; rfl

/-- **Theorem 4a — Pocket-World Union Commutativity & Associativity on the Trusted Frontier:** -/
theorem frontier_union_comm (E₁ E₂ : ESet) (trust : EnvelopeTrust) :
    Frontier (eUnion E₁ E₂) trust = Frontier (eUnion E₂ E₁) trust := by
  apply frontier_ext _ trust
  funext e
  exact propext or_comm

theorem frontier_union_assoc (E₁ E₂ E₃ : ESet) (trust : EnvelopeTrust) :
    Frontier (eUnion (eUnion E₁ E₂) E₃) trust = Frontier (eUnion E₁ (eUnion E₂ E₃)) trust := by
  apply frontier_ext _ trust
  funext e
  exact propext or_assoc

/--
  **Theorem 4b — Untrusted Tips Cannot Supersede Trusted Claims:**
  Adding an untrusted envelope `u` (`¬ trust u`) pointing `after` any trusted claims leaves
  `Frontier` identically unchanged.
-/
theorem untrusted_tip_cannot_supersede (E : ESet) (u : SpineEnvelope) (trust : EnvelopeTrust)
    (hUntrusted : ¬ trust u) :
    Frontier (fun e => E e ∨ e = u) trust = Frontier E trust := by
  have hSubEq : trustedSub (fun e => E e ∨ e = u) trust = trustedSub E trust := by
    funext e
    apply propext
    simp only [trustedSub]
    constructor
    · rintro ⟨hE | rfl, hT⟩
      · exact ⟨hE, hT⟩
      · exact False.elim (hUntrusted hT)
    · rintro ⟨hE, hT⟩
      exact ⟨Or.inl hE, hT⟩
  funext e
  apply propext
  simp only [Frontier, hSubEq]

/--
  **Theorem 4c — Honest Concurrency & Clean Merge Resolution:**
  Two offline pocket worlds `E₁ = {e₁}`, `E₂ = {e₂}` with no causal link between `e₁` and `e₂`
  BOTH survive in `Frontier (eUnion E₁ E₂) trust` (no fake clock race!). Once a merge envelope
  `m` pointing `after := [e₁.id, e₂.id]` arrives, `m` cleanly supersedes both so the frontier
  collapses to `{m}`.
-/
theorem concurrent_pockets_and_merge_resolution :
    ∃ (e₁ e₂ m : SpineEnvelope) (_ : BoundedSpine (fun e => e = e₁ ∨ e = e₂ ∨ e = m)),
      e₁ ≠ e₂ ∧
      let E₁ : ESet := fun e => e = e₁
      let E₂ : ESet := fun e => e = e₂
      let EMerged : ESet := fun e => e = e₁ ∨ e = e₂ ∨ e = m
      let trustAll : EnvelopeTrust := fun _ => True
      Frontier (eUnion E₁ E₂) trustAll e₁ ∧
      Frontier (eUnion E₁ E₂) trustAll e₂ ∧
      (∀ e, Frontier EMerged trustAll e ↔ e = m) := by
  let e₁ : SpineEnvelope := {
    id := 1, entity := "doc:1", author := "alice", leafId := 101, after := [], clockTime := some 100
  }
  let e₂ : SpineEnvelope := {
    id := 2, entity := "doc:1", author := "bob", leafId := 102, after := [], clockTime := some 90
  }
  let m : SpineEnvelope := {
    id := 3, entity := "doc:1", author := "alice", leafId := 103, after := [1, 2], clockTime := some 110
  }
  let EMerged : ESet := fun e => e = e₁ ∨ e = e₂ ∨ e = m
  let bs : BoundedSpine EMerged := {
    bound := 3
    id_le_bound := by intro e h; rcases h with rfl | rfl | rfl <;> simp [e₁, e₂, m]
    after_acyclic := by
      intro e p he hp
      rcases he with rfl | rfl | rfl
      · simp [e₁] at hp
      · simp [e₂] at hp
      · simp [m] at hp; rcases hp with rfl | rfl <;> simp [m]
  }
  refine ⟨e₁, e₂, m, bs, by decide, ?_, ?_, ?_⟩
  · -- e₁ survives in E₁ ∪ E₂
    refine ⟨⟨Or.inl rfl, trivial⟩, ?_⟩
    rintro ⟨e', hBef⟩
    have hDir : ∃ x y, DirectAfter (trustedSub (eUnion (fun e => e = e₁) (fun e => e = e₂)) (fun _ => True)) x y := by
      induction hBef with
      | step hD => exact ⟨_, _, hD⟩
      | trans _ hD _ => exact ⟨_, _, hD⟩
    rcases hDir with ⟨_, y, _, ⟨hy, _⟩, hIn⟩
    rcases hy with rfl | rfl <;> simp [e₁, e₂] at hIn
  · -- e₂ survives in E₁ ∪ E₂
    refine ⟨⟨Or.inr rfl, trivial⟩, ?_⟩
    rintro ⟨e', hBef⟩
    have hDir : ∃ x y, DirectAfter (trustedSub (eUnion (fun e => e = e₁) (fun e => e = e₂)) (fun _ => True)) x y := by
      induction hBef with
      | step hD => exact ⟨_, _, hD⟩
      | trans _ hD _ => exact ⟨_, _, hD⟩
    rcases hDir with ⟨_, y, _, ⟨hy, _⟩, hIn⟩
    rcases hy with rfl | rfl <;> simp [e₁, e₂] at hIn
  · -- After merge `m`, frontier is exactly `{m}`
    intro e
    constructor
    · rintro ⟨⟨he, _⟩, hMax⟩
      rcases he with rfl | rfl | rfl
      · exfalso
        apply hMax
        exact ⟨m, CausalBefore.step ⟨⟨Or.inl rfl, trivial⟩, ⟨Or.inr (Or.inr rfl), trivial⟩, by simp [e₁, m]⟩⟩
      · exfalso
        apply hMax
        exact ⟨m, CausalBefore.step ⟨⟨Or.inr (Or.inl rfl), trivial⟩, ⟨Or.inr (Or.inr rfl), trivial⟩, by simp [e₂, m]⟩⟩
      · rfl
    · rintro rfl
      refine ⟨⟨Or.inr (Or.inr rfl), trivial⟩, ?_⟩
      rintro ⟨e', hBef⟩
      have hLt : m.id < e'.id := by
        have hSub : ∀ {x y}, CausalBefore (trustedSub EMerged (fun _ => True)) x y →
            CausalBefore EMerged x y := by
          intro x y h
          induction h with
          | step hD => exact CausalBefore.step ⟨hD.1.1, hD.2.1.1, hD.2.2⟩
          | trans _ hD ih => exact CausalBefore.trans ih ⟨hD.1.1, hD.2.1.1, hD.2.2⟩
        exact causalBefore_id_lt bs (hSub hBef)
      have hE' : EMerged e' := by
        cases hBef with
        | step hD => exact hD.2.1.1
        | trans _ hD => exact hD.2.1.1
      have hLe : e'.id ≤ 3 := bs.id_le_bound e' hE'
      simp only [m] at hLt
      exact Nat.not_lt.mpr hLe hLt

/-! ### Part 3: Per-Entity O(local) Isolation & Cross-Entity Pocket Merging -/

/-- The pocket of envelopes scoped to a single entity `ent`. -/
def EntityPocket (E : ESet) (ent : EntityId) : ESet :=
  fun e => E e ∧ e.entity = ent

/--
  No cross-entity causal edge leaves `ent` in `E`: if `a` has entity `ent` and `b ∈ E` directly
  points `after` `a`, then `b` also has entity `ent`.
-/
def EntityCausalClosed (E : ESet) (ent : EntityId) : Prop :=
  ∀ a b, E a → E b → a.entity = ent → a.id ∈ b.after → b.entity = ent

private theorem causalBefore_stays_in_entity {E : ESet} {ent : EntityId}
    (hClosed : EntityCausalClosed E ent) (trust : EnvelopeTrust) {a b : SpineEnvelope}
    (hBef : CausalBefore (trustedSub E trust) a b) (hEntA : a.entity = ent) :
    CausalBefore (trustedSub (EntityPocket E ent) trust) a b ∧ b.entity = ent := by
  induction hBef with
  | @step y hD =>
    have hEntY : y.entity = ent := hClosed a y hD.1.1 hD.2.1.1 hEntA hD.2.2
    exact ⟨CausalBefore.step ⟨⟨⟨hD.1.1, hEntA⟩, hD.1.2⟩, ⟨⟨hD.2.1.1, hEntY⟩, hD.2.1.2⟩, hD.2.2⟩, hEntY⟩
  | @trans y z _ hD ih =>
    rcases ih with ⟨hPrev, hEntMid⟩
    have hEntZ : z.entity = ent := hClosed y z hD.1.1 hD.2.1.1 hEntMid hD.2.2
    exact ⟨CausalBefore.trans hPrev
      ⟨⟨⟨hD.1.1, hEntMid⟩, hD.1.2⟩, ⟨⟨hD.2.1.1, hEntZ⟩, hD.2.1.2⟩, hD.2.2⟩, hEntZ⟩

private theorem causalBefore_lift_entity {E : ESet} {ent : EntityId} (trust : EnvelopeTrust)
    {a b : SpineEnvelope} (hBef : CausalBefore (trustedSub (EntityPocket E ent) trust) a b) :
    CausalBefore (trustedSub E trust) a b := by
  induction hBef with
  | step hD => exact CausalBefore.step ⟨⟨hD.1.1.1, hD.1.2⟩, ⟨hD.2.1.1.1, hD.2.1.2⟩, hD.2.2⟩
  | trans _ hD ih => exact CausalBefore.trans ih ⟨⟨hD.1.1.1, hD.1.2⟩, ⟨hD.2.1.1.1, hD.2.1.2⟩, hD.2.2⟩

/--
  **Theorem 5a — Per-Entity O(local) Frontier Isolation (Preserving SPEC-17):**
  When no cross-entity `after` edge leaves `ent` (`EntityCausalClosed E ent`), computing the
  trusted frontier for `ent` over the local slice `EntityPocket E ent` yields the EXACT same
  envelopes as computing over the entire store `E` and filtering to `ent`.
-/
theorem disjoint_entity_pocket_local (E : ESet) (ent : EntityId) (trust : EnvelopeTrust)
    (hClosed : EntityCausalClosed E ent) (e : SpineEnvelope) :
    Frontier (EntityPocket E ent) trust e ↔ (Frontier E trust e ∧ e.entity = ent) := by
  constructor
  · rintro ⟨⟨⟨hEe, hEnt⟩, hT⟩, hMaxLocal⟩
    refine ⟨⟨⟨hEe, hT⟩, ?_⟩, hEnt⟩
    rintro ⟨e', hBef⟩
    exact hMaxLocal ⟨e', (causalBefore_stays_in_entity hClosed trust hBef hEnt).1⟩
  · rintro ⟨⟨⟨hEe, hT⟩, hMaxGlobal⟩, hEnt⟩
    refine ⟨⟨⟨hEe, hEnt⟩, hT⟩, ?_⟩
    rintro ⟨e', hBefLocal⟩
    exact hMaxGlobal ⟨e', causalBefore_lift_entity trust hBefLocal⟩

/--
  **Theorem 5b — Cross-Entity Bridge Merges Two Pocket Worlds:**
  When a bridge envelope `bridge` references tips `eA` (in `entA`) and `eB` (in `entB`,
  `entA ≠ entB`) via `bridge.after := [eA.id, eB.id]`, both pockets become causally prior to
  `bridge` inside the merged store.
-/
theorem bridge_merges_pockets :
    ∃ (eA eB bridge : SpineEnvelope),
      eA.entity ≠ eB.entity ∧
      let E : ESet := fun e => e = eA ∨ e = eB ∨ e = bridge
      CausalBefore E eA bridge ∧ CausalBefore E eB bridge := by
  let eA : SpineEnvelope := {
    id := 1, entity := "entity:A", author := "alice", leafId := 10, after := [], clockTime := none
  }
  let eB : SpineEnvelope := {
    id := 2, entity := "entity:B", author := "bob", leafId := 20, after := [], clockTime := none
  }
  let bridge : SpineEnvelope := {
    id := 3, entity := "pocket:AB", author := "alice", leafId := 30, after := [1, 2], clockTime := none
  }
  refine ⟨eA, eB, bridge, by decide, ?_, ?_⟩
  · exact CausalBefore.step ⟨Or.inl rfl, Or.inr (Or.inr rfl), by simp [eA, bridge]⟩
  · exact CausalBefore.step ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), by simp [eB, bridge]⟩

/-! ### Part 4: Where Complexity Moves — Erasure Holes & Optional L5 Clock Anchors -/

/--
  **Theorem 6a (Complexity-Shift Counterexample) — Erasing an Intermediate Spine Node Resurrects Superseded Ancestors:**
  In a 3-step chain `c → b → a`, `a` is causally superseded by `c` (`CausalBefore E a c`, so
  `¬ Frontier E trust a`). If the intermediate *spine envelope* `b` is removed (leaving
  `E' = {a, c}`), `CausalBefore E' a c` becomes FALSE and `a` **resurrects into `Frontier E'`**!
  This proves why erasure must either keep the non-private spine intact (`payload_erasure_preserves_spine_order`)
  or compact/re-anchor direct ancestors before pruning spine nodes.
-/
theorem erasing_intermediate_spine_node_resurrects_ancestor :
    ∃ (a b c : SpineEnvelope),
      let E : ESet := fun e => e = a ∨ e = b ∨ e = c
      let E' : ESet := fun e => e = a ∨ e = c
      let trustAll : EnvelopeTrust := fun _ => True
      CausalBefore E a c ∧
      ¬ Frontier E trustAll a ∧
      ¬ CausalBefore E' a c ∧
      Frontier E' trustAll a ∧
      Frontier E' trustAll c := by
  let a : SpineEnvelope := {
    id := 1, entity := "doc:1", author := "alice", leafId := 10, after := [], clockTime := none
  }
  let b : SpineEnvelope := {
    id := 2, entity := "doc:1", author := "alice", leafId := 11, after := [1], clockTime := none
  }
  let c : SpineEnvelope := {
    id := 3, entity := "doc:1", author := "alice", leafId := 12, after := [2], clockTime := none
  }
  refine ⟨a, b, c, ?_, ?_, ?_, ?_, ?_⟩
  · -- CausalBefore E a c via b
    exact CausalBefore.trans
      (CausalBefore.step ⟨Or.inl rfl, Or.inr (Or.inl rfl), by simp [a, b]⟩)
      ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), by simp [b, c]⟩
  · -- a is NOT in Frontier E
    intro hF
    apply hF.2
    exact ⟨b, CausalBefore.step ⟨⟨Or.inl rfl, trivial⟩, ⟨Or.inr (Or.inl rfl), trivial⟩, by simp [a, b]⟩⟩
  · -- After erasing b, CausalBefore E' a c is FALSE
    intro hBef
    have hDir : ∃ x y, DirectAfter (fun e => e = a ∨ e = c) x y := by
      cases hBef with
      | step hD => exact ⟨_, _, hD⟩
      | trans _ hD => exact ⟨_, _, hD⟩
    rcases hDir with ⟨x, y, hx, hy, hIn⟩
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [a, c] at hIn
  · -- a RESURRECTS into Frontier E'
    refine ⟨⟨Or.inl rfl, trivial⟩, ?_⟩
    rintro ⟨e', hBef⟩
    have hDir : ∃ x y, DirectAfter (trustedSub (fun e => e = a ∨ e = c) (fun _ => True)) x y := by
      induction hBef with
      | step hD => exact ⟨_, _, hD⟩
      | trans _ hD _ => exact ⟨_, _, hD⟩
    rcases hDir with ⟨x, y, ⟨hx, _⟩, ⟨hy, _⟩, hIn⟩
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [a, c] at hIn
  · -- c is ALSO in Frontier E' (a and c now look concurrent!)
    refine ⟨⟨Or.inr rfl, trivial⟩, ?_⟩
    rintro ⟨e', hBef⟩
    have hDir : ∃ x y, DirectAfter (trustedSub (fun e => e = a ∨ e = c) (fun _ => True)) x y := by
      induction hBef with
      | step hD => exact ⟨_, _, hD⟩
      | trans _ hD _ => exact ⟨_, _, hD⟩
    rcases hDir with ⟨x, y, ⟨hx, _⟩, ⟨hy, _⟩, hIn⟩
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [a, c] at hIn

/-- Optional L5 external clock attestation (transparency log / TSA / blockchain anchor). -/
structure ClockAnchor where
  anchorKey : AuthorId
  targetId : DeltaId
  height : Nat
  deriving DecidableEq, Repr

/-- Earliest attested height for `e.id` under trusted `anchorKey` (optional L5 policy helper). -/
def anchorHeightOf (anchorKey : AuthorId) (anchors : List ClockAnchor) (id : DeltaId) : Option Nat :=
  (anchors.filter (fun a => a.anchorKey == anchorKey && a.targetId == id)).foldl
    (fun acc a => match acc with | none => some a.height | some h => some (min h a.height)) none

/--
  **Theorem 6b — Optional L5 Clock Anchor Breaks Concurrent Ties Without Taxing Offline Peers:**
  For two concurrent offline frontier tips `e₁`, `e₂` (neither causally precedes the other):
  - An offline reader (ignoring `anchors`) keeps BOTH in `Frontier`.
  - A policy that opts into an L5 `anchorKey` reads objective inclusion heights (`h₁ < h₂`),
    breaking the tie deterministically even when `e₁` and `e₂` have inverted or absent local clocks.
-/
theorem optional_clock_anchor_breaks_concurrent_tie :
    ∃ (e₁ e₂ : SpineEnvelope) (anchors : List ClockAnchor) (anchorKey : AuthorId) (h₁ h₂ : Nat),
      let E : ESet := fun e => e = e₁ ∨ e = e₂
      let trustAll : EnvelopeTrust := fun _ => True
      -- Offline frontier keeps both concurrent tips (with inverted local clocks)
      e₁.clockTime = some 500 ∧ e₂.clockTime = some 100 ∧
      Frontier E trustAll e₁ ∧ Frontier E trustAll e₂ ∧
      -- Optional L5 anchor supplies objective heights independent of local clocks
      anchorHeightOf anchorKey anchors e₁.id = some h₁ ∧
      anchorHeightOf anchorKey anchors e₂.id = some h₂ ∧
      h₁ < h₂ := by
  let e₁ : SpineEnvelope := {
    id := 1, entity := "doc:1", author := "alice", leafId := 10, after := [], clockTime := some 500
  }
  let e₂ : SpineEnvelope := {
    id := 2, entity := "doc:1", author := "bob", leafId := 20, after := [], clockTime := some 100
  }
  let anchors : List ClockAnchor := [
    { anchorKey := "anchor:log-1", targetId := 1, height := 1000 },
    { anchorKey := "anchor:log-1", targetId := 2, height := 1005 }
  ]
  refine ⟨e₁, e₂, anchors, "anchor:log-1", 1000, 1005, rfl, rfl, ?_, ?_, by decide, by decide, by omega⟩
  · refine ⟨⟨Or.inl rfl, trivial⟩, ?_⟩
    rintro ⟨_, hBef⟩
    have hDir : ∃ x y, DirectAfter (trustedSub (fun e => e = e₁ ∨ e = e₂) (fun _ => True)) x y := by
      induction hBef with
      | step hD => exact ⟨_, _, hD⟩
      | trans _ hD _ => exact ⟨_, _, hD⟩
    rcases hDir with ⟨_, y, _, ⟨hy, _⟩, hIn⟩
    rcases hy with rfl | rfl <;> simp [e₁, e₂] at hIn
  · refine ⟨⟨Or.inr rfl, trivial⟩, ?_⟩
    rintro ⟨_, hBef⟩
    have hDir : ∃ x y, DirectAfter (trustedSub (fun e => e = e₁ ∨ e = e₂) (fun _ => True)) x y := by
      induction hBef with
      | step hD => exact ⟨_, _, hD⟩
      | trans _ hD _ => exact ⟨_, _, hD⟩
    rcases hDir with ⟨_, y, _, ⟨hy, _⟩, hIn⟩
    rcases hy with rfl | rfl <;> simp [e₁, e₂] at hIn

end Rhizomatic.CausalSpine
