/-
  Rhizomatic Formal Kernel — L3 HyperSchemas, DAG Expansion Termination,
  `group` Consent, SPEC-9 Oriented-Slot Aliases & Governed Schema Isolation
  (SPEC-1 §2.3, SPEC-2 §4.4–§4.5, SPEC-3 §2–§6, SPEC-9 §2–§4, SPEC-17 §5)

  Machine-checked theorems (zero `sorry`, zero custom axioms, zero external dependencies):

  Part A — `group` Filing Consent & Unanchored `group(const)` (SPEC-1 §2.3, SPEC-2 §4.4):
  1. `contextless_pointer_excluded_from_byTargetContext` — backpointers are consent:
     contextless pointers (`ctx = none`) never grow a property under `group(byTargetContext)`,
     even though they still file under `group(byRole)`.
  2. `unanchored_groupConst_unsound` — counterexample proving why SPEC-17 forbids unanchored
     `group(const)` (a delta targeting `e₂ ≠ root` vanishes in `Scope D {root}`).

  Part B — L3 Schema DAG Expansion Termination & Static Depth Bound (SPEC-3 §3):
  3. `hview_depth_le_schema_rank` — for ANY acyclic `SchemaRegistry` and ANY (possibly cyclic!)
     delta list `D`, expansion terminates with `treeDepth (evalExpand reg D s root) ≤ reg.rank s`.
  4. `cyclic_data_terminates_under_dag_schema` — concrete 2-node data cycle
     (`person:keanu ↔ comic:brzrkr`) terminating cleanly with depth ≤ 1 under a 2-schema DAG.

  Part C — SPEC-9 `aliased` Oriented-Slot Closure & Unanchored Counterexample:
  5. `alias_preserves_slot_orientation` — distinct slots of the same concept
     (`employment#worker` vs. `employment#org`) never cross-contaminate.
  6. `untrusted_mapping_and_negation_ignored` — deltas failing `trust` have zero effect on
     `aliasClosure`.
  7. `aliased_breaks_anchored_scope` — counterexample proving why SPEC-17 MUST reject
     `aliased` as unanchored (`Scope D {root}` misses mapping deltas anchored at `concept:slot`).

  Part D — SPEC-3 §5.1–§5.2 Governed Schema Definition & Lens Binding Isolation:
  8. `governed_schema_immune_to_unselected_negation` — pre-slicing by selected authors &
     validity before `mask(drop)` guarantees unselected authors' negations can never suppress
     selected schema definitions or lens bindings.
-/

import Rhizomatic.Core
import Rhizomatic.GovernedNegation

namespace Rhizomatic.SchemaL3

open Rhizomatic.Core
open Rhizomatic.GovernedNegation

/-! ### Part A: `group` Backpointer Consent & Contextless Exclusion (SPEC-1 §2.3, SPEC-2 §4.4) -/

/-- `group(byTargetContext, D) @ root`: delta `d` files under `prop` iff it has a pointer targeting `root` with `context = some prop`. -/
def groupByTargetContext (root : EntityId) (D : DSet) (prop : Context) (d : Delta) : Prop :=
  D d ∧ ∃ p ∈ d.pointers, p.target = Target.entity root (some prop)

/-- `group(byRole, D) @ root`: delta `d` files under `r` iff it has a pointer with role `r` targeting `root` (with or without context). -/
def groupByRole (root : EntityId) (D : DSet) (r : Role) (d : Delta) : Prop :=
  D d ∧ ∃ p ∈ d.pointers, p.role = r ∧ ∃ ctx, p.target = Target.entity root ctx

/-- `group(const(s), D) @ root`: every delta in `D` files under `s`, no root pointer required. -/
def groupConst (D : DSet) (d : Delta) : Prop :=
  D d

/--
  **Theorem 1 — Backpointer Consent (`contextless_pointer_excluded_from_byTargetContext`):**
  If a delta `d ∈ D` points at `root` only WITHOUT a `context` (`ctx = none`), then `d`
  NEVER appears in ANY property of `group(byTargetContext, D) @ root` — while it DOES
  still appear under `group(byRole, D) @ root`.
-/
theorem contextless_pointer_excluded_from_byTargetContext (root : EntityId) (D : DSet) (d : Delta)
    (hDd : D d) (r : Role)
    (hHasRolePtr : ⟨r, Target.entity root none⟩ ∈ d.pointers)
    (hNoContext : ∀ p ∈ d.pointers, ∀ c, p.target ≠ Target.entity root (some c)) :
    (∀ prop, ¬ groupByTargetContext root D prop d) ∧ groupByRole root D r d := by
  constructor
  · intro prop ⟨_, p, hp, hT⟩
    exact hNoContext p hp prop hT
  · exact ⟨hDd, ⟨r, Target.entity root none⟩, hHasRolePtr, rfl, none, rfl⟩

/--
  **Theorem 2 (Counterexample) — Unanchored `group(const)` Diverges Under `Scope D {root}`:**
  Justifies SPEC-17 §5's rule rejecting unanchored `group(const)`: a delta pointing to
  `other ≠ root` is included in `groupConst D` but absent from `groupConst (Scope D {root})`.
-/
theorem unanchored_groupConst_unsound :
    ∃ (D : DSet) (root : EntityId),
      groupConst (Scope D (fun e => e = root)) ≠ groupConst D := by
  let dOther : Delta := {
    id := 1, author := "alice", timestamp := 10
    pointers := [⟨"subject", Target.entity "entity:other" (some "note")⟩]
  }
  let D : DSet := fun d => d = dOther
  refine ⟨D, "entity:root", ?_⟩
  intro hEq
  have hInD : groupConst D dOther := rfl
  have hInS : groupConst (Scope D (fun e => e = "entity:root")) dOther := hEq.symm ▸ hInD
  cases hInS with
  | base _ hTgt =>
    rcases hTgt with ⟨p, hp, e, ctx, hP, hE⟩
    simp [dOther] at hp
    rw [hp] at hP
    cases hP
    simp at hE
  | neg _ _ hDir =>
    simp [directNegates, dOther] at hDir

/-! ### Part B: L3 Schema DAG Expansion Termination & Static Depth Bound (SPEC-3 §3) -/

abbrev SchemaId := String

/-- A schema expansion rule: expand pointers with `role` using child schema `childSchema`. -/
structure ExpandRule where
  role : Role
  childSchema : SchemaId
  deriving DecidableEq, Repr

/--
  An acyclic L3 Schema Registry (SPEC-3 §3):
  Every `SchemaId` has a list of `ExpandRule`s and a statically checkable DAG `rank` such
  that every referenced child schema has strictly smaller rank (`rank child < rank parent`).
-/
structure SchemaRegistry where
  rules : SchemaId → List ExpandRule
  rank : SchemaId → Nat
  dag_acyclic : ∀ s r, r ∈ rules s → rank r.childSchema < rank s

/-- Nested HyperView tree produced by `expand`. -/
inductive HViewTree where
  | node (root : EntityId) (children : List HViewTree)
  deriving Repr

/-- Depth of an `HViewTree` (`0` for a leaf node with no expanded children). -/
def treeDepth : HViewTree → Nat
  | .node _ cs =>
    match cs with
    | [] => 0
    | _ => 1 + listMaxDepth cs
where
  listMaxDepth : List HViewTree → Nat
    | [] => 0
    | t :: rest => max (treeDepth t) (listMaxDepth rest)

/-- Extract child entity IDs reachable from `root` via pointers matching `role` in `D`. -/
def childTargets (D : List Delta) (root : EntityId) (role : Role) : List EntityId :=
  D.flatMap fun d =>
    if d.pointers.any (fun p => match p.target with | Target.entity e _ => e == root | _ => false) then
      d.pointers.filterMap fun p =>
        if p.role == role then
          match p.target with
          | Target.entity e _ => some e
          | _ => none
        else none
    else []

/--
  Well-founded recursive expansion over an acyclic `SchemaRegistry` and an ARBITRARY
  (possibly cyclic!) delta list `D`: terminates unconditionally by induction on `reg.rank s`.
-/
def evalExpand (reg : SchemaRegistry) (D : List Delta) (s : SchemaId) (root : EntityId) :
    HViewTree :=
  let expandedChildren :=
    (reg.rules s).attach.flatMap fun ⟨rule, hMem⟩ =>
      have _hDec : reg.rank rule.childSchema < reg.rank s := reg.dag_acyclic s rule hMem
      (childTargets D root rule.role).map (evalExpand reg D rule.childSchema)
  .node root expandedChildren
termination_by reg.rank s

private theorem listMaxDepth_le_of_all (B : Nat) :
    ∀ ts : List HViewTree, (∀ t ∈ ts, treeDepth t ≤ B) → treeDepth.listMaxDepth ts ≤ B
  | [], _ => Nat.zero_le B
  | t :: rest, hAll => by
    simp only [treeDepth.listMaxDepth]
    have ht : treeDepth t ≤ B := hAll t (by simp)
    have hRest : treeDepth.listMaxDepth rest ≤ B :=
      listMaxDepth_le_of_all B rest (fun x hx => hAll x (by simp [hx]))
    omega

/--
  **Theorem 3 — SPEC-3 §3 Static Depth Bound (`hview_depth_le_schema_rank`):**
  For ANY acyclic `SchemaRegistry`, ANY (possibly cyclic!) data `D`, ANY schema `s`, and
  ANY root entity `root`, expansion terminates and `treeDepth (evalExpand reg D s root) ≤ reg.rank s`.
-/
theorem hview_depth_le_schema_rank (reg : SchemaRegistry) (D : List Delta)
    (s : SchemaId) (root : EntityId) :
    treeDepth (evalExpand reg D s root) ≤ reg.rank s := by
  unfold evalExpand
  simp only [treeDepth]
  let cs := (reg.rules s).attach.flatMap fun ⟨rule, _⟩ =>
    (childTargets D root rule.role).map (evalExpand reg D rule.childSchema)
  change (match cs with | [] => 0 | _ => 1 + treeDepth.listMaxDepth cs) ≤ reg.rank s
  cases hCs : cs with
  | nil => exact Nat.zero_le _
  | cons hd tl =>
    have hHeadMem : hd ∈ cs := by rw [hCs]; exact List.mem_cons_self
    have hRankPos : 0 < reg.rank s := by
      simp only [cs, List.mem_flatMap, List.mem_map, List.mem_attach] at hHeadMem
      rcases hHeadMem with ⟨⟨rule, hRuleMem⟩, _, _, _, _⟩
      have hLt := reg.dag_acyclic s rule hRuleMem
      omega
    have hAll : ∀ t ∈ hd :: tl, treeDepth t ≤ reg.rank s - 1 := by
      intro t ht
      rw [← hCs] at ht
      simp only [cs, List.mem_flatMap, List.mem_map, List.mem_attach] at ht
      rcases ht with ⟨⟨rule, hRuleMem⟩, _, childRoot, _, rfl⟩
      have hLt : reg.rank rule.childSchema < reg.rank s := reg.dag_acyclic s rule hRuleMem
      have hIH : treeDepth (evalExpand reg D rule.childSchema childRoot) ≤ reg.rank rule.childSchema :=
        hview_depth_le_schema_rank reg D rule.childSchema childRoot
      dsimp only
      omega
    have hMax := listMaxDepth_le_of_all (reg.rank s - 1) (hd :: tl) hAll
    dsimp only
    omega
termination_by reg.rank s

/--
  **Theorem 4 — Cyclic Data Terminates Cleanly Under Acyclic Schema DAG (SPEC-3 §3):**
  Concrete 2-node data cycle (`person:keanu ↔ comic:brzrkr`) evaluated under a 2-schema DAG
  (`PersonSchema → ComicLeafSchema`) terminates with `treeDepth ≤ 1`.
-/
theorem cyclic_data_terminates_under_dag_schema :
    ∃ (reg : SchemaRegistry) (D : List Delta),
      ("comic:brzrkr" ∈ childTargets D "person:keanu" "created") ∧
      ("person:keanu" ∈ childTargets D "comic:brzrkr" "creator") ∧
      treeDepth (evalExpand reg D "PersonSchema" "person:keanu") ≤ 1 := by
  let dCycle : Delta := {
    id := 1, author := "alice", timestamp := 10
    pointers := [
      ⟨"creator", Target.entity "person:keanu" (some "works")⟩,
      ⟨"created", Target.entity "comic:brzrkr" (some "creators")⟩
    ]
  }
  let reg : SchemaRegistry := {
    rules := fun s =>
      if s == "PersonSchema" then [{ role := "created", childSchema := "ComicLeaf" }] else []
    rank := fun s => if s == "PersonSchema" then 1 else 0
    dag_acyclic := by
      intro s r hr
      by_cases hS : s = "PersonSchema"
      · subst hS
        simp at hr
        subst hr
        simp
      · have hBeq : (s == "PersonSchema") = false := beq_false_of_ne hS
        simp [hBeq] at hr
  }
  refine ⟨reg, [dCycle], ?_, ?_, ?_⟩
  · simp [childTargets, dCycle]
  · simp [childTargets, dCycle]
  · exact hview_depth_le_schema_rank reg [dCycle] "PersonSchema" "person:keanu"

/-! ### Part C: SPEC-9 `aliased` Oriented-Slot Closure & Unanchored Counterexample -/

/-- A mapping delta asserts `(fragment, slot)` (SPEC-9 §3). -/
def assertsMapping (d : Delta) (frag : String) (slot : EntityId) : Prop :=
  ⟨"rhizomatic.alias.fragment", Target.prim frag⟩ ∈ d.pointers ∧
  ∃ ctx, ⟨"rhizomatic.alias.slot", Target.entity slot ctx⟩ ∈ d.pointers

/-- A slot declaration delta asserts `slot` belongs to `concept` (SPEC-9 §2). -/
def assertsSlotOf (d : Delta) (slot concept : EntityId) : Prop :=
  (∃ ctx₁, ⟨"rhizomatic.alias.slot", Target.entity slot ctx₁⟩ ∈ d.pointers) ∧
  (∃ ctx₂, ⟨"rhizomatic.alias.concept", Target.entity concept ctx₂⟩ ∈ d.pointers)

/--
  SPEC-9 §4.1 `aliased(name, via?, trust?)` closure over ambient `(D, bc)`:
  1. Restrict `D` to `T = select trust D`.
  2. Compute survivors `S = maskDrop T` (negation chains walked strictly inside `T`).
  3. Collect surviving `(frag, slot)` mappings (optionally restricted to slots declared in `via`).
  4. Fragment `f` is in the closure of `name` iff `f = name` or `f` and `name` share a slot `s`.
-/
def aliasClosure (D : DSet) (bc : BoundedCausal D) (trust : Pred)
    (via : Option EntityId) (name : String) (frag : String) : Prop :=
  let T : DSet := select trust D
  let bcT : BoundedCausal T := boundedCausalOfSubset bc (fun _ h => h.1)
  let S : DSet := maskDrop T bcT
  frag = name ∨
    ∃ slot : EntityId,
      (∀ c, via = some c → ∃ sd, S sd ∧ assertsSlotOf sd slot c) ∧
      (∃ d₁, S d₁ ∧ assertsMapping d₁ name slot) ∧
      (∃ d₂, S d₂ ∧ assertsMapping d₂ frag slot)

/--
  **Theorem 5 — SPEC-9 Oriented-Slot Separation (`alias_preserves_slot_orientation`):**
  Fragments mapped to DIFFERENT slots of the same concept (`"employer" → employment#worker`,
  `"staff" → employment#org`) NEVER alias each other!
-/
theorem alias_preserves_slot_orientation :
    ∃ (D : DSet) (bc : BoundedCausal D),
      ¬ aliasClosure D bc (fun _ => True) (some "concept:employment") "employer" "staff" := by
  let sd1 : Delta := {
    id := 1, author := "curator", timestamp := 10
    pointers := [
      ⟨"rhizomatic.alias.slot", Target.entity "concept:employment#worker" none⟩,
      ⟨"rhizomatic.alias.concept", Target.entity "concept:employment" none⟩
    ]
  }
  let sd2 : Delta := {
    id := 2, author := "curator", timestamp := 10
    pointers := [
      ⟨"rhizomatic.alias.slot", Target.entity "concept:employment#org" none⟩,
      ⟨"rhizomatic.alias.concept", Target.entity "concept:employment" none⟩
    ]
  }
  let m1 : Delta := {
    id := 3, author := "curator", timestamp := 20
    pointers := [
      ⟨"rhizomatic.alias.fragment", Target.prim "employer"⟩,
      ⟨"rhizomatic.alias.slot", Target.entity "concept:employment#worker" (some "rhizomatic.alias.mappings")⟩
    ]
  }
  let m2 : Delta := {
    id := 4, author := "curator", timestamp := 20
    pointers := [
      ⟨"rhizomatic.alias.fragment", Target.prim "staff"⟩,
      ⟨"rhizomatic.alias.slot", Target.entity "concept:employment#org" (some "rhizomatic.alias.mappings")⟩
    ]
  }
  let D : DSet := fun d => d = sd1 ∨ d = sd2 ∨ d = m1 ∨ d = m2
  have bc : BoundedCausal D := {
    bound := 4
    id_le_bound := by intro d h; rcases h with rfl | rfl | rfl | rfl <;> simp [sd1, sd2, m1, m2]
    causal_acyclic := by
      intro n _ hn hNeg
      rcases hn with rfl | rfl | rfl | rfl <;> simp [directNegates, sd1, sd2, m1, m2] at hNeg
  }
  refine ⟨D, bc, ?_⟩
  rintro (hEq | ⟨slot, _, ⟨d₁, hSd1, hMap1⟩, ⟨d₂, hSd2, hMap2⟩⟩)
  · simp at hEq
  · have hSlot1 : slot = "concept:employment#worker" := by
      rcases hSd1.1.1 with rfl | rfl | rfl | rfl <;>
        simp [assertsMapping, sd1, sd2, m1, m2] at hMap1
      exact hMap1
    have hSlot2 : slot = "concept:employment#org" := by
      rcases hSd2.1.1 with rfl | rfl | rfl | rfl <;>
        simp [assertsMapping, sd1, sd2, m1, m2] at hMap2
      exact hMap2
    rw [hSlot1] at hSlot2
    simp at hSlot2

/--
  **Theorem 6 — Untrusted Mappings & Negations Have Zero Effect on `aliasClosure` (SPEC-9 §4.1):**
  If a delta `u` fails `trust`, adding `u` to `D` never changes `select trust D`, so
  `aliasClosure` is completely immune to untrusted mappings and untrusted negations.
-/
theorem untrusted_mapping_and_negation_ignored (D : DSet)
    (trust : Pred) (u : Delta) (hUntrusted : ¬ trust u) :
    select trust (fun d => D d ∨ d = u) = select trust D := by
  funext d; apply propext
  constructor
  · rintro ⟨hD | rfl, hT⟩
    · exact ⟨hD, hT⟩
    · exact False.elim (hUntrusted hT)
  · rintro ⟨hD, hT⟩
    exact ⟨Or.inl hD, hT⟩

/--
  **Theorem 7 (Counterexample) — Why SPEC-17 Must Reject `aliased` as Unanchored:**
  A mapping delta binding `"note"` and `"summary"` points to `concept:topic#note`, NOT to
  `root = "topic:bootstrap"`. Therefore `Scope D {root}` omits the mapping delta, so
  `aliasClosure` over `Scope D {root}` misses `"summary"` while `aliasClosure` over `D` includes it!
-/
theorem aliased_breaks_anchored_scope :
    ∃ (D : DSet) (bcD : BoundedCausal D) (root : EntityId),
      let hClosed := scope_negation_closed D (fun e => e = root)
      let bcS := boundedCausalOfSubset bcD hClosed.1
      aliasClosure D bcD (fun _ => True) none "note" "summary" ∧
      ¬ aliasClosure (Scope D (fun e => e = root)) bcS (fun _ => True) none "note" "summary" := by
  let mNote : Delta := {
    id := 1, author := "curator", timestamp := 10
    pointers := [
      ⟨"rhizomatic.alias.fragment", Target.prim "note"⟩,
      ⟨"rhizomatic.alias.slot", Target.entity "concept:topic#note" (some "rhizomatic.alias.mappings")⟩
    ]
  }
  let mSummary : Delta := {
    id := 2, author := "curator", timestamp := 10
    pointers := [
      ⟨"rhizomatic.alias.fragment", Target.prim "summary"⟩,
      ⟨"rhizomatic.alias.slot", Target.entity "concept:topic#note" (some "rhizomatic.alias.mappings")⟩
    ]
  }
  let D : DSet := fun d => d = mNote ∨ d = mSummary
  have bcD : BoundedCausal D := {
    bound := 2
    id_le_bound := by intro d h; rcases h with rfl | rfl <;> simp [mNote, mSummary]
    causal_acyclic := by
      intro n _ hn hNeg; rcases hn with rfl | rfl <;> simp [directNegates, mNote, mSummary] at hNeg
  }
  refine ⟨D, bcD, "topic:bootstrap", ?_, ?_⟩
  · right
    refine ⟨"concept:topic#note", ?_, ?_, ?_⟩
    · intro _ h; cases h
    · refine ⟨mNote, ⟨⟨Or.inl rfl, trivial⟩, ?_⟩, by simp [assertsMapping, mNote]⟩
      rw [negated_iff]
      rintro ⟨n, ⟨hDn, _⟩, hDir, _⟩
      rcases hDn with rfl | rfl <;> simp [directNegates, mNote, mSummary] at hDir
    · refine ⟨mSummary, ⟨⟨Or.inr rfl, trivial⟩, ?_⟩, by simp [assertsMapping, mSummary]⟩
      rw [negated_iff]
      rintro ⟨n, ⟨hDn, _⟩, hDir, _⟩
      rcases hDn with rfl | rfl <;> simp [directNegates, mNote, mSummary] at hDir
  · rintro (hEq | ⟨_, _, ⟨d₁, hSd1, _⟩, _⟩)
    · simp at hEq
    · cases hSd1.1.1 with
      | base hDd1 hTgt =>
        rcases hTgt with ⟨p, hp, e, ctx, hP, hE⟩
        rcases hDd1 with rfl | rfl <;>
          simp [mNote, mSummary] at hp <;>
          rcases hp with rfl | rfl <;>
          cases hP <;>
          simp at hE
      | neg _ hDn hDir =>
        rcases hDn with rfl | rfl <;> simp [directNegates, mNote, mSummary] at hDir

/-! ### Part D: SPEC-3 §5.1–§5.2 — Governed Schema Definition & Lens Binding Isolation -/

/--
  SPEC-3 §5.1 governed slice: retain only deltas by `selectedAuthors` valid at `now` BEFORE
  applying `mask(drop)`.
-/
def governedSlice (D : DSet) (now : Nat) (winOf : Delta → ValidityWindow)
    (selectedAuthors : AuthorId → Prop) : DSet :=
  fun d => D d ∧ selectedAuthors d.author ∧ validAt now (winOf d)

/--
  **Theorem 8 — SPEC-3 §5.1–§5.2 Governed Schema & Lens Binding Isolation:**
  A valid definition or named lens binding `defDelta` authored by a selected author
  (`selectedAuthors defDelta.author`) can NEVER be suppressed by negations from unselected
  authors (if every held direct negator of `defDelta` is by an unselected author, `defDelta`
  survives `maskDrop` over `governedSlice`).
-/
theorem governed_schema_immune_to_unselected_negation {D : DSet} (bcD : BoundedCausal D)
    (now : Nat) (winOf : Delta → ValidityWindow) (selectedAuthors : AuthorId → Prop)
    (defDelta : Delta)
    (hInD : D defDelta)
    (hSel : selectedAuthors defDelta.author)
    (hVal : validAt now (winOf defDelta))
    (hOnlyUnselectedNeg : ∀ n, D n → directNegates n defDelta → ¬ selectedAuthors n.author) :
    let G := governedSlice D now winOf selectedAuthors
    let bcG := boundedCausalOfSubset bcD (fun _ h => h.1)
    maskDrop G bcG defDelta := by
  intro G bcG
  refine ⟨⟨hInD, hSel, hVal⟩, ?_⟩
  rw [negated_iff bcG defDelta]
  rintro ⟨n, ⟨hDn, hSelN, _⟩, hDir, _⟩
  exact hOnlyUnselectedNeg n hDn hDir hSelN

end Rhizomatic.SchemaL3
