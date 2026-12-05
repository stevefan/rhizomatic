# Rhizomatic — Lean 4 Formal Model (`formal/`)

A zero-dependency, zero-`sorry` Lean 4 formalization of a model of Rhizomatic's core invariants
(CRDT delta sets, governed negation, L2 operator algebra, L3 DAG schema expansion, SPEC-5 resolution
ordering, admission/replay non-interference, and SPEC-21 local algebra push-down & closure).

> **Scope:** These are machine-checked theorems about an idealized **model** of the specifications,
> not proofs about the TypeScript or Rust implementations.

## Model Simplifications & Omissions

All modules share the following modelling assumptions and omissions:

- **Causal rank (`BoundedCausal` / `BoundedDeltaRef`):** Real delta IDs are opaque content hashes
  and carry no numeric order (`spec/01-delta.md:108`). On a finite store, acyclicity of `DeltaRef`
  pointers induces a finite topological rank; the model assumes such a bounded rank directly by
  taking `DeltaId := Nat` with `d.id ≤ bound` and `targetId < refDelta.id` (`bound` bounds
  numeric IDs, not store cardinality).
- **Extensional sets & record identity (`DSet := Delta → Prop`):** Delta sets are modelled
  extensionally without wire encoding, CBOR canonicalization, signatures, or physical storage
  layouts. Set membership uses whole-record identity rather than deduplicating or intersecting by
  `Delta.id` (`spec/01-delta.md:335`, `spec/02-operators.md:174`); unique IDs per store are
  assumed where needed and stated explicitly in `Resolution.pickBest_perm_invariant`.
- **Validity windows (`ValidityWindow`, `now : Nat`):** `GovernedNegation.lean` models `validFrom`,
  `validUntil`, and `now` as `Nat` (so `validUntil > validFrom` is not enforced structurally,
  unlike `spec/01-delta.md:67`, which allows finite IEEE-754 numbers including negatives and
  requires `validUntil > validFrom`).
- **L2 (`AlgebraL2.lean`):** `mask(annotate)`, `match`/`ValMatch`, and the `role(r)` extract
  (`spec/02-operators.md:104-107,178`) are not modelled. `difference` was removed in SPEC-2 E24
  (PR #203). `anchored_pure_term_sound` covers reflection-free `PureTerm`s (not `inView`).
- **L3 (`SchemaL3.lean`):** Part C models `spec/09-alias.PROPOSAL.md` (**PROPOSAL**). Part A's
  `unanchored_groupConst_unsound` documents the counterexample motivating SPEC-2 E25 (PR #204,
  which removed `group(const)`).
- **L5 (`Resolution.lean`):** `byPred` and `byValidFrom` (`spec/05-resolution.md:70`) are not
  modelled. `Order.chain` takes `List Order` (allowing `chain []`, which falls through to
  `lexById`, whereas `spec/05-resolution.md:120` requires non-empty chains).
- **Admission (`Admission.lean`):** Part A models pure-function output factoring only (not full
  SPEC-7 §4 replay verification of `derived.from`, claim rebuild, content address, or signature).
  Part B models `spec/06-peer-admission.PROPOSAL.md` (**PROPOSAL**).
- **Local Algebra (`LocalAlgebra.lean`):** Models the SPEC-21 **PROPOSAL** on
  [PR #205](https://github.com/bombadil-labs/rhizomatic/pull/205) (`spec/21-local-algebra.PROPOSAL.md`,
  not yet on `main`). `HVEntry` trees are depth-indexed by `bound + 1` (sufficient by `BoundedDeltaRef`).

## Build & Axiom Verification

```bash
cd formal
lake build
lake env lean -DwarningAsError=true CheckAxioms.lean
```

Builds in a few seconds using only Lean 4's standard library (`leanprover/lean4:v4.36.0`, no Mathlib).
CI runs these two steps in the `lean` job of `.github/workflows/ci.yml`. Each step exits non-zero on a failure.

### What a green job claims

1. **Every file is checked.** The model is one library, `Rhizomatic`.
   [`CheckAxioms.lean`](CheckAxioms.lean) lists every `.lean` file under `formal/`, at any depth.
   It skips the build directory `.lake`.
   Each file must be `Rhizomatic.lean`, a file under `Rhizomatic/`, or the audit script itself.
   The script refuses any other file by name, and states this rule.
   So a file beside `Rhizomatic.lean`, a new directory and a second library are refused.
   It maps each allowed file to its module name.
   It fails, and names the file, when that module is not one that `import Rhizomatic` loaded.
   The script finds `formal/` from its own path, not from the working directory.
   It ignores a file whose extension is not lowercase `.lean`. Lake cannot load such a file.
2. **The build refuses each `sorry` that gives a warning.** [`lakefile.toml`](lakefile.toml) sets `warningAsError = true` for the package.
   So `lake build` fails on every warning, such as a `sorry` or a linter warning.
   A failed module stores no `.olean` file, so a second build with a warm cache fails again.
   CI runs the audit script with `-DwarningAsError=true` too, so a `sorry` in the script fails.
3. **Every stored declaration of a model module has no `sorryAx` and no custom axiom.**
   A model module is a loaded module whose first name component is `Rhizomatic`.
   Check 1 makes this selection complete: no other file under `formal/` can be a module.
   No toolchain module has a name that starts with `Rhizomatic`.
   The script reads each declaration of those modules, also `private` ones.
   It also reads every declaration of the script itself that comes before its audit command.
   It refuses an `axiom` declaration directly, without `collectAxioms`.
   It runs `Lean.collectAxioms` on each other declaration.
   It refuses a result that holds `sorryAx` or any axiom outside `propext`, `Quot.sound` and `Classical.choice`.

Every theorem depends only on the standard Lean axioms `propext`, `Quot.sound` and `Classical.choice`.

### Limits

Each limit below was tested on the model at the time of writing.

- An anonymous `example` or a `#check` stores no declaration. The audit cannot read its axioms.
  For example, `example : 1 + 1 = 2 := by native_decide` passes. The same proof as a named `theorem` fails.
- `#check (by sorry : False)` passes. It gives no warning and stores no declaration.
- An explicit `set_option warningAsError false` or `set_option warn.sorry false` lets an anonymous `sorry` pass.
  A named declaration with a `sorry` still fails the audit under either option.
- A declaration that is added to the audit script after its audit command is not audited.
- `lakefile.toml` and `lake-manifest.json` are part of the checker.
  A change that points a library at sources outside `formal/` needs a human review.
  A change that adds a dependency needs a human review too.

## Modules & Machine-Checked Theorems

### 1. [`Rhizomatic/Core.lean`](Rhizomatic/Core.lean) *(SPEC-1, SPEC-2, SPEC-17)*
- `union_comm`, `union_assoc`, `union_idem` — grow-only set CRDT laws (`spec/01-delta.md:335`).
- `select_union`, `select_comp` — pointwise selection laws (`spec/02-operators.md:164`).
- `negated_iff`, `negated_reinstatement` — well-founded negation fixpoint and even-chain
  reinstatement under `BoundedCausal` (`spec/02-operators.md:178`, supporting issue #169).
- `closure_lemma` — **SPEC-17 §4 Closure Lemma** (`spec/17-anchored-reads.PROPOSAL.md:73`): for any
  negation-closed `S ⊆ D` and `x ∈ S`, `negated S x ↔ negated D x`.
- `anchored_maskDrop_sound` — anchored `mask(drop)` read soundness (single-operator special case of
  SPEC-17 §6, `spec/17-anchored-reads.PROPOSAL.md:104`; see `AlgebraL2.anchored_pure_term_sound` for
  the DSet-fragment theorem).
- `naive_entity_lens_unsound` — counterexample supporting issue #156: entity-only selection without
  negation closure drops retractions and diverges from full-store evaluation.

### 2. [`Rhizomatic/GovernedNegation.lean`](Rhizomatic/GovernedNegation.lean) *(SPEC-1, SPEC-2, SPEC-4, SPEC-17)*
- `govNegated_iff`, `missing_target_not_negated` — well-founded fixpoint for governed,
  validity-windowed (`[validFrom, validUntil)`) negation under suppression rule
  `rule : Delta → Delta → Prop`, requiring the target to be held in `D` (`spec/02-operators.md:178,286`,
  `spec/04-reactor.md:68-72`).
- `expired_negation_never_suppresses`, `expired_target_still_negatable` — an invalid/expired
  negation never suppresses its target, while an expired historical held target remains negatable
  (`spec/04-reactor.md:68-72`).
- `outsider_negation_never_suppresses` — under `selfRetractOnly` or any rule `rule`, unpermitted
  negations cannot suppress `d`.
- `governed_closure_lemma` — SPEC-17 §4 Closure Lemma (`spec/17-anchored-reads.PROPOSAL.md:73`)
  generalized to arbitrary suppression rules and validity windows at any `now`.

### 3. [`Rhizomatic/AlgebraL2.lean`](Rhizomatic/AlgebraL2.lean) *(SPEC-2, SPEC-17)*
- `subsumes_refl`, `subsumes_sound` — reflexive, sound syntactic predicate implication check
  (`Pred₁ ⊑ Pred₂`, `spec/02-operators.md:40`; never under-matches; not a complete decision
  procedure).
- `select_inter`, `select_strat_comp` — safe optimizer pushdowns (`spec/02-operators.md:99-101,164,260`).
- `maskDrop_union_not_distributive`, `local_inView_breaks_select_comp` — counterexamples showing
  pushing `mask(drop)` into `union` is unsound (`spec/02-operators.md:178`) and evaluating an
  actual `StratPred.spInView` locally on the operand breaks `select` composition
  (`spec/02-operators.md:99-101`).
- `unstratified_inView_no_fixpoint` — liar-paradox proof ruling out self-referential negative
  reflection (acyclic multi-level stratification has no liar paradox; depth 1 in
  `spec/02-operators.md:110-117` is a separate architectural choice).
- `InViewRootTerm` & `StratPred.spInView` — restricts the `inView` sub-term root to the SPEC-2
  §3.1 allowlist (`input | select | union | mask`, `spec/02-operators.md:95-98`) while allowing any
  `PureTerm` underneath, with independent candidate (`candField`) and extracted (`ex`) facets
  (`spec/02-operators.md:108`).
- `evalPureTerm_negation_closed_agree`, `anchored_pure_term_sound` — **DSet-Fragment SPEC-17 §6
  Anchored Soundness** (`spec/17-anchored-reads.PROPOSAL.md:73,104`) across the 6 modelled DSet
  operators (`input`, `select`, `union`, `intersect`, `mask(drop)`, `mask(trust)`; `mask(annotate)`,
  `group`, and `expand` are outside this fragment).

### 4. [`Rhizomatic/SchemaL3.lean`](Rhizomatic/SchemaL3.lean) *(SPEC-1, SPEC-2, SPEC-3, SPEC-9 PROPOSAL, SPEC-17)*
- `contextless_pointer_excluded_from_byTargetContext` — backpointer consent (`ctx = none` excluded
  from `group(byTargetContext)`, retained by `group(byRole)`, `spec/01-delta.md:75`,
  `spec/02-operators.md:203`).
- `unanchored_groupConst_unsound` — counterexample motivating SPEC-2 E25 (PR #204, removing
  `group(const)`).
- `hview_depth_le_schema_rank`, `cyclic_data_terminates_under_dag_schema` — termination and static
  depth bound `treeDepth ≤ reg.rank s` (with exact `treeDepth = 1` witness) on cyclic data graphs
  under an acyclic schema DAG (`spec/03-schema.md:58`).
- `alias_preserves_slot_orientation`, `alias_distinct_slots_populated_example`,
  `untrusted_mapping_and_negation_ignored`, `aliased_breaks_anchored_scope` — **SPEC-9 (PROPOSAL,
  `spec/09-alias.PROPOSAL.md:28-159`)** universal oriented-slot separation (requiring SPEC-9 §2's
  exact contexts `rhizomatic.alias.concept` / `rhizomatic.alias.slots`), populated two-slot
  witness, direct `aliasClosure` immunity to untrusted mappings/negations, and unanchored scope
  counterexample (`spec/17-anchored-reads.PROPOSAL.md:85`).
- `governed_schema_immune_to_unselected_negation` — author-governed schema and lens binding
  isolation (`spec/03-schema.md:117-158`).

### 5. [`Rhizomatic/Resolution.lean`](Rhizomatic/Resolution.lean) *(SPEC-5)*
- `cmpResolved_trichotomy`, `cmpResolved_irrefl`, `cmpResolved_antisymm`, `cmpResolved_trans` —
  every modelled SPEC-5 §3 `Order` (`byTimestampDesc`, `byTimestampAsc`, `byAuthorRank`, `chain`,
  `lexById`) finished by structural `lexById` forms a strict total order on unique-ID deltas
  (`spec/05-resolution.md:70`).
- `pickBest_perm_invariant` — `pickBest o xs = pickBest o ys` for any two lists containing the same
  unique-ID deltas in any order (`spec/05-resolution.md:18,131`).
- `omitting_lexById_breaks_determinism` — counterexample showing omitting `lexById` breaks
  permutation invariance on equal-timestamp claims.

### 6. [`Rhizomatic/Admission.lean`](Rhizomatic/Admission.lean) *(SPEC-7, SPEC-6 vNext PROPOSAL)*
- `output_factors_iff_noninterfering`, `reading_name_breaks_noninterference` — a pure derivation
  function's output factors through `(fnHash, binding root, input HyperView canonical bytes)` iff
  non-interfering (`spec/07-derivation.md:49`, supporting issue #182; full SPEC-7 §4 replay also
  verifies `derived.from`, claim rebuild, content address, and signature, outside this model).
- `nonprovisional_blocks_unadmitted_grant`, `provisional_admission_unsound` — **SPEC-6 vNext §2
  (PROPOSAL, `spec/06-peer-admission.PROPOSAL.md:44`)** non-provisional batch admission safety and
  provisional-admission counterexample (where an unadmitted rogue grant fails `guard preAdmitted`
  yet authorizes a dependent delta when provisionally admitted).

### 7. [`Rhizomatic/LocalAlgebra.lean`](Rhizomatic/LocalAlgebra.lean) *(SPEC-21 PROPOSAL on [PR #205](https://github.com/bombadil-labs/rhizomatic/pull/205), Issue #202)*
Covers the three initial SPEC-21 §11 proof obligations plus the §4.5 general `about`-closure theorem
(see PR #205 §11 for the full table including remaining open items):
- **§4.3 Policy-vs-Gather `mask` push-down:**
  - `struck_buildEntry_iff_govNegatedFuel`, `pushdown_survivor_deltas_eq`,
    `policy_gather_pushdown_deltaOnly` — proves SPEC-21 §4.3's push-down equation for any abstract
    `DeltaOnlyPolicy` function (a function of the surviving entry delta set alone, ignoring `about`
    trees and expanded sub-views; SPEC-5 `resolve` is not modelled directly here) whenever `about`
    carries `"negates"`.
  - `pushdown_attested_live_eq` — proves the push-down preserves `attested(role, by, atLeast)` on
    non-`"negates"` roles when `attested` counts only un-struck (`¬ struck p`) attestations AND the
    RHS `about` tree is gathered from the masked set `maskPred D p` (Condition 4, PR #205 `80624c90`).
  - `pushdown_fails_when_about_omits_negates` — counterexample showing `about "negates"` is
    necessary.
  - `pushdown_fails_for_raw_attested_on_struck_attestation` — counterexample showing that if
    `attested` counts struck attestations in `about(e)` without checking `¬ struck p`, pushing
    `mask(p)` into the gather changes `attested`'s result.
  - `pushdown_fails_when_ambient_unmasked` — counterexample showing Condition 4 is necessary: if
    the RHS gathers `about` from the unmasked ambient store `D` with `about'`, a struck attestation
    still appears on the RHS while `liveAttestations` excludes it on the LHS.
- **§8 Monotonicity:** `evalLocalMonotone_monotone`, `filesUnder_monotone`, `buildEntry_monotone`,
  `pruneHView_monotone`, and counterexample `maskPred_not_monotone`.
- **§3 Named-set program closure:** `evalLocalTerm_negation_closed_agree`,
  `evalLocalTerm_bounded_source_eq`, `evalProgram_closure_sound`, and `evalProgram_anchored_sound`.
- **§4.5 General `about`-closure (`ScopeAbout`):** `buildEntry_about_closed_eq`,
  `groupHView_scopeAbout_eq`, `evalProgram_groupHView_about_closure_sound` (operand-local
  `groupHView`; no condition on the body, each named set bounded by its source), and `evalProgram_groupHViewAmbient_about_closure_sound`
  (ambient-store `groupHViewAmbient`) — exact `HView` equality (including recursive negation,
  evidence, and opinion `about` trees) over `about`-closed scopes.

### 8. [`Rhizomatic/SameIngest.lean`](Rhizomatic/SameIngest.lean) *(SPEC-21 §3.3 PROPOSAL on [PR #205](https://github.com/bombadil-labs/rhizomatic/pull/205))*
Addresses the SPEC-21 §11 open obligation for §3.3 (*"in one ingest, no view is computed with a stale set"*):
- `evalLocalPred_env_congr`, `evalLocalTerm_env_congr` — syntactic set-reference congruence: a
  `LocalTerm`'s output depends only on the named sets it references.
- `refreshOrdered_preserves_fresh`, `refreshOrdered_eq_cold`, `refreshOrderedAmbient_eq_cold` —
  refreshing declared sets left-to-right before refreshing the view (and ambient `group`) equals
  cold `evalProgram` on every ingest.
- `refreshSelective_eq_cold`, `scope_unchanged_implies_term_eq` — selective dependency-aware
  dispatch (skipping unaffected sets whose `ScopeOf` source slice and referenced upstream sets
  did not change, under `NoDupSetNames`) matches cold `evalProgram`.
- `view_before_sets_leaks_revoked_claim` — counterexample on admissible deltas (`¬ d.pointers.isEmpty`)
  modelling the §3.3 conformance vector: revoking a grant drops the author's claim immediately
  under `refreshOrdered`, whereas evaluating the view before refreshing sets leaks the revoked claim.
- `out_of_order_sets_leaks_revoked_claim` — counterexample on a chained two-set program
  (`[trusted, endorsed]`): refreshing sets in reversed order before the view still leaks a revoked
  author's claim through the stale upstream set.

## Notes Surfaced by Formalization

1. **Negation well-foundedness (supporting issue #169):** Because `negated(d, D)` recurses forward
   from `d` to its negator `n`, acyclicity alone does not rule out infinite ascending chains of
   negators; finiteness of `D` (one sufficient condition, abstracted here by `BoundedCausal.bound`,
   which bounds numeric IDs rather than store cardinality) ensures termination.
2. **Naive entity selection without negation closure (supporting issue #156):** `select (targetsAny E) D`
   drops `targetDelta` negations (`naive_entity_lens_unsound`).
3. **SPEC-21 §4.2/§4.3 `attested` push-down & Condition 4:** For `mask(p)` push-down to preserve
   `attested(role, by, atLeast)`, two conditions are needed: (a) `attested` must exclude
   `struck(by: p)` attestations (`pushdown_fails_for_raw_attested_on_struck_attestation`), and
   (b) the RHS `about` tree must be gathered from the masked set `mask(p, D)` rather than unmasked
   ambient `D` (`pushdown_fails_when_ambient_unmasked`, reflected in PR #205 `80624c90` Condition 4).
