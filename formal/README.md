# Rhizomatic — Lean 4 Formal Kernel (`formal/`)

A zero-dependency, zero-`sorry` Lean 4 formalization extracting the load-bearing invariants across Rhizomatic's three interlocking layers (`Core`, `Peer`, `Derivation`).

## Build & Verify

```bash
cd formal
lake build
```

Builds in ~3 seconds using only Lean 4's standard library (no Mathlib required). Every theorem uses only standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`) — zero `sorry`, zero custom axioms.

## Modules & Machine-Checked Theorems

### 1. [`Rhizomatic/Core.lean`](Rhizomatic/Core.lean) *(SPEC-1, SPEC-2, SPEC-17)*
- `union_comm`, `union_assoc`, `union_idem` — grow-only set CRDT laws.
- `select_union`, `select_comp` — pointwise operator algebra laws.
- `negated_iff`, `negated_reinstatement` — well-founded negation semantics and even-chain reinstatement.
- `closure_lemma` — **SPEC-17 §4 Closure Lemma**: for any negation-closed `S ⊆ D` and `x ∈ S`, `negated S x ↔ negated D x`.
- `anchored_read_sound` — **SPEC-17 §6 Theorem**: `select (targetsAny E) (maskDrop (Scope D E)) = select (targetsAny E) (maskDrop D)`.
- `naive_entity_lens_unsound` — **Counterexample theorem**: formally proves that an entity-only lens without negation closure silently drops retractions and diverges from batch evaluation.

### 2. [`Rhizomatic/GovernedNegation.lean`](Rhizomatic/GovernedNegation.lean) *(SPEC-2 §5, SPEC-4 §3.1, SPEC-17 §4)*
- `govNegated_iff` — well-founded fixpoint for governed, validity-windowed (`[validFrom, validUntil)`) negation under caller-supplied suppression rule `rule : Delta → Delta → Prop`.
- `expired_negation_never_suppresses`, `expired_target_still_negatable` — per SPEC-4 §3.1, an expired negation never suppresses its target, while an expired historical target can still be queried as negated.
- `outsider_negation_never_suppresses` — under self-retraction (`selfRetractOnly`) or any author-gated rule, unpermitted outsiders cannot suppress a claim.
- `governed_closure_lemma` — **SPEC-17 §4 Closure Lemma** generalized to arbitrary suppression rules and validity windows at any `now`.

### 3. [`Rhizomatic/AlgebraL2.lean`](Rhizomatic/AlgebraL2.lean) *(SPEC-2 §1–§4, SPEC-17 §4–§5 — Full L2 AST, Optimizer Rewrites & Stratified `inView`)*
- `subsumes_sound` — decidable syntactic predicate subsumption (`Pred₁ ⊑ Pred₂`) is sound for Reactor dispatch optimization.
- `select_inter`, `select_diff`, `select_strat_comp` — safe query-optimizer pushdowns (including `select` composition under ambient `inView`).
- `maskDrop_union_not_distributive`, `local_inView_breaks_select_comp`, `unstratified_inView_no_fixpoint` — formal counterexamples proving pushing `mask(drop)` into `union` is unsound, local-operand `inView` breaks `select` composition, and unstratified `inView` creates a liar paradox.
- `inView_lowering_exact` — lowering `inView` once per operator application to a static `inSet` is exact.
- `evalPureTerm_negation_closed_agree`, `anchored_pure_term_sound` — **Full-Grammar SPEC-17 Anchored Soundness** across all 7 `PureTerm` operators (`input`, `select`, `union`, `intersect`, `difference`, `mask(drop)`, `mask(trust)`).

### 4. [`Rhizomatic/SchemaL3.lean`](Rhizomatic/SchemaL3.lean) *(SPEC-1 §2.3, SPEC-3 §2–§6, SPEC-9 §2–§4, SPEC-17 §5 — L3 DAG Expansion & Oriented-Slot Aliases)*
- `contextless_pointer_excluded_from_byTargetContext`, `unanchored_groupConst_unsound` — backpointer consent (`ctx = none` excluded from `group(byTargetContext)` while retained by `group(byRole)`) and counterexample showing why SPEC-17 forbids unanchored `group(const)`.
- `hview_depth_le_schema_rank`, `cyclic_data_terminates_under_dag_schema` — proves total termination and static depth bound `treeDepth ≤ reg.rank s` on arbitrary cyclic data graphs under an acyclic schema DAG.
- `alias_preserves_slot_orientation`, `untrusted_mapping_and_negation_ignored`, `aliased_breaks_anchored_scope` — SPEC-9 oriented-slot separation, untrusted immunity, and counterexample proving why SPEC-17 must reject `aliased` as unanchored.
- `governed_schema_immune_to_unselected_negation` — SPEC-3 §5.1–§5.2 author-governed schema and lens binding isolation.

### 5. [`Rhizomatic/Reactor.lean`](Rhizomatic/Reactor.lean) *(Issue #190, SPEC-1 §4–§5, SPEC-4 §1–§3)*
- `keepFirst_not_commutative` — **Counterexample theorem (Issue #190)**: first-write-wins dedup on `Delta.id` violates CRDT commutativity when an unsigned copy arrives before a verified signed copy.
- `mergeSig_comm`, `mergeSig_assoc`, `mergeSig_idem`, `unsigned_cannot_shadow_signed` — upgrading `Option Sig` as a join-semilattice (`none ⊔ some s = some s`) restores CRDT laws and prevents signature shadowing.
- `ingestOne_preserves_inv`, `ingestList_preserves_inv` — **SPEC-4 §1 Incremental Equivalence**: stateful incremental `targetsIdx` and `negatorsIdx` always match cold batch queries over `toDSet`.
- `ingest_order_independent`, `negation_before_target_converges` — any stream permutation (including negation arriving before its target) converges to identical `DSet` and secondary index memberships.

### 4. [`Rhizomatic/Resolution.lean`](Rhizomatic/Resolution.lean) *(SPEC-5 §3 — Resolution Total Order & P5 Determinism)*
- `cmpResolved_trichotomy`, `cmpResolved_irrefl`, `cmpResolved_antisymm`, `cmpResolved_trans` — every SPEC-5 `Order` (`byTimestampDesc`, `byTimestampAsc`, `byAuthorRank`, `chain`, `lexById`) finished by structural `lexById` forms a strict total order on unique-ID deltas.
- `pickBest_perm_invariant` — **SPEC-5 Permutation Invariance**: `pickBest o xs = pickBest o ys` for any two lists containing the same unique-ID deltas in any order.
- `omitting_lexById_breaks_determinism` — **Counterexample theorem**: omitting `lexById` breaks permutation invariance on equal-timestamp claims.

### 5. [`Rhizomatic/Peer.lean`](Rhizomatic/Peer.lean) *(SPEC-6 vNext, SPEC-18 §7)*
- `admit_preserves_wf`, `erase_preserves_wf`, `negateErasure_preserves_wf`, `deletePeer_preserves_wf`, `runTrace_preserves_wf` — store well-formedness across arbitrary action traces.
- `erased_never_readmitted` — **Permanent refusal monotonicity**: once delta `d` is erased at peer `p`, no finite sequence of subsequent actions (re-offers, negating erasure testimony, other peers' actions) can ever re-admit `d` to `p`.
- `erase_peer_isolation`, `admit_peer_isolation` — strict isolation across peers sharing one physical store.
- `erase_frees_bytes_iff_unheld` — physical bytes are removed iff no other peer holds `d`.

### 6. [`Rhizomatic/Derivation.lean`](Rhizomatic/Derivation.lean) *(SPEC-7, SPEC-6 §7, SPEC-12 §4)*
- `pure_replay_deterministic` — pure derived emissions depend solely on `(fnHash, author, InputCommitment)`.
- `retraction_implies_staleness` — closes **SPEC-7 §10**'s open staleness question: retracting any pinned input delta provably marks derived claims citing it `Stale`.
- `erasure_implies_permanent_staleness` — erasing an input at peer `p` permanently marks derived claims citing it `Stale` across all subsequent traces at `p`.
- `revoked_blob_permanently_unreadable` — Tier-2 key destruction permanently renders wrapped raw or derived blobs unreadable.

### 7. [`Rhizomatic/DerivationHost.lean`](Rhizomatic/DerivationHost.lean) *(Issues #184, #191, #194, #178 — SPEC-2, SPEC-7 §4–§5)*
- `binding_order_diverges_on_dependency`, `independent_bindings_commute` — **Issue #184**: reproduces `[z, a]` (TS install order) vs. `[a, z]` (Rust name order) receipt divergence on a shared dependency, and proves the exact confluence condition when bindings are mutually independent.
- `unpinned_replay_accepts_wrong_root`, `pinned_replay_rejects_wrong_root` — **Issue #191**: proves omitting `root = view.id` lets replay accept a mismatched root when `fn` ignores `root`, while pinning `root = view.id` rejects every mismatch.
- `wall_clock_timestamp_breaks_replay`, `input_derived_timestamp_preserves_replay` — **Issue #194**: proves wall-clock timestamps break cross-host pure replay, while any input-derived timestamp `tsOf c` (e.g., `0` or `max` input timestamp) preserves identical delta IDs across all wall-clock times.
- `omitting_validity_causes_hview_collision`, `full_claims_hview_separates_validity` — **Issue #178**: proves omitting `(validFrom, validUntil)` from `HVEntry` canonical encoding causes collisions across distinct validity windows, while full claims encoding separates them.

### 8. [`Rhizomatic/AdmissionAndPack.lean`](Rhizomatic/AdmissionAndPack.lean) *(Issue #182, SPEC-6 vNext §2, SPEC-8 §2–§3, Issue #186)*
- `replay_sound_iff_noninterfering`, `reading_name_breaks_replay` — **Issue #182**: pure derivation replay holds iff the function factors through canonical hashed bytes; reading unhashed `readingName` breaks replay.
- `nonprovisional_blocks_unadmitted_grant`, `provisional_admission_unsound` — **SPEC-6 vNext §2**: evaluating batch guards strictly against `preAdmitted` blocks un-admitted grants in the same batch; provisional evaluation is counterexample-unsound.
- `pack_roundtrip_exact`, `pack_preserves_id` — **SPEC-8 §2–§3**: `rehydrate m (dehydrate m d) = d` for all deltas `d` and manifests `m` (including divergent authors and timestamps), preserving `d.id`.
- `sequential_keyed_self_negates`, `atomic_keyed_preserves_batch_and_negates_priors` — **Issue #186 (SPEC-7 §5)**: sequential same-trigger keyed emission self-negates claim 1; atomic per-trigger supersession negates only matching priors while keeping all current-trigger emissions live.

### 9. [`Rhizomatic/Endorsement.lean`](Rhizomatic/Endorsement.lean) *(SPEC-2 §3, SPEC-7 §4–§5, SPEC-17 §4 — M-of-N Operator Endorsements)*
- `sybil_single_operator_cannot_reach_two`, `outsiders_cannot_form_quorum` — anti-Sybil and outsider exclusion: one operator submitting arbitrarily many endorsement deltas can never satisfy $M \ge 2$, and non-roster authors never count toward $M$.
- `quorum_monotone_threshold`, `quorum_monotone_roster` — threshold and roster monotonicity.
- `endorsedByM_ext`, `endorsedByM_union_comm` — CRDT extensionality and order-independence across union.
- `endorsedByM_closure_iff` — **SPEC-17 anchored quorum soundness**: checking an $M$-of-$N$ quorum over a negation-closed scope containing the target's endorsement deltas equals checking over the full store `D`.
- `quorum_cert_fresh_when_witnessed`, `retraction_stales_quorum_cert`, `erasure_permanently_stales_quorum_cert` — derived quorum notary certificates (`DerivedClaim`) stay `Fresh` while witnessed inputs are live, become `Stale` on any input retraction, and become permanently `Stale` at peer `p` on erasure.
- `tight_quorum_broken_on_full_retraction` — pure Lean 4 pigeonhole proof that removing all live endorsements of one operator breaks an $M$-of-$M$ roster quorum.
- `partial_retraction_stales_cert_but_preserves_quorum` — formally proves the double-endorsement subtlety: if an operator holds two live endorsements (`e1`, `e2`) and retracts only `e1`, the old certificate citing `e1` becomes `Stale` while the $M$-quorum still holds via `e2`.

### 10. [`Rhizomatic/CapabilityDAG.lean`](Rhizomatic/CapabilityDAG.lean) *(Exploratory proposal: Merkle Capability DAG + Unison `fnHash` + Key Oracle + Market Verification)*
- `exec_ok_iff_all_ancestors_live` — blackbox execution succeeds iff every transitive ancestor key, Unison `fnHash`, and object hash is live in the oracle.
- `revokeKey_kills_chain`, `revokeFn_kills_chain`, `dropNode_kills_chain` — removing any ancestor key, function hash, or object hash permanently kills the entire downstream computation chain across arbitrary future revocation traces.
- `revokeKey_preserves_disjoint` — revoking Alice's key causes zero collateral damage to Bob's independent derivations.
- `recompute_after_partial_revocation` — after Alice revokes her input, the old joint aggregate dies while a fresh recomputation over Bob's surviving input succeeds with a new Merkle environment digest.
- `laundered_claim_never_accepted`, `revokeKey_invalidates_market_claim` — stripping provenance ("napkin laundering") can never produce a market-accepted claim, and key revocation immediately invalidates market acceptance of every backed descendant.
- `cached_lease_diverges_on_revocation` — pins why cached pre-revocation OTPs/leases must carry short expiry bounds and markets must check live oracle state.

### 11. [`Rhizomatic/ThresholdPrivacy.lean`](Rhizomatic/ThresholdPrivacy.lean) *(Exploratory proposal: Threshold $M$-of-$N$ Key-Oracles, Blind Encrypted Chains, ZK Provenance & Differencing Defenses)*
- `byzantine_revocation_kills_chain`, `threshold_liveness_under_crashes`, `threshold_revocation_preserves_disjoint` — Byzantine quorum-intersection revocation safety (if $< M$ operators are corrupt/stale and honest operators revoke any ancestor key `k`, no coalition can ever execute `n` across all future traces), crash fault-tolerance up to $N - M$ offline operators, and zero collateral damage to disjoint chains.
- `blind_eval_matches_exec`, `contributor_veto_kills_blind_chain` — keyless blind ciphertext evaluation (`evalBlind`) matches `execBlackbox`'s digest, while any single contributor revoking their ancestor key before final decryption permanently blocks `BlindDecryptOk`.
- `zk_witness_invalidated_by_revocation`, `zk_distinct_lineages_same_public_transcript` — revoking any ancestor key invalidates a ZK lineage witness, while two disjoint private lineages sharing the same commitment root and output produce identical public statements (metadata unlinkability).
- `differencing_attack_recovers_secret`, `single_revocation_uniquely_identifies`, `k_batch_revocation_hides_individual_secret`, `no_deterministic_attacker_breaks_k_batch` — proves single-user partial revocation uniquely leaks the revoked secret via `pre - post`, while $k \ge 2$ epoch batching makes individual secrets algebraically non-identifiable to any deterministic attacker.

### 12. [`Rhizomatic/GameTheory.lean`](Rhizomatic/GameTheory.lean) *(Exploratory proposal: Mechanism Design, Bribery Bounds, Verifier's Dilemma & Pluralistic Reputation Services)*
- `no_feasible_bribe_if_quorum_slash_exceeds_attack`, `whistleblower_strictly_dominates_collusion` — proves any bribe vector (even uneven) corrupting ≥ $M$ rational operators is strictly unprofitable when $V_{\text{attack}} \le M \cdot P$, and a whistleblower bounty exceeding the bribe share turns secret cartels into a Prisoner's Dilemma.
- `rubber_stamp_strictly_dominates_without_audit`, `canary_audit_makes_honest_strictly_dominant` — proves the Verifier's Dilemma (rubber-stamping strictly dominates when audit probability is `0` and $c > 0$) and the exact rational threshold `pNum * (slashPenalty + catchBounty) > pDen * c` that restores honest checking dominance.
- `cheap_pseudonyms_enable_whitewashing`, `entry_bond_prevents_whitewashing`, `exit_scam_prevented_by_scaled_quorum` — Friedman-Resnick whitewashing impossibility under zero-cost fresh pseudonyms, the entry-bond / future-value defense, and quorum-scaled exit-scam unprofitability.
- `sybil_component_unreachable_from_seeds`, `sybil_ring_zero_weight_sum`, `sybil_ring_cannot_reach_weighted_quorum` — proves that under any seed-anchored pluralistic reputation service with zero honest-to-Sybil edges, a Sybil ring of arbitrary size is unreachable, sums to `totalWeight = 0`, and can never satisfy any weighted quorum $W \ge 1$ over `Endorsement.LiveEndorsement`.
- `napkin_laundering_unprofitable` — proves selling laundered/revoked plaintext yields strictly negative expected profit whenever `pDen * vLaundered < pDen * stealCost + pDetectNum * slashPenalty`.

## Spec Findings Surfaced by Formalization

1. **SPEC-2 §4.3 well-foundedness requires finiteness, not just acyclicity.** Content addressing guarantees `d.id < n.id` (a negator is created after its target). Because `negated(d, D)` recurses *forward* from `d` to its negator `n`, acyclicity alone does not decrease rank — finiteness of `D` (an upper bound `bound` so `bound - d.id` decreases) is an explicit required hypothesis (`BoundedCausal`).
2. **Naive entity lenses are provably unsound (`naive_entity_lens_unsound`).** A `DSet` `select` matching `targetEntity` drops `targetDelta` negations; federation lenses must be negation-closed (`Scope D E`).
3. **SPEC-7 §5 provenance discipline *(resolved in [#176](https://github.com/bombadil-labs/rhizomatic/pull/176), closing [#168](https://github.com/bombadil-labs/rhizomatic/issues/168))*.** `InputCommitment` commits via a fixed-size content hash + input IDs rather than embedding raw serialized input bytes; PR #176 updated both the TS and Rust derivation hosts (and `spec/07-derivation.ERRATA.md` G6) so `rhizomatic.derived.from` now carries `contentAddress(canonical CBOR bytes of the input view)`.
4. **Live upstream issues formalized with counterexamples & repairs:**
   - **[#190](https://github.com/bombadil-labs/rhizomatic/issues/190):** `keepFirst_not_commutative` vs. `mergeSig_*` / `unsigned_cannot_shadow_signed` (`Reactor.lean`).
   - **[#182](https://github.com/bombadil-labs/rhizomatic/issues/182):** `reading_name_breaks_replay` vs. `replay_sound_iff_noninterfering` (`AdmissionAndPack.lean`).
   - **[#186](https://github.com/bombadil-labs/rhizomatic/issues/186):** `sequential_keyed_self_negates` vs. `atomic_keyed_preserves_batch_and_negates_priors` (`AdmissionAndPack.lean`).
   - **[#184](https://github.com/bombadil-labs/rhizomatic/issues/184):** `binding_order_diverges_on_dependency` vs. `independent_bindings_commute` (`DerivationHost.lean`).
   - **[#191](https://github.com/bombadil-labs/rhizomatic/issues/191):** `unpinned_replay_accepts_wrong_root` vs. `pinned_replay_rejects_wrong_root` (`DerivationHost.lean`).
   - **[#194](https://github.com/bombadil-labs/rhizomatic/issues/194):** `wall_clock_timestamp_breaks_replay` vs. `input_derived_timestamp_preserves_replay` (`DerivationHost.lean`).
   - **[#178](https://github.com/bombadil-labs/rhizomatic/issues/178):** `omitting_validity_causes_hview_collision` vs. `full_claims_hview_separates_validity` (`DerivationHost.lean`).
