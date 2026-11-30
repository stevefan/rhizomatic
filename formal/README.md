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

### 2. [`Rhizomatic/Peer.lean`](Rhizomatic/Peer.lean) *(SPEC-6 vNext, SPEC-18 §7)*
- `admit_preserves_wf`, `erase_preserves_wf`, `negateErasure_preserves_wf`, `deletePeer_preserves_wf`, `runTrace_preserves_wf` — store well-formedness across arbitrary action traces.
- `erased_never_readmitted` — **Permanent refusal monotonicity**: once delta `d` is erased at peer `p`, no finite sequence of subsequent actions (re-offers, negating erasure testimony, other peers' actions) can ever re-admit `d` to `p`.
- `erase_peer_isolation`, `admit_peer_isolation` — strict isolation across peers sharing one physical store.
- `erase_frees_bytes_iff_unheld` — physical bytes are removed iff no other peer holds `d`.

### 3. [`Rhizomatic/Derivation.lean`](Rhizomatic/Derivation.lean) *(SPEC-7, SPEC-6 §7, SPEC-12 §4)*
- `pure_replay_deterministic` — pure derived emissions depend solely on `(fnHash, author, InputCommitment)`.
- `retraction_implies_staleness` — closes **SPEC-7 §10**'s open staleness question: retracting any pinned input delta provably marks derived claims citing it `Stale`.
- `erasure_implies_permanent_staleness` — erasing an input at peer `p` permanently marks derived claims citing it `Stale` across all subsequent traces at `p`.
- `revoked_blob_permanently_unreadable` — Tier-2 key destruction permanently renders wrapped raw or derived blobs unreadable.

### 4. [`Rhizomatic/CapabilityDAG.lean`](Rhizomatic/CapabilityDAG.lean) *(Exploratory proposal: Merkle Capability DAG + Unison `fnHash` + Key Oracle + Market Verification)*
- `exec_ok_iff_all_ancestors_live` — blackbox execution succeeds iff every transitive ancestor key, Unison `fnHash`, and object hash is live in the oracle.
- `revokeKey_kills_chain`, `revokeFn_kills_chain`, `dropNode_kills_chain` — removing any ancestor key, function hash, or object hash permanently kills the entire downstream computation chain across arbitrary future revocation traces.
- `revokeKey_preserves_disjoint` — revoking Alice's key causes zero collateral damage to Bob's independent derivations.
- `recompute_after_partial_revocation` — after Alice revokes her input, the old joint aggregate dies while a fresh recomputation over Bob's surviving input succeeds with a new Merkle environment digest.
- `laundered_claim_never_accepted`, `revokeKey_invalidates_market_claim` — stripping provenance ("napkin laundering") can never produce a market-accepted claim, and key revocation immediately invalidates market acceptance of every backed descendant.
- `cached_lease_diverges_on_revocation` — pins why cached pre-revocation OTPs/leases must carry short expiry bounds and markets must check live oracle state.

## Spec Findings Surfaced by Formalization

1. **SPEC-2 §4.3 well-foundedness requires finiteness, not just acyclicity.** Content addressing guarantees `d.id < n.id` (a negator is created after its target). Because `negated(d, D)` recurses *forward* from `d` to its negator `n`, acyclicity alone does not decrease rank — finiteness of `D` (an upper bound `bound` so `bound - d.id` decreases) is an explicit required hypothesis (`BoundedCausal`).
2. **Naive entity lenses are provably unsound (`naive_entity_lens_unsound`).** A `DSet` `select` matching `targetEntity` drops `targetDelta` negations; federation lenses must be negation-closed (`Scope D E`).
3. **SPEC-7 §5 provenance discipline *(resolved in [#176](https://github.com/bombadil-labs/rhizomatic/pull/176), closing [#168](https://github.com/bombadil-labs/rhizomatic/issues/168))*.** `InputCommitment` commits via a fixed-size content hash + input IDs rather than embedding raw serialized input bytes; PR #176 updated both the TS and Rust derivation hosts (and `spec/07-derivation.ERRATA.md` G6) so `rhizomatic.derived.from` now carries `contentAddress(canonical CBOR bytes of the input view)`.
