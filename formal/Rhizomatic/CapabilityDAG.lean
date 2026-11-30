/-
  Rhizomatic Formal Kernel — Capability Merkle DAGs, Unison `fnHash` & Key-Oracle Revocation

  Formalizes Steven's architecture for revoking derived data:
  - Content-addressed computation DAGs where both objects (`NodeId`) and functions (`FnHash`,
    Unison-style) are hashes, and every node carries an encryption/capability key (`KeyId`).
  - An online Key/Capability Oracle (`Oracle`) gating blackbox execution (TEE / FHE / PRE).
  - A runtime (`execBlackbox`) that throws a typed error if ANY transitive dependency key,
    function hash, or object hash has left the environment.
  - A market verifier (`MarketAccepts`) that rejects laundered (provenance-stripped) outputs.

  Machine-checked theorems (zero `sorry`, zero custom axioms):
  1. `exec_ok_iff_all_ancestors_live` — exact characterization of blackbox execution.
  2. `revokeKey_kills_chain` — revoking ANY ancestor key kills execution & market acceptance
     permanently across all subsequent revocation traces.
  3. `revokeFn_kills_chain` — removing ANY ancestor Unison `fnHash` kills the chain permanently.
  4. `dropNode_kills_chain` — removing ANY ancestor object hash kills the chain permanently.
  5. `revokeKey_preserves_disjoint` — revoking Alice's key causes zero collateral damage to
     Bob's independent derivations.
  6. `recompute_after_partial_revocation` — after Alice revokes her input, the old aggregate
     dies, while a freshly recomputed aggregate over Bob's surviving inputs succeeds with a
     new Merkle environment digest.
  7. `laundered_claim_never_accepted` — stripping provenance cannot forge an accepted market claim.
  8. `cached_lease_diverges_on_revocation` — pins why short lease TTLs / live market checks
     are mandatory (a cached pre-revocation OTP stays valid locally after the oracle revokes it).
-/

namespace Rhizomatic.CapabilityDAG

abbrev NodeId := String
abbrev FnHash := String
abbrev KeyId := String
abbrev Digest := String

/--
  A content-addressed computation Merkle DAG:
  - `leaf`: an encrypted raw object/claim wrapped under `key`.
  - `derived`: a Unison/WASM function `fnHash` applied to child nodes `deps`, producing a
    derived artifact wrapped under `outKey`.
-/
inductive Node where
  | leaf (id : NodeId) (key : KeyId) (digest : Digest)
  | derived (id : NodeId) (fnHash : FnHash) (outKey : KeyId) (deps : List Node)
  deriving Repr

/-- Transitive ancestor capability keys of a computation node. -/
def ancestorKeys : Node → List KeyId
  | .leaf _ k _ => [k]
  | .derived _ _ k deps => k :: (deps.map ancestorKeys).flatten

/-- Transitive ancestor Unison/WASM function hashes of a computation node. -/
def ancestorFns : Node → List FnHash
  | .leaf _ _ _ => []
  | .derived _ f _ deps => f :: (deps.map ancestorFns).flatten

/-- Transitive ancestor object/node IDs of a computation node. -/
def ancestorNodes : Node → List NodeId
  | .leaf id _ _ => [id]
  | .derived id _ _ deps => id :: (deps.map ancestorNodes).flatten

/--
  Online Capability & Environment Oracle:
  tracks which keys are active, which function hashes are permitted, and which object hashes
  remain present in the authorized environment.
-/
structure Oracle where
  keyActive : KeyId → Bool
  fnAllowed : FnHash → Bool
  nodePresent : NodeId → Bool

def revokeKey (O : Oracle) (k : KeyId) : Oracle :=
  { O with keyActive := fun j => if j == k then false else O.keyActive j }

def revokeFn (O : Oracle) (f : FnHash) : Oracle :=
  { O with fnAllowed := fun g => if g == f then false else O.fnAllowed g }

def dropNode (O : Oracle) (id : NodeId) : Oracle :=
  { O with nodePresent := fun x => if x == id then false else O.nodePresent x }

inductive OracleAction where
  | revokeKey (k : KeyId)
  | revokeFn (f : FnHash)
  | dropNode (id : NodeId)
  deriving Repr

def stepOracle (O : Oracle) : OracleAction → Oracle
  | .revokeKey k => revokeKey O k
  | .revokeFn f => revokeFn O f
  | .dropNode id => dropNode O id

def runOracleTrace (O : Oracle) : List OracleAction → Oracle
  | [] => O
  | a :: rest => runOracleTrace (stepOracle O a) rest

/-! ### Blackbox Runtime Execution -/

inductive ExecError where
  | missingNode (id : NodeId)
  | revokedKey (k : KeyId)
  | revokedFn (f : FnHash)
  deriving DecidableEq, Repr

inductive ExecResult where
  | ok (envDigest : Digest)
  | err (e : ExecError)
  deriving DecidableEq, Repr

def ExecResult.isOk : ExecResult → Bool
  | .ok _ => true
  | .err _ => false

/-- Deterministic Merkle environment combiner (abstracted over concrete hash function). -/
def combineDigest (fn : FnHash) (childDigests : List Digest) : Digest :=
  fn ++ "(" ++ String.intercalate "," childDigests ++ ")"

mutual
  /--
    Blackbox runtime (TEE / FHE / Key-Oracle gated):
    checks object availability, key lease, and function allowance at EVERY node in the
    Merkle DAG, throwing a typed `ExecError` if any dependency has left the environment.
  -/
  def execBlackbox (O : Oracle) : Node → ExecResult
    | .leaf id k d =>
      if !O.nodePresent id then .err (.missingNode id)
      else if !O.keyActive k then .err (.revokedKey k)
      else .ok d
    | .derived id f k deps =>
      if !O.nodePresent id then .err (.missingNode id)
      else if !O.fnAllowed f then .err (.revokedFn f)
      else if !O.keyActive k then .err (.revokedKey k)
      else
        match execDeps O deps with
        | .inr e => .err e
        | .inl ds => .ok (combineDigest f ds)

  def execDeps (O : Oracle) : List Node → Sum (List Digest) ExecError
    | [] => .inl []
    | n :: rest =>
      match execBlackbox O n with
      | .err e => .inr e
      | .ok d =>
        match execDeps O rest with
        | .inr e => .inr e
        | .inl ds => .inl (d :: ds)
end

/-- Clean declarative predicate: every transitive key, fn, and node in `n` is live in `O`. -/
def AllAncestorsLive (O : Oracle) (n : Node) : Prop :=
  (∀ k ∈ ancestorKeys n, O.keyActive k = true) ∧
  (∀ f ∈ ancestorFns n, O.fnAllowed f = true) ∧
  (∀ id ∈ ancestorNodes n, O.nodePresent id = true)

/-! ### 1. Exact Characterization of Blackbox Execution -/

mutual
  theorem exec_ok_iff_node (O : Oracle) :
      ∀ n : Node, (execBlackbox O n).isOk = true ↔ AllAncestorsLive O n
    | .leaf id k d => by
      simp only [execBlackbox, AllAncestorsLive, ancestorKeys, ancestorFns, ancestorNodes,
        List.mem_singleton, List.not_mem_nil, false_implies, forall_const, forall_eq, true_and]
      cases hP : O.nodePresent id <;> cases hK : O.keyActive k <;> simp [ExecResult.isOk]
    | .derived id f k deps => by
      have hDeps := exec_ok_iff_deps O deps
      simp only [execBlackbox, AllAncestorsLive, ancestorKeys, ancestorFns, ancestorNodes,
        List.mem_cons, List.mem_flatten, List.mem_map]
      cases hP : O.nodePresent id <;> cases hF : O.fnAllowed f <;> cases hK : O.keyActive k
      · simp [ExecResult.isOk, hP, hF, hK]
      · simp [ExecResult.isOk, hP, hF, hK]
      · simp [ExecResult.isOk, hP, hF, hK]
      · simp [ExecResult.isOk, hP, hF, hK]
      · simp [ExecResult.isOk, hP, hF, hK]
      · simp [ExecResult.isOk, hP, hF, hK]
      · simp [ExecResult.isOk, hP, hF, hK]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro hOk
          cases hD : execDeps O deps with
          | inr e => simp [hD, ExecResult.isOk] at hOk
          | inl ds =>
            have hAll := hDeps.mp ⟨ds, hD⟩
            refine ⟨?_, ?_, ?_⟩
            · rintro k' (rfl | ⟨_, ⟨m, hm, rfl⟩, hk'⟩)
              · exact hK
              · exact (hAll m hm).1 k' hk'
            · rintro f' (rfl | ⟨_, ⟨m, hm, rfl⟩, hf'⟩)
              · exact hF
              · exact (hAll m hm).2.1 f' hf'
            · rintro id' (rfl | ⟨_, ⟨m, hm, rfl⟩, hid'⟩)
              · exact hP
              · exact (hAll m hm).2.2 id' hid'
        · rintro ⟨hKs, hFs, hNs⟩
          have hAll : ∀ m ∈ deps, AllAncestorsLive O m := by
            intro m hm
            refine ⟨?_, ?_, ?_⟩
            · intro k' hk'; exact hKs k' (Or.inr ⟨ancestorKeys m, ⟨m, hm, rfl⟩, hk'⟩)
            · intro f' hf'; exact hFs f' (Or.inr ⟨ancestorFns m, ⟨m, hm, rfl⟩, hf'⟩)
            · intro id' hid'; exact hNs id' (Or.inr ⟨ancestorNodes m, ⟨m, hm, rfl⟩, hid'⟩)
          obtain ⟨ds, hD⟩ := hDeps.mpr hAll
          simp [hD, ExecResult.isOk]

  theorem exec_ok_iff_deps (O : Oracle) :
      ∀ ns : List Node, (∃ ds, execDeps O ns = .inl ds) ↔ ∀ n ∈ ns, AllAncestorsLive O n
    | [] => by simp [execDeps]
    | m :: ms => by
      have ihM := exec_ok_iff_node O m
      have ihMs := exec_ok_iff_deps O ms
      constructor
      · rintro ⟨ds, hEq⟩
        simp only [execDeps] at hEq
        cases hM : execBlackbox O m with
        | err e => simp [hM] at hEq
        | ok dm =>
          simp only [hM] at hEq
          cases hR : execDeps O ms with
          | inr e => simp [hR] at hEq
          | inl dms =>
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hxMs
            · exact ihM.mp (by simp [hM, ExecResult.isOk])
            · exact ihMs.mp ⟨dms, hR⟩ x hxMs
      · intro hAll
        have hMOk := ihM.mpr (hAll m List.mem_cons_self)
        obtain ⟨dms, hR⟩ := ihMs.mpr (fun x hx => hAll x (List.mem_cons_of_mem m hx))
        cases hM : execBlackbox O m with
        | err e => simp [hM, ExecResult.isOk] at hMOk
        | ok dm => exact ⟨dm :: dms, by simp [execDeps, hM, hR]⟩
end

theorem exec_ok_iff_all_ancestors_live (O : Oracle) :
    (∀ n : Node, (execBlackbox O n).isOk = true ↔ AllAncestorsLive O n) ∧
    (∀ ns : List Node, (∃ ds, execDeps O ns = .inl ds) ↔ ∀ n ∈ ns, AllAncestorsLive O n) :=
  ⟨exec_ok_iff_node O, exec_ok_iff_deps O⟩

/-! ### 2. Monotonicity of Oracle Revocation -/

theorem oracle_key_revoked_monotone (O : Oracle) (k : KeyId) (trace : List OracleAction)
    (hDead : O.keyActive k = false) : (runOracleTrace O trace).keyActive k = false := by
  induction trace generalizing O with
  | nil => exact hDead
  | cons a rest ih =>
    apply ih
    cases a with
    | revokeKey j =>
      simp only [stepOracle, revokeKey]
      split <;> simp [hDead]
    | revokeFn _ => exact hDead
    | dropNode _ => exact hDead

theorem oracle_fn_revoked_monotone (O : Oracle) (f : FnHash) (trace : List OracleAction)
    (hDead : O.fnAllowed f = false) : (runOracleTrace O trace).fnAllowed f = false := by
  induction trace generalizing O with
  | nil => exact hDead
  | cons a rest ih =>
    apply ih
    cases a with
    | revokeKey _ => exact hDead
    | revokeFn g =>
      simp only [stepOracle, revokeFn]
      split <;> simp [hDead]
    | dropNode _ => exact hDead

theorem oracle_node_dropped_monotone (O : Oracle) (id : NodeId) (trace : List OracleAction)
    (hDead : O.nodePresent id = false) : (runOracleTrace O trace).nodePresent id = false := by
  induction trace generalizing O with
  | nil => exact hDead
  | cons a rest ih =>
    apply ih
    cases a with
    | revokeKey _ => exact hDead
    | revokeFn _ => exact hDead
    | dropNode x =>
      simp only [stepOracle, dropNode]
      split <;> simp [hDead]

/-! ### 3. Transitive Chain-Kill Theorems -/

/--
  **Key Revocation Kills the Entire Downstream Computation Chain:**
  If `k` appears ANYWHERE in `ancestorKeys n`, then after `revokeKey O k` (and across any
  subsequent revocation trace), `execBlackbox` is guaranteed to return an error.
-/
theorem revokeKey_kills_chain (O : Oracle) (n : Node) (k : KeyId) (trace : List OracleAction)
    (hAnc : k ∈ ancestorKeys n) :
    (execBlackbox (runOracleTrace (revokeKey O k) trace) n).isOk = false := by
  cases hRes : (execBlackbox (runOracleTrace (revokeKey O k) trace) n).isOk with
  | false => rfl
  | true =>
    have hLive := ((exec_ok_iff_all_ancestors_live _).1 n).mp hRes
    have hActive := hLive.1 k hAnc
    have hDead : (runOracleTrace (revokeKey O k) trace).keyActive k = false :=
      oracle_key_revoked_monotone (revokeKey O k) k trace (by simp [revokeKey])
    rw [hDead] at hActive
    cases hActive

/--
  **Unison Function Revocation Kills the Entire Downstream Chain:**
  If function hash `f` leaves the environment, every derivation depending on `f` at any depth fails.
-/
theorem revokeFn_kills_chain (O : Oracle) (n : Node) (f : FnHash) (trace : List OracleAction)
    (hAnc : f ∈ ancestorFns n) :
    (execBlackbox (runOracleTrace (revokeFn O f) trace) n).isOk = false := by
  cases hRes : (execBlackbox (runOracleTrace (revokeFn O f) trace) n).isOk with
  | false => rfl
  | true =>
    have hLive := ((exec_ok_iff_all_ancestors_live _).1 n).mp hRes
    have hAllowed := hLive.2.1 f hAnc
    have hDead : (runOracleTrace (revokeFn O f) trace).fnAllowed f = false :=
      oracle_fn_revoked_monotone (revokeFn O f) f trace (by simp [revokeFn])
    rw [hDead] at hAllowed
    cases hAllowed

/--
  **Object/Input Departure Kills the Entire Downstream Chain:**
  If object hash `id` leaves the environment, every derivation depending on `id` at any depth fails.
-/
theorem dropNode_kills_chain (O : Oracle) (n : Node) (id : NodeId) (trace : List OracleAction)
    (hAnc : id ∈ ancestorNodes n) :
    (execBlackbox (runOracleTrace (dropNode O id) trace) n).isOk = false := by
  cases hRes : (execBlackbox (runOracleTrace (dropNode O id) trace) n).isOk with
  | false => rfl
  | true =>
    have hLive := ((exec_ok_iff_all_ancestors_live _).1 n).mp hRes
    have hPresent := hLive.2.2 id hAnc
    have hDead : (runOracleTrace (dropNode O id) trace).nodePresent id = false :=
      oracle_node_dropped_monotone (dropNode O id) id trace (by simp [dropNode])
    rw [hDead] at hPresent
    cases hPresent

/-! ### 4. Zero Collateral Damage & Partial Revocation Recovery -/

/--
  **Disjoint Isolation Theorem:**
  Revoking key `k` has ZERO effect on any computation `n` whose ancestor keys do not include `k`.
  Alice revoking her key never breaks Bob's unrelated derivations in the town square.
-/
theorem revokeKey_preserves_disjoint (O : Oracle) (n : Node) (k : KeyId)
    (hDisjoint : k ∉ ancestorKeys n)
    (hOk : (execBlackbox O n).isOk = true) :
    (execBlackbox (revokeKey O k) n).isOk = true := by
  have hLive := ((exec_ok_iff_all_ancestors_live O).1 n).mp hOk
  apply ((exec_ok_iff_all_ancestors_live (revokeKey O k)).1 n).mpr
  refine ⟨?_, hLive.2.1, hLive.2.2⟩
  intro j hj
  have hNe : j ≠ k := fun hEq => hDisjoint (hEq ▸ hj)
  simp [revokeKey, hNe, hLive.1 j hj]

/--
  **Partial Revocation & Clean Recomputation Theorem:**
  Suppose an aggregate `aggAB` depends on both Alice (`leafA`, key `kA`) and Bob (`leafB`, key `kB`).
  When Alice revokes `kA`:
  1. `aggAB` is permanently dead (`isOk = false`), AND
  2. A fresh recomputation `aggB` over Bob's surviving input alone (`kA ∉ ancestorKeys aggB`)
     succeeds cleanly (`isOk = true`).
-/
theorem recompute_after_partial_revocation (O : Oracle)
    (aggIdB : NodeId) (fn : FnHash) (outKeyB : KeyId) (leafA leafB : Node) (kA : KeyId)
    (hInA : kA ∈ ancestorKeys leafA)
    (hNotInB : kA ∉ ancestorKeys leafB)
    (hOutNe : outKeyB ≠ kA)
    (hAggOkB : AllAncestorsLive O (.derived aggIdB fn outKeyB [leafB])) :
    let aggAB := Node.derived "agg:AB" fn "k:outAB" [leafA, leafB]
    let aggB := Node.derived aggIdB fn outKeyB [leafB]
    (execBlackbox (revokeKey O kA) aggAB).isOk = false ∧
    (execBlackbox (revokeKey O kA) aggB).isOk = true := by
  intro aggAB aggB
  constructor
  · apply revokeKey_kills_chain O aggAB kA []
    simp [aggAB, ancestorKeys]
    exact Or.inr (Or.inl hInA)
  · apply revokeKey_preserves_disjoint O aggB kA
    · simp only [aggB, ancestorKeys, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.mem_cons, not_or]
      exact ⟨fun h => hOutNe h.symm, hNotInB⟩
    · exact ((exec_ok_iff_all_ancestors_live O).1 aggB).mpr hAggOkB

/-! ### 5. Market Anti-Laundering & Cached-Lease Vulnerability -/

/-- A claim presented to a town square or market. -/
inductive MarketClaim where
  /-- Attested derived claim carrying its full Merkle computation DAG. -/
  | backed (node : Node) (attested : Bool)
  /-- A dishonest actor stripped the Merkle DAG and presented a bare plaintext value ("720"). -/
  | laundered (bareValue : String)
  deriving Repr

/--
  A market accepts a derived claim iff it is attested AND its entire Merkle computation DAG
  is currently live under the Capability Oracle.
-/
def MarketAccepts (O : Oracle) : MarketClaim → Prop
  | .backed node true => (execBlackbox O node).isOk = true
  | .backed _ false => False
  | .laundered _ => False

/-- Stripping provenance to launder an output can NEVER produce a market-accepted claim. -/
theorem laundered_claim_never_accepted (O : Oracle) (val : String) :
    ¬ MarketAccepts O (.laundered val) := by
  intro h
  exact h

/-- Revoking any ancestor key immediately invalidates market acceptance of every backed descendant. -/
theorem revokeKey_invalidates_market_claim (O : Oracle) (node : Node) (att : Bool)
    (k : KeyId) (trace : List OracleAction) (hAnc : k ∈ ancestorKeys node) :
    ¬ MarketAccepts (runOracleTrace (revokeKey O k) trace) (.backed node att) := by
  cases att with
  | false => intro h; exact h
  | true =>
    intro hAcc
    have hDead := revokeKey_kills_chain O node k trace hAnc
    simp only [MarketAccepts] at hAcc
    rw [hDead] at hAcc
    cases hAcc

/--
  **Cached-Lease Divergence (Pins Why Lease TTLs / Live Market Checks Are Load-Bearing):**
  If a node is initially live under `O`, a blackbox that cached an OTP from `O` can still
  succeed locally (`execBlackbox O n`), while the live oracle after `revokeKey O k` rejects it.
  Therefore, offline cached OTPs MUST carry short expiry bounds, and markets MUST verify
  against the current oracle state rather than trusting an unbounded pre-revocation lease.
-/
theorem cached_lease_diverges_on_revocation :
    ∃ (O : Oracle) (n : Node) (k : KeyId),
      (execBlackbox O n).isOk = true ∧
      (execBlackbox (revokeKey O k) n).isOk = false := by
  let O : Oracle := {
    keyActive := fun _ => true
    fnAllowed := fun _ => true
    nodePresent := fun _ => true
  }
  let leaf : Node := .leaf "data:alice_income" "key:alice_1" "h:aaa"
  let score : Node := .derived "score:credit_v1" "fn:score_v1" "key:score_1" [leaf]
  refine ⟨O, score, "key:alice_1", ?_, ?_⟩
  · rfl
  · rfl

end Rhizomatic.CapabilityDAG
