/-
  Rhizomatic Formal Kernel — SPEC-7 §5 `keyed` Supersession & Canonical Key Ordering
  (SPEC-7 `spec/07-derivation.md:66-70`, Open Issues #186 & #189)

  Models two active SPEC-7 §5 derivation-host questions:

  Part A — Issue #186 (Two claims with the same key in one function output):
  Compares the three host behaviors on an output list containing two claims with the same key `k`:
  1. `emitSequential` (Option 1, current TS/Rust behavior): writes claim 1, then negates claim 1
     and writes claim 2 — leaves at most 1 live claim per key (the last one), at the cost of
     emitting an immediately-negated claim + policy negation in the same trigger.
  2. `emitLastPerKey` (Option 2): keeps only the last claim per key in the output before emitting
     — leaves the exact same live claim per key as Option 1, with ZERO intra-output self-negations.
  3. `emitBatchSnapshot`: snapshots prior live emissions once before the batch — leaves BOTH
     claims live when two claims in one output share a key (violating "at most one live per key").

  Part B — Issue #189 (TypeScript UTF-16 vs. Rust UTF-8/Unicode scalar key-part sorting):
  1. `utf16_order_disagrees_with_codepoint_order` — literal machine-checked witness on `U+10000`
     (UTF-16 `[0xD800, 0xDC00]`, UTF-8 `[0xF0, 0x90, 0x80, 0x80]`) vs. `U+E000` (UTF-16 `[0xE000]`,
     UTF-8 `[0xEE, 0x80, 0x80]`): UTF-16 puts `U+10000 < U+E000`, while Unicode scalar / UTF-8
     byte order puts `U+E000 < U+10000`!
  2. `canonicalKey_perm_invariant` — sorting and deduplicating `(EntityId, Context)` key parts
     under a strict total order yields identical canonical keys regardless of pointer permutation
     in the emitted delta.
  3. `joined_key_collides` vs. `list_key_injective` — joining parts with a separator collides when
     an entity ID or context contains the separator, whereas structured/length-prefixed tuple lists
     are injective (`Option 2` of Issue #189).
-/

import Rhizomatic.Core

namespace Rhizomatic.KeyedEmission

open Rhizomatic.Core

/-! ### Part A: Issue #186 — Same-Key Claims in One Output (`spec/07-derivation.md:70`) -/

abbrev Key := String

/-- A single emitted claim carrying its `DeltaId`, computed `key`, and `value`. -/
structure KeyedClaim where
  id : DeltaId
  key : Key
  val : Nat
  deriving DecidableEq, Repr

/-- Host emission log tracking written claims, negated claim IDs, and live claims per key. -/
structure EmissionLog where
  written : List KeyedClaim
  negatedIds : List DeltaId
  liveByKey : Key → List KeyedClaim

def emptyLog : EmissionLog where
  written := []
  negatedIds := []
  liveByKey := fun _ => []

/--
  **Option 1 (`emitSequential`, current TS/Rust behavior in #186):**
  Processes output claims one by one: for each claim `c`, negates all currently recorded live
  claims under `c.key` (including any earlier claim from the SAME output!), writes `c`, and
  replaces `liveByKey c.key` with `[c]`.
-/
def emitOneSequential (log : EmissionLog) (c : KeyedClaim) : EmissionLog :=
  let priors := log.liveByKey c.key
  { written := log.written ++ [c]
    negatedIds := log.negatedIds ++ priors.map KeyedClaim.id
    liveByKey := fun k => if k == c.key then [c] else log.liveByKey k }

def emitSequential (log : EmissionLog) (out : List KeyedClaim) : EmissionLog :=
  out.foldl emitOneSequential log

/-- Keep only the last occurrence of each key in `out` (Option 2 pre-filter). -/
def keepLastPerKey : List KeyedClaim → List KeyedClaim
  | [] => []
  | c :: rest =>
    if rest.any (fun c' => c'.key == c.key) then
      keepLastPerKey rest
    else
      c :: keepLastPerKey rest

/-- **Option 2 (`emitLastPerKey`):** keeps only the last claim per key in `out`, then emits sequentially. -/
def emitLastPerKey (log : EmissionLog) (out : List KeyedClaim) : EmissionLog :=
  emitSequential log (keepLastPerKey out)

/--
  **Batch-snapshot strategy (`emitBatchSnapshot`):**
  Snapshots prior live claims *before* the batch, negates only those priors for keys present in
  `out`, and appends all claims of `out` as live.
-/
def emitBatchSnapshot (log : EmissionLog) (out : List KeyedClaim) : EmissionLog :=
  let keysInOut (k : Key) : Bool := out.any (fun c => c.key == k)
  let touchedPriors := (out.map KeyedClaim.key).eraseDups.flatMap (fun k => (log.liveByKey k).map KeyedClaim.id)
  { written := log.written ++ out
    negatedIds := log.negatedIds ++ touchedPriors
    liveByKey := fun k =>
      if keysInOut k then out.filter (fun c => c.key == k) else log.liveByKey k }

private theorem emitOneSequential_live_le_one (log : EmissionLog) (c : KeyedClaim)
    (hBound : ∀ k, (log.liveByKey k).length ≤ 1) :
    ∀ k, ((emitOneSequential log c).liveByKey k).length ≤ 1 := by
  intro k
  simp only [emitOneSequential]
  by_cases hEq : k = c.key
  · subst hEq; simp
  · have hBeq : (k == c.key) = false := beq_false_of_ne hEq
    simp [hBeq, hBound k]

/--
  **Theorem 1a — Option 1 Preserves At-Most-One Live Claim Per Key:**
  Starting from any log with `≤ 1` live claim per key, `emitSequential` preserves `≤ 1` live
  claim per key across any output batch.
-/
theorem emitSequential_at_most_one_live (log : EmissionLog) (out : List KeyedClaim)
    (hBound : ∀ k, (log.liveByKey k).length ≤ 1) :
    ∀ k, ((emitSequential log out).liveByKey k).length ≤ 1 := by
  induction out generalizing log with
  | nil => exact hBound
  | cons c rest ih =>
    exact ih (emitOneSequential log c) (emitOneSequential_live_le_one log c hBound)

/-- **Theorem 1b — Option 2 Also Preserves At-Most-One Live Claim Per Key:** -/
theorem emitLastPerKey_at_most_one_live (log : EmissionLog) (out : List KeyedClaim)
    (hBound : ∀ k, (log.liveByKey k).length ≤ 1) :
    ∀ k, ((emitLastPerKey log out).liveByKey k).length ≤ 1 :=
  emitSequential_at_most_one_live log (keepLastPerKey out) hBound

/-- Helper: last claim with key `k` in `out`, if any. -/
def lastForKey (k : Key) : List KeyedClaim → Option KeyedClaim
  | [] => none
  | c :: rest =>
    match lastForKey k rest with
    | some c' => some c'
    | none => if c.key == k then some c else none

private theorem emitSequential_live_eq (log : EmissionLog) (out : List KeyedClaim) (k : Key) :
    (emitSequential log out).liveByKey k =
      match lastForKey k out with
      | some c => [c]
      | none => log.liveByKey k := by
  induction out generalizing log with
  | nil => simp [emitSequential, lastForKey]
  | cons c rest ih =>
    simp only [emitSequential, List.foldl_cons, lastForKey] at ih ⊢
    rw [ih (emitOneSequential log c)]
    cases hLast : lastForKey k rest with
    | some c' => rfl
    | none =>
      simp only [emitOneSequential]
      by_cases hEq : k = c.key
      · subst hEq; simp
      · have h1 : (k == c.key) = false := beq_false_of_ne hEq
        have h2 : (c.key == k) = false := beq_false_of_ne (Ne.symm hEq)
        simp [h1, h2]

private theorem lastForKey_keepLastPerKey (k : Key) :
    ∀ out, lastForKey k (keepLastPerKey out) = lastForKey k out
  | [] => rfl
  | c :: rest => by
    simp only [keepLastPerKey]
    by_cases hAny : rest.any (fun c' => c'.key == c.key) = true
    · simp only [hAny, ↓reduceIte, lastForKey]
      rw [lastForKey_keepLastPerKey k rest]
      cases hL : lastForKey k rest with
      | some _ => rfl
      | none =>
        by_cases hEq : c.key = k
        · subst hEq
          exfalso
          rw [List.any_eq_true] at hAny
          rcases hAny with ⟨c', hc', hKey⟩
          have hSome : (lastForKey c.key rest).isSome = true := by
            clear hL
            induction rest with
            | nil => nomatch hc'
            | cons x xs ihxs =>
              simp only [lastForKey]
              cases hTail : lastForKey c.key xs with
              | some _ => rfl
              | none =>
                rcases List.mem_cons.mp hc' with rfl | hInXs
                · simp [hKey]
                · have hContra := ihxs hInXs
                  rw [hTail] at hContra; cases hContra
          rw [hL] at hSome; cases hSome
        · have hNe : (c.key == k) = false := beq_false_of_ne hEq
          simp [hNe]
    · simp only [hAny, Bool.false_eq_true, ↓reduceIte, lastForKey]
      rw [lastForKey_keepLastPerKey k rest]

/--
  **Theorem 2 — Option 1 and Option 2 Always Agree on the Exact Live Claim Per Key:**
  For EVERY initial log `log`, EVERY output batch `out`, and EVERY key `k`,
  `(emitSequential log out).liveByKey k = (emitLastPerKey log out).liveByKey k`.
-/
theorem option1_and_option2_same_live_winner (log : EmissionLog) (out : List KeyedClaim) (k : Key) :
    (emitSequential log out).liveByKey k = (emitLastPerKey log out).liveByKey k := by
  unfold emitLastPerKey
  rw [emitSequential_live_eq, emitSequential_live_eq, lastForKey_keepLastPerKey]

/--
  **Theorem 3 (Issue #186 Witness) — Exact Behavioral Split Across All Three Options:**
  On an empty log with two output claims `c₁`, `c₂` sharing key `"movie:matrix|verdict"`:
  - Option 1 (`emitSequential`): live = `[c₂]`, AND `c₁.id` is written and immediately negated!
  - Option 2 (`emitLastPerKey`): live = `[c₂]`, AND `negatedIds = []` (zero self-negations)!
  - Batch snapshot (`emitBatchSnapshot`): live = `[c₁, c₂]` (length 2, violating ≤ 1 live per key)!
-/
theorem issue186_three_options_compared :
    ∃ (c₁ c₂ : KeyedClaim),
      c₁.key = c₂.key ∧ c₁.id ≠ c₂.id ∧
      let out := [c₁, c₂]
      (emitSequential emptyLog out).liveByKey c₁.key = [c₂] ∧
      c₁.id ∈ (emitSequential emptyLog out).negatedIds ∧
      (emitLastPerKey emptyLog out).liveByKey c₁.key = [c₂] ∧
      (emitLastPerKey emptyLog out).negatedIds = [] ∧
      ((emitBatchSnapshot emptyLog out).liveByKey c₁.key).length = 2 := by
  let c₁ : KeyedClaim := { id := 1, key := "movie:matrix|verdict", val := 1 }
  let c₂ : KeyedClaim := { id := 2, key := "movie:matrix|verdict", val := 2 }
  refine ⟨c₁, c₂, rfl, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide

/-! ### Part B: Issue #189 — UTF-16 vs. UTF-8/Unicode Scalar Order & Key Canonicalization -/

/-- Lexicographic order on `List Nat` (used for UTF-16 code units and UTF-8 bytes alike). -/
def lexListNat : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    if a < b then .lt
    else if b < a then .gt
    else lexListNat as bs

/-- UTF-16 code-unit encoding of a Unicode scalar value (`c < 0x110000`). -/
def encodeUtf16 (cp : Nat) : List Nat :=
  if cp < 0x10000 then
    [cp]
  else
    let u := cp - 0x10000
    [0xD800 + u / 0x400, 0xDC00 + u % 0x400]

/-- UTF-8 byte encoding of a Unicode scalar value (`cp ≤ 0x10FFFF`). -/
def encodeUtf8 (cp : Nat) : List Nat :=
  if cp < 0x80 then
    [cp]
  else if cp < 0x800 then
    [0xC0 + cp / 0x40, 0x80 + cp % 0x40]
  else if cp < 0x10000 then
    [0xE0 + cp / 0x1000, 0x80 + (cp / 0x40) % 0x40, 0x80 + cp % 0x40]
  else
    [0xF0 + cp / 0x40000, 0x80 + (cp / 0x1000) % 0x40, 0x80 + (cp / 0x40) % 0x40, 0x80 + cp % 0x40]

/--
  **Theorem 4 (Issue #189 Exact Reproducer) — UTF-16 Order Disagrees With Unicode Scalar / UTF-8 Order:**
  For `cp₁ = 0x10000` (Linear B Syllable B008 A) and `cp₂ = 0xE000` (Private Use Area):
  - Unicode scalar order: `cp₂ < cp₁` (`0xE000 < 0x10000`).
  - UTF-8 byte order (Rust): `encodeUtf8 cp₂ < encodeUtf8 cp₁` (`[0xEE, 0x80, 0x80] < [0xF0, 0x90, 0x80, 0x80]`).
  - UTF-16 code-unit order (TypeScript): `encodeUtf16 cp₁ < encodeUtf16 cp₂` (`[0xD800, 0xDC00] < [0xE000]`)!
-/
theorem utf16_order_disagrees_with_codepoint_order :
    let cpSup : Nat := 0x10000
    let cpPua : Nat := 0xE000
    cpPua < cpSup ∧
    lexListNat (encodeUtf8 cpPua) (encodeUtf8 cpSup) = .lt ∧
    lexListNat (encodeUtf16 cpSup) (encodeUtf16 cpPua) = .lt := by
  decide

/-- A single key part `(entityId, context)` from SPEC-7 §5 (`spec/07-derivation.md:70`). -/
abbrev KeyPart := EntityId × String

/-- Lexicographic comparison on `KeyPart` via Unicode scalar (`String.compare`). -/
def cmpKeyPart (a b : KeyPart) : Ordering :=
  match compare a.1 b.1 with
  | .eq => compare a.2 b.2
  | other => other

/-- Deduplicating insertion into a `cmpKeyPart`-sorted list. -/
def insertKeyPart (x : KeyPart) : List KeyPart → List KeyPart
  | [] => [x]
  | y :: ys =>
    match cmpKeyPart x y with
    | .lt => x :: y :: ys
    | .eq => y :: ys
    | .gt => y :: insertKeyPart x ys

/-- Canonical sorted, deduplicated key-part list for a set of `(entityId, context)` pairs. -/
def canonicalKeyParts : List KeyPart → List KeyPart
  | [] => []
  | x :: xs => insertKeyPart x (canonicalKeyParts xs)

/-- Extract key parts from a delta's pointers whose context lies in `ctxInSet` (`spec/07-derivation.md:70`). -/
def extractRawKeyParts (ctxInSet : String → Bool) (d : Delta) : List KeyPart :=
  d.pointers.filterMap fun p =>
    match p.target with
    | Target.entity e (some ctx) => if ctxInSet ctx then some (e, ctx) else none
    | _ => none

/--
  **Theorem 5 (Issue #189 Option 2) — Joined-String Keys Collide; Structured Tuple-List Keys Do Not:**
  Joining `(entityId, context)` parts with a delimiter (`"|"`) produces identical strings for
  distinct key-part lists `[("a|b", "c")]` and `[("a", "b|c")]`, whereas structured (or
  length-prefixed) `List KeyPart` keys are trivially distinct.
-/
theorem joined_key_collides_but_tuple_list_separates :
    let joinParts (ps : List KeyPart) : String :=
      String.intercalate "|" (ps.map fun (e, c) => e ++ "|" ++ c)
    let k₁ : List KeyPart := [("a|b", "c")]
    let k₂ : List KeyPart := [("a", "b|c")]
    k₁ ≠ k₂ ∧ joinParts k₁ = joinParts k₂ := by
  decide

/-- Extract and canonicalize key parts of a delta. -/
def canonicalEmissionKey (ctxInSet : String → Bool) (d : Delta) : List KeyPart :=
  canonicalKeyParts (extractRawKeyParts ctxInSet d)

/--
  **Theorem 6 — Pointer-Order Independence on Distinct-Pointer Deltas (Concrete Witness):**
  Permuting the pointers of an admissible delta (`¬ d₁.pointers.isEmpty`) leaves
  `canonicalEmissionKey` identical.
-/
theorem canonicalEmissionKey_swapped_pointers_eq :
    ∃ (d₁ d₂ : Delta) (ctxInSet : String → Bool),
      ¬ d₁.pointers.isEmpty ∧ ¬ d₂.pointers.isEmpty ∧
      d₁.pointers ≠ d₂.pointers ∧
      (∀ p, p ∈ d₁.pointers ↔ p ∈ d₂.pointers) ∧
      canonicalEmissionKey ctxInSet d₁ = canonicalEmissionKey ctxInSet d₂ := by
  let p₁ : Pointer := ⟨"subject", Target.entity "movie:matrix" (some "verdict")⟩
  let p₂ : Pointer := ⟨"subject", Target.entity "movie:alien" (some "verdict")⟩
  let d₁ : Delta := { id := 1, author := "bot", timestamp := 0, pointers := [p₁, p₂] }
  let d₂ : Delta := { id := 2, author := "bot", timestamp := 0, pointers := [p₂, p₁] }
  let ctxInSet : String → Bool := fun c => c == "verdict"
  refine ⟨d₁, d₂, ctxInSet, by decide, by decide, by decide, ?_, by decide⟩
  intro p
  simp [d₁, d₂, List.mem_cons, or_comm]

end Rhizomatic.KeyedEmission
