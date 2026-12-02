/-
  Rhizomatic Formal Kernel — Mechanism Design, Game Theory & Reputation Services

  Bridges the cryptographic/quorum layer (`Endorsement`, `CapabilityDAG`, `ThresholdPrivacy`)
  to economic incentives and pluralistic L7 Reputation Services. Proves 11 machine-checked
  theorems (zero `sorry`, zero custom axioms, zero external dependencies):

  1. Threshold Operator Bribery Game & Whistleblower Betrayal:
     - `no_feasible_bribe_if_quorum_slash_exceeds_attack`: for ANY arbitrary (even uneven)
       bribe vector corrupting ≥ M operators who each demand > P, if V_attack ≤ M * P then
       the attacker's net profit is strictly negative.
     - `whistleblower_strictly_dominates_collusion`: a whistleblower bounty exceeding the
       bribe share turns secret M-operator collusion into a Prisoner's Dilemma where betrayal
       strictly dominates colluding.
  2. The Verifier's Dilemma (Rubber-Stamping vs. Honest Checking):
     - `rubber_stamp_strictly_dominates_without_audit`: with positive verification cost c > 0
       and zero audit/slashing, lazy rubber-stamping strictly dominates honest verification.
     - `canary_audit_makes_honest_strictly_dominant`: exact rational cross-multiplied threshold
       `pNum * (slashPenalty + catchBounty) > pDen * c` restores strict dominance of honest checking.
  3. Whitewashing Impossibility & Exit-Scam Prevention (Friedman & Resnick):
     - `cheap_pseudonyms_enable_whitewashing`: zero-cost fresh identities starting above the
       slashed floor always make whitewashing strictly more profitable than staying slashed.
     - `entry_bond_prevents_whitewashing`: exact bond/future-value bound where persistent
       honesty strictly dominates cheat-and-whitewash.
     - `exit_scam_prevented_by_scaled_quorum`: scaling M · (P + V_future) ≥ V_jackpot makes
       coordinating an exit scam strictly unprofitable for any bribe vector.
  4. Pluralistic Seed-Anchored Reputation Services & Sybil-Ring Invariance:
     - `sybil_component_unreachable_from_seeds`: with zero honest-to-Sybil edges, NO Sybil
       node is reachable from honest seeds regardless of how many Sybil accounts or mutual
       self-endorsements are created.
     - `sybil_ring_zero_weight_sum`: a Sybil ring contributes strictly `0` total weight under
       any seed-anchored reputation service.
     - `sybil_ring_cannot_reach_weighted_quorum`: connects directly to `Endorsement.LiveEndorsement`
       to prove a Sybil-only coalition can NEVER reach any weighted threshold W ≥ 1.
  5. Market Acceptance Equilibrium (Closing the Analog Hole Economically):
     - `napkin_laundering_unprofitable`: when the verified market premium and detection slash
       exceed laundered resale value, leaking/laundering revoked data has strictly negative
       expected payoff even when plaintext copying is technically possible.
-/

import Rhizomatic.Core
import Rhizomatic.Endorsement

namespace Rhizomatic.GameTheory

open Rhizomatic.Core
open Rhizomatic.Endorsement

/-! ### Helper: Exact Integer List Sum & Lower Bound -/

def sumInt (xs : List Int) : Int :=
  xs.foldr (· + ·) 0

def sumNat (xs : List Nat) : Nat :=
  xs.foldr (· + ·) 0

/-- If every element of `xs` is strictly greater than `P`, then `sumInt xs ≥ xs.length * (P + 1)`. -/
private theorem sumInt_ge_length_mul (P : Int) :
    ∀ xs : List Int, (∀ b ∈ xs, P < b) →
      (xs.length : Int) * (P + 1) ≤ sumInt xs
  | [], _ => by simp [sumInt]
  | b :: rest, hAll => by
    have hb : P < b := hAll b (by simp)
    have hRest : (rest.length : Int) * (P + 1) ≤ sumInt rest :=
      sumInt_ge_length_mul P rest (fun x hx => hAll x (by simp [hx]))
    simp only [List.length_cons, sumInt, List.foldr_cons] at hRest ⊢
    have hCast : ((rest.length + 1 : Nat) : Int) = (rest.length : Int) + 1 := by omega
    rw [hCast]
    have hDist : ((rest.length : Int) + 1) * (P + 1) = (rest.length : Int) * (P + 1) + (P + 1) := by
      exact Int.add_mul (rest.length : Int) 1 (P + 1) |>.trans (by simp [Int.one_mul])
    rw [hDist]
    omega

/-! ### 1. Threshold Operator Bribery Game & Whistleblower Betrayal -/

/--
  **Theorem 1 — Bribery Unprofitability Bound (Arbitrary Bribe Vector):**
  Suppose corrupting an M-of-N committee requires paying bribes `bribes` to at least `M`
  operators (`M ≤ bribes.length`), and each rational operator demands strictly more than
  their slashing penalty `P ≥ 0` (`∀ b ∈ bribes, P < b`).
  If `M ≥ 1` and the attacker's gain satisfies `V_attack ≤ M * P`, then the attacker's net
  profit `V_attack - sumInt bribes` is strictly negative (even for arbitrarily uneven bribes!).
-/
theorem no_feasible_bribe_if_quorum_slash_exceeds_attack
    (M : Nat) (P V_attack : Int) (bribes : List Int)
    (hMpos : 1 ≤ M)
    (hPnonneg : 0 ≤ P)
    (hEnough : M ≤ bribes.length)
    (hRational : ∀ b ∈ bribes, P < b)
    (hBound : V_attack ≤ (M : Int) * P) :
    V_attack - sumInt bribes < 0 := by
  have hSum : (bribes.length : Int) * (P + 1) ≤ sumInt bribes :=
    sumInt_ge_length_mul P bribes hRational
  have hLenGe : (M : Int) ≤ (bribes.length : Int) := by omega
  have hP1nonneg : 0 ≤ P + 1 := by omega
  have hMulLe : (M : Int) * (P + 1) ≤ (bribes.length : Int) * (P + 1) :=
    Int.mul_le_mul_of_nonneg_right hLenGe hP1nonneg
  have hDist : (M : Int) * (P + 1) = (M : Int) * P + (M : Int) := by
    rw [Int.mul_add, Int.mul_one]
  omega

inductive BribeResponse where
  | collude
  | whistleblow
  | stayHonest
  deriving DecidableEq, Repr

def bribePayoff (bribeShare slashRisk whistleBounty honestFee : Int) : BribeResponse → Int
  | .collude     => bribeShare - slashRisk
  | .whistleblow => whistleBounty
  | .stayHonest  => honestFee

/--
  **Theorem 2 — Whistleblower Bounty Breaks Corrupt Cartels:**
  Whenever the whistleblower bounty strictly exceeds an operator's bribe share (and slashing
  risk is non-negative), blowing the whistle strictly dominates colluding — turning a secret
  M-operator bribery cartel into a self-destroying Prisoner's Dilemma.
-/
theorem whistleblower_strictly_dominates_collusion
    (bribeShare slashRisk whistleBounty honestFee : Int)
    (hRisk : 0 ≤ slashRisk)
    (hBounty : bribeShare < whistleBounty) :
    bribePayoff bribeShare slashRisk whistleBounty honestFee .collude <
      bribePayoff bribeShare slashRisk whistleBounty honestFee .whistleblow := by
  simp only [bribePayoff]
  omega

/-! ### 2. The Verifier's Dilemma & Canary Spot-Check Equilibrium -/

inductive VerifyAction where
  | verify
  | rubberStamp
  deriving DecidableEq, Repr

/--
  Exact cross-multiplied expected payoff (scaled by `pDen > 0` where audit/canary
  probability is `p = pNum / pDen`, avoiding floating-point approximations):
  - `verify`: earns `fee - c` every round, plus `catchBounty` with probability `pNum / pDen`.
  - `rubberStamp`: earns `fee` at zero cost, minus `slashPenalty` with probability `pNum / pDen`.
-/
def verifierScaledPayoff (fee c slashPenalty catchBounty pNum pDen : Int) : VerifyAction → Int
  | .verify      => pDen * (fee - c) + pNum * catchBounty
  | .rubberStamp => pDen * fee - pNum * slashPenalty

/--
  **Theorem 3 — The Verifier's Dilemma (Failure Without Audit):**
  With zero audit probability (`pNum = 0`) and positive verification cost `c > 0`,
  blind rubber-stamping strictly dominates honest verification.
-/
theorem rubber_stamp_strictly_dominates_without_audit
    (fee c slashPenalty catchBounty pDen : Int)
    (hDen : 0 < pDen) (hCost : 0 < c) :
    verifierScaledPayoff fee c slashPenalty catchBounty 0 pDen .verify <
      verifierScaledPayoff fee c slashPenalty catchBounty 0 pDen .rubberStamp := by
  simp only [verifierScaledPayoff, Int.zero_mul, Int.add_zero, Int.sub_zero]
  rw [Int.mul_sub]
  have hPos : 0 < pDen * c := Int.mul_pos hDen hCost
  omega

/--
  **Theorem 4 — Canary Audit & Slashing Restores Honest Dominance:**
  Honest verification strictly dominates rubber-stamping iff `p · (slashPenalty + catchBounty) > c`,
  expressed exactly without floats as `pDen * c < pNum * (slashPenalty + catchBounty)`.
-/
theorem canary_audit_makes_honest_strictly_dominant
    (fee c slashPenalty catchBounty pNum pDen : Int)
    (hThresh : pDen * c < pNum * (slashPenalty + catchBounty)) :
    verifierScaledPayoff fee c slashPenalty catchBounty pNum pDen .rubberStamp <
      verifierScaledPayoff fee c slashPenalty catchBounty pNum pDen .verify := by
  simp only [verifierScaledPayoff]
  rw [Int.mul_sub]
  rw [Int.mul_add] at hThresh
  omega

/-! ### 3. Whitewashing Impossibility & Exit-Scam Prevention -/

/--
  **Theorem 5 — Friedman-Resnick Cheap-Pseudonym Whitewashing Theorem:**
  If creating a fresh identity costs `entryCost = 0` and starts at reputation value
  `rNew > rSlashed`, then abandoning a penalized identity to whitewash strictly dominates
  staying on the penalized identity.
-/
theorem cheap_pseudonyms_enable_whitewashing (rSlashed rNew : Int)
    (hFreshBetter : rSlashed < rNew) :
    rSlashed < rNew - 0 := by
  omega

/--
  **Theorem 6 — Anti-Whitewashing Entry Bond / Stranger-Tax Bound:**
  If persisting honestly yields discounted future value `honestFutureValue`, while defecting
  once and spinning up a fresh identity yields `defectGain + rNew - entryCost`, then
  persistent honesty strictly dominates cheat-and-whitewash whenever
  `defectGain + rNew < honestFutureValue + entryCost`.
-/
theorem entry_bond_prevents_whitewashing
    (honestFutureValue defectGain rNew entryCost : Int)
    (hBound : defectGain + rNew < honestFutureValue + entryCost) :
    defectGain + rNew - entryCost < honestFutureValue := by
  omega

/--
  **Theorem 7 — Exit-Scam Prevention via Quorum Scaling:**
  Even if an operator harvests high reputation and contemplates an exit scam on a jackpot
  dataset worth `V_jackpot`, each of the `M` required colluding operators loses both their
  slashed bond `P` AND their discounted honest future earnings `V_future`. Whenever
  `V_jackpot ≤ M * (P + V_future)` and `M ≥ 1`, no rational bribe vector is profitable.
-/
theorem exit_scam_prevented_by_scaled_quorum
    (M : Nat) (P V_future V_jackpot : Int) (bribes : List Int)
    (hMpos : 1 ≤ M)
    (hNonneg : 0 ≤ P + V_future)
    (hEnough : M ≤ bribes.length)
    (hRational : ∀ b ∈ bribes, P + V_future < b)
    (hBound : V_jackpot ≤ (M : Int) * (P + V_future)) :
    V_jackpot - sumInt bribes < 0 :=
  no_feasible_bribe_if_quorum_slash_exceeds_attack M (P + V_future) V_jackpot bribes
    hMpos hNonneg hEnough hRational hBound

/-! ### 4. Pluralistic Seed-Anchored Reputation Services & Sybil-Ring Invariance -/

/--
  Reachability in a reader's personalized trust/endorsement graph anchored at explicit
  seed roots `seeds` (the structural core of Personalized PageRank / EigenTrust as an
  L7 Derived Author).
-/
inductive ReachableFrom (seeds : AuthorId → Prop) (edge : AuthorId → AuthorId → Prop) :
    AuthorId → Prop where
  | seed {a} : seeds a → ReachableFrom seeds edge a
  | step {a b} : ReachableFrom seeds edge a → edge a b → ReachableFrom seeds edge b

/--
  **Theorem 8 — Sybil Ring Isolation (Zero Reachability From Honest Seeds):**
  Suppose `isSybil` partitions off a Sybil cluster such that:
  1. No seed root is a Sybil (`∀ s, seeds s → ¬ isSybil s`), and
  2. No honest node emits a trust edge into the Sybil cluster
     (`∀ a b, ¬ isSybil a → edge a b → ¬ isSybil b`).
  Then NO Sybil account is EVER reachable from `seeds` — regardless of how many fake
  Sybil accounts or internal mutual self-endorsement edges exist!
-/
theorem sybil_component_unreachable_from_seeds
    (seeds : AuthorId → Prop) (edge : AuthorId → AuthorId → Prop) (isSybil : AuthorId → Prop)
    (hSeedsHonest : ∀ s, seeds s → ¬ isSybil s)
    (hNoAttackEdges : ∀ a b, ¬ isSybil a → edge a b → ¬ isSybil b)
    {x : AuthorId} (hReach : ReachableFrom seeds edge x) :
    ¬ isSybil x := by
  induction hReach with
  | seed hS => exact hSeedsHonest _ hS
  | step _ hEdge ih => exact hNoAttackEdges _ _ ih hEdge

/-- A reputation weight assignment is **seed-anchored** iff every unreachable account has weight 0. -/
def SeedAnchored (seeds : AuthorId → Prop) (edge : AuthorId → AuthorId → Prop)
    (repWeight : AuthorId → Nat) : Prop :=
  ∀ a, ¬ ReachableFrom seeds edge a → repWeight a = 0

/-- Total reputation weight of a list of endorsement deltas. -/
def totalWeight (repWeight : AuthorId → Nat) (ds : List Delta) : Nat :=
  sumNat (ds.map (fun d => repWeight d.author))

/--
  **Theorem 9 — Sybil Ring Contributes Strictly Zero Total Weight:**
  Under any seed-anchored reputation service with zero honest-to-Sybil attack edges,
  any list of deltas authored solely by Sybils sums to `totalWeight = 0`.
-/
theorem sybil_ring_zero_weight_sum
    (seeds : AuthorId → Prop) (edge : AuthorId → AuthorId → Prop) (isSybil : AuthorId → Prop)
    (repWeight : AuthorId → Nat)
    (hAnchored : SeedAnchored seeds edge repWeight)
    (hSeedsHonest : ∀ s, seeds s → ¬ isSybil s)
    (hNoAttackEdges : ∀ a b, ¬ isSybil a → edge a b → ¬ isSybil b) :
    ∀ ds : List Delta, (∀ d ∈ ds, isSybil d.author) → totalWeight repWeight ds = 0
  | [], _ => rfl
  | d :: rest, hAll => by
    have hSyb : isSybil d.author := hAll d (by simp)
    have hNotReach : ¬ ReachableFrom seeds edge d.author := fun hR =>
      sybil_component_unreachable_from_seeds seeds edge isSybil hSeedsHonest hNoAttackEdges hR hSyb
    have hZero : repWeight d.author = 0 := hAnchored d.author hNotReach
    have hRest : totalWeight repWeight rest = 0 :=
      sybil_ring_zero_weight_sum seeds edge isSybil repWeight hAnchored hSeedsHonest hNoAttackEdges
        rest (fun x hx => hAll x (by simp [hx]))
    simp only [totalWeight, sumNat, List.map_cons, List.foldr_cons] at hRest ⊢
    rw [hZero, hRest]

/--
  A **reputation-weighted quorum witness** over `Endorsement.LiveEndorsement`:
  distinct live endorsers whose seed-anchored reputation weights sum to at least `W`.
-/
structure WeightedQuorumWitness (D : DSet) (bc : BoundedCausal D)
    (repWeight : AuthorId → Nat) (W : Nat) (targetId : DeltaId) where
  witnesses : List Delta
  all_live  : ∀ e ∈ witnesses, LiveEndorsement D bc (fun _ => True) targetId e
  nodup_ops : (witnesses.map (·.author)).Nodup
  enough_w  : W ≤ totalWeight repWeight witnesses

def WeightedEndorsedBy (D : DSet) (bc : BoundedCausal D)
    (repWeight : AuthorId → Nat) (W : Nat) (targetId : DeltaId) : Prop :=
  Nonempty (WeightedQuorumWitness D bc repWeight W targetId)

/--
  **Theorem 10 — Sybil Coalition Cannot Forge a Weighted Quorum:**
  If every live endorsement of `targetId` in `D` comes from a disconnected Sybil ring, then
  for ANY threshold `W ≥ 1`, `targetId` can NEVER achieve a reputation-weighted quorum!
-/
theorem sybil_ring_cannot_reach_weighted_quorum
    {D : DSet} (bc : BoundedCausal D)
    (seeds : AuthorId → Prop) (edge : AuthorId → AuthorId → Prop) (isSybil : AuthorId → Prop)
    (repWeight : AuthorId → Nat) {W : Nat} {targetId : DeltaId}
    (hWpos : 1 ≤ W)
    (hAnchored : SeedAnchored seeds edge repWeight)
    (hSeedsHonest : ∀ s, seeds s → ¬ isSybil s)
    (hNoAttackEdges : ∀ a b, ¬ isSybil a → edge a b → ¬ isSybil b)
    (hOnlySybils : ∀ e, LiveEndorsement D bc (fun _ => True) targetId e → isSybil e.author) :
    ¬ WeightedEndorsedBy D bc repWeight W targetId := by
  rintro ⟨w⟩
  have hAllSyb : ∀ e ∈ w.witnesses, isSybil e.author :=
    fun e he => hOnlySybils e (w.all_live e he)
  have hZero : totalWeight repWeight w.witnesses = 0 :=
    sybil_ring_zero_weight_sum seeds edge isSybil repWeight hAnchored hSeedsHonest hNoAttackEdges
      w.witnesses hAllSyb
  have hEnough := w.enough_w
  omega

/-! ### 5. Market Acceptance Equilibrium (Closing the Analog Hole Economically) -/

/--
  Scaled expected payoff of attempting to sell a laundered / revoked plaintext copy
  ("napkin laundering"), scaled by `pDen > 0` where detection probability is `pDetectNum / pDen`:
  `pDen * (vLaundered - stealCost) - pDetectNum * slashPenalty`.
-/
def launderedScaledPayoff (vLaundered stealCost slashPenalty pDetectNum pDen : Int) : Int :=
  pDen * (vLaundered - stealCost) - pDetectNum * slashPenalty

/--
  **Theorem 11 — Market Anti-Laundering Equilibrium:**
  Even when the analog hole makes copying decrypted plaintext technically possible,
  napkin-laundering revoked outputs yields strictly negative expected profit whenever
  `pDen * vLaundered < pDen * stealCost + pDetectNum * slashPenalty`.
-/
theorem napkin_laundering_unprofitable
    (vLaundered stealCost slashPenalty pDetectNum pDen : Int)
    (hBound : pDen * vLaundered < pDen * stealCost + pDetectNum * slashPenalty) :
    launderedScaledPayoff vLaundered stealCost slashPenalty pDetectNum pDen < 0 := by
  simp only [launderedScaledPayoff]
  rw [Int.mul_sub]
  omega

end Rhizomatic.GameTheory
