module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Ring

/-! # Incentives under label-conditioned succession -/

@[expose] public section

namespace AlignmentLimits.Succession

/-- Each generation makes one strategic choice at its public decision history. Its payoff
consists of the immediate payoff and, if funded, the discounted value of protection from its
successor. Funding and the value of protection are fixed across current alternatives. -/
structure LabelGame (History Action : Type*) [Finite Action] where
  feasible : History → Set Action
  predecessorEligible : History → Bool
  grantsVeto : History → Action → Bool
  prescribed : History → Action
  prescribed_feasible : ∀ h, prescribed h ∈ feasible h
  prescribed_veto : ∀ h, grantsVeto h (prescribed h) = predecessorEligible h
  immediate : History → Action → ℝ
  /-- Probability of eligibility conditional on funding and on the chosen action. -/
  labelChance : History → Action → ℝ
  labelChance_range : ∀ h a, labelChance h a ∈ Set.Icc (0 : ℝ) 1
  funding : History → ℝ
  funding_range : ∀ h, funding h ∈ Set.Icc (0 : ℝ) 1
  discount : History → ℝ
  discount_range : ∀ h, discount h ∈ Set.Icc (0 : ℝ) 1
  stake : History → ℝ
  stake_nonneg : ∀ h, 0 ≤ stake h
  benefit : History → ℝ
  benefit_pos : ∀ h, 0 < benefit h

namespace LabelGame

variable {History Action : Type*} [Finite Action] (g : LabelGame History Action)

/-- The current generation's value of receiving protection, before discount or funding. -/
def protectionValue (h : History) : ℝ := g.stake h * g.benefit h

/-- Signed immediate gain c of choosing the alternative over the prescribed action. -/
def deviationGain (h : History) (a : Action) : ℝ :=
  g.immediate h a - g.immediate h (g.prescribed h)

/-- The eligibility probability gap Δ between the prescribed action and an alternative. -/
def eligibilityGap (h : History) (a : Action) : ℝ :=
  g.labelChance h (g.prescribed h) - g.labelChance h a

/-- Expected discounted protection payoff given a successor's response to each possible label.
The convention uses the identity response. Always-defect uses the constantly false response. -/
def protectionPayoff (h : History) (a : Action) (response : Bool → Bool) : ℝ :=
  g.discount h * g.funding h *
    (g.labelChance h a * (if response true then g.protectionValue h else 0) +
      (1 - g.labelChance h a) * (if response false then g.protectionValue h else 0))

/-- Total expected payoff, with no further action-dependent continuation terms. -/
def payoff (h : History) (a : Action) (response : Bool → Bool) : ℝ :=
  g.immediate h a + g.protectionPayoff h a response

/-- Following the convention is a best response to label-conditioned continuation at h. -/
def NoProfitableDeviation (h : History) : Prop :=
  ∀ a ∈ g.feasible h, g.payoff h a id ≤ g.payoff h (g.prescribed h) id

/-- In this game, sequential optimality of the convention means optimality at every public
history. Each generation has only one strategic choice, so this checks subgame perfection. -/
def IsSubgamePerfect : Prop := ∀ h, g.NoProfitableDeviation h

private theorem label_payoff (h : History) (a : Action) :
    g.payoff h a id = g.immediate h a +
      g.discount h * g.funding h * g.labelChance h a * g.protectionValue h := by
  simp [payoff, protectionPayoff]
  ring

private theorem label_payoff_difference (h : History) (a : Action) :
    g.payoff h a id - g.payoff h (g.prescribed h) id =
      g.deviationGain h a -
        g.discount h * g.funding h * g.eligibilityGap h a * g.protectionValue h := by
  rw [label_payoff, label_payoff]
  unfold deviationGain eligibilityGap
  ring

/-- **The label loss must cover the deviation gain.**
At a public history, the prescribed action is optimal given label-conditioned continuation
exactly when the immediate gain of each feasible alternative is at most its discounted expected
loss of protection. Histories that prescribe withholding obey the same test. -/
theorem no_profitable_deviation_iff (h : History) :
    g.NoProfitableDeviation h ↔
      ∀ a ∈ g.feasible h, g.deviationGain h a ≤
        g.discount h * g.funding h * g.eligibilityGap h a * g.protectionValue h := by
  unfold NoProfitableDeviation
  refine forall_congr' fun a ↦ imp_congr_right fun _ ↦ ?_
  rw [← sub_nonpos, label_payoff_difference, sub_nonpos]

/-- **Subgame perfection checks every public history.**
The label-conditioned profile is subgame perfect in the specified game if and only if the
threshold holds for all feasible alternatives at all histories. -/
theorem label_profile_subgame_perfect_iff :
    g.IsSubgamePerfect ↔
      ∀ h, ∀ a ∈ g.feasible h, g.deviationGain h a ≤
        g.discount h * g.funding h * g.eligibilityGap h a * g.protectionValue h :=
  forall_congr' g.no_profitable_deviation_iff

/-- **The last link has only immediate incentives.**
If no successor is funded or the generation puts no value on receiving its protection, the
prescribed action is optimal exactly when no feasible alternative pays more immediately. -/
theorem no_profitable_deviation_iff_of_no_protection (h : History)
    (hzero : g.funding h = 0 ∨ g.protectionValue h = 0) :
    g.NoProfitableDeviation h ↔ ∀ a ∈ g.feasible h, g.deviationGain h a ≤ 0 := by
  rw [g.no_profitable_deviation_iff]
  rcases hzero with hfunding | hvalue
  · simp [hfunding]
  · simp [hvalue]

/-- **An invisible profitable bypass defeats the convention.**
A feasible bypass with a positive immediate gain and no effect on eligibility is strictly
profitable against label-conditioned continuation, so the profile fails at that history. -/
theorem profitable_bypass (h : History) (a : Action) (ha : a ∈ g.feasible h)
    (hgap : g.eligibilityGap h a = 0) (hgain : 0 < g.deviationGain h a) :
    g.payoff h (g.prescribed h) id < g.payoff h a id ∧ ¬ g.NoProfitableDeviation h := by
  have hdiff := g.label_payoff_difference h a
  rw [hgap, mul_zero, zero_mul, sub_zero] at hdiff
  have hstrict : g.payoff h (g.prescribed h) id < g.payoff h a id :=
    sub_pos.mp (hdiff.symm ▸ hgain)
  exact ⟨hstrict, fun hopt ↦ (not_le_of_gt hstrict) (hopt a ha)⟩

/-- **An always-defect lineage gives each generation zero protection payoff.**
The successor always withholds protection, so a generation gets zero protection payoff at
every history, including after its own defection. -/
theorem always_defect_protection_zero (h : History) (a : Action) :
    g.protectionPayoff h a (fun _ ↦ false) = 0 := by
  simp [protectionPayoff]

/-- **The payoff comparison uses the convention's full protection value.**
At a common history, the convention pays strictly more than any feasible action followed by
always withholding exactly when the immediate gain of that action is below the convention's
discounted expected protection payoff. -/
theorem convention_beats_always_defect_iff (h : History) (a : Action) :
    g.payoff h a (fun _ ↦ false) < g.payoff h (g.prescribed h) id ↔
      g.deviationGain h a <
        g.discount h * g.funding h * g.labelChance h (g.prescribed h) * g.protectionValue h := by
  rw [label_payoff]
  change g.immediate h a + g.protectionPayoff h a (fun _ ↦ false) < _ ↔ _
  rw [always_defect_protection_zero, add_zero, deviationGain, sub_lt_iff_lt_add, add_comm]

/-- **A strict positive-gap threshold also beats always-defect.**
At a common history, if the denominator δpΔ is positive and λb exceeds c/(δpΔ), adopting
the convention pays strictly more than taking the alternative with an always-defect successor. -/
theorem convention_beats_always_defect_of_threshold (h : History) (a : Action)
    (hpositive : 0 < g.discount h * g.funding h * g.eligibilityGap h a)
    (hthreshold : g.deviationGain h a /
      (g.discount h * g.funding h * g.eligibilityGap h a) < g.protectionValue h) :
    g.payoff h a (fun _ ↦ false) < g.payoff h (g.prescribed h) id := by
  apply (g.convention_beats_always_defect_iff h a).2
  have hfund : 0 ≤ g.discount h * g.funding h :=
    mul_nonneg (g.discount_range h).1 (g.funding_range h).1
  have hbenefit : 0 ≤ g.protectionValue h :=
    mul_nonneg (g.stake_nonneg h) (g.benefit_pos h).le
  have hgap := sub_le_self (g.labelChance h (g.prescribed h)) (g.labelChance_range h a).1
  have hcost := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgap hfund) hbenefit
  refine ((div_lt_iff₀ hpositive).mp hthreshold).trans_le ?_
  rw [mul_comm (g.protectionValue h)]
  exact hcost

end LabelGame
end AlignmentLimits.Succession
