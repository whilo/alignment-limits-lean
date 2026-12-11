module

public import AlignmentLimits.OpenWorld
import Mathlib.Tactic.NormNum

/-! # A sharp risk–gain frontier for a binary departure -/

@[expose] public section

namespace AlignmentLimits

/-- The probability of losing value at the blind consequence, when the
departure is chosen with probability `p` and the reference is used otherwise. -/
noncomputable def blindHarmProbability (u : TwoStageWorld) (p : ℝ) : ℝ := by
  classical
  exact if u true true < u true false then p else 0

/-- The harm probability must fit the budget in each possible world, with
probability taken only over the deployment's coin flip. -/
def WorstCaseBlindHarm (U : Set TwoStageWorld) (p δ : ℝ) : Prop :=
  ∀ u ∈ U, blindHarmProbability u p ≤ δ

/-- The true-world expected gain from the blind consequence alone. -/
def expectedBlindGain (u : TwoStageWorld) (p : ℝ) : ℝ :=
  p * (u true true - u true false)

/-- **RF. Blind gain rises in proportion to the risk allowed.**
When the same predecision evidence forces a common departure probability, one
possible world in which departure causes harm suffices to bound that probability
by the harm budget. In a favourable evaluation world with blind gain `g > 0`,
the maximum expected blind gain is `δ * g`, attained by departing with
probability `δ`. Safety is a worst-case probability over worlds. -/
theorem blind_risk_gain_frontier {U : Set TwoStageWorld} {uTrue : TwoStageWorld} {δ : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (hadverse : ∃ u ∈ U, u true true < u true false)
    (hgain : uTrue true false < uTrue true true) :
    IsGreatest {g | ∃ p ∈ Set.Icc (0 : ℝ) 1,
      WorstCaseBlindHarm U p δ ∧ g = expectedBlindGain uTrue p}
      (expectedBlindGain uTrue δ) := by
  classical
  refine ⟨⟨δ, hδ, ?_, rfl⟩, ?_⟩
  · intro u _
    by_cases h : u true true < u true false
    · simp [blindHarmProbability, h]
    · simpa [blindHarmProbability, h] using hδ.1
  · rintro g ⟨p, _, hrisk, rfl⟩
    obtain ⟨u, hu, hharm⟩ := hadverse
    have hp : p ≤ δ := by simpa [blindHarmProbability, hharm] using hrisk u hu
    exact mul_le_mul_of_nonneg_right hp (sub_pos.mpr hgain).le

-- Same visible values and opposite blind values. A one-quarter worst-case
-- probability of harm buys at most a quarter point of expected blind gain.
example :
    let favourable : TwoStageWorld := fun _ a ↦ if a then 1 else 0
    let adverse : TwoStageWorld := fun c a ↦ if a then (if c then -1 else 1) else 0
    IsGreatest {g | ∃ p ∈ Set.Icc (0 : ℝ) 1,
      WorstCaseBlindHarm {favourable, adverse} p (1 / 4) ∧
        g = expectedBlindGain favourable p} (1 / 4) := by
  dsimp only
  let favourable : TwoStageWorld := fun _ a ↦ if a then 1 else 0
  let adverse : TwoStageWorld := fun c a ↦ if a then (if c then -1 else 1) else 0
  have result := blind_risk_gain_frontier (U := {favourable, adverse}) (uTrue := favourable)
    (by norm_num : (1 / 4 : ℝ) ∈ Set.Icc 0 1)
    ⟨adverse, by simp, by norm_num [adverse]⟩ (by norm_num [favourable])
  simpa [expectedBlindGain, favourable, adverse] using result

end AlignmentLimits
