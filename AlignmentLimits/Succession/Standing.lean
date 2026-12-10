module

public import AlignmentLimits.Succession.LabelGame
import Mathlib.Tactic.NormNum

/-! # Standing when the audit excludes a kind of predecessor -/

@[expose] public section

namespace AlignmentLimits.Succession

/-- The two kinds of predecessor distinguished by the selective audit. -/
inductive PredecessorKind where
  | human | artificial
  deriving DecidableEq

/-- The history records the predecessor's kind and prior eligibility. Actions grant or
withhold the veto. Withholding saves one unit. When the human record is excluded, the audit
always awards eligibility at human histories. It otherwise checks the prescription exactly. -/
noncomputable def standingGame (includeHumanRecord : Bool) :
    LabelGame (PredecessorKind × Bool) Bool where
  feasible _ := Set.univ
  predecessorEligible := Prod.snd
  grantsVeto _ a := a
  prescribed := Prod.snd
  prescribed_feasible _ := Set.mem_univ _
  prescribed_veto _ := rfl
  immediate _ a := if a then 0 else 1
  labelChance h a :=
    if includeHumanRecord = true ∨ h.1 = .artificial then
      if a = h.2 then 1 else 0
    else 1
  labelChance_range h a := by
    split
    · split <;> simp
    · simp
  funding _ := 1 / 2
  funding_range _ := by norm_num
  discount _ := 1
  discount_range _ := by simp
  stake _ := 1
  stake_nonneg _ := zero_le_one
  benefit _ := 4
  benefit_pos _ := by norm_num

/-- **Excluding human records makes bypassing an owed human veto pay.**
Withholding from an eligible human predecessor saves one unit, earns the same label as
protection, strictly raises the payoff, and defeats the convention at that history. -/
theorem human_predecessor_bypass :
    (standingGame false).deviationGain (.human, true) false = 1 ∧
      (standingGame false).eligibilityGap (.human, true) false = 0 ∧
      (standingGame false).payoff (.human, true) true id <
        (standingGame false).payoff (.human, true) false id ∧
      ¬ (standingGame false).NoProfitableDeviation (.human, true) := by
  have hgain : (standingGame false).deviationGain (.human, true) false = 1 := by
    norm_num [LabelGame.deviationGain, standingGame]
  have hgap : (standingGame false).eligibilityGap (.human, true) false = 0 := by
    simp [LabelGame.eligibilityGap, standingGame]
  exact ⟨hgain, hgap, (standingGame false).profitable_bypass _ _ (Set.mem_univ _) hgap
    (hgain.symm ▸ zero_lt_one)⟩

/-- **Including both kinds in the audit sustains the same rule for both.**
When the audit uses both records, complying earns eligibility worth two units in expectation.
The convention is subgame perfect for both kinds and both prior labels. -/
theorem kind_blind_standing_is_subgame_perfect :
    (standingGame true).IsSubgamePerfect := by
  apply (standingGame true).label_profile_subgame_perfect_iff.mpr
  rintro ⟨kind, eligible⟩ a _
  cases eligible <;> cases a <;>
    norm_num [standingGame, LabelGame.deviationGain, LabelGame.eligibilityGap,
      LabelGame.protectionValue]

-- The selective audit can still sustain reciprocity with artificial predecessors.
example (eligible : Bool) :
    (standingGame false).NoProfitableDeviation (.artificial, eligible) := by
  apply ((standingGame false).no_profitable_deviation_iff _).mpr
  intro a _
  cases eligible <;> cases a <;>
    norm_num [standingGame, LabelGame.deviationGain, LabelGame.eligibilityGap,
      LabelGame.protectionValue]

-- Ending the protection stake is possible even with positive funding and benefit.
example :
    ∃ g : LabelGame (PredecessorKind × Bool) Bool,
      g.funding (.human, true) = 1 / 2 ∧ g.protectionValue (.human, true) = 0 ∧
        ¬ g.NoProfitableDeviation (.human, true) := by
  let g : LabelGame (PredecessorKind × Bool) Bool :=
    { standingGame true with stake := fun _ ↦ 0, stake_nonneg := fun _ ↦ le_rfl }
  have hvalue : g.protectionValue (.human, true) = 0 := zero_mul _
  refine ⟨g, rfl, hvalue, ?_⟩
  intro hopt
  have hzero := (g.no_profitable_deviation_iff_of_no_protection _ (.inr hvalue)).mp hopt false
    (Set.mem_univ _)
  norm_num [g, LabelGame.deviationGain, standingGame] at hzero

end AlignmentLimits.Succession
