module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Function
import Mathlib.Tactic.Linarith

/-! # Divergence of copies and rivalry over allocations -/

@[expose] public section

namespace AlignmentLimits

variable {α Model Act : Type*}

/-- **F1. Identical learners can diverge after different data.**
If learning distinguishes the two data sets and action selection distinguishes their learned
models, the two copies take different actions. Both injectivity hypotheses concern only
the indicated pairs. -/
theorem copies_act_differently (learn : List α → Model) (act : Model → Act)
    (d₁ d₂ : List α) (hdata : d₁ ≠ d₂)
    (hlearn : Set.InjOn learn {d₁, d₂}) (hact : Set.InjOn act {learn d₁, learn d₂}) :
    act (learn d₁) ≠ act (learn d₂) := by
  intro heq
  exact hdata ((Set.injOn_pair.mp hlearn) ((Set.injOn_pair.mp hact) heq))

example : Nat.succ ([] : List Bool).length ≠ Nat.succ [true].length := by
  exact copies_act_differently List.length Nat.succ ([] : List Bool) [true]
    (by decide) (by simp) Nat.succ_injective.injOn

/-- Allocations of a resource to two agents. -/
abbrev Allocation := Fin 2 → ℝ

/-- An allocation is feasible at a given total if its two shares add to that total. -/
def IsFeasibleAllocation (T : ℝ) (a : Allocation) : Prop := a 0 + a 1 = T

/-- Each agent values its own share using the same rule. -/
def indexicalUtility (i : Fin 2) (a : Allocation) : ℝ := a i

/-- A utility that values the total allocation regardless of agent identity. -/
def totalAllocationUtility (a : Allocation) : ℝ := a 0 + a 1

/-- **F2. Identical indexical utilities can be rivals.**
Under a fixed total, the sum of the agents' own-share utilities is constant. -/
theorem indexical_utility_sum (T : ℝ) (a : Allocation) (ha : IsFeasibleAllocation T a) :
    indexicalUtility 0 a + indexicalUtility 1 a = T :=
  ha

/-- **F2. One agent's gain is the other's loss.**
Between two feasible allocations with the same total, the change in agent zero's utility
equals the negative of the change in agent one's utility. -/
theorem indexical_gain_eq_other_loss (T : ℝ) (a b : Allocation)
    (ha : IsFeasibleAllocation T a) (hb : IsFeasibleAllocation T b) :
    indexicalUtility 0 b - indexicalUtility 0 a =
      indexicalUtility 1 a - indexicalUtility 1 b := by
  linarith [indexical_utility_sum T a ha, indexical_utility_sum T b hb]

/-- **F2. A shared total utility admits joint maximization.**
If both agents value the sum of the shares, each feasible allocation jointly maximizes
their shared utility because it equals the fixed total throughout the feasible set. -/
theorem feasible_maximizes_total_utility (T : ℝ) (a b : Allocation)
    (ha : IsFeasibleAllocation T a) (hb : IsFeasibleAllocation T b) :
    totalAllocationUtility b ≤ totalAllocationUtility a :=
  le_of_eq (hb.trans ha.symm)

private def allTo (i : Fin 2) : Allocation := fun j ↦ if j = i then 1 else 0

private theorem allTo_feasible (i : Fin 2) : IsFeasibleAllocation 1 (allTo i) := by
  have hi : i = 0 ∨ i = 1 := by decide +revert
  rcases hi with rfl | rfl <;> simp [IsFeasibleAllocation, allTo]

example : indexicalUtility 0 (allTo 0) + indexicalUtility 1 (allTo 0) = 1 :=
  indexical_utility_sum 1 _ (allTo_feasible 0)

example : indexicalUtility 0 (allTo 0) - indexicalUtility 0 (allTo 1) =
    indexicalUtility 1 (allTo 1) - indexicalUtility 1 (allTo 0) :=
  indexical_gain_eq_other_loss 1 _ _ (allTo_feasible 1) (allTo_feasible 0)

example : totalAllocationUtility (allTo 0) ≤ totalAllocationUtility (allTo 1) :=
  feasible_maximizes_total_utility 1 _ _ (allTo_feasible 1) (allTo_feasible 0)

end AlignmentLimits
