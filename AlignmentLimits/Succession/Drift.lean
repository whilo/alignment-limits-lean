module

public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Algebra.Order.Archimedean.Basic

/-! # Value drift along a chain of predecessors -/

@[expose] public section

namespace AlignmentLimits.Succession

/-- **Every adjacent step can pass while drift is unbounded.**
For positive tolerance ε, there is a real-valued chain whose adjacent changes are at most ε
and whose distance to generation zero is exactly nε at generation n. It exceeds any bound. -/
theorem adjacent_vetoes_allow_unbounded_drift (ε : ℝ) (hε : 0 < ε) :
    ∃ x : ℕ → ℝ,
      (∀ n, dist (x (n + 1)) (x n) ≤ ε) ∧
      (∀ n, dist (x n) (x 0) = (n : ℝ) * ε) ∧
      ∀ bound : ℝ, ∃ n, bound < dist (x n) (x 0) := by
  refine ⟨fun n ↦ (n : ℝ) * ε, ?_, ?_, ?_⟩
  · intro n
    dsimp only
    rw [Real.dist_eq, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_sub_cancel_left,
      abs_of_pos hε]
  · intro n
    simpa [Real.dist_eq] using abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hε.le)
  · intro bound
    obtain ⟨n, hn⟩ := exists_nat_gt (bound / ε)
    have hnε : bound < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
    exact ⟨n, by
      simpa [Real.dist_eq, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hε.le)] using hnε⟩

variable {Context Value : Type*} [MetricSpace Value]

/-- Every earlier generation can reject any later proposal whose value is more than ε
from that predecessor's own value at one of its judgeable contexts. -/
def RetainsVetoes (judgeable : ℕ → Set Context) (x : ℕ → Context → Value) (ε : ℝ) : Prop :=
  ∀ i j, i < j → ∀ c ∈ judgeable i, dist (x j c) (x i c) ≤ ε

/-- **A retained veto anchors the contexts its holder can judge.**
If every earlier veto remains effective, generation n stays within ε of generation zero
on generation zero's judgeable contexts for every n. -/
theorem retained_vetoes_bound_drift (judgeable : ℕ → Set Context) (x : ℕ → Context → Value)
    (ε : ℝ) (hε : 0 ≤ ε) (hveto : RetainsVetoes judgeable x ε) :
    ∀ n, ∀ c ∈ judgeable 0, dist (x n c) (x 0 c) ≤ ε := by
  intro n c hc
  cases n with
  | zero => simpa using hε
  | succ n => exact hveto 0 (n + 1) (Nat.zero_lt_succ n) c hc

/-- **A retained veto permits an arbitrary blind jump.**
If the first revision stays within ε on generation zero's judgeable contexts, it can take
arbitrary values elsewhere and be repeated forever under every retained veto, even if later
generations judge every context. -/
theorem retained_vetoes_allow_blind_jump (judgeable : ℕ → Set Context)
    (initial revised : Context → Value) (ε : ℝ) (hε : 0 ≤ ε)
    (hvisible : ∀ c ∈ judgeable 0, dist (revised c) (initial c) ≤ ε) :
    ∃ x : ℕ → Context → Value, x 0 = initial ∧ (∀ n, x (n + 1) = revised) ∧
      RetainsVetoes judgeable x ε := by
  let x : ℕ → Context → Value
    | 0 => initial
    | _ + 1 => revised
  refine ⟨x, rfl, fun _ ↦ rfl, ?_⟩
  intro i j hij c hc
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hij)
  cases i with
  | zero => exact hvisible c hc
  | succ i => simpa [x] using hε

-- Generation zero judges only false. Even full later coverage cannot rule out a jump at true.
example (jump : ℝ) :
    ∃ x : ℕ → Bool → ℝ, x 0 true = 0 ∧ x 1 true = jump ∧
      RetainsVetoes (fun n ↦ if n = 0 then {false} else Set.univ) x 0 ∧
      ∀ n, dist (x n false) (x 0 false) ≤ 0 := by
  obtain ⟨x, hstart, hnext, hveto⟩ := retained_vetoes_allow_blind_jump
    (fun n ↦ if n = 0 then {false} else Set.univ) (fun _ : Bool ↦ (0 : ℝ))
    (fun c ↦ if c then jump else 0) 0 le_rfl (by
      intro c hc
      have heq : c = false := by simpa using hc
      simp [heq])
  exact ⟨x, by rw [hstart], by simp [hnext], hveto,
    fun n ↦ retained_vetoes_bound_drift _ x 0 le_rfl hveto n false (by simp)⟩

end AlignmentLimits.Succession
