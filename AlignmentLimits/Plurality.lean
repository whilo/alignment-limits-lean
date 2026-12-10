module

public import AlignmentLimits.Dominance
import Mathlib.Tactic.NormNum

/-! # Uniform pooling of sequence predictors. -/

@[expose] public section

namespace AlignmentLimits

variable {α ι : Type*}

/-- A mixture that assigns the same weight to every observer. -/
noncomputable def uniformMixture [Fintype ι] (M : ι → List α → ℝ) : List α → ℝ :=
  mixture (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) M

private theorem uniform_weights [Fintype ι] [Nonempty ι] :
    IsMixtureWeights (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) := by
  have hk : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), by simp [hk]⟩

/-- **C. Independent observers are cheap and powerful.**
The uniform pool of `k` observers pays at most `log k` nats more than any observer that
assigns positive probability to the sequence. The inequality holds for arbitrary predictors. -/
theorem uniform_codeLength_le [Fintype ι] [Nonempty ι] (M : ι → List α → ℝ)
    (x : List α) (j : ι) (hM : ∀ i, 0 ≤ M i x) (hj : 0 < M j x) :
    codeLength (uniformMixture M) x ≤ codeLength (M j) x + Real.log (Fintype.card ι) := by
  have hk : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simpa [uniformMixture, Real.log_inv, sub_neg_eq_add] using
    mixture_codeLength_le _ M x j uniform_weights hM (inv_pos.mpr hk) hj

/-- **C. Pooling identical observers adds nothing.**
If every member of a nonempty pool uses the same predictor, the uniform mixture equals it. -/
theorem uniformMixture_eq_of_identical [Fintype ι] [Nonempty ι]
    (M : ι → List α → ℝ) (M₀ : List α → ℝ) (hM : ∀ j, M j = M₀) :
    uniformMixture M = M₀ := by
  have hk : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  funext x
  simp [uniformMixture, mixture, hM, hk]

example : codeLength (uniformMixture (fun _ : Fin 2 ↦ fun _ : List Bool ↦ 1)) [] ≤
    codeLength (fun _ : List Bool ↦ 1) [] + Real.log 2 := by
  simpa using uniform_codeLength_le
    (fun _ : Fin 2 ↦ fun _ : List Bool ↦ (1 : ℝ)) [] 0 (fun _ ↦ zero_le_one) zero_lt_one

example : uniformMixture (fun _ : Fin 2 ↦ fun _ : List Bool ↦ 1) = (fun _ ↦ 1) :=
  uniformMixture_eq_of_identical _ _ (fun _ ↦ rfl)

/-- A predictor that assigns mass 3/4 to its preferred letter and 1/4 to the other. -/
noncomputable def binaryObserver (preferred : Bool) : List Bool → ℝ
  | [b] => if b = preferred then 3 / 4 else 1 / 4
  | _ => 0

/-- Worst-case code length over the two sequences of length one. -/
noncomputable def binaryWorstCase (P : List Bool → ℝ) : ℝ :=
  max (codeLength P [false]) (codeLength P [true])

/-- **C. Complementary observers can beat both individual worst cases.**
For opposite preferences on a two-letter alphabet, the uniform pool has strictly smaller
worst-case code length on the two singleton sequences than either individual predictor. -/
theorem binary_pool_strictly_better (j : Bool) :
    binaryWorstCase (uniformMixture binaryObserver) < binaryWorstCase (binaryObserver j) := by
  have hhalf (b : Bool) : uniformMixture binaryObserver [b] = 1 / 2 := by
    cases b <;> norm_num [uniformMixture, mixture, binaryObserver]
  have hquarter : binaryObserver j [!j] = 1 / 4 := by
    cases j <;> norm_num [binaryObserver]
  calc
    binaryWorstCase (uniformMixture binaryObserver) = -Real.log (1 / 2) := by
      simp [binaryWorstCase, codeLength, hhalf]
    _ < codeLength (binaryObserver j) [!j] := by
      rw [codeLength, hquarter]
      exact neg_lt_neg (Real.log_lt_log (by norm_num) (by norm_num))
    _ ≤ binaryWorstCase (binaryObserver j) := by
      cases j
      · exact le_max_right _ _
      · exact le_max_left _ _

example (j : Bool) : binaryObserver j [false] + binaryObserver j [true] = 1 ∧
    0 < binaryObserver j [false] ∧ 0 < binaryObserver j [true] := by
  cases j <;> norm_num [binaryObserver]

end AlignmentLimits
