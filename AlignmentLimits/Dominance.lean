module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Linarith

/-! # Code-length bounds for finite mixtures of sequence predictors. -/

@[expose] public section

namespace AlignmentLimits

variable {α ι : Type*}

/-- Code length in nats at a sequence of positive probability.
To express it in bits, multiply by `1 / Real.log 2`. -/
noncomputable def codeLength (P : List α → ℝ) (x : List α) : ℝ :=
  -Real.log (P x)

/-- Nonnegative weights whose total is one. -/
def IsMixtureWeights [Fintype ι] (w : ι → ℝ) : Prop :=
  (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1

/-- A finite weighted mixture of sequence predictors. -/
def mixture [Fintype ι] (w : ι → ℝ) (P : ι → List α → ℝ) (x : List α) : ℝ :=
  ∑ j, w j * P j x

/-- **A. You can only foresee what you could already do.**
On any sequence assigned positive probability by a positively weighted component, the mixture's
code length is at most that component's code length plus the cost of its weight. -/
theorem mixture_codeLength_le [Fintype ι] (w : ι → ℝ) (P : ι → List α → ℝ)
    (x : List α) (i : ι) (hw : IsMixtureWeights w) (hP : ∀ j, 0 ≤ P j x)
    (hwi : 0 < w i) (hPi : 0 < P i x) :
    codeLength (mixture w P) x ≤ codeLength (P i) x - Real.log (w i) := by
  classical
  have hterm : w i * P i x ≤ mixture w P x :=
    Finset.single_le_sum (f := fun j ↦ w j * P j x)
      (fun j _ ↦ mul_nonneg (hw.1 j) (hP j)) (Finset.mem_univ i)
  have hpos := mul_pos hwi hPi
  have hlog := Real.log_le_log hpos hterm
  rw [Real.log_mul hwi.ne' hPi.ne'] at hlog
  unfold codeLength
  linarith

/-- **A′. A large advantage rules out representation at appreciable weight.**
If the successor saves more than `B` nats over the mixture on a sequence of positive
probability under both predictors, no component of weight at least `exp (-B)` equals it. -/
theorem not_represented_of_codeLength_advantage [Fintype ι] (w : ι → ℝ)
    (P : ι → List α → ℝ) (q : List α → ℝ) (x : List α) (B : ℝ)
    (hw : IsMixtureWeights w) (hP : ∀ j, 0 ≤ P j x)
    (hq : 0 < q x) (_hmix : 0 < mixture w P x)
    (hgain : B < codeLength (mixture w P) x - codeLength q x) :
    ¬ ∃ i, P i = q ∧ Real.exp (-B) ≤ w i := by
  rintro ⟨i, rfl, hweight⟩
  have hwi := (Real.exp_pos (-B)).trans_le hweight
  have hbound := mixture_codeLength_le w P x i hw hP hwi hq
  have hlog := Real.log_le_log (Real.exp_pos (-B)) hweight
  rw [Real.log_exp] at hlog
  linarith

example : codeLength (mixture (fun _ : Unit ↦ 1) (fun (_ : Unit) (_ : List Bool) ↦ 1)) [] ≤
    codeLength (fun _ : List Bool ↦ 1) [] - Real.log 1 := by
  apply mixture_codeLength_le _ _ _ ()
  · exact ⟨fun _ ↦ zero_le_one, by simp⟩
  · intro _
    exact zero_le_one
  · exact zero_lt_one
  · exact zero_lt_one

example : ¬ ∃ i : Unit, (fun _ : List Bool ↦ Real.exp (-1)) = (fun _ ↦ 1) ∧
    Real.exp (-(0 : ℝ)) ≤ (fun _ : Unit ↦ (1 : ℝ)) i := by
  apply not_represented_of_codeLength_advantage
    (w := fun _ : Unit ↦ 1) (P := fun _ _ ↦ Real.exp (-1))
    (q := fun _ : List Bool ↦ 1) (x := []) (B := 0)
  · exact ⟨fun _ ↦ zero_le_one, by simp⟩
  · intro _
    exact (Real.exp_pos _).le
  · exact zero_lt_one
  · simpa [mixture] using Real.exp_pos (-1)
  · simp [codeLength, mixture]

end AlignmentLimits
