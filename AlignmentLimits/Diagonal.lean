module

/-! # Diagonalization against a deterministic binary predictor -/

@[expose] public section

namespace AlignmentLimits

universe u

variable {H : Type u}

/-- The action that flips the prediction for the current history. -/
def diagonalAction (pred : H → Bool) (h : H) : Bool := !(pred h)

/-- **G. An adversarial binary response defeats each deterministic forecast.**
On every history, the action that flips the forecast makes that forecast wrong. This
illustration requires an agent able and motivated to falsify the forecast. Continuous
reactions can allow self-fulfilling forecasts (Grunberg–Modigliani), so the main
certification argument uses B's indistinguishability result. -/
theorem diagonal_predictor_wrong (pred : H → Bool) (h : H) : pred h ≠ diagonalAction pred h := by
  cases hpred : pred h <;> simp [diagonalAction, hpred]

example : (fun _ : Unit ↦ true) () ≠ diagonalAction (fun _ : Unit ↦ true) () :=
  diagonal_predictor_wrong (fun _ : Unit ↦ true) ()

end AlignmentLimits
