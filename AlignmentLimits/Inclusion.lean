module

public import Mathlib.Logic.Function.Basic

/-! # Recovering actions from exact world predictions -/

@[expose] public section

namespace AlignmentLimits

variable {E A O : Type*}

/-- **E. Predicting a world means predicting the agents in it.**
If each environment's observation distinguishes actions, a single decoder determined by
the observation map recovers every policy from its exact world predictions. Nonemptiness
allows a default action for observations outside the image. -/
theorem exists_policy_decoder [Nonempty A] (g : E → A → O)
    (hg : ∀ e, Function.Injective (g e)) :
    ∃ decode : E → O → A, ∀ (π : E → A) (pred : E → O),
      (∀ e, pred e = g e (π e)) → ∀ e, π e = decode e (pred e) := by
  refine ⟨fun e ↦ Function.invFun (g e), ?_⟩
  intro π pred hpred e
  rw [hpred e]
  exact (Function.leftInverse_invFun (hg e) (π e)).symm

/-- Decode by searching the supplied action list for a matching observation. -/
def decodeObservation [DecidableEq O] (g : E → A → O) (actions : List A) (fallback : A)
    (e : E) (observation : O) : A :=
  (actions.find? (fun a ↦ decide (g e a = observation))).getD fallback

/-- **E. An exact world prediction recovers the action by finite search.**
With an exhaustive action list and decidable observation equality, evaluating the observation
map on the list finds the unique action giving the predicted observation. -/
theorem policy_eq_decodeObservation [DecidableEq O] (g : E → A → O)
    (hg : ∀ e, Function.Injective (g e)) (actions : List A) (hall : ∀ a, a ∈ actions)
    (fallback : A) (π : E → A) (pred : E → O) (hpred : ∀ e, pred e = g e (π e)) (e : E) :
    π e = decodeObservation g actions fallback e (pred e) := by
  let isMatch (a : A) : Bool := decide (g e a = pred e)
  have hex : (actions.find? isMatch).isSome := List.find?_isSome.mpr
    ⟨π e, hall (π e), by simp [isMatch, hpred e]⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hex
  have hfound : isMatch a := List.find?_some ha
  have hmatch : g e a = pred e := of_decide_eq_true hfound
  have heq : a = π e := hg e (hmatch.trans (hpred e))
  change π e = (actions.find? isMatch).getD fallback
  simp [ha, heq]

private def boolObservation (e a : Bool) : Bool × Bool := (e, a)

example : ∃ decode : Bool → Bool × Bool → Bool, ∀ e, (!e) = decode e (e, !e) := by
  obtain ⟨decode, hdecode⟩ :=
    exists_policy_decoder boolObservation (fun _ _ _ h ↦ congrArg Prod.snd h)
  exact ⟨decode, hdecode Bool.not (fun e ↦ (e, !e)) (fun _ ↦ rfl)⟩

example (e : Bool) :
    (!e) = decodeObservation boolObservation [false, true] false e (e, !e) := by
  exact policy_eq_decodeObservation boolObservation (fun _ _ _ h ↦ congrArg Prod.snd h)
    [false, true] (by intro a; cases a <;> simp) false Bool.not (fun b ↦ (b, !b))
    (fun _ ↦ rfl) e

end AlignmentLimits
