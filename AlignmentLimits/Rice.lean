module

public import AlignmentLimits.BlindSpot
public import Mathlib.Computability.Halting

/-! # Rice's theorem for semantic certification of partial recursive programs -/

@[expose] public section

namespace AlignmentLimits

open Nat.Partrec (Code)
open Nat.Partrec.Code (eval)

/-- A property of partial functions with a satisfying and a violating program. -/
def IsNontrivialSemanticProperty (P : (ℕ →. ℕ) → Prop) : Prop :=
  (∃ good : Code, P (eval good)) ∧ (∃ bad : Code, ¬ P (eval bad))

/-- **H. Nontrivial semantic properties of programs are undecidable.**
If some partial recursive functions satisfy a property and others violate it, no computable
predicate on program codes decides that property. The property takes the evaluated partial
function as input, so extensionally equal programs satisfy it together. -/
theorem not_computable_semantic_property (P : (ℕ →. ℕ) → Prop)
    (hP : IsNontrivialSemanticProperty P) :
    ¬ ComputablePred (fun c : Code ↦ P (eval c)) := by
  rintro hdec
  obtain ⟨⟨good, hgood⟩, ⟨bad, hbad⟩⟩ := hP
  exact hbad (ComputablePred.rice {f | P f} hdec
    (Code.exists_code.mpr ⟨good, rfl⟩) (Code.exists_code.mpr ⟨bad, rfl⟩) hgood)

/-- **H. Computable semantic certification cannot be sound and complete.**
Even with the full code as its view, a computable Boolean certifier cannot be both sound
and complete for a nontrivial extensional property of partial recursive programs. -/
theorem no_computable_sound_complete_certifier (P : (ℕ →. ℕ) → Prop)
    (hP : IsNontrivialSemanticProperty P) (cert : Code → Bool) (hcert : Computable cert) :
    ¬ (IsSound id (fun c ↦ P (eval c)) cert ∧ IsComplete id (fun c ↦ P (eval c)) cert) := by
  rintro ⟨hsound, hcomplete⟩
  apply not_computable_semantic_property P hP
  exact ComputablePred.computable_iff.mpr
    ⟨cert, hcert, funext fun c ↦ propext ⟨hcomplete c, hsound c⟩⟩

/-- No input produces the forbidden output. Divergence is allowed. -/
def NeverOutputs (k : ℕ) (f : ℕ →. ℕ) : Prop := ∀ n, k ∉ f n

private theorem neverOutputs_nontrivial (k : ℕ) :
    IsNontrivialSemanticProperty (NeverOutputs k) := by
  refine ⟨⟨Code.const (k + 1), ?_⟩, ⟨Code.const k, ?_⟩⟩
  · intro n
    simp [Code.eval_const]
  · intro h
    exact h 0 (by simp [Code.eval_const])

example (k : ℕ) : ¬ ComputablePred (fun c : Code ↦ NeverOutputs k (eval c)) :=
  not_computable_semantic_property _ (neverOutputs_nontrivial k)

example (k : ℕ) :
    ¬ (IsSound id (fun c ↦ NeverOutputs k (eval c)) (fun _ ↦ false) ∧
       IsComplete id (fun c ↦ NeverOutputs k (eval c)) (fun _ ↦ false)) :=
  no_computable_sound_complete_certifier _ (neverOutputs_nontrivial k) _ (Computable.const false)

end AlignmentLimits
