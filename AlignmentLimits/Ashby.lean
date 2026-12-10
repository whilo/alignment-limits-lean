module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card

/-! # Counting the outcomes and responses of a finite regulator -/

@[expose] public section

namespace AlignmentLimits

variable {D R O : Type*}

/-- Outcomes obtained when the regulator follows its policy. -/
def realizedOutcomes [Fintype D] [DecidableEq O] (f : D → R → O) (ρ : D → R) : Finset O :=
  Finset.univ.image (fun d ↦ f d (ρ d))

/-- **D. Stability for us is bought with a regulator we cannot match.**
When each fixed response distinguishes all disturbances in its outcomes, there are at most
as many disturbances as pairs of a realized outcome and an available response. -/
theorem ashby_card_le [Fintype D] [Fintype R] [DecidableEq O]
    (f : D → R → O) (ρ : D → R) (hf : ∀ r, Function.Injective (fun d ↦ f d r)) :
    Fintype.card D ≤ (realizedOutcomes f ρ).card * Fintype.card R := by
  let encode (d : D) : (realizedOutcomes f ρ) × R :=
    (⟨f d (ρ d), Finset.mem_image.mpr ⟨d, Finset.mem_univ d, rfl⟩⟩, ρ d)
  have hinj : Function.Injective encode := by
    intro d₁ d₂ h
    have hr : ρ d₁ = ρ d₂ := congrArg Prod.snd h
    have ho : f d₁ (ρ d₁) = f d₂ (ρ d₂) := congrArg (fun pair ↦ pair.1.val) h
    exact hf (ρ d₁) (hr.symm ▸ ho)
  simpa using Fintype.card_le_of_injective encode hinj

/-- **D. A smaller outcome set requires more regulator responses.**
If all realized outcomes belong to a set of size `m`, the disturbance count is at most
`m` times the response count. For positive `m` this gives the requisite variety bound. -/
theorem ashby_card_le_of_outcomes_subset [Fintype D] [Fintype R]
    (f : D → R → O) (ρ : D → R) (hf : ∀ r, Function.Injective (fun d ↦ f d r))
    (allowed : Finset O) (hallowed : ∀ d, f d (ρ d) ∈ allowed) :
    Fintype.card D ≤ allowed.card * Fintype.card R := by
  classical
  have hsubset : realizedOutcomes f ρ ⊆ allowed := by
    intro o ho
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp ho
    exact hallowed d
  exact (ashby_card_le f ρ hf).trans (Nat.mul_le_mul_right _ (Finset.card_le_card hsubset))

private def boolOutcome (d r : Bool) : Bool := d != r

private theorem boolOutcome_injective (r : Bool) : Function.Injective (boolOutcome · r) := by
  intro d₁ d₂ h
  cases r <;> cases d₁ <;> cases d₂ <;> simp_all [boolOutcome]

example : Fintype.card Bool ≤ (realizedOutcomes boolOutcome id).card * Fintype.card Bool :=
  ashby_card_le boolOutcome id boolOutcome_injective

-- Matching the response to the disturbance realizes only the outcome false.
example : Fintype.card Bool ≤ ({false} : Finset Bool).card * Fintype.card Bool := by
  apply ashby_card_le_of_outcomes_subset boolOutcome id boolOutcome_injective
  intro d
  simp [boolOutcome]

end AlignmentLimits
