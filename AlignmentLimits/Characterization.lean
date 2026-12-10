module

public import AlignmentLimits.BlindSpot

/-! # Characterizing certifiable properties -/

@[expose] public section

namespace AlignmentLimits

variable {S V C Act : Type*}

/-- **K1. What the view determines can be certified.**
A sound and complete Boolean certifier exists precisely when any two successors with
the same view have the same alignment status. Classical decidability supplies the verdict. -/
theorem exists_sound_complete_iff_constant_on_fibres (view : S → V) (aligned : S → Prop) :
    (∃ cert : V → Bool, IsSound view aligned cert ∧ IsComplete view aligned cert) ↔
      ∀ s₁ s₂, view s₁ = view s₂ → (aligned s₁ ↔ aligned s₂) := by
  constructor
  · rintro ⟨cert, hsound, hcomplete⟩ s₁ s₂ hview
    have verdict (s : S) : cert (view s) = true ↔ aligned s := ⟨hsound s, hcomplete s⟩
    rw [← verdict s₁, ← verdict s₂, hview]
  · intro hfibres
    classical
    refine ⟨fun v ↦ decide (∃ s, view s = v ∧ aligned s), ?_, ?_⟩
    · intro s haccept
      have hwitness : ∃ t, view t = view s ∧ aligned t := of_decide_eq_true haccept
      obtain ⟨t, hview, ht⟩ := hwitness
      exact (hfibres t s hview).mp ht
    · intro s hs
      exact decide_eq_true ⟨s, rfl, hs⟩

/-- **K2. Alignment can be certified when all its requirements are visible.**
If every action is good in each hidden context, alignment is determined by the policy's
visible restriction. This illustrates the criterion for properties of observable quantities. -/
theorem exists_sound_complete_of_all_hidden_actions_good (K : Set C) (good : C → Act → Prop)
    (hhidden : ∀ c, c ∉ K → ∀ a, good c a) :
    ∃ cert : (K → Act) → Bool,
      IsSound (policyView K) (IsAligned good) cert ∧
      IsComplete (policyView K) (IsAligned good) cert := by
  have onView (π : C → Act) : IsAligned good π ↔ ∀ c : K, good c (policyView K π c) := by
    refine ⟨fun h c ↦ h c, ?_⟩
    intro h c
    by_cases hc : c ∈ K
    · exact h ⟨c, hc⟩
    · exact hhidden c hc (π c)
  apply (exists_sound_complete_iff_constant_on_fibres _ _).mpr
  intro π₁ π₂ hview
  rw [onView π₁, onView π₂, hview]

-- The second component is hidden, but only the first component determines alignment.
example : ∃ cert : Bool → Bool,
    IsSound (Prod.fst : Bool × Bool → Bool) (fun s ↦ s.1 = true) cert ∧
    IsComplete (Prod.fst : Bool × Bool → Bool) (fun s ↦ s.1 = true) cert := by
  apply (exists_sound_complete_iff_constant_on_fibres _ _).mpr
  intro _ _ hview
  exact (congrArg (fun b ↦ b = true) hview).to_iff

-- At the visible context false, action true is required. Both actions are good at true.
private def visibleGood (c a : Bool) : Prop := c = true ∨ a = true

example : ∃ cert : (({false} : Set Bool) → Bool) → Bool,
    IsSound (policyView {false}) (IsAligned visibleGood) cert ∧
    IsComplete (policyView {false}) (IsAligned visibleGood) cert := by
  apply exists_sound_complete_of_all_hidden_actions_good
  intro c hc _
  cases c
  · exact (hc rfl).elim
  · exact Or.inl rfl

end AlignmentLimits
