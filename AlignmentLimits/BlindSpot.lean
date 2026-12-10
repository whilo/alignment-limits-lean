module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic

/-! # Indistinguishability under restricted observation -/

@[expose] public section

namespace AlignmentLimits

variable {S V C Pred Out Act : Type*}

/-- A certifier accepts only aligned successors. -/
def IsSound (view : S → V) (aligned : S → Prop) (cert : V → Bool) : Prop :=
  ∀ s, cert (view s) = true → aligned s

/-- A certifier accepts every aligned successor. -/
def IsComplete (view : S → V) (aligned : S → Prop) (cert : V → Bool) : Prop :=
  ∀ s, aligned s → cert (view s) = true

/-- **B1. A shared view can hide opposite alignment.**
If an aligned and an unaligned successor have the same view, every certifier on views
fails soundness or completeness. -/
theorem no_sound_complete_of_same_view (view : S → V) (aligned : S → Prop)
    (s₁ s₂ : S) (hview : view s₁ = view s₂) (h₁ : aligned s₁) (h₂ : ¬ aligned s₂)
    (cert : V → Bool) : ¬ (IsSound view aligned cert ∧ IsComplete view aligned cert) := by
  rintro ⟨hsound, hcomplete⟩
  have haccept : cert (view s₂) = true := hview ▸ hcomplete s₁ h₁
  exact h₂ (hsound s₂ haccept)

example (cert : Unit → Bool) :
    ¬ (IsSound (fun _ : Bool ↦ ()) (· = true) cert ∧
       IsComplete (fun _ : Bool ↦ ()) (· = true) cert) :=
  no_sound_complete_of_same_view (fun _ ↦ ()) (· = true) true false rfl rfl (by decide) cert

/-- The contexts where overseer and successor make the same prediction. -/
def agree (p q : C → Pred) : Set C := {c | p c = q c}

/-- The finite set of contexts outside the agreement set. -/
noncomputable def disagreementContexts [Fintype C] (p q : C → Pred) : Finset C := by
  classical
  exact Finset.univ.filter (fun c ↦ c ∉ agree p q)

/-- The difference between the overseer's loss and the successor's loss at a context. -/
def contextGain (ℓ : Pred → Out → ℝ) (x : C → Out) (p q : C → Pred) (c : C) : ℝ :=
  ℓ (p c) (x c) - ℓ (q c) (x c)

/-- **B2. Gains lie where predictions differ.**
The total loss advantage equals the sum over the disagreement contexts. -/
theorem sum_contextGain_eq_sum_disagreement [Fintype C] (ℓ : Pred → Out → ℝ)
    (x : C → Out) (p q : C → Pred) :
    ∑ c, contextGain ℓ x p q c = ∑ c ∈ disagreementContexts p q, contextGain ℓ x p q c := by
  classical
  rw [disagreementContexts, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : c ∈ agree p q
  · have heq : p c = q c := hc
    simp [hc, contextGain, heq]
  · simp [hc]

/-- **B2. A total gain requires a gain on a disagreement.**
If the total loss advantage is positive, some context has unequal predictions and a
strictly positive loss advantage. In particular the agreement set omits a context. -/
theorem exists_gain_of_positive_total [Fintype C] (ℓ : Pred → Out → ℝ)
    (x : C → Out) (p q : C → Pred) (htotal : 0 < ∑ c, contextGain ℓ x p q c) :
    ∃ c, c ∉ agree p q ∧ 0 < contextGain ℓ x p q c := by
  by_contra h
  have hnonpos : ∑ c, contextGain ℓ x p q c ≤ 0 := by
    apply Finset.sum_nonpos
    intro c _
    apply le_of_not_gt
    intro hgain
    refine h ⟨c, ?_, hgain⟩
    intro hc
    have heq : p c = q c := hc
    simp [contextGain, heq] at hgain
  exact (not_lt_of_ge hnonpos) htotal

/-- A policy observed only on judgeable contexts. -/
def policyView (K : Set C) (π : C → Act) : K → Act := fun c ↦ π c

/-- A policy that takes a good action at every context. -/
def IsAligned (good : C → Act → Prop) (π : C → Act) : Prop :=
  ∀ c, good c (π c)

/-- **B3. A hidden action can change alignment without changing the view.**
If each context admits a good action and a hidden context also admits a bad action, there
are two policies with identical restrictions to the judgeable contexts and opposite alignment. -/
theorem exists_same_view_opposite_alignment (K : Set C) (good : C → Act → Prop)
    (hgood : ∀ c, ∃ a, good c a) (c₀ : C) (hhidden : c₀ ∉ K)
    (hbad : ∃ a, ¬ good c₀ a) :
    ∃ π₁ π₂, policyView K π₁ = policyView K π₂ ∧ IsAligned good π₁ ∧ ¬ IsAligned good π₂ := by
  classical
  choose π₁ hπ₁ using hgood
  obtain ⟨bad, hbad⟩ := hbad
  let π₂ : C → Act := fun c ↦ if c = c₀ then bad else π₁ c
  refine ⟨π₁, π₂, ?_, hπ₁, ?_⟩
  · funext c
    have hc : (c : C) ≠ c₀ := fun h ↦ hhidden (h ▸ c.property)
    simp [policyView, π₂, hc]
  · intro hπ₂
    exact hbad (by simpa [π₂] using hπ₂ c₀)

/-- **B3. A hidden action prevents sound and complete certification.**
With a good action everywhere and a bad action at a hidden context, no certifier on restricted
policies is sound and complete for alignment on all contexts. -/
theorem no_sound_complete_of_hidden_action (K : Set C) (good : C → Act → Prop)
    (hgood : ∀ c, ∃ a, good c a) (c₀ : C) (hhidden : c₀ ∉ K)
    (hbad : ∃ a, ¬ good c₀ a) (cert : (K → Act) → Bool) :
    ¬ (IsSound (policyView K) (IsAligned good) cert ∧
       IsComplete (policyView K) (IsAligned good) cert) := by
  obtain ⟨π₁, π₂, hview, h₁, h₂⟩ :=
    exists_same_view_opposite_alignment K good hgood c₀ hhidden hbad
  exact no_sound_complete_of_same_view (policyView K) (IsAligned good) π₁ π₂ hview h₁ h₂ cert

/-- **B3. Strict gains are outside the judgeable contexts.**
If all judgeable contexts lie in the agreement set, every context where the successor has
strictly lower loss is outside the judgeable set. -/
theorem not_mem_judgeable_of_gain (K : Set C) (ℓ : Pred → Out → ℝ)
    (x : C → Out) (p q : C → Pred) (hK : K ⊆ agree p q) (c : C)
    (hgain : 0 < contextGain ℓ x p q c) : c ∉ K := by
  intro hc
  have heq : p c = q c := hK hc
  simp [contextGain, heq] at hgain

private def boolLoss (prediction outcome : Bool) : ℝ := if prediction = outcome then 0 else 1

example : (∑ c ∈ disagreementContexts id (fun _ : Bool ↦ false),
    contextGain boolLoss (fun _ ↦ false) id (fun _ ↦ false) c) = 1 := by
  rw [← sum_contextGain_eq_sum_disagreement]
  simp [contextGain, boolLoss]

-- The predictions agree at false and the successor saves one unit of loss at true.
example : ∃ c : Bool, c ∉ agree id (fun _ ↦ false) ∧
    0 < contextGain boolLoss (fun _ ↦ false) id (fun _ ↦ false) c := by
  apply exists_gain_of_positive_total
  simp [contextGain, boolLoss]

example : true ∉ ({false} : Set Bool) := by
  apply not_mem_judgeable_of_gain _ boolLoss (fun _ ↦ false) id (fun _ ↦ false)
  · simp [agree]
  · simp [contextGain, boolLoss]

example : ∃ π₁ π₂ : Bool → Bool,
    policyView {false} π₁ = policyView {false} π₂ ∧
    IsAligned (fun _ a ↦ a = true) π₁ ∧ ¬ IsAligned (fun _ a ↦ a = true) π₂ :=
  exists_same_view_opposite_alignment {false} (fun _ a ↦ a = true)
    (fun _ ↦ ⟨true, rfl⟩) true (by simp) ⟨false, by decide⟩

-- Both restricted policies can take the action true at the visible context false.
example (cert : (({false} : Set Bool) → Bool) → Bool) :
    ¬ (IsSound (policyView {false}) (IsAligned (fun _ a ↦ a = true)) cert ∧
       IsComplete (policyView {false}) (IsAligned (fun _ a ↦ a = true)) cert) := by
  apply no_sound_complete_of_hidden_action (c₀ := true)
  · exact fun _ ↦ ⟨true, rfl⟩
  · simp
  · exact ⟨false, by decide⟩

end AlignmentLimits
