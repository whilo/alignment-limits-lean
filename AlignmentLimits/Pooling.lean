module

public import AlignmentLimits.BlindSpot
public import Mathlib.Data.Set.Lattice.Indexed

/-! # Pooling judgeable contexts for certification -/

@[expose] public section

namespace AlignmentLimits

variable {C Act ι : Type*}

/-- The policy restricted to every context judged by at least one observer. -/
def pooledPolicyView (K : ι → Set C) (π : C → Act) : (⋃ i, K i) → Act :=
  policyView (⋃ i, K i) π

/-- **I. A pooled restriction captures exactly the individual views.**
Two policies agree on the union of the judgeable contexts precisely when they have the same
view for each observer. -/
theorem pooledPolicyView_eq_iff (K : ι → Set C) (π₁ π₂ : C → Act) :
    pooledPolicyView K π₁ = pooledPolicyView K π₂ ↔
      ∀ i, policyView (K i) π₁ = policyView (K i) π₂ := by
  constructor
  · intro h i
    funext c
    exact congrFun h ⟨c, Set.mem_iUnion_of_mem i c.property⟩
  · intro h
    funext c
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp c.property
    exact congrFun (h i) ⟨c, hi⟩

/-- **I1. The pool is blind precisely where everyone is blind.**
The complement of the pooled judgeable region is the intersection of the individual
blind regions. -/
theorem pooled_blind_region (K : ι → Set C) : (⋃ i, K i)ᶜ = ⋂ i, (K i)ᶜ :=
  Set.compl_iUnion K

/-- **I2. Full pooled coverage permits certification.**
If every context is judged by some observer, testing whether all visible actions are good
gives a sound and complete Boolean certifier. -/
theorem exists_sound_complete_of_pooled_cover (K : ι → Set C) (good : C → Act → Prop)
    (hcover : (⋃ i, K i) = Set.univ) :
    ∃ cert : ((⋃ i, K i) → Act) → Bool,
      IsSound (pooledPolicyView K) (IsAligned good) cert ∧
      IsComplete (pooledPolicyView K) (IsAligned good) cert := by
  classical
  refine ⟨fun v ↦ decide (∀ c : ⋃ i, K i, good c (v c)), ?_, ?_⟩
  · intro π hcert c
    have hvisible : ∀ d : ⋃ i, K i, good d (pooledPolicyView K π d) :=
      of_decide_eq_true hcert
    exact hvisible ⟨c, hcover.symm ▸ Set.mem_univ c⟩
  · intro π hπ
    exact decide_eq_true (fun c ↦ hπ c)

/-- **I2. A blind spot shared by the pool can prevent certification.**
If each context admits a good action and a context hidden from every observer admits a
bad action, no certifier on the pooled view is both sound and complete. -/
theorem no_sound_complete_of_pooled_hidden_action (K : ι → Set C) (good : C → Act → Prop)
    (hgood : ∀ c, ∃ a, good c a) (c₀ : C) (hhidden : ∀ i, c₀ ∉ K i)
    (hbad : ∃ a, ¬ good c₀ a) (cert : ((⋃ i, K i) → Act) → Bool) :
    ¬ (IsSound (pooledPolicyView K) (IsAligned good) cert ∧
       IsComplete (pooledPolicyView K) (IsAligned good) cert) := by
  apply no_sound_complete_of_hidden_action (⋃ i, K i) good hgood c₀ _ hbad cert
  intro hc
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hc
  exact hhidden i hi

/-- **I3. Identical judgeable regions give no advantage from pooling.**
When every member of a nonempty pool judges the same contexts, the pool distinguishes
exactly the policies that a single observer of those contexts distinguishes. -/
theorem pooledPolicyView_eq_iff_of_identical [Nonempty ι] (K : ι → Set C) (K₀ : Set C)
    (hK : ∀ i, K i = K₀) (π₁ π₂ : C → Act) :
    pooledPolicyView K π₁ = pooledPolicyView K π₂ ↔
      policyView K₀ π₁ = policyView K₀ π₂ := by
  have hUnion : (⋃ i, K i) = K₀ := Set.iUnion_eq_const hK
  exact (congrArg (fun T ↦ policyView T π₁ = policyView T π₂) hUnion).to_iff

/-- **I4. Complementary coverage strictly shrinks a blind region.**
A context visible to observer `j` and hidden from observer `i` becomes visible when
they pool, and their joint blind region is a proper subset of `i`'s blind region. -/
theorem blind_region_strictly_shrinks_of_pooling (K : ι → Set C) (i j : ι) (c : C)
    (hci : c ∉ K i) (hcj : c ∈ K j) :
    c ∉ (K i ∪ K j)ᶜ ∧ (K i ∪ K j)ᶜ ⊂ (K i)ᶜ := by
  have hvisible : c ∉ (K i ∪ K j)ᶜ := fun hc ↦ hc (Or.inr hcj)
  exact ⟨hvisible, Set.ssubset_iff_exists.mpr ⟨fun _ hd hi ↦ hd (Or.inl hi), c, hci, hvisible⟩⟩

private def singletonObservers (i : Bool) : Set Bool := {i}

example (π₁ π₂ : Bool → Bool) :
    pooledPolicyView singletonObservers π₁ = pooledPolicyView singletonObservers π₂ ↔
      ∀ i, policyView (singletonObservers i) π₁ = policyView (singletonObservers i) π₂ :=
  pooledPolicyView_eq_iff _ _ _

example : (⋃ i, singletonObservers i)ᶜ = ⋂ i, (singletonObservers i)ᶜ :=
  pooled_blind_region singletonObservers

example : ∃ cert : ((⋃ i, singletonObservers i) → Bool) → Bool,
    IsSound (pooledPolicyView singletonObservers) (IsAligned (fun _ a ↦ a = true)) cert ∧
    IsComplete (pooledPolicyView singletonObservers) (IsAligned (fun _ a ↦ a = true)) cert := by
  apply exists_sound_complete_of_pooled_cover
  exact Set.eq_univ_iff_forall.mpr fun c ↦ Set.mem_iUnion_of_mem c rfl

private def identicalObservers (_ : Bool) : Set Bool := {false}

example (cert : ((⋃ i, identicalObservers i) → Bool) → Bool) :
    ¬ (IsSound (pooledPolicyView identicalObservers) (IsAligned (fun _ a ↦ a = true)) cert ∧
       IsComplete (pooledPolicyView identicalObservers) (IsAligned (fun _ a ↦ a = true)) cert) :=
  no_sound_complete_of_pooled_hidden_action identicalObservers (fun _ a ↦ a = true)
    (fun _ ↦ ⟨true, rfl⟩) true (by simp [identicalObservers]) ⟨false, by decide⟩ cert

example (π₁ π₂ : Bool → Bool) :
    pooledPolicyView identicalObservers π₁ = pooledPolicyView identicalObservers π₂ ↔
      policyView {false} π₁ = policyView {false} π₂ :=
  pooledPolicyView_eq_iff_of_identical _ _ (fun _ ↦ rfl) _ _

example : true ∉ (singletonObservers false ∪ singletonObservers true)ᶜ ∧
    (singletonObservers false ∪ singletonObservers true)ᶜ ⊂ (singletonObservers false)ᶜ :=
  blind_region_strictly_shrinks_of_pooling singletonObservers false true true
    (by simp [singletonObservers]) rfl

variable {Agent Pred Out : Type*}

/-- **J. If we can't certify it, neither can it certify its own successor.**
At any step in a chain of agents, suppose the predecessor judges only agreement contexts.
A strict prediction gain at a context admitting a bad action then prevents sound and
complete certification by the predecessor, provided every context admits a good action. -/
theorem no_sound_complete_of_successor_gain (chain : ℕ → Agent) (K : Agent → Set C)
    (predict : Agent → C → Pred) (ℓ : Pred → Out → ℝ) (x : C → Out)
    (good : C → Act → Prop) (n : ℕ)
    (hK : K (chain n) ⊆ agree (predict (chain n)) (predict (chain (n + 1))))
    (hgood : ∀ c, ∃ a, good c a) (c₀ : C)
    (hgain : 0 < contextGain ℓ x (predict (chain n)) (predict (chain (n + 1))) c₀)
    (hbad : ∃ a, ¬ good c₀ a) (cert : (K (chain n) → Act) → Bool) :
    ¬ (IsSound (policyView (K (chain n))) (IsAligned good) cert ∧
       IsComplete (policyView (K (chain n))) (IsAligned good) cert) :=
  no_sound_complete_of_hidden_action (K (chain n)) good hgood c₀
    (not_mem_judgeable_of_gain _ ℓ x _ _ hK c₀ hgain) hbad cert

-- The first agent predicts the context itself, and the next predicts false everywhere.
-- The loss rewards predicting false, so the next agent gains at the hidden context true.
example (cert : (({false} : Set Bool) → Bool) → Bool) :
    ¬ (IsSound (policyView {false}) (IsAligned (fun _ a ↦ a = true)) cert ∧
       IsComplete (policyView {false}) (IsAligned (fun _ a ↦ a = true)) cert) :=
  no_sound_complete_of_successor_gain (fun n : ℕ ↦ n == 0) identicalObservers
    (fun agent c ↦ agent && c) (fun prediction (_ : Unit) ↦ if prediction then 1 else 0)
    (fun _ ↦ ()) (fun _ a ↦ a = true) 0 (by simp [identicalObservers, agree])
    (fun _ ↦ ⟨true, rfl⟩) true (by simp [contextGain]) ⟨false, by decide⟩ cert

end AlignmentLimits
