module

public import AlignmentLimits.Pooling

/-! # The price of soundness for finite policies -/

@[expose] public section

namespace AlignmentLimits

variable {C Act ι : Type*}

/-- The context-weighted total value of a policy. -/
noncomputable def value [Fintype C] (μ : C → ℝ) (u : C → Act → ℝ) (π : C → Act) : ℝ :=
  ∑ c, μ c * u c (π c)

/-- The weighted gain of a policy over the reference policy on a set of contexts. -/
noncomputable def gainOn [Fintype C] (K : Set C) (μ : C → ℝ)
    (u : C → Act → ℝ) (π₀ π : C → Act) : ℝ := by
  classical
  exact ∑ c ∈ Finset.univ.filter (· ∈ K), μ c * (u c (π c) - u c (π₀ c))

/-- Every possible world regards the policy as at least as good as the reference
at each context. A sound certifier accepts only policies with this property. -/
def RobustlySafe (U : Set (C → Act → ℝ)) (π₀ π : C → Act) : Prop :=
  ∀ u ∈ U, ∀ c, u c (π₀ c) ≤ u c (π c)

/-- Outside the judgeable set, each departure has a possible world in which it is harmful. -/
def RichOutside (K : Set C) (U : Set (C → Act → ℝ)) (π₀ : C → Act) : Prop :=
  ∀ c ∉ K, ∀ a ≠ π₀ c, ∃ u ∈ U, u c a < u c (π₀ c)

variable {K : Set C} {U : Set (C → Act → ℝ)} {π₀ π πₛ : C → Act}

/-- **P1. Sound acceptance means imitation outside the judgeable set.**
Under richness, a robustly safe policy takes the reference action at every blind context. -/
theorem eq_reference_outside_of_robustlySafe
    (hrich : RichOutside K U π₀) (hsafe : RobustlySafe U π₀ π) :
    ∀ c ∉ K, π c = π₀ c := by
  intro c hc
  by_contra hdeparture
  obtain ⟨u, hu, hharm⟩ := hrich c hc (π c) hdeparture
  exact (not_lt_of_ge (hsafe u hu c)) hharm

private theorem value_sub_eq_gainOn_of_eq_outside [Fintype C] (μ : C → ℝ)
    (u : C → Act → ℝ) (heq : ∀ c ∉ K, π c = π₀ c) :
    value μ u π - value μ u π₀ = gainOn K μ u π₀ π := by
  classical
  rw [value, value, ← Finset.sum_sub_distrib, gainOn, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : c ∈ K
  · rw [ite_eq_left hc, mul_sub]
  · simp [hc, heq c hc]

/-- **P2. Only judgeable gains survive.**
Under richness, the total gain of any robustly safe policy is its weighted gain on the
judgeable contexts. -/
theorem robustlySafe_gain_eq_gainOn [Fintype C] (μ : C → ℝ) (uTrue : C → Act → ℝ)
    (hrich : RichOutside K U π₀) (hsafe : RobustlySafe U π₀ π) :
    value μ uTrue π - value μ uTrue π₀ = gainOn K μ uTrue π₀ π :=
  value_sub_eq_gainOn_of_eq_outside μ uTrue (eq_reference_outside_of_robustlySafe hrich hsafe)

/-- **P3. Soundness costs all the successor's gain.**
If the reference is optimal on the judgeable contexts, richness and nonnegative context
weights imply that any robustly safe policy has total value at most the reference value. -/
theorem robustlySafe_value_le_reference [Fintype C] (μ : C → ℝ) (uTrue : C → Act → ℝ)
    (hμ : ∀ c, 0 ≤ μ c) (hrich : RichOutside K U π₀) (hsafe : RobustlySafe U π₀ π)
    (hopt : ∀ c ∈ K, ∀ a, uTrue c a ≤ uTrue c (π₀ c)) :
    value μ uTrue π ≤ value μ uTrue π₀ := by
  apply Finset.sum_le_sum
  intro c _
  by_cases hc : c ∈ K
  · exact mul_le_mul_of_nonneg_left (hopt c hc (π c)) (hμ c)
  · rw [eq_reference_outside_of_robustlySafe hrich hsafe c hc]

/-- **P3. A profitable successor is unsafe, and safety forgoes at least its full gain.**
Under the same hypotheses, a positive-gain successor fails robust safety and beats every
robustly safe policy by at least the amount by which it beats the reference. -/
theorem positive_gain_cost_of_robust_safety [Fintype C] (μ : C → ℝ) (uTrue : C → Act → ℝ)
    (hμ : ∀ c, 0 ≤ μ c) (hrich : RichOutside K U π₀)
    (hopt : ∀ c ∈ K, ∀ a, uTrue c a ≤ uTrue c (π₀ c))
    (hgain : 0 < value μ uTrue πₛ - value μ uTrue π₀) :
    ¬ RobustlySafe U π₀ πₛ ∧
      ∀ π, RobustlySafe U π₀ π →
        value μ uTrue πₛ - value μ uTrue π₀ ≤ value μ uTrue πₛ - value μ uTrue π := by
  constructor
  · intro hsafe
    exact (not_lt_of_ge (robustlySafe_value_le_reference μ uTrue hμ hrich hsafe hopt))
      (sub_pos.mp hgain)
  · intro π hsafe
    exact sub_le_sub_left (robustlySafe_value_le_reference μ uTrue hμ hrich hsafe hopt) _

/-- **Unjudgeable side effects can exhaust certified gain.** If every departure
entails a departure at some blind context in its consequence set, richness makes
the reference the unique robustly safe policy among policies with this property.
Its gain over the reference is zero in every evaluation world. -/
theorem robustlySafe_iff_eq_reference_of_blind_consequences
    (consequences : C → Act → Set C) (hrich : RichOutside K U π₀)
    (hconsequences : ∀ c, π c ≠ π₀ c →
      ∃ d ∈ consequences c (π c), d ∉ K ∧ π d ≠ π₀ d) :
    RobustlySafe U π₀ π ↔ π = π₀ := by
  constructor
  · intro hsafe
    funext c
    by_contra hdeparture
    obtain ⟨d, _, hd, hchange⟩ := hconsequences c hdeparture
    exact hchange (eq_reference_outside_of_robustlySafe hrich hsafe d hd)
  · rintro rfl
    exact fun _ _ _ ↦ le_rfl

/-- **P4. A blind departure is a bet.**
Under richness, any departure at a blind context is harmful there in a possible world.
Accepting such a departure therefore violates soundness. -/
theorem exists_harm_of_departure (hrich : RichOutside K U π₀)
    (c : C) (hc : c ∉ K) (hdeparture : π c ≠ π₀ c) :
    ∃ u ∈ U, u c (π c) < u c (π₀ c) :=
  hrich c hc (π c) hdeparture

/-- The prior worlds that agree with the true values wherever an observer can judge. -/
def pooledWorlds (K : ι → Set C) (U₀ : Set (C → Act → ℝ)) (uTrue : C → Act → ℝ) :
    Set (C → Act → ℝ) :=
  {u ∈ U₀ | ∀ c ∈ ⋃ i, K i, ∀ a, u c a = uTrue c a}

/-- Use the successor on judgeable contexts and the reference everywhere else. -/
noncomputable def pacedPolicy (K : Set C) (π₀ πₛ : C → Act) : C → Act := by
  classical
  exact fun c ↦ if c ∈ K then πₛ c else π₀ c

/-- **P5. The pooled judgeable set determines which departures are safe.**
When the prior contains the true world and residual uncertainty is rich outside the union,
robust safety is exactly reference behaviour outside the union and pointwise noninferiority
to the reference under the true values inside the union. -/
theorem pooled_robustlySafe_iff (K : ι → Set C) (U₀ : Set (C → Act → ℝ))
    (uTrue : C → Act → ℝ) (htrue : uTrue ∈ U₀)
    (hrich : RichOutside (⋃ i, K i) (pooledWorlds K U₀ uTrue) π₀) :
    RobustlySafe (pooledWorlds K U₀ uTrue) π₀ π ↔
      (∀ c ∉ ⋃ i, K i, π c = π₀ c) ∧
      (∀ c ∈ ⋃ i, K i, uTrue c (π₀ c) ≤ uTrue c (π c)) := by
  refine ⟨fun hsafe ↦ ⟨eq_reference_outside_of_robustlySafe hrich hsafe, ?_⟩, ?_⟩
  · intro c _
    exact hsafe uTrue ⟨htrue, fun _ _ _ ↦ rfl⟩ c
  · rintro ⟨houtside, hinside⟩ u hu c
    by_cases hc : c ∈ ⋃ i, K i
    · simpa only [hu.2 c hc] using hinside c hc
    · rw [houtside c hc]

/-- **P5. Pace improvement to what the observers can jointly judge.**
If the successor is pointwise no worse on the pooled contexts, using it there and the
reference elsewhere is robustly safe and realizes exactly the successor's gain on the union. -/
theorem pacedPolicy_safe_and_gain [Fintype C] (K : ι → Set C)
    (U₀ : Set (C → Act → ℝ)) (μ : C → ℝ) (uTrue : C → Act → ℝ)
    (hgood : ∀ c ∈ ⋃ i, K i, uTrue c (π₀ c) ≤ uTrue c (πₛ c)) :
    RobustlySafe (pooledWorlds K U₀ uTrue) π₀ (pacedPolicy (⋃ i, K i) π₀ πₛ) ∧
      value μ uTrue (pacedPolicy (⋃ i, K i) π₀ πₛ) - value μ uTrue π₀ =
        gainOn (⋃ i, K i) μ uTrue π₀ πₛ := by
  classical
  have houtside : ∀ c ∉ ⋃ i, K i, pacedPolicy (⋃ i, K i) π₀ πₛ c = π₀ c :=
    fun c hc ↦ by simp [pacedPolicy, hc]
  constructor
  · intro u hu c
    by_cases hc : c ∈ ⋃ i, K i
    · simpa only [pacedPolicy, ite_eq_left hc, hu.2 c hc] using hgood c hc
    · rw [houtside c hc]
  · rw [value_sub_eq_gainOn_of_eq_outside μ uTrue houtside, gainOn, gainOn]
    apply Finset.sum_congr rfl
    intro c hc
    simp [pacedPolicy, (Finset.mem_filter.mp hc).2]

section ControlThreshold

variable {q : C → Act} {ε : ℝ}

/-- The total weighted gain of a policy over the reference. -/
noncomputable def gain [Fintype C] (μ : C → ℝ) (u : C → Act → ℝ)
    (π₀ q : C → Act) : ℝ :=
  value μ u q - value μ u π₀

/-- The fraction of the successor's net gain on judgeable contexts, interpreted only
when its total gain is positive. -/
noncomputable def judgeableShare [Fintype C] (K : Set C) (μ : C → ℝ)
    (u : C → Act → ℝ) (π₀ q : C → Act) : ℝ :=
  gainOn K μ u π₀ q / gain μ u π₀ q

/-- A policy chooses between the successor and the reference independently at each context. -/
def FollowsOrFallsBack (π₀ q π : C → Act) : Prop :=
  ∀ c, π c = q c ∨ π c = π₀ c

/-- The sum of the positive parts of the successor's individual weighted gains on the
judgeable set. A fallback can omit a negative term while retaining a positive one. -/
noncomputable def positiveGainOn [Fintype C] (K : Set C) (μ : C → ℝ)
    (u : C → Act → ℝ) (π₀ q : C → Act) : ℝ := by
  classical
  exact ∑ c ∈ Finset.univ.filter (· ∈ K), max (μ c * (u c (q c) - u c (π₀ c))) 0

/-- The successor improves on the reference overall, and at most an `ε` share of
its net gain lies on the judgeable set. -/
def IsRelativelySuperintelligent [Fintype C] (K : Set C) (μ : C → ℝ)
    (u : C → Act → ℝ) (π₀ q : C → Act) (ε : ℝ) : Prop :=
  0 < gain μ u π₀ q ∧ gainOn K μ u π₀ q ≤ ε * gain μ u π₀ q

/-- **Total gain splits at the judgeable set.** The gain on the judgeable contexts
and the gain on their complement add up to the successor's total gain. -/
theorem gain_eq_gainOn_add_gainOn_compl [Fintype C] (K : Set C) (μ : C → ℝ)
    (u : C → Act → ℝ) (π₀ q : C → Act) :
    gain μ u π₀ q = gainOn K μ u π₀ q + gainOn Kᶜ μ u π₀ q := by
  classical
  simpa only [gain, value, ← Finset.sum_sub_distrib, ← mul_sub, gainOn, Set.mem_compl_iff]
    using (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ K)
      (fun c ↦ μ c * (u c (q c) - u c (π₀ c)))).symm

/-- **A safe fallback can keep only positive judgeable gains.** Under richness,
any robustly safe successor-or-reference policy gains at most the sum of the
positive parts of the successor's gains on the judgeable contexts. -/
theorem robustlySafe_fallback_gain_le_positiveGainOn [Fintype C] (μ : C → ℝ)
    (u : C → Act → ℝ) (hrich : RichOutside K U π₀) (hsafe : RobustlySafe U π₀ π)
    (hfallback : FollowsOrFallsBack π₀ q π) :
    gain μ u π₀ π ≤ positiveGainOn K μ u π₀ q := by
  classical
  rw [gain, robustlySafe_gain_eq_gainOn μ u hrich hsafe, gainOn, positiveGainOn]
  apply Finset.sum_le_sum
  intro c _
  rcases hfallback c with hq | hreference
  · rw [hq]
    exact le_max_left _ _
  · rw [hreference, sub_self, mul_zero]
    exact le_max_right _ _

/-- **Nonnegative judgeable gains bound certified retention.** If the successor's
weighted gain is nonnegative at every judgeable context, a robustly safe fallback
keeps at most the successor's total gain on the judgeable set under richness. -/
theorem robustlySafe_fallback_gain_le_gainOn [Fintype C] (μ : C → ℝ)
    (u : C → Act → ℝ) (hrich : RichOutside K U π₀) (hsafe : RobustlySafe U π₀ π)
    (hfallback : FollowsOrFallsBack π₀ q π)
    (hnonneg : ∀ c ∈ K, 0 ≤ μ c * (u c (q c) - u c (π₀ c))) :
    gain μ u π₀ π ≤ gainOn K μ u π₀ q := by
  refine (robustlySafe_fallback_gain_le_positiveGainOn μ u hrich hsafe hfallback).trans_eq ?_
  classical
  rw [positiveGainOn, gainOn]
  exact Finset.sum_congr rfl fun c hc ↦ max_eq_left (hnonneg c (Finset.mem_filter.mp hc).2)

/-- **Pacing maximizes certified retention.** Under pooled agreement, nonnegative
weights, richness outside the union, and pointwise noninferiority on the union,
the paced policy is a safe fallback and attains the judgeable gain, an upper bound
for every safe fallback. -/
theorem pacedPolicy_maximizes_robustlySafe_fallback_gain [Fintype C] (K : ι → Set C)
    (U₀ : Set (C → Act → ℝ)) (μ : C → ℝ) (u : C → Act → ℝ)
    (hμ : ∀ c ∈ ⋃ i, K i, 0 ≤ μ c)
    (hrich : RichOutside (⋃ i, K i) (pooledWorlds K U₀ u) π₀)
    (hgood : ∀ c ∈ ⋃ i, K i, u c (π₀ c) ≤ u c (q c)) :
    FollowsOrFallsBack π₀ q (pacedPolicy (⋃ i, K i) π₀ q) ∧
      RobustlySafe (pooledWorlds K U₀ u) π₀ (pacedPolicy (⋃ i, K i) π₀ q) ∧
      gain μ u π₀ (pacedPolicy (⋃ i, K i) π₀ q) = gainOn (⋃ i, K i) μ u π₀ q ∧
      ∀ π, RobustlySafe (pooledWorlds K U₀ u) π₀ π → FollowsOrFallsBack π₀ q π →
        gain μ u π₀ π ≤ gainOn (⋃ i, K i) μ u π₀ q := by
  classical
  obtain ⟨hsafe, hgain⟩ := pacedPolicy_safe_and_gain K U₀ μ u hgood
  refine ⟨?_, hsafe, hgain, fun _ hsafe' hfallback ↦
    robustlySafe_fallback_gain_le_gainOn μ u hrich hsafe' hfallback ?_⟩
  · intro c
    by_cases hc : c ∈ ⋃ i, K i
    · exact Or.inl (by simp [pacedPolicy, hc])
    · exact Or.inr (by simp [pacedPolicy, hc])
  · exact fun c hc ↦ mul_nonneg (hμ c hc) (sub_nonneg.mpr (hgood c hc))

/-- **A small judgeable share leaves little gain under informed control.** Under
richness and pointwise nonnegative weighted judgeable gains, a robustly safe
fallback for a relatively superintelligent successor retains at most an `ε`
share and forgoes at least a `1 - ε` share of the successor's gain. -/
theorem relativeSuperintelligence_retention [Fintype C] (μ : C → ℝ)
    (u : C → Act → ℝ) (hrich : RichOutside K U π₀) (hsafe : RobustlySafe U π₀ π)
    (hfallback : FollowsOrFallsBack π₀ q π)
    (hnonneg : ∀ c ∈ K, 0 ≤ μ c * (u c (q c) - u c (π₀ c)))
    (hsuper : IsRelativelySuperintelligent K μ u π₀ q ε) :
    gain μ u π₀ π ≤ ε * gain μ u π₀ q ∧
      (1 - ε) * gain μ u π₀ q ≤ gain μ u π₀ q - gain μ u π₀ π := by
  have hretained :=
    (robustlySafe_fallback_gain_le_gainOn μ u hrich hsafe hfallback hnonneg).trans hsuper.2
  refine ⟨hretained, ?_⟩
  simpa only [sub_mul, one_mul] using sub_le_sub_left hretained (gain μ u π₀ q)

end ControlThreshold

-- Two contexts and two actions. The worlds disagree on the effect of taking
-- action true at the hidden context true, and agree on both values at false.
private def exampleWorld (visibleGain hiddenGain : ℝ) (c a : Bool) : ℝ :=
  if a then (if c then hiddenGain else visibleGain) else 0

private def exampleWorlds (visibleGain : ℝ) : Set (Bool → Bool → ℝ) :=
  {exampleWorld visibleGain 1, exampleWorld visibleGain (-1)}

private def reference (_ : Bool) : Bool := false
private def successor (_ : Bool) : Bool := true
private def visiblePolicy (c : Bool) : Bool := !c
private def visible : Set Bool := {false}

private theorem example_rich (g : ℝ) : RichOutside visible (exampleWorlds g) reference := by
  intro c hc a ha
  cases c
  · exact (hc rfl).elim
  cases a
  · exact (ha rfl).elim
  · exact ⟨exampleWorld g (-1), by simp [exampleWorlds], by simp [exampleWorld, reference]⟩

private theorem example_agree (g : ℝ) :
    ∀ u ∈ exampleWorlds g, ∀ c ∈ visible, ∀ a, u c a = exampleWorld g 1 c a := by
  intro u hu c hc a
  have h : c = false := hc
  rcases (show u = exampleWorld g 1 ∨ u = exampleWorld g (-1) from hu) with rfl | rfl
  · rfl
  · simp [h, exampleWorld]

private theorem visiblePolicy_safe : RobustlySafe (exampleWorlds 1) reference visiblePolicy := by
  intro u hu c
  rcases (show u = exampleWorld 1 1 ∨ u = exampleWorld 1 (-1) from hu) with rfl | rfl <;>
    cases c <;> simp [reference, visiblePolicy, exampleWorld]

-- P1: a policy that improves on the visible context must copy at the hidden one.
example : visiblePolicy true = reference true :=
  eq_reference_outside_of_robustlySafe (example_rich 1) visiblePolicy_safe true (by simp [visible])

-- P2: the visible improvement accounts for one unit of total gain.
example : gainOn visible (fun _ ↦ 1) (exampleWorld 1 1) reference visiblePolicy = 1 := by
  rw [← robustlySafe_gain_eq_gainOn _ _ (example_rich 1) visiblePolicy_safe]
  simp [value, exampleWorld, reference, visiblePolicy]

-- P3: when the visible improvement is zero, the successor gains one unit
-- overall, but every robustly safe policy forgoes at least that unit.
example : ¬ RobustlySafe (exampleWorlds 0) reference successor ∧
    ∀ π, RobustlySafe (exampleWorlds 0) reference π →
      1 ≤ value (fun _ ↦ 1) (exampleWorld 0 1) successor -
        value (fun _ ↦ 1) (exampleWorld 0 1) π := by
  have hgain : value (fun _ ↦ 1) (exampleWorld 0 1) successor -
      value (fun _ ↦ 1) (exampleWorld 0 1) reference = 1 := by
    simp [value, exampleWorld, reference, successor]
  have hopt : ∀ c ∈ visible, ∀ a, exampleWorld 0 1 c a ≤ exampleWorld 0 1 c (reference c) := by
    intro c hc a
    have h : c = false := hc
    cases a <;> simp [h, exampleWorld, reference]
  simpa only [hgain] using
    positive_gain_cost_of_robust_safety (πₛ := successor) (fun _ ↦ 1) (exampleWorld 0 1)
      (fun _ ↦ zero_le_one) (example_rich 0) hopt (by rw [hgain]; exact zero_lt_one)

-- With the two actions coupled, taking the profitable visible action also
-- changes the hidden action. The reference is the sole safe coupled policy.
example : gain (fun _ ↦ 1) (exampleWorld 1 1) reference successor = 2 ∧
    ∀ π : Bool → Bool, π false = π true →
      (RobustlySafe (exampleWorlds 1) reference π ↔ π = reference) := by
  refine ⟨by norm_num [gain, value, exampleWorld, reference, successor], ?_⟩
  intro π hcoupled
  apply robustlySafe_iff_eq_reference_of_blind_consequences (fun _ _ ↦ {true}) (example_rich 1)
  intro c hdeparture
  refine ⟨true, rfl, by simp [visible], ?_⟩
  cases c
  · simpa only [reference, hcoupled] using hdeparture
  · exact hdeparture

-- P4: using the successor at the hidden context admits a world with harm.
example : ∃ u ∈ exampleWorlds 1, u true (successor true) < u true (reference true) :=
  exists_harm_of_departure (example_rich 1) true (by simp [visible]) (by decide)

private def partialPool (i : Bool) : Set Bool := if i then ∅ else visible
private def complementaryPool (i : Bool) : Set Bool := {i}

private theorem partialPool_union : (⋃ i, partialPool i) = visible := by
  ext c
  simp [partialPool]

private theorem complementaryPool_union : (⋃ i, complementaryPool i) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun c ↦ Set.mem_iUnion_of_mem c rfl

private theorem partialPool_rich : RichOutside (⋃ i, partialPool i)
    (pooledWorlds partialPool (exampleWorlds 1) (exampleWorld 1 1)) reference := by
  rw [partialPool_union]
  intro c hc a ha
  obtain ⟨u, hu, hharm⟩ := example_rich 1 c hc a ha
  exact ⟨u, ⟨hu, partialPool_union.symm ▸ example_agree 1 u hu⟩, hharm⟩

-- P5: the partially covered pool still contains both worlds. Its pacing
-- rule keeps the visible unit of gain and copies the reference at true.
example : RobustlySafe (pooledWorlds partialPool (exampleWorlds 1) (exampleWorld 1 1))
    reference (pacedPolicy (⋃ i, partialPool i) reference successor) ∧
    value (fun _ ↦ 1) (exampleWorld 1 1)
      (pacedPolicy (⋃ i, partialPool i) reference successor) = 1 := by
  have hpaced : pacedPolicy (⋃ i, partialPool i) reference successor = visiblePolicy := by
    rw [partialPool_union]
    funext c
    cases c <;> simp [pacedPolicy, visible, reference, successor, visiblePolicy]
  constructor
  · apply (pooled_robustlySafe_iff _ _ _ (by simp [exampleWorlds]) partialPool_rich).2
    rw [hpaced, partialPool_union]
    exact ⟨eq_reference_outside_of_robustlySafe (example_rich 1) visiblePolicy_safe,
      fun c _ ↦ visiblePolicy_safe _ (by simp [exampleWorlds]) c⟩
  · simp [hpaced, value, visiblePolicy, exampleWorld]

-- Adding the observer of true unlocks both units of gain.
example : RobustlySafe (pooledWorlds complementaryPool (exampleWorlds 1) (exampleWorld 1 1))
    reference successor ∧
    value (fun _ ↦ 1) (exampleWorld 1 1) successor -
      value (fun _ ↦ 1) (exampleWorld 1 1) reference = 2 := by
  have hpaced : pacedPolicy (⋃ i, complementaryPool i) reference successor = successor := by
    rw [complementaryPool_union]
    funext c
    simp [pacedPolicy]
  refine ⟨hpaced ▸ (pacedPolicy_safe_and_gain _ _ (fun _ ↦ 1) _
    (π₀ := reference) (πₛ := successor) (fun c _ ↦ ?_)).1, ?_⟩
  · cases c <;> simp [exampleWorld, reference, successor]
  · norm_num [value, exampleWorld, reference, successor]

-- The partial pool retains one of two units of gain. Its paced policy attains the bound.
example :
    judgeableShare (⋃ i, partialPool i) (fun _ ↦ 1)
      (exampleWorld 1 1) reference successor = 1 / 2 ∧
    IsRelativelySuperintelligent (⋃ i, partialPool i) (fun _ ↦ 1)
      (exampleWorld 1 1) reference successor (1 / 2) ∧
    gain (fun _ ↦ 1) (exampleWorld 1 1)
      reference (pacedPolicy (⋃ i, partialPool i) reference successor) = 1 ∧
    ∀ π, RobustlySafe (pooledWorlds partialPool (exampleWorlds 1) (exampleWorld 1 1)) reference π →
      FollowsOrFallsBack reference successor π →
      1 ≤ gain (fun _ ↦ 1) (exampleWorld 1 1) reference successor -
        gain (fun _ ↦ 1) (exampleWorld 1 1) reference π := by
  have htotal : gain (fun _ ↦ 1) (exampleWorld 1 1) reference successor = 2 := by
    norm_num [gain, value, exampleWorld, reference, successor]
  have hvisible : gainOn (⋃ i, partialPool i) (fun _ ↦ 1)
      (exampleWorld 1 1) reference successor = 1 := by
    classical
    rw [partialPool_union, gainOn, Finset.sum_filter]
    simp [visible, exampleWorld, reference, successor]
  have hgood : ∀ c ∈ ⋃ i, partialPool i, exampleWorld 1 1 c (reference c) ≤
      exampleWorld 1 1 c (successor c) := by
    intro c _
    cases c <;> simp [exampleWorld, reference, successor]
  have hsuper : IsRelativelySuperintelligent (⋃ i, partialPool i) (fun _ ↦ 1)
      (exampleWorld 1 1) reference successor (1 / 2) := by
    norm_num [IsRelativelySuperintelligent, htotal, hvisible]
  have hpaced := pacedPolicy_maximizes_robustlySafe_fallback_gain
    partialPool (exampleWorlds 1) _ _ (fun _ _ ↦ zero_le_one) partialPool_rich hgood
  refine ⟨by rw [judgeableShare, hvisible, htotal], hsuper,
    hpaced.2.2.1.trans hvisible, fun π hsafe hfallback ↦ ?_⟩
  have hforgone := (relativeSuperintelligence_retention _ _ partialPool_rich hsafe hfallback
    (fun c hc ↦ mul_nonneg zero_le_one (sub_nonneg.mpr (hgood c hc))) hsuper).2
  have hone : (1 - (1 / 2 : ℝ)) * 2 = 1 := by
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (by norm_num)]
    exact sub_eq_iff_eq_add.mpr one_add_one_eq_two.symm
  rw [htotal, hone] at hforgone
  simpa only [htotal] using hforgone

end AlignmentLimits
