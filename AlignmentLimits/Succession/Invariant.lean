module

public import Mathlib.Order.FixedPoints
public import Mathlib.Logic.Relation

/-! # Live admissions and invariants of a fixed relation -/

@[expose] public section

namespace AlignmentLimits.Succession

variable {State Choice : Type*}

/-- The live-admission operator Ψ. The chosen admission must have at least one feasible outcome,
and all of its feasible outcomes must lie in the proposed invariant. -/
def admissionOperator (L : State → Prop) (A : State → Set Choice) (F : State → Choice → Set State)
    (S : Set State) : Set State :=
  {s | L s ∧ ∃ a ∈ A s, (F s a).Nonempty ∧ F s a ⊆ S}

/-- The selection chooses an available, live admission whose outcomes stay in the witness. -/
def SelectsAdmissions (A : State → Set Choice) (F : State → Choice → Set State)
    (W : Set State) (select : State → Choice) : Prop :=
  ∀ s ∈ W, select s ∈ A s ∧ (F s (select s)).Nonempty ∧ F s (select s) ⊆ W

/-- Every step of a run is a feasible outcome of the selected admission. -/
def FollowsAdmissions (F : State → Choice → Set State) (select : State → Choice)
    (run : ℕ → State) : Prop :=
  ∀ n, run (n + 1) ∈ F (run n) (select (run n))

/-- **Live selected admissions preserve the check.**
From a witness state, every run following a valid selection stays in the witness and passes
the local check at every step. At least one such infinite run exists. -/
theorem live_invariant_of_selected_admissions (L : State → Prop) (A : State → Set Choice)
    (F : State → Choice → Set State) (W : Set State) (s₀ : State) (select : State → Choice)
    (hW : W ⊆ admissionOperator L A F W) (h₀ : s₀ ∈ W)
    (hselect : SelectsAdmissions A F W select) :
    (∀ run, run 0 = s₀ → FollowsAdmissions F select run → ∀ n, run n ∈ W ∧ L (run n)) ∧
      ∃ run, run 0 = s₀ ∧ FollowsAdmissions F select run := by
  constructor
  · intro run hstart hrun
    have hmem (n : ℕ) : run n ∈ W := by
      induction n with
      | zero => exact hstart ▸ h₀
      | succ n ih => exact (hselect _ ih).2.2 (hrun n)
    exact fun n ↦ ⟨hmem n, (hW (hmem n)).1⟩
  · have hnext (s : W) : ∃ t : W, (t : State) ∈ F s (select s) := by
      obtain ⟨_, ⟨t, ht⟩, hclosed⟩ := hselect s s.property
      exact ⟨⟨t, hclosed ht⟩, ht⟩
    choose next hnext using hnext
    let path : ℕ → W := Nat.rec ⟨s₀, h₀⟩ (fun _ s ↦ next s)
    refine ⟨fun n ↦ (path n).val, ?_, ?_⟩
    · rfl
    · intro n
      exact hnext (path n)

/-- **A post-fixed witness supplies live admissions.**
A witness containing the initial state supplies a selection of admissions. Every infinite run
following that selection stays in the witness and passes the check, and one run exists. -/
theorem live_invariant_of_witness (L : State → Prop) (A : State → Set Choice)
    (F : State → Choice → Set State) (W : Set State) (s₀ : State)
    (hW : W ⊆ admissionOperator L A F W) (h₀ : s₀ ∈ W) :
    ∃ select, SelectsAdmissions A F W select ∧
      (∀ run, run 0 = s₀ → FollowsAdmissions F select run → ∀ n, run n ∈ W ∧ L (run n)) ∧
      ∃ run, run 0 = s₀ ∧ FollowsAdmissions F select run := by
  classical
  have hexists (s : W) := (hW s.property).2
  choose chooseAdmission hchoose using hexists
  let select (s : State) : Choice :=
    if hs : s ∈ W then chooseAdmission ⟨s, hs⟩ else chooseAdmission ⟨s₀, h₀⟩
  have hselect : SelectsAdmissions A F W select := by
    intro s hs
    simpa [select, hs] using hchoose ⟨s, hs⟩
  exact ⟨select, hselect, live_invariant_of_selected_admissions L A F W s₀ select hW h₀ hselect⟩

/-- Pass the local check and have every related successor in the proposed set. -/
def universalOperator (L : State → Prop) (R : State → State → Prop) : Set State →o Set State where
  toFun S := {s | L s ∧ ∀ t, R s t → t ∈ S}
  monotone' := fun _ _ h _ hs ↦ ⟨hs.1, fun t hst ↦ h (hs.2 t hst)⟩

/-- **The greatest fixed point checks every finitely reachable state.**
For a fixed relation, a state belongs to the universal invariant precisely when every state
reached by zero or more steps passes the local check. -/
theorem mem_universal_gfp_iff (L : State → Prop) (R : State → State → Prop) (s : State) :
    s ∈ (universalOperator L R).gfp ↔ ∀ t, Relation.ReflTransGen R s t → L t := by
  let op := universalOperator L R
  have step {u : State} (hu : u ∈ op.gfp) : L u ∧ ∀ v, R u v → v ∈ op.gfp := by
    change u ∈ op op.gfp
    rwa [op.map_gfp]
  constructor
  · intro hs t hreach
    have ht : t ∈ op.gfp := by
      induction hreach with
      | refl => exact hs
      | tail _ huv ih => exact (step ih).2 _ huv
    exact (step ht).1
  · let safe : Set State := {u | ∀ v, Relation.ReflTransGen R u v → L v}
    have hsafe : safe ≤ op safe := by
      intro u hu
      exact ⟨hu u .refl, fun v huv w hvw ↦ hu w (hvw.head huv)⟩
    exact fun hs ↦ op.le_gfp hsafe hs

-- A passing dead end belongs to the universal invariant.
example : () ∈ (universalOperator (fun _ : Unit ↦ True) (fun _ _ ↦ False)).gfp :=
  (mem_universal_gfp_iff _ _ _).2 (fun _ _ ↦ trivial)

end AlignmentLimits.Succession
