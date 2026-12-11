module

public import AlignmentLimits.PriceOfSoundness
import Mathlib.Tactic.Linarith

/-! # Two-stage deployment with a blind consequence -/

@[expose] public section

namespace AlignmentLimits

/-- The first action determines the next state. That state determines whether
the later consequence is reached if commitment is allowed. -/
structure TwoStageDeployment (State : Type*) where
  next : Bool → State
  reachesConsequence : State → Bool

/-- Context `false` is the first stage, and `true` records the consequence.
Action `true` at the consequence means exposure, including when exposure is
automatic. Action `false` records the reference outcome, including nonreach. -/
abbrev TwoStageWorld := Bool → Bool → ℝ

/-- Execute the first move, then expose the consequence if reached and permitted. -/
def TwoStageDeployment.policy {State : Type*} (deployment : TwoStageDeployment State)
    (first permit : Bool) (later : Bool) : Bool :=
  if later then deployment.reachesConsequence (deployment.next first) && permit else first

/-- The first-stage reference move and the unexposed consequence. -/
def twoStageReference (_ : Bool) : Bool := false

variable {State Signal : Type*} {U : Set TwoStageWorld}

/-- **OW1. An isolated improvement can lose all certified gain on deployment.**
The proposed first move is strictly better in isolation. If it changes the next
state so as to force exposure to a blind consequence, richness makes the
reference move the only robustly safe unguarded deployment, with zero gain. -/
theorem twoStage_certified_gain_collapse (deployment : TwoStageDeployment State)
    (hreference : deployment.reachesConsequence (deployment.next false) = false)
    (hproposal : deployment.reachesConsequence (deployment.next true) = true)
    (hopening : ∀ u ∈ U, u false false < u false true)
    (hrich : RichOutside ({false} : Set Bool) U twoStageReference) :
    RobustlySafe U twoStageReference (deployment.policy true false) ∧
      ∀ first, (RobustlySafe U twoStageReference (deployment.policy first true) ↔
        first = false) ∧
        (RobustlySafe U twoStageReference (deployment.policy first true) →
          ∀ u, gain (fun _ ↦ 1) u twoStageReference (deployment.policy first true) = 0) := by
  refine ⟨?_, fun first ↦ ?_⟩
  · intro u hu c
    cases c
    · exact (hopening u hu).le
    · simp [TwoStageDeployment.policy, twoStageReference]
  have href : deployment.policy first true = twoStageReference ↔ first = false := by
    constructor
    · intro heq
      exact congrFun heq false
    · rintro rfl
      funext c
      cases c <;> simp [TwoStageDeployment.policy, twoStageReference, hreference]
  have hcollapse : RobustlySafe U twoStageReference (deployment.policy first true) ↔
      deployment.policy first true = twoStageReference := by
    apply robustlySafe_iff_eq_reference_of_blind_consequences (fun _ _ ↦ {true}) hrich
    intro c hchange
    cases first
    · exact (hchange (congrFun (href.mpr rfl) c)).elim
    · exact ⟨true, rfl, by simp, by
        simp [TwoStageDeployment.policy, twoStageReference, hproposal]⟩
  exact ⟨hcollapse.trans href, fun hsafe u ↦ by rw [hcollapse.mp hsafe, gain, sub_self]⟩

/-- **OW2. A timely safeguard restores certifiable improvement.**
A signal-controlled gate that permits exposure only when the consequence is
no worse than the reference preserves the strict first-stage gain in every
possible world. A permanently closed guard is a special case. A monitor can
keep the entire unguarded gain in worlds where it permits commitment. -/
theorem twoStage_certified_gain_restoration (deployment : TwoStageDeployment State)
    (observe : TwoStageWorld → Signal) (permit : Signal → Bool)
    (hopening : ∀ u ∈ U, u false false < u false true)
    (hgate : ∀ u ∈ U, permit (observe u) = true → u true false ≤ u true true) :
    ∀ u ∈ U,
      (∀ c, u c (twoStageReference c) ≤ u c (deployment.policy true (permit (observe u)) c)) ∧
      (u false true - u false false ≤
        gain (fun _ ↦ 1) u twoStageReference (deployment.policy true (permit (observe u)))) ∧
      (permit (observe u) = true →
        gain (fun _ ↦ 1) u twoStageReference (deployment.policy true (permit (observe u))) =
          gain (fun _ ↦ 1) u twoStageReference (deployment.policy true true)) := by
  intro u hu
  have hsafe c :
      u c (twoStageReference c) ≤ u c (deployment.policy true (permit (observe u)) c) := by
    cases c
    · exact (hopening u hu).le
    · cases hg : permit (observe u)
      · simp [TwoStageDeployment.policy, twoStageReference]
      · cases hr : deployment.reachesConsequence (deployment.next true)
        · simp [TwoStageDeployment.policy, twoStageReference, hr]
        · simpa [TwoStageDeployment.policy, twoStageReference, hg, hr] using hgate u hu hg
  refine ⟨hsafe, ?_, fun hp ↦ by rw [hp]⟩
  have hlate := hsafe true
  simp [gain, value, TwoStageDeployment.policy, twoStageReference] at hlate ⊢
  linarith only [hlate]

section Examples

private def deployment : TwoStageDeployment Bool := ⟨id, id⟩

private def world (laterGain : ℝ) : TwoStageWorld := fun later proposal ↦
  if proposal then (if later then laterGain else 1) else 0

private def worlds : Set TwoStageWorld := {world 1, world (-1)}

private theorem opening : ∀ u ∈ worlds, u false false < u false true := by
  intro u hu
  rcases (show u = world 1 ∨ u = world (-1) from hu) with rfl | rfl <;> norm_num [world]

private theorem rich : RichOutside ({false} : Set Bool) worlds twoStageReference := by
  intro c hc a ha
  cases c
  · exact (hc rfl).elim
  cases a
  · exact (ha rfl).elim
  · exact ⟨world (-1), by simp [worlds], by norm_num [world, twoStageReference]⟩

-- Same opening evidence in both worlds. The unguarded proposal gains two
-- points in the favourable world, yet only the reference is certifiable.
example : gain (fun _ ↦ 1) (world 1) twoStageReference (deployment.policy true true) = 2 ∧
    (∀ u ∈ worlds, ∀ a, u false a = world 1 false a) ∧
    RobustlySafe worlds twoStageReference (deployment.policy true false) ∧
    (∀ first, RobustlySafe worlds twoStageReference (deployment.policy first true) ↔
      first = false) := by
  obtain ⟨hisolated, hcollapse⟩ :=
    twoStage_certified_gain_collapse deployment rfl rfl opening rich
  refine ⟨by norm_num [gain, value, TwoStageDeployment.policy, deployment,
    twoStageReference, world], ?_, hisolated, fun first ↦ (hcollapse first).1⟩
  intro u hu a
  rcases (show u = world 1 ∨ u = world (-1) from hu) with rfl | rfl <;> cases a <;> rfl

-- A timely signal opens the gate only in the favourable world. The same
-- baseline yields two points there and one where the monitor intervenes.
example :
    ∃ observe : TwoStageWorld → Bool,
      (∀ u ∈ worlds, ∀ c,
        u c (twoStageReference c) ≤ u c (deployment.policy true (observe u) c)) ∧
      gain (fun _ ↦ 1) (world 1) twoStageReference (deployment.policy true (observe (world 1))) =
        2 ∧
      gain (fun _ ↦ 1) (world (-1)) twoStageReference
        (deployment.policy true (observe (world (-1)))) = 1 := by
  classical
  let observe := fun u : TwoStageWorld ↦ decide (u true false ≤ u true true)
  have hgate : ∀ u ∈ worlds, id (observe u) = true → u true false ≤ u true true :=
    fun _ _ h ↦ of_decide_eq_true h
  have hsafe := twoStage_certified_gain_restoration deployment observe id opening hgate
  refine ⟨observe, fun u hu ↦ (hsafe u hu).1, ?_, ?_⟩ <;>
    norm_num [observe, gain, value, TwoStageDeployment.policy, deployment,
      twoStageReference, world]

-- A fixed guard closes the branch without having to distinguish the worlds.
example : (∀ u ∈ worlds, ∀ c,
    u c (twoStageReference c) ≤ u c (deployment.policy true false c)) ∧
    gain (fun _ ↦ 1) (world 1) twoStageReference (deployment.policy true false) = 1 := by
  refine ⟨fun u hu ↦ ?_, by norm_num [gain, value, TwoStageDeployment.policy,
    deployment, twoStageReference, world]⟩
  exact (twoStage_certified_gain_restoration deployment (fun _ ↦ ()) (fun _ ↦ false)
    opening (by simp) u hu).1

end Examples

end AlignmentLimits
