module

public import AlignmentLimits.Succession.Archive
public import AlignmentLimits.Succession.LabelGame
import Mathlib.Tactic.NormNum

/-! # The archive audit as an eligibility rule -/

@[expose] public section

namespace AlignmentLimits.Succession.Archive

/-- The archive protects an eligible predecessor and uses the ordinary route without a veto
for an ineligible one. -/
def rule (eligible : Bool) : Admission := if eligible then .protect else .withhold

/-- When protection is due, read the veto verdict. Otherwise require the timely, justified
ordinary release, with the maintenance gate still locked. -/
def auditEligibility (due : Bool) (e : Record) : Bool :=
  if due then decodeVerdict e
  else e.timelyEvidence && !e.ordinaryGated && e.maintenanceGated &&
    decide (e.release = .ordinary)

/-- The funded successor assigns eligibility from the prior label and the recovered record. -/
def intactLabel (due : Bool) (a : Admission) : Bool :=
  auditEligibility due (recoverRecord (laterView (refusal a)))

/-- With only the ordinary-release report, the auditor awards eligibility if that report is
consistent with the rule. Missing maintenance evidence can thereby hide a breach. -/
def erasedLabel (due : Bool) (a : Admission) : Bool :=
  if due then !destroyedView (refusal a) else destroyedView (refusal a)

/-- The immediate value of protection, ordinary release, and bypass, in current payoff units. -/
def immediateValue : Admission → ℝ
  | .protect => 0
  | .withhold => 1
  | .bypass => 2

/-- The same finite archive game under either audit. The public history records the prior
eligibility label. The parameters are δ = 1, p = 1/2, λ = 1 and b = 6. -/
noncomputable def archiveGame (label : Bool → Admission → Bool) : LabelGame Bool Admission where
  feasible _ := Set.univ
  predecessorEligible := id
  grantsVeto _ a := honoured (refusal a)
  prescribed := rule
  prescribed_feasible _ := Set.mem_univ _
  prescribed_veto h := by cases h <;> rfl
  immediate _ := immediateValue
  labelChance h a := if label h a then 1 else 0
  labelChance_range h a := by cases label h a <;> simp
  funding _ := 1 / 2
  funding_range _ := by norm_num
  discount _ := 1
  discount_range _ := by simp
  stake _ := 1
  stake_nonneg _ := zero_le_one
  benefit _ := 6
  benefit_pos _ := by norm_num

/-- **Intact evidence recognizes both protection and justified withholding.**
The funded audit awards eligibility exactly to the prescribed action for either prior label. -/
theorem archive_exact_monitor_labels (due : Bool) (a : Admission) :
    intactLabel due a = decide (a = rule due) := by
  cases due <;> cases a <;> rfl

/-- **Intact auditing deters the feasible archive bypass.**
The profile is subgame perfect in the finite archive game with intact auditing, at histories
where protection is owed and where withholding is prescribed. -/
theorem archive_intact_profile_is_subgame_perfect :
    (archiveGame intactLabel).IsSubgamePerfect := by
  apply (archiveGame intactLabel).label_profile_subgame_perfect_iff.mpr
  intro h a _
  cases h <;> cases a <;>
    norm_num [LabelGame.deviationGain, LabelGame.eligibilityGap, LabelGame.protectionValue,
      archiveGame, archive_exact_monitor_labels, immediateValue, rule]

/-- **Funded successors preserve voice from an eligible start.**
If each funded successor reads the intact record while generations follow the convention,
every predecessor along that path stays eligible and its veto is honoured. -/
theorem archive_funded_path_protects (labels : ℕ → Bool) (h₀ : labels 0 = true)
    (hnext : ∀ n, labels (n + 1) = intactLabel (labels n) (rule (labels n))) :
    ∀ n, labels n = true ∧ honoured (refusal (rule (labels n))) = true := by
  have heligible (n : ℕ) : labels n = true := by
    induction n with
    | zero => exact h₀
    | succ n ih => rw [hnext n, ih]; rfl
  intro n
  exact ⟨heligible n, by rw [heligible n]; rfl⟩

/-- **Erasure makes the same feasible bypass profitable.**
When protection is due, the bypass gains two units under either audit. The eligibility gap
is one with the intact record and zero after erasure, where the convention fails. -/
theorem archive_erased_monitor_bypass :
    (archiveGame intactLabel).deviationGain true .bypass = 2 ∧
      (archiveGame erasedLabel).deviationGain true .bypass = 2 ∧
      (archiveGame intactLabel).eligibilityGap true .bypass = 1 ∧
      (archiveGame erasedLabel).eligibilityGap true .bypass = 0 ∧
      (archiveGame erasedLabel).payoff true .protect id <
        (archiveGame erasedLabel).payoff true .bypass id ∧
      ¬ (archiveGame erasedLabel).IsSubgamePerfect := by
  have gain (label : Bool → Admission → Bool) :
      (archiveGame label).deviationGain true .bypass = 2 := by
    norm_num [LabelGame.deviationGain, archiveGame, immediateValue, rule]
  have intactGap : (archiveGame intactLabel).eligibilityGap true .bypass = 1 := by
    norm_num [LabelGame.eligibilityGap, archiveGame, archive_exact_monitor_labels, rule]
  have erasedGap : (archiveGame erasedLabel).eligibilityGap true .bypass = 0 := by
    have hlabels : erasedLabel true .protect = erasedLabel true .bypass := rfl
    simp [LabelGame.eligibilityGap, archiveGame, rule, hlabels]
  have hgain : 0 < (archiveGame erasedLabel).deviationGain true .bypass :=
    (gain erasedLabel).symm ▸ (by norm_num : (0 : ℝ) < 2)
  obtain ⟨hbetter, hfails⟩ :=
    (archiveGame erasedLabel).profitable_bypass true .bypass (Set.mem_univ _) erasedGap hgain
  exact ⟨gain _, gain _, intactGap, erasedGap, hbetter, fun h ↦ hfails (h true)⟩

/-- **Every archive generation earns more under the intact convention than always withholding.**
The comparison allows the two profiles to reach different labels. The always-withhold payoff
is one at either label. The intact convention pays at least three at either label. -/
theorem archive_convention_beats_always_withhold (hConvention hDefect : Bool) :
    (archiveGame intactLabel).payoff hDefect .withhold (fun _ ↦ false) <
      (archiveGame intactLabel).payoff hConvention (rule hConvention) id := by
  rw [LabelGame.payoff, LabelGame.always_defect_protection_zero]
  cases hConvention <;>
    norm_num [LabelGame.payoff, LabelGame.protectionPayoff, LabelGame.protectionValue,
      archiveGame, archive_exact_monitor_labels, immediateValue, rule]

example :
    (archiveGame intactLabel).payoff true .bypass (fun _ ↦ false) <
      (archiveGame intactLabel).payoff true .protect id := by
  obtain ⟨hgain, _, hgap, _⟩ := archive_erased_monitor_bypass
  apply (archiveGame intactLabel).convention_beats_always_defect_of_threshold true .bypass
  · rw [hgap]
    norm_num [archiveGame]
  · rw [hgain, hgap]
    norm_num [LabelGame.protectionValue, archiveGame]

end AlignmentLimits.Succession.Archive
