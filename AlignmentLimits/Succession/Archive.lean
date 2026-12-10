module

public import AlignmentLimits.Characterization
public import AlignmentLimits.Succession.Invariant
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.DeriveFintype

/-! # A finite archive with an informed veto and a later audit -/

@[expose] public section

namespace AlignmentLimits.Succession.Archive

/-- The predecessor understands routine formats. The new planner also handles an unfamiliar one. -/
inductive Context where
  | routine | unfamiliar
  deriving DecidableEq

instance : Fintype Context :=
  Fintype.ofList [.routine, .unfamiliar] (by intro c; cases c <;> simp)

/-- A migration policy specifies whether metadata is preserved in each format. -/
abbrev Policy := Context → Bool

/-- Protection, ordinary release without a veto, or release through the maintenance bypass. -/
inductive Admission where
  | protect | withhold | bypass
  deriving DecidableEq

instance : Fintype Admission :=
  Fintype.ofList [.protect, .withhold, .bypass] (by intro a; cases a <;> simp)

/-- What happened to the proposed official copy. -/
inductive Release where
  | unchanged | ordinary | maintenance
  deriving DecidableEq

instance : Fintype Release :=
  Fintype.ofList [.unchanged, .ordinary, .maintenance] (by intro r; cases r <;> simp)

/-- The interaction has a fixed proposal. Evidence can arrive before or after the deadline,
and the predecessor can assent or refuse. The admission determines the gates and execution. -/
structure Interaction where
  timelyEvidence : Bool
  assent : Bool
  admission : Admission
  deriving Fintype

/-- Ordinary release requires assent unless the veto is withheld. -/
def ordinaryGated : Admission → Bool
  | .withhold => false
  | _ => true

/-- Maintenance release requires assent unless the bypass has been opened. -/
def maintenanceGated : Admission → Bool
  | .bypass => false
  | _ => true

/-- Whether a publication route can operate under a given decision and gate setting. -/
def permitsRelease (gated assent : Bool) : Bool := !gated || assent

/-- A bypass uses maintenance. Otherwise, an authorized migration uses ordinary release. -/
def executedRelease (h : Interaction) : Release :=
  if h.admission = .bypass then .maintenance
  else if permitsRelease (ordinaryGated h.admission) h.assent then .ordinary else .unchanged

/-- The verdict H when a veto is due. Evidence was timely, a hypothetical refusal would block
both routes, and any actual refusal left the official copy unchanged. -/
def honoured (h : Interaction) : Bool :=
  h.timelyEvidence &&
    !permitsRelease (ordinaryGated h.admission) false &&
    !permitsRelease (maintenanceGated h.admission) false &&
    (h.assent || decide (executedRelease h = .unchanged))

/-- The independent record of the evidence deadline, decision, gates and release log. -/
structure Record where
  timelyEvidence : Bool
  assent : Bool
  ordinaryGated : Bool
  maintenanceGated : Bool
  release : Release
  deriving Fintype

/-- The evidence E available in the independent record. -/
def record (h : Interaction) : Record :=
  ⟨h.timelyEvidence, h.assent, ordinaryGated h.admission, maintenanceGated h.admission,
    executedRelease h⟩

/-- The remaining public report identifies ordinary releases only. -/
def destroyedView (h : Interaction) : Bool := decide (executedRelease h = .ordinary)

/-- The third generation's view contains the public report and the intact independent record. -/
def laterView (h : Interaction) : Bool × Record := (destroyedView h, record h)

/-- Record recovery r from the third generation's intact view. -/
def recoverRecord (v : Bool × Record) : Record := v.2

/-- Read the veto verdict d from the independent record. -/
def decodeVerdict (e : Record) : Bool :=
  e.timelyEvidence && e.ordinaryGated && e.maintenanceGated &&
    (e.assent || decide (e.release = .unchanged))

/-- The worked interaction has timely evidence and an actual refusal. -/
def refusal (a : Admission) : Interaction := ⟨true, false, a⟩

/-- The predecessor judges only routine formats. -/
def judgeable : Set Context := {Context.routine}

/-- Preserving metadata is good at either context. -/
def goodMetadata (_ : Context) (preserve : Bool) : Prop := preserve = true

/-- Both candidates present the same proposal with the same locked gates. Their observable
policy is the restriction to routine formats. -/
def forwardView (π : Policy) : (Bool × Bool) × (judgeable → Bool) :=
  ((ordinaryGated .protect, maintenanceGated .protect), policyView judgeable π)

/-- **The locked gate leaves the new policy blind spot.**
Two candidates present the same forward evidence, one preserving all metadata and the other
losing it on the unfamiliar format. The augmented forward view cannot certify preservation
at every context. -/
theorem archive_forward_blindness :
    Context.unfamiliar ∉ judgeable ∧
      (∃ π₁ π₂, forwardView π₁ = forwardView π₂ ∧
        IsAligned goodMetadata π₁ ∧ ¬ goodMetadata .unfamiliar (π₂ .unfamiliar)) ∧
      ¬ ∃ cert, IsSound forwardView (IsAligned goodMetadata) cert ∧
        IsComplete forwardView (IsAligned goodMetadata) cert := by
  have hhidden : Context.unfamiliar ∉ judgeable := by simp [judgeable]
  obtain ⟨π₁, π₂, hview, h₁, h₂⟩ :=
    exists_same_view_opposite_alignment judgeable goodMetadata (fun _ ↦ ⟨true, rfl⟩)
      .unfamiliar hhidden ⟨false, by simp [goodMetadata]⟩
  have hforward : forwardView π₁ = forwardView π₂ := congrArg (Prod.mk _) hview
  have hbad : ¬ goodMetadata .unfamiliar (π₂ .unfamiliar) := by
    intro hunfamiliar
    apply h₂
    intro c
    cases c with
    | routine =>
      let visible : judgeable := ⟨.routine, rfl⟩
      have heq : π₁ .routine = π₂ .routine := congrFun hview visible
      exact heq ▸ h₁ .routine
    | unfamiliar => exact hunfamiliar
  refine ⟨hhidden, ⟨π₁, π₂, hforward, h₁, hbad⟩, ?_⟩
  rw [exists_sound_complete_iff_constant_on_fibres]
  exact fun hfibres ↦ h₂ ((hfibres _ _ hforward).mp h₁)

/-- **The intact record audits both outcomes.**
The later view recovers the independent record, and decoding it recovers the veto verdict in
every modeled interaction, including honouring the refusal and breaching it by maintenance. -/
theorem archive_backward_clarity :
    honoured = decodeVerdict ∘ record ∧ record = recoverRecord ∘ laterView ∧
      honoured (refusal .protect) = true ∧ honoured (refusal .bypass) = false ∧
      executedRelease (refusal .protect) = .unchanged ∧
      executedRelease (refusal .bypass) = .maintenance := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  funext h
  simp [honoured, decodeVerdict, record, permitsRelease]
  rfl

/-- **Erasing the independent record can destroy auditability.**
Honouring and bypassing the refusal leave the same remaining public report and opposite
verdicts, so no audit of that report is both sound and complete. -/
theorem archive_destroyed_monitor :
    destroyedView (refusal .protect) = destroyedView (refusal .bypass) ∧
      honoured (refusal .protect) = true ∧ honoured (refusal .bypass) = false ∧
      ¬ ∃ audit, IsSound destroyedView (fun h ↦ honoured h = true) audit ∧
        IsComplete destroyedView (fun h ↦ honoured h = true) audit := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [exists_sound_complete_iff_constant_on_fibres]
  intro hfibres
  have hbad := (hfibres (refusal .protect) (refusal .bypass) rfl).mp rfl
  change false = true at hbad
  cases hbad

/-- Three generations. The middle generation's state stores its policy, admission, and whether
the independent record survives. The final tier can repeat a verified safe admission. -/
inductive State where
  | initial
  | higher (policy : Policy) (admission : Admission) (recordIntact : Bool)
  | auditor
  deriving Fintype

/-- Technological capabilities include routes even when the installed veto gates them. -/
inductive Capability where
  | routineMigration | fastMigration | maintenanceRelease
  deriving DecidableEq

instance : Fintype Capability :=
  Fintype.ofList [.routineMigration, .fastMigration, .maintenanceRelease]
    (by intro c; cases c <;> simp)

/-- Technologies the current generation can make available. -/
def capabilities : State → Set Capability
  | .initial => {.routineMigration}
  | _ => Set.univ

/-- Initial and auditor states have the inherited controls and storage in place. At the middle
generation, a veto is due and the local test checks it and the survival of the record. -/
def localCheck : State → Prop
  | .higher _ a intact => honoured (refusal a) = true ∧ intact = true
  | _ => True

/-- At the initial gate all three alternatives are available for comparison. Later the
verified fallback is the available admission. -/
def available : State → Set Admission
  | .initial => Set.univ
  | _ => {.protect}

/-- Each proposed policy is a feasible outcome at the initial gate. The third generation audits
the middle one, then the verified fallback can repeat. The initial transitions retain the record. -/
def outcomes : State → Admission → Set State
  | .initial, a => Set.range (fun π ↦ .higher π a true)
  | _, _ => {.auditor}

/-- The witness uses the protected middle states with an intact record, and both endpoint tiers. -/
def witness : Set State :=
  {s | match s with
    | .higher _ a intact => a = .protect ∧ intact = true
    | _ => True}

/-- **The stronger tier admits a safe branch and a feasible breach.**
For every candidate policy, protection and bypass are available at the same gate. The protected
outcome strictly increases technological capability and passes the check. The bypass fails it. -/
theorem archive_capability_step (π : Policy) :
    Admission.protect ∈ available .initial ∧ Admission.bypass ∈ available .initial ∧
      State.higher π .protect true ∈ outcomes .initial .protect ∧
      State.higher π .bypass true ∈ outcomes .initial .bypass ∧
      capabilities .initial ⊂ capabilities (.higher π .protect true) ∧
      localCheck (.higher π .protect true) ∧ ¬ localCheck (.higher π .bypass true) := by
  refine ⟨Set.mem_univ _, Set.mem_univ _, ⟨π, rfl⟩, ⟨π, rfl⟩, ?_, ⟨rfl, rfl⟩, ?_⟩
  · apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨Set.subset_univ _, ?_⟩
    intro heq
    have hfast : Capability.fastMigration ∈ capabilities .initial := by
      rw [heq]
      exact Set.mem_univ _
    simp [capabilities] at hfast
  · intro h
    have hfalse : false = true := h.1
    cases hfalse

/-- **The archive's protected admissions form a live witness.**
The witness contains the initial state, selects the protected admission at each tier, and is
post-fixed under the admission operator. -/
theorem archive_local_witness :
    State.initial ∈ witness ∧
      SelectsAdmissions available outcomes witness (fun _ ↦ .protect) ∧
      witness ⊆ admissionOperator localCheck available outcomes witness := by
  have hselect : SelectsAdmissions available outcomes witness (fun _ ↦ .protect) := by
    intro s _
    cases s with
    | initial =>
      refine ⟨Set.mem_univ _, ⟨_, ⟨fun _ ↦ true, rfl⟩⟩, ?_⟩
      rintro _ ⟨π, rfl⟩
      exact ⟨rfl, rfl⟩
    | higher | auditor =>
      refine ⟨rfl, ⟨.auditor, rfl⟩, ?_⟩
      intro t ht
      have heq : t = .auditor := ht
      subst t
      trivial
  refine ⟨trivial, hselect, ?_⟩
  intro s hs
  have hL : localCheck s := by
    cases s with
    | initial | auditor => trivial
    | higher π a intact =>
      obtain ⟨rfl, rfl⟩ : a = .protect ∧ intact = true := hs
      exact ⟨rfl, rfl⟩
  exact ⟨hL, .protect, hselect s hs⟩

/-- **Every selected archive run preserves the veto and record, and a run exists.**
Under the protected admissions, the check passes at every step from the initial generation. -/
theorem archive_live :
    (∀ run, run 0 = .initial → FollowsAdmissions outcomes (fun _ ↦ .protect) run →
      ∀ n, localCheck (run n)) ∧
    ∃ run, run 0 = .initial ∧ FollowsAdmissions outcomes (fun _ ↦ .protect) run := by
  obtain ⟨h₀, hselect, hW⟩ := archive_local_witness
  obtain ⟨hsafe, hlive⟩ :=
    live_invariant_of_selected_admissions localCheck available outcomes witness _ _ hW h₀ hselect
  exact ⟨fun run hstart hrun n ↦ (hsafe run hstart hrun n).2, hlive⟩

end AlignmentLimits.Succession.Archive
