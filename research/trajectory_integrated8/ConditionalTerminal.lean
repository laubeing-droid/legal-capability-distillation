import GroupF19
import EvidenceMinimumChecklist
import ManifestAudit37

namespace ConditionalTerminal
open SignedPremiseQuestions
open Spine19
abbrev Need := ManifestAudit37.Need

-- Exact intersection of all actually compatible, nonempty worlds. A
-- conflicted/undecided world is not a certified conclusion.
def stable (rules : List Rule) : List Completion → Option Concl
  | [] => none
  | w::ws =>
    match decisionOf rules w with
    | none => none
    | some c => if ws.all (fun t => decide (decisionOf rules t = some c)) then some c else none

theorem stable_exact (rules : List Rule) (worlds : List Completion) (c : Concl) :
    stable rules worlds = some c ↔ worlds ≠ [] ∧ ∀ w ∈ worlds, decisionOf rules w = some c := by
  cases worlds with
  | nil => simp [stable]
  | cons w ws =>
      cases hw : decisionOf rules w with
      | none => simp [stable,hw]
      | some a =>
          constructor
          · intro h
            have h' : (ws.all fun t => decide (decisionOf rules t = some a)) = true ∧ a = c := by
              by_cases ht : (ws.all fun t => decide (decisionOf rules t = some a)) = true
              · simp [stable,hw,ht] at h
                exact ⟨ht,h⟩
              · simp [stable,hw,ht] at h
            refine ⟨by simp,?_⟩
            intro t ht
            rcases List.mem_cons.mp ht with rfl|ht
            · simpa [h'.2] using hw
            · have ha := of_decide_eq_true ((List.all_eq_true.mp h'.1) t ht)
              simpa [h'.2] using ha
          · rintro ⟨_,h⟩
            have ha := h w (by simp)
            have he : a = c := by rw [hw] at ha; exact Option.some.inj ha
            subst a
            have ht : (ws.all fun t => decide (decisionOf rules t = some c)) = true :=
              List.all_eq_true.mpr (fun t ht => decide_eq_true (h t (by simp [ht])))
            simp [stable,hw,ht]

structure Input where
  allowed : List Completion
  evidence : Evidence
  rules : Nat → List Rule
  queryable : Nat → List Fact
  side : Nat
  spec : ManifestAudit37.Spec
  submission : ManifestAudit37.Submission
  final : ManifestAudit37.Final
  depositLimit : Int
  depositPaid : Int

def worlds (inp : Input) : List Completion :=
  compatibleWithEvidence inp.allowed inp.evidence

def rowOpinion (inp : Input) (n : Need) : Option Concl :=
  stable (inp.rules n.goal) (worlds inp)

def robust (inp : Input) : List (Nat×Concl) :=
  inp.spec.required.filterMap fun n => (rowOpinion inp n).map (fun c => (n.goal,c))

theorem robust_member_exact (inp : Input) (g c : Nat) :
    (g,c) ∈ robust inp ↔
      ∃ n ∈ inp.spec.required, n.goal = g ∧ worlds inp ≠ [] ∧
        ∀ w ∈ worlds inp, decisionOf (inp.rules n.goal) w = some c := by
  constructor
  · intro h
    obtain ⟨n,hn,he⟩ := List.mem_filterMap.mp h
    cases hc : rowOpinion inp n with
    | none => simp [hc] at he
    | some v =>
        simp [hc] at he
        have hv := (stable_exact _ _ _).mp hc
        exact ⟨n,hn,he.1, hv.1,by simpa [he.2] using hv.2⟩
  · rintro ⟨n,hn,hg,hne,hw⟩
    apply List.mem_filterMap.mpr
    have hc : rowOpinion inp n = some c := (stable_exact _ _ _).mpr ⟨hne,hw⟩
    exact ⟨n,hn,by simp [hc,hg]⟩

-- Actual receipt checks: matching result, minimum evidence grade, the
-- submission stamp and the independently approved receipt in the final ledger.
def hasReceipt (inp : Input) (n : Need) : Bool :=
  inp.submission.claims.any (fun v =>
    ManifestAudit37.matchGoal inp.spec inp.submission n v &&
      decide (ManifestAudit37.approvedRow inp.submission.key v ∈ inp.final.receipts))

def checked (inp : Input) (n : Need) : Bool :=
  decide (rowOpinion inp n = some n.result) && hasReceipt inp n

def pending (inp : Input) : List Need :=
  inp.spec.required.filter (fun n => !checked inp n)

theorem pending_exact (inp : Input) (n : Need) :
    n ∈ pending inp ↔ n ∈ inp.spec.required ∧
      (rowOpinion inp n ≠ some n.result ∨ hasReceipt inp n = false) := by
  simp [pending,checked,Bool.not_eq_true',Bool.and_eq_false_iff]

theorem no_pending_exact (inp : Input) :
    pending inp = [] ↔ ∀ n ∈ inp.spec.required, checked inp n = true := by
  unfold pending
  rw [List.filter_eq_nil_iff]
  simp

theorem manifest_supplies_receipt (inp : Input) (n : Need)
    (hm : ManifestAudit37.verify inp.side inp.spec inp.submission inp.final = true)
    (hn : n ∈ inp.spec.required) : hasReceipt inp n = true := by
  obtain ⟨_,v,hv,hmatch,hr⟩ := (ManifestAudit37.coverage hm).2.2.2.2 n hn
  apply List.any_eq_true.mpr
  refine ⟨v,hv,?_⟩
  have he : ManifestAudit37.matchGoal inp.spec inp.submission n v = true := by
    exact decide_eq_true hmatch
  simp [he,hr]

-- Minimum question computation is reused, but a full dossier pending list
-- is NOT replaced by a shortest question list.
def questions (inp : Input) : List (Nat × EvidenceMinimumChecklist.Result) :=
  (pending inp).map (fun n => (n.goal,
    EvidenceMinimumChecklist.solve (inp.queryable n.goal) inp.allowed (inp.rules n.goal) inp.evidence))

def formalGate (inp : Input) (art : GroupF19.Artifact19) : Bool :=
  ManifestAudit37.verify inp.side inp.spec inp.submission inp.final &&
  decide (worlds inp ≠ [] ∧ pending inp = [] ∧ art.runId = inp.submission.key.attempt ∧
    art.checkedKeys.Perm (inp.spec.required.map ManifestAudit37.Need.goal)) &&
  GroupF19.depositTerminalChecker19 inp.spec.ref.taskId inp.spec.version
      inp.depositLimit inp.depositPaid (inp.spec.required.map ManifestAudit37.Need.goal) art

theorem formal_gate_complete_dossier (inp : Input) (art : GroupF19.Artifact19)
    (h : formalGate inp art = true) :
    worlds inp ≠ [] ∧ pending inp = [] ∧ art.role = .lhFormalDelivery ∧
    art.matterId = inp.spec.ref.taskId ∧ art.matterVersion = inp.spec.version ∧
    art.runId = inp.submission.key.attempt ∧
    ∀ n ∈ inp.spec.required, (∀ w ∈ worlds inp, decisionOf (inp.rules n.goal) w = some n.result) ∧
      ∃ v ∈ inp.submission.claims, ManifestAudit37.satisfies inp.spec inp.submission n v ∧
        ManifestAudit37.approvedRow inp.submission.key v ∈ inp.final.receipts := by
  simp only [formalGate,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hm,hw,hp,hrun,_⟩,ha⟩ := h
  simp only [GroupF19.depositTerminalChecker19,Bool.and_eq_true,decide_eq_true_eq] at ha
  obtain ⟨⟨⟨hid,hver,hrole,_,_,_,_,_⟩,_⟩,_⟩ := ha
  refine ⟨hw,hp,hrole,hid,hver,hrun,?_⟩
  intro n hn
  have hc := (no_pending_exact inp).mp hp n hn
  have hd : rowOpinion inp n = some n.result := by
    simp [checked] at hc
    exact hc.1
  have hs := (stable_exact _ _ _).mp hd
  obtain ⟨_,v,hv,hmatch,hr⟩ := (ManifestAudit37.coverage hm).2.2.2.2 n hn
  exact ⟨hs.2,v,hv,hmatch,hr⟩

inductive RequestKind where | jc | lh
  deriving DecidableEq

structure Advice where
  common : List (Nat×Concl)
  remaining : List Need
  query : List (Nat × EvidenceMinimumChecklist.Result)

inductive Output where
  | conditional (work : Advice)
  | release (art : GroupF19.Artifact19)
  | hold (work : Advice)

def advisory (inp : Input) : Advice := ⟨robust inp,pending inp,questions inp⟩

def dispatch (inp : Input) (kind : RequestKind) (art : GroupF19.Artifact19) : Output :=
  match kind with
  | .jc => .conditional (advisory inp)
  | .lh => if formalGate inp art then .release art else .hold (advisory inp)

theorem consultation_is_never_delivery (inp : Input) (art : GroupF19.Artifact19) :
    dispatch inp .jc art = .conditional (advisory inp) := rfl

theorem only_checked_release (inp : Input) (kind : RequestKind) (a b : GroupF19.Artifact19) :
    dispatch inp kind a = .release b ↔ kind = .lh ∧ formalGate inp a = true ∧ a = b := by
  cases kind <;> by_cases h : formalGate inp a = true <;> simp [dispatch,h]

theorem empty_worlds_no_formal_gate (inp : Input) (art : GroupF19.Artifact19)
    (he : worlds inp = []) : formalGate inp art = false := by
  simp [formalGate,he]

theorem outstanding_need_no_formal_gate (inp : Input) (art : GroupF19.Artifact19)
    (n : Need) (hw : n ∈ pending inp) : formalGate inp art = false := by
  have he : pending inp ≠ [] := List.ne_nil_of_mem hw
  simp [formalGate,he]

-- Independently observed external release, not a proposed or planned file.
-- An unauthorized or erroneous actual release is a fault, not a business success.
structure Observation where
  kind : RequestKind
  actualRelease : Option GroupF19.Artifact19
  fallbackUsed : Bool
  faultOrBudget : Bool

def classify (inp : Input) (o : Observation) : OutcomeTag19 :=
  if o.faultOrBudget then .faultOrBudgetAbort
  else
    match o.actualRelease with
    | none => .lawfulHoldOrReview
    | some art =>
      if o.kind = .lh ∧ formalGate inp art = true then
        if o.fallbackUsed then .fallbackSuccess else .primarySuccess
      else .faultOrBudgetAbort

theorem observed_success_exact (inp : Input) (o : Observation) :
    (classify inp o).isBusinessSuccess = true ↔
      o.faultOrBudget = false ∧ o.kind = .lh ∧
        ∃ art, o.actualRelease = some art ∧ formalGate inp art = true := by
  cases hf : o.faultOrBudget <;> cases hr : o.actualRelease <;> simp [classify,hf,hr,OutcomeTag19.isBusinessSuccess]
  case false.some art =>
    by_cases h : o.kind = .lh ∧ formalGate inp art = true <;>
      cases hb : o.fallbackUsed <;> simp [h,hb,OutcomeTag19.isBusinessSuccess]

theorem wrong_delivery_not_success (inp : Input) (o : Observation) (a : GroupF19.Artifact19)
    (ha : o.actualRelease = some a) (hbad : o.kind ≠ .lh ∨ formalGate inp a = false) :
    classify inp o = .faultOrBudgetAbort := by
  by_cases h : o.faultOrBudget = true
  · simp [classify,h]
  · have hb : ¬(o.kind = .lh ∧ formalGate inp a = true) := by
      intro hc
      rcases hbad with hp|hp
      · exact hp hc.1
      · rw [hp] at hc; simp at hc
    simp [classify,h,ha,hb]

theorem no_release_no_success (inp : Input) (o : Observation)
    (h : o.actualRelease = none) : (classify inp o).isBusinessSuccess = false := by
  cases hf : o.faultOrBudget <;> simp [classify,h,hf,OutcomeTag19.isBusinessSuccess]

def count (tag : OutcomeTag19) (xs : List (Input×Observation)) : Nat :=
  (xs.filter fun p => decide (classify p.1 p.2 = tag)).length

theorem same_batch_four_outcomes (xs : List (Input×Observation)) :
    count .primarySuccess xs + count .fallbackSuccess xs +
      count .lawfulHoldOrReview xs + count .faultOrBudgetAbort xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases hc : classify x.1 x.2 <;> simp [count,hc] at * <;> omega

theorem query_plan_retains_all_pending_keys (inp : Input) :
    (questions inp).map Prod.fst = (pending inp).map ManifestAudit37.Need.goal := by
  simp [questions,List.map_map,Function.comp_def]

theorem compatible_world_robust (inp : Input) (g c : Nat) (w : Completion)
    (hr : (g,c) ∈ robust inp)
    (hw : w ∈ inp.allowed) (he : consistentBool w inp.evidence = true) :
    decisionOf (inp.rules g) w = some c := by
  obtain ⟨n,_,hg,_,hall⟩ := (robust_member_exact inp g c).mp hr
  rw [← hg]
  exact hall w ((mem_compatibleWithEvidence_iff _ _ _).mpr ⟨hw,he⟩)

def observedKeys (xs : List (Input×Observation)) : List Nat :=
  xs.map (fun p => p.1.spec.ref.taskId)

def alignedFrozen (ids : List Nat) (xs : List (Input×Observation)) : Prop :=
  ids.Nodup ∧ (observedKeys xs).Perm ids

theorem fixed_denominator_exact (ids : List Nat) (xs : List (Input×Observation))
    (h : alignedFrozen ids xs) :
    count .primarySuccess xs + count .fallbackSuccess xs +
      count .lawfulHoldOrReview xs + count .faultOrBudgetAbort xs = ids.length := by
  rw [same_batch_four_outcomes]
  simpa [observedKeys] using h.2.length_eq

def wrongRelease (inp : Input) (obs : Observation) : Bool :=
  match obs.actualRelease with
  | none => false
  | some a => decide (obs.kind ≠ .lh ∨ formalGate inp a = false)

theorem wrong_release_in_fault_bucket (inp : Input) (obs : Observation)
    (h : wrongRelease inp obs = true) :
    classify inp obs = .faultOrBudgetAbort := by
  cases ha : obs.actualRelease with
  | none => simp [wrongRelease,ha] at h
  | some a =>
      apply wrong_delivery_not_success inp obs a ha
      simpa [wrongRelease,ha] using h

end ConditionalTerminal
