import Std

namespace ConditionalStageScope

abbrev StageId := Nat
abbrev BranchId := Nat
abbrev MatterId := Nat
abbrev Time := Nat
abbrev Version := Nat
abbrev FieldId := Nat
abbrev CredId := Nat

structure Stage where
  id : StageId
  applies : MatterId → BranchId → Time → Version → Bool
  fields : List FieldId
  prereqs : List StageId
  conflicts : List StageId
  creds : List CredId

structure HeldCred where
  id : CredId
  obtainedAt : Time

structure Entry where
  matter : MatterId
  branch : BranchId
  time : Time
  version : Version
  stage : StageId
  fields : List FieldId
  creds : List HeldCred

inductive StepResult where
  | qualified
  | missingCredential
  | conflict
  | notApplicable
  deriving DecidableEq

def findStage : List Stage → StageId → Option Stage
  | [], _ => none
  | s :: ss, id => if s.id = id then some s else findStage ss id

def memId (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x = y then true else memId x ys

def allSatisfy (p : Nat → Bool) : List Nat → Bool
  | [] => true
  | x :: xs => p x && allSatisfy p xs

def hasStageInBranch : List Entry → BranchId → StageId → Bool
  | [], _, _ => false
  | a :: rest, b, st =>
      if a.branch = b ∧ a.stage = st then true
      else hasStageInBranch rest b st

def hasCredAt : List HeldCred → CredId → Time → Bool
  | [], _, _ => false
  | c :: rest, id, t =>
      if c.id = id ∧ c.obtainedAt ≤ t then true
      else hasCredAt rest id t

def fieldsOK (e : Entry) (s : Stage) : Bool :=
  allSatisfy (fun f => memId f e.fields) s.fields

def prereqsOK (acc : List Entry) (e : Entry) (s : Stage) : Bool :=
  allSatisfy (fun st => hasStageInBranch acc e.branch st) s.prereqs

def credsOK (e : Entry) (s : Stage) : Bool :=
  allSatisfy (fun id => hasCredAt e.creds id e.time) s.creds

def requirementsMet (acc : List Entry) (e : Entry) (s : Stage) : Bool :=
  (fieldsOK e s && prereqsOK acc e s) && credsOK e s

def conflictWithPrior (catalog : List Stage) (s : Stage) (e p : Entry) : Bool :=
  if p.branch = e.branch then
    if memId p.stage s.conflicts = true then true
    else
      match findStage catalog p.stage with
      | none => false
      | some ps => memId s.id ps.conflicts
  else
    false

def hasConflict (catalog : List Stage) (s : Stage) (e : Entry) : List Entry → Bool
  | [] => false
  | p :: ps =>
      if conflictWithPrior catalog s e p = true then true
      else hasConflict catalog s e ps

def classifyWithStage (catalog : List Stage) (acc : List Entry)
    (e : Entry) (s : Stage) : StepResult :=
  if s.applies e.matter e.branch e.time e.version = true then
    if hasConflict catalog s e acc = true then
      .conflict
    else if requirementsMet acc e s = true then
      .qualified
    else
      .missingCredential
  else
    .notApplicable

def classify (catalog : List Stage) (acc : List Entry) (e : Entry) : StepResult :=
  match findStage catalog e.stage with
  | none => .notApplicable
  | some s => classifyWithStage catalog acc e s

def QualifiedRecord (catalog : List Stage) (a : Entry) : Prop :=
  ∃ acc, classify catalog acc a = .qualified

def stepOK : StepResult → Bool
  | .qualified => true
  | .missingCredential => false
  | .conflict => false
  | .notApplicable => true

def advance (acc : List Entry) (e : Entry) (r : StepResult) : List Entry :=
  if r = .qualified then e :: acc else acc

def checkFrom (catalog : List Stage) : List Entry → List Entry → Bool
  | [], _ => true
  | e :: rest, acc =>
      if stepOK (classify catalog acc e) = true then
        checkFrom catalog rest (advance acc e (classify catalog acc e))
      else
        false

def evalTrace (catalog : List Stage) : List Entry → List Entry → List StepResult
  | [], _ => []
  | e :: rest, acc =>
      classify catalog acc e ::
        evalTrace catalog rest (advance acc e (classify catalog acc e))

def runTrace (catalog : List Stage) (es : List Entry) : List StepResult :=
  evalTrace catalog es []

def checkTrace (catalog : List Stage) (es : List Entry) : Bool :=
  checkFrom catalog es []

def Passes (catalog : List Stage) (es : List Entry) : Prop :=
  checkTrace catalog es = true

theorem condAnd_true_iff {a b : Bool} :
    (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> simp

theorem allSatisfy_true_iff (p : Nat → Bool) (xs : List Nat) :
    allSatisfy p xs = true ↔ ∀ x, x ∈ xs → p x = true := by
  induction xs with
  | nil =>
      simp [allSatisfy]
  | cons y ys ih =>
      change (p y && allSatisfy p ys) = true ↔
        ∀ x, x ∈ y :: ys → p x = true
      rw [condAnd_true_iff, ih]
      constructor
      · intro h x hx
        rcases List.mem_cons.mp hx with hxy | hxys
        · rw [hxy]
          exact h.1
        · exact h.2 x hxys
      · intro h
        constructor
        · exact h y (by simp)
        · intro x hx
          exact h x (by simp [hx])

theorem hasStageInBranch_spec (acc : List Entry) (b : BranchId) (st : StageId)
    (h : hasStageInBranch acc b st = true) :
    ∃ a, a ∈ acc ∧ a.branch = b ∧ a.stage = st := by
  revert h
  induction acc with
  | nil =>
      intro h
      have hf : false = true := h
      cases hf
  | cons a rest ih =>
      intro h
      by_cases hcond : a.branch = b ∧ a.stage = st
      · exact ⟨a, by simp, hcond.1, hcond.2⟩
      · have hrest : hasStageInBranch rest b st = true := by
          simpa [hasStageInBranch, hcond] using h
        rcases ih hrest with ⟨x, hx, hxb, hxs⟩
        exact ⟨x, by simp [hx], hxb, hxs⟩

theorem hasCredAt_late_cons (c : HeldCred) (rest : List HeldCred)
    (id : CredId) (t : Time) (hlate : t < c.obtainedAt) :
    hasCredAt (c :: rest) id t = hasCredAt rest id t := by
  have hnot : ¬ c.obtainedAt ≤ t := Nat.not_le.mpr hlate
  simp [hasCredAt, hnot]

theorem hasCredAt_append_late (cs : List HeldCred) (c : HeldCred)
    (id : CredId) (t : Time) (hlate : t < c.obtainedAt) :
    hasCredAt (cs ++ [c]) id t = hasCredAt cs id t := by
  induction cs with
  | nil =>
      simpa using hasCredAt_late_cons c [] id t hlate
  | cons d ds ih =>
      by_cases hcond : d.id = id ∧ d.obtainedAt ≤ t
      · simp [hasCredAt, hcond]
      · simp [hasCredAt, hcond, ih]

theorem allSatisfy_hasCredAt_append_late (req : List CredId)
    (cs : List HeldCred) (c : HeldCred) (t : Time)
    (hlate : t < c.obtainedAt) :
    allSatisfy (fun id => hasCredAt (cs ++ [c]) id t) req =
    allSatisfy (fun id => hasCredAt cs id t) req := by
  induction req with
  | nil => simp [allSatisfy]
  | cons r rs ih =>
      change (hasCredAt (cs ++ [c]) r t &&
          allSatisfy (fun id => hasCredAt (cs ++ [c]) id t) rs) =
        (hasCredAt cs r t &&
          allSatisfy (fun id => hasCredAt cs id t) rs)
      rw [hasCredAt_append_late cs c r t hlate, ih]

theorem requirementsMet_components (acc : List Entry) (e : Entry) (s : Stage)
    (h : requirementsMet acc e s = true) :
    fieldsOK e s = true ∧ prereqsOK acc e s = true ∧ credsOK e s = true := by
  unfold requirementsMet at h
  have h1 := condAnd_true_iff.mp h
  have h2 := condAnd_true_iff.mp h1.1
  exact ⟨h2.1, h2.2, h1.2⟩

theorem classifyWithStage_eq_qualified_iff
    (catalog : List Stage) (acc : List Entry) (e : Entry) (s : Stage) :
    classifyWithStage catalog acc e s = .qualified ↔
      s.applies e.matter e.branch e.time e.version = true ∧
      hasConflict catalog s e acc = false ∧
      requirementsMet acc e s = true := by
  unfold classifyWithStage
  cases happ : s.applies e.matter e.branch e.time e.version with
  | false =>
      simp
  | true =>
      cases hconf : hasConflict catalog s e acc with
      | true =>
          simp
      | false =>
          cases hreq : requirementsMet acc e s with
          | false =>
              simp
          | true =>
              simp

theorem classify_eq_qualified_iff
    (catalog : List Stage) (acc : List Entry) (e : Entry) (s : Stage)
    (hfind : findStage catalog e.stage = some s) :
    classify catalog acc e = .qualified ↔
      s.applies e.matter e.branch e.time e.version = true ∧
      hasConflict catalog s e acc = false ∧
      requirementsMet acc e s = true := by
  unfold classify
  rw [hfind]
  exact classifyWithStage_eq_qualified_iff catalog acc e s

theorem qualified_prereq_supported
    (catalog : List Stage) (acc : List Entry) (e : Entry) (s : Stage)
    (hfind : findStage catalog e.stage = some s)
    (hclass : classify catalog acc e = .qualified)
    (p : StageId) (hp : p ∈ s.prereqs) :
    ∃ a, a ∈ acc ∧ a.branch = e.branch ∧ a.stage = p := by
  have hdetails := (classify_eq_qualified_iff catalog acc e s hfind).mp hclass
  have hreq : requirementsMet acc e s = true := hdetails.2.2
  have hcomp := requirementsMet_components acc e s hreq
  have hpreOK : prereqsOK acc e s = true := hcomp.2.1
  have hpreAll : allSatisfy (fun st => hasStageInBranch acc e.branch st)
      s.prereqs = true := by
    simpa [prereqsOK] using hpreOK
  have hstageTrue : hasStageInBranch acc e.branch p = true :=
    (allSatisfy_true_iff (fun st => hasStageInBranch acc e.branch st)
      s.prereqs).mp hpreAll p hp
  exact hasStageInBranch_spec acc e.branch p hstageTrue

theorem credsOK_late_credential (e : Entry) (s : Stage) (c : HeldCred)
    (hlate : e.time < c.obtainedAt) :
    credsOK { e with creds := e.creds ++ [c] } s = credsOK e s := by
  simpa [credsOK] using
    allSatisfy_hasCredAt_append_late s.creds e.creds c e.time hlate

theorem requirementsMet_late_credential (acc : List Entry) (e : Entry) (s : Stage)
    (c : HeldCred) (hlate : e.time < c.obtainedAt) :
    requirementsMet acc { e with creds := e.creds ++ [c] } s =
    requirementsMet acc e s := by
  unfold requirementsMet
  rw [credsOK_late_credential e s c hlate]
  rfl

theorem classifyWithStage_late_credential
    (catalog : List Stage) (acc : List Entry) (e : Entry) (s : Stage)
    (c : HeldCred) (hlate : e.time < c.obtainedAt) :
    classifyWithStage catalog acc { e with creds := e.creds ++ [c] } s =
    classifyWithStage catalog acc e s := by
  unfold classifyWithStage
  rw [requirementsMet_late_credential acc e s c hlate]
  have hc : hasConflict catalog s { e with creds := e.creds ++ [c] } acc =
      hasConflict catalog s e acc := by
    induction acc with
    | nil => rfl
    | cons p ps ih => simp [hasConflict, conflictWithPrior, ih]
  rw [hc]

theorem classify_late_credential (catalog : List Stage) (acc : List Entry)
    (e : Entry) (c : HeldCred) (hlate : e.time < c.obtainedAt) :
    classify catalog acc { e with creds := e.creds ++ [c] } =
    classify catalog acc e := by
  unfold classify
  have hstage : ({ e with creds := e.creds ++ [c] } : Entry).stage = e.stage := rfl
  rw [hstage]
  cases hfind : findStage catalog e.stage with
  | none => rfl
  | some s =>
      exact classifyWithStage_late_credential catalog acc e s c hlate

theorem late_credential_cannot_change_acceptance
    (catalog : List Stage) (acc : List Entry) (e : Entry) (c : HeldCred)
    (hlate : e.time < c.obtainedAt) :
    classify catalog acc { e with creds := e.creds ++ [c] } =
    classify catalog acc e :=
  classify_late_credential catalog acc e c hlate

theorem stepOK_true_iff (r : StepResult) :
    stepOK r = true ↔ r = .qualified ∨ r = .notApplicable := by
  cases r with
  | qualified => simp [stepOK]
  | missingCredential => simp [stepOK]
  | conflict => simp [stepOK]
  | notApplicable => simp [stepOK]

theorem classifyWithStage_notApplicable_iff
    (catalog : List Stage) (acc : List Entry) (e : Entry) (s : Stage) :
    classifyWithStage catalog acc e s = .notApplicable ↔
      s.applies e.matter e.branch e.time e.version = false := by
  unfold classifyWithStage
  cases happ : s.applies e.matter e.branch e.time e.version with
  | false =>
      simp
  | true =>
      cases hconf : hasConflict catalog s e acc with
      | true =>
          simp
      | false =>
          cases hreq : requirementsMet acc e s with
          | false =>
              simp
          | true =>
              simp

theorem classify_notApplicable_iff
    (catalog : List Stage) (acc : List Entry) (e : Entry) (s : Stage)
    (hfind : findStage catalog e.stage = some s) :
    classify catalog acc e = .notApplicable ↔
      s.applies e.matter e.branch e.time e.version = false := by
  unfold classify
  rw [hfind]
  exact classifyWithStage_notApplicable_iff catalog acc e s

theorem classify_eq_qualified_of_active_stepOK
    (catalog : List Stage) (acc : List Entry) (e : Entry) (s : Stage)
    (hfind : findStage catalog e.stage = some s)
    (hactive : s.applies e.matter e.branch e.time e.version = true)
    (hok : stepOK (classify catalog acc e) = true) :
    classify catalog acc e = .qualified := by
  rcases (stepOK_true_iff (classify catalog acc e)).mp hok with hq | hna
  · exact hq
  · have hfalse : s.applies e.matter e.branch e.time e.version = false :=
      (classify_notApplicable_iff catalog acc e s hfind).mp hna
    rw [hactive] at hfalse
    cases hfalse

theorem inactive_stage_not_required
    (catalog : List Stage) (acc : List Entry) (e : Entry) (s : Stage)
    (hfind : findStage catalog e.stage = some s)
    (hinactive : s.applies e.matter e.branch e.time e.version = false) :
    classify catalog acc e = .notApplicable ∧
    stepOK (classify catalog acc e) = true ∧
    classify catalog acc e ≠ .missingCredential ∧
    classify catalog acc e ≠ .conflict := by
  have hna : classify catalog acc e = .notApplicable :=
    (classify_notApplicable_iff catalog acc e s hfind).mpr hinactive
  refine ⟨hna, ?_, ?_, ?_⟩
  · simp [hna, stepOK]
  · rw [hna]
    intro h
    cases h
  · rw [hna]
    intro h
    cases h

theorem inactive_entry_preserves_trace
    (catalog : List Stage) (acc : List Entry) (e : Entry) (rest : List Entry)
    (s : Stage)
    (hfind : findStage catalog e.stage = some s)
    (hinactive : s.applies e.matter e.branch e.time e.version = false)
    (hrest : checkFrom catalog rest acc = true) :
    checkFrom catalog (e :: rest) acc = true := by
  have hna : classify catalog acc e = .notApplicable :=
    (classify_notApplicable_iff catalog acc e s hfind).mpr hinactive
  have hok : stepOK (classify catalog acc e) = true := by
    simp [hna, stepOK]
  have hadv : advance acc e (classify catalog acc e) = acc := by
    simp [advance, hna]
  simp [checkFrom, hok, hadv, hrest]

theorem checkFrom_cons_iff (catalog : List Stage) (e : Entry)
    (rest acc : List Entry) :
    checkFrom catalog (e :: rest) acc = true ↔
      stepOK (classify catalog acc e) = true ∧
      checkFrom catalog rest (advance acc e (classify catalog acc e)) = true := by
  by_cases hok : stepOK (classify catalog acc e) = true
  · simp [checkFrom, hok]
  · simp [checkFrom, hok]

theorem checkFrom_prefix_aux
    (catalog : List Stage) («prefix» : List Entry) (e : Entry) (rest : List Entry)
    (acc : List Entry)
    (h : checkFrom catalog («prefix» ++ (e :: rest)) acc = true) :
    ∃ acc', checkFrom catalog (e :: rest) acc' = true ∧
      (∀ a, a ∈ acc' → a ∈ acc ∨ (a ∈ «prefix» ∧ QualifiedRecord catalog a)) ∧
      stepOK (classify catalog acc' e) = true := by
  revert h
  induction «prefix» generalizing acc with
  | nil =>
      intro h
      have h0 : checkFrom catalog (e :: rest) acc = true := by simpa using h
      have hstep := (checkFrom_cons_iff catalog e rest acc).mp h0
      refine ⟨acc, h0, ?_, hstep.1⟩
      intro a ha
      exact Or.inl ha
  | cons x xs ih =>
      intro h
      have hx : checkFrom catalog (x :: (xs ++ (e :: rest))) acc = true := by
        simpa using h
      have hstep := (checkFrom_cons_iff catalog x (xs ++ (e :: rest)) acc).mp hx
      have htail : checkFrom catalog (xs ++ (e :: rest))
          (advance acc x (classify catalog acc x)) = true := hstep.2
      rcases ih (advance acc x (classify catalog acc x)) htail with
        ⟨acc', hacc', hmem, hok⟩
      refine ⟨acc', hacc', ?_, hok⟩
      intro a ha
      rcases hmem a ha with hprev | hxs
      · by_cases hq : classify catalog acc x = .qualified
        · have hprev' : a ∈ x :: acc := by
            simpa [advance, hq] using hprev
          rcases List.mem_cons.mp hprev' with hax | hacc
          · refine Or.inr ⟨?_, ?_⟩
            · simp [hax]
            · exact ⟨acc, by rw [hax]; exact hq⟩
          · exact Or.inl hacc
        · have hprev' : a ∈ acc := by
            simpa [advance, hq] using hprev
          exact Or.inl hprev'
      · rcases hxs with ⟨hxs, hqrec⟩
        exact Or.inr ⟨by simp [hxs], hqrec⟩

theorem checkFrom_member_stepOK
    (catalog : List Stage) (es : List Entry) (acc : List Entry)
    (h : checkFrom catalog es acc = true) :
    ∀ a, a ∈ es → ∃ acc', stepOK (classify catalog acc' a) = true := by
  revert h
  induction es generalizing acc with
  | nil =>
      intro h a ha
      cases ha
  | cons e rest ih =>
      intro h a ha
      have hstep := (checkFrom_cons_iff catalog e rest acc).mp h
      rcases List.mem_cons.mp ha with haw | har
      · rw [haw]
        exact ⟨acc, hstep.1⟩
      · exact ih (advance acc e (classify catalog acc e)) hstep.2 a har

theorem passing_trace_all_steps_classified
    (catalog : List Stage) (es : List Entry) (hpass : Passes catalog es) :
    ∀ a, a ∈ es → ∃ acc', stepOK (classify catalog acc' a) = true := by
  unfold Passes checkTrace at hpass
  exact checkFrom_member_stepOK catalog es [] hpass

theorem passing_trace_active_step_qualified
    (catalog : List Stage) («prefix» : List Entry) (e : Entry) (suffix : List Entry)
    (hpass : Passes catalog («prefix» ++ (e :: suffix)))
    (s : Stage) (hfind : findStage catalog e.stage = some s)
    (hactive : s.applies e.matter e.branch e.time e.version = true) :
    ∃ acc', classify catalog acc' e = .qualified := by
  unfold Passes checkTrace at hpass
  rcases checkFrom_prefix_aux catalog «prefix» e suffix [] hpass with
    ⟨acc', _, _, hok⟩
  exact ⟨acc', classify_eq_qualified_of_active_stepOK catalog acc' e s hfind hactive hok⟩

theorem passing_trace_dependencies
    (catalog : List Stage) («prefix» : List Entry) (e : Entry) (suffix : List Entry)
    (hpass : Passes catalog («prefix» ++ (e :: suffix)))
    (s : Stage) (hfind : findStage catalog e.stage = some s)
    (hactive : s.applies e.matter e.branch e.time e.version = true)
    (p : StageId) (hp : p ∈ s.prereqs) :
    ∃ a, a ∈ «prefix» ∧ QualifiedRecord catalog a ∧
      a.branch = e.branch ∧ a.stage = p := by
  unfold Passes checkTrace at hpass
  rcases checkFrom_prefix_aux catalog «prefix» e suffix [] hpass with
    ⟨acc', _, hmem, hok⟩
  have hqualified : classify catalog acc' e = .qualified :=
    classify_eq_qualified_of_active_stepOK catalog acc' e s hfind hactive hok
  have hsupp := qualified_prereq_supported catalog acc' e s hfind hqualified p hp
  rcases hsupp with ⟨a, ha, hb, hs⟩
  have hpre : a ∈ «prefix» ∧ QualifiedRecord catalog a := by
    rcases hmem a ha with hempty | hpair
    · cases hempty
    · exact hpair
  exact ⟨a, hpre.1, hpre.2, hb, hs⟩

def exampleCatalog : List Stage :=
  [ { id := 1
      applies := fun _ _ _ _ => true
      fields := []
      prereqs := []
      conflicts := []
      creds := [] },
    { id := 2
      applies := fun _ _ _ _ => true
      fields := []
      prereqs := []
      conflicts := [1]
      creds := [] } ]

def mkExampleEntry (b t st : Nat) : Entry :=
  { matter := 0
    branch := b
    time := t
    version := 1
    stage := st
    fields := []
    creds := [] }

def branchOneTrace : List Entry :=
  [mkExampleEntry 1 1 1, mkExampleEntry 1 2 2]

def branchTwoTrace : List Entry :=
  [mkExampleEntry 2 3 2]

def combinedExampleTrace : List Entry :=
  branchOneTrace ++ branchTwoTrace

def lastResult : List StepResult → Option StepResult
  | [] => none
  | r :: rest =>
      match rest with
      | [] => some r
      | _ :: _ => lastResult rest

def markConflict : List StepResult → List StepResult
  | [] => []
  | _ :: rs => .conflict :: markConflict rs

def borrowTerminalConflict (source target : List StepResult) : List StepResult :=
  match lastResult source with
  | none => target
  | some r =>
      match r with
      | .conflict => markConflict target
      | _ => target

theorem branchOne_terminal_conflict :
    lastResult (runTrace exampleCatalog branchOneTrace) = some .conflict := by
  decide

theorem branchTwo_terminal_qualified :
    lastResult (runTrace exampleCatalog branchTwoTrace) = some .qualified := by
  decide

theorem combined_terminal_qualified :
    lastResult (runTrace exampleCatalog combinedExampleTrace) = some .qualified := by
  decide

theorem branchTwo_does_not_borrow_error :
    borrowTerminalConflict
        (runTrace exampleCatalog branchOneTrace)
        (runTrace exampleCatalog branchTwoTrace) ≠
      runTrace exampleCatalog branchTwoTrace := by
  decide

theorem borrowed_terminal_error_counterexample :
    lastResult (runTrace exampleCatalog branchOneTrace) = some .conflict ∧
    lastResult (runTrace exampleCatalog branchTwoTrace) = some .qualified ∧
    borrowTerminalConflict
        (runTrace exampleCatalog branchOneTrace)
        (runTrace exampleCatalog branchTwoTrace) ≠
      runTrace exampleCatalog branchTwoTrace :=
  ⟨branchOne_terminal_conflict, branchTwo_terminal_qualified,
    branchTwo_does_not_borrow_error⟩

end ConditionalStageScope
