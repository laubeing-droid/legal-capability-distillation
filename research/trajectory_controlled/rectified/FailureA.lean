import WitnessA

namespace FailureA
open TraceA TransferA RunA GroupF19

variable {S : Type} {f : Origin.Image} (p : Policy f S) (w : World)

-- Check the alleged source and parameters against the decision at this prefix.
-- Even a denial must have come from an open state and a statically allowed call.
def proposal (n : Nat) (s : S) (xs : Log) (src : Route) (c : Call) : Bool :=
  !p.task.spec.terminalGoal s &&
  decide (decideAt p n s xs = some (src,c.tool)) &&
  decide (c = bindCall p s xs c.tool) &&
  decide (c.tool ∈ p.task.menu) && decide (c.tool ∈ p.task.auth) &&
  decide (c.tool ∈ p.frame.2.authorityMask) && p.task.spec.stepLegal s c.tool

-- Trace-directed audit. The result and the runtime journal are never inputs to each other.
def check : Nat → S → Log → Journal → Bool
  | _, s, _, .done => p.task.spec.terminalGoal s
  | 0, s, _, .exhausted => !p.task.spec.terminalGoal s
  | n+1, s, xs, .uncovered =>
      !p.task.spec.terminalGoal s && (decideAt p n s xs).isNone
  | n+1, s, xs, .denied src c =>
      proposal p n s xs src c && !(fresh w .dispatch xs c && fresh w .commit xs c)
  | n+1, s, xs, .pending src c obs =>
      proposal p n s xs src c && fresh w .dispatch xs c && fresh w .commit xs c &&
      decide (w.exchange xs c = obs) &&
      match obs with
      | none => true
      | some r => !(fresh w .receive xs c && bindOK p c r)
  | n+1, s, xs, .step src c r t =>
      proposal p n s xs src c && fresh w .dispatch xs c && fresh w .commit xs c &&
      decide (w.exchange xs c = some r) && fresh w .receive xs c && bindOK p c r &&
      check n (p.task.spec.transition s c.tool r.envelope.payload)
        (xs ++ [(c.tool,r.envelope.payload)]) t
  | _, _, _, _ => false

private theorem extract {n : Nat} {s : S} {xs : Log} {src : Route} {c : Call}
    (h : proposal p n s xs src c = true) :
    p.task.spec.terminalGoal s = false ∧ decideAt p n s xs = some (src,c.tool) ∧
    c = bindCall p s xs c.tool := by
  simp only [proposal,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1,h.1.1.1.1.1.2,h.1.1.1.1.2⟩

private theorem proposeOK (ok : Ready p) (aligned : p.task.auth = p.frame.2.authorityMask)
    {n : Nat} {s : S} {xs : Log} {src : Route} {a : Nat}
    (g : p.task.spec.terminalGoal s ≠ true) (d : decideAt p n s xs = some (src,a)) :
    proposal p n s xs src (bindCall p s xs a) = true := by
  obtain ⟨m,v⟩ := selected p ok d
  obtain ⟨⟨au,l⟩,_⟩ := (localStep p.task n s a).mp v
  simp only [proposal,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨Bool.eq_false_iff.mpr g,d⟩,rfl⟩,m⟩,au.1⟩,aligned ▸ au.1⟩,l⟩

-- Sound even before proving the bank and the masks consistent.
theorem faithful (n : Nat) (s : S) (xs : Log) (j : Journal) (h : check p w n s xs j = true) :
    run p w n s xs = j := by
  induction j generalizing n s xs with
  | done =>
    cases n <;> simp only [check] at h <;> simp [run,h]
  | exhausted =>
    cases n with
    | zero =>
      simp only [check,Bool.not_eq_true'] at h
      simp [run,h]
    | succ => contradiction
  | uncovered =>
    cases n with
    | zero => contradiction
    | succ n =>
      simp only [check,Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none] at h
      simp [run,h.1,h.2]
  | denied src c =>
    cases n with
    | zero => contradiction
    | succ n =>
      change (proposal p n s xs src c && !authorized w xs c) = true at h
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
      obtain ⟨g,d,b⟩ := extract p h.1
      simp only [run,g,Bool.false_eq_true,↓reduceIte,d,← b,h.2]
  | pending src c obs =>
    cases n with
    | zero => contradiction
    | succ n =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨u,i⟩,k⟩,e⟩,bad⟩ := h
      obtain ⟨g,d,b⟩ := extract p u
      cases obs with
      | none =>
        simp only [run,g,Bool.false_eq_true,↓reduceIte,d,← b,authorized,i,k,Bool.true_and,e]
      | some r =>
        change (!(fresh w .receive xs c && bindOK p c r)) = true at bad
        simp only [Bool.not_eq_true'] at bad
        simp only [run,g,Bool.false_eq_true,↓reduceIte,d,← b,authorized,i,k,Bool.true_and,e,bad]
  | step src c r t ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨u,i⟩,k⟩,e⟩,a⟩,v⟩,tail⟩ := h
      obtain ⟨g,d,b⟩ := extract p u
      simp only [run,g,Bool.false_eq_true,↓reduceIte,d,← b,authorized,i,k,Bool.true_and,e,a,v,
        ih _ _ _ tail]

theorem complete (ok : Ready p) (aligned : p.task.auth = p.frame.2.authorityMask)
    (n : Nat) (s : S) (xs : Log) : check p w n s xs (run p w n s xs) = true := by
  induction n generalizing s xs with
  | zero => rw [run]; split <;> simp_all [check]
  | succ n ih =>
    rw [run]
    split
    · assumption
    · rename_i g
      split
      · rename_i d
        simp [check,g,d]
      · rename_i src a d
        have u := proposeOK p ok aligned g d
        dsimp only
        split
        · rename_i ch
          simp only [authorized,Bool.and_eq_true] at ch
          split
          · rename_i e
            simp [check,u,ch.1,ch.2,e]
          · rename_i r e
            split
            · rename_i v
              simp only [Bool.and_eq_true] at v
              simp only [check,u,ch.1,ch.2,e,v.1,v.2,decide_true,Bool.true_and]
              exact ih _ _
            · rename_i v
              simp only [check,u,ch.1,ch.2,e,decide_true,Bool.true_and,Bool.not_eq_true']
              exact Bool.eq_false_iff.mpr v
        · rename_i off
          change (proposal p n s xs src (bindCall p s xs a) &&
            !authorized w xs (bindCall p s xs a)) = true
          simp [u,off]

theorem exactAudit (ok : Ready p) (aligned : p.task.auth = p.frame.2.authorityMask)
    (n : Nat) (s : S) (xs : Log) (j : Journal) :
    check p w n s xs j = true ↔ run p w n s xs = j :=
  ⟨faithful p w n s xs j,fun h => h ▸ complete p w ok aligned n s xs⟩

-- The first failed gate is deterministic. A forged journal has no verdict.
inductive Stop where
  | goal | exhausted | uncovered | dispatch | commit | lost | receive | echo | envelope | payload
  deriving DecidableEq

private def reason : Log → Journal → Stop
  | _, .done => .goal
  | _, .exhausted => .exhausted
  | _, .uncovered => .uncovered
  | xs, .denied _ c => if fresh w .dispatch xs c then .commit else .dispatch
  | _, .pending _ _ none => .lost
  | xs, .pending _ c (some r) =>
    if !fresh w .receive xs c then .receive
    else if r.echo ≠ c then .echo
    else if !receiptBindingValid19 p.frame p.expiry r.envelope then .envelope
    else .payload
  | xs, .step _ c r t => reason (xs ++ [(c.tool,r.envelope.payload)]) t

def review (n : Nat) (s : S) (xs : Log) (j : Journal) : Option Stop :=
  if check p w n s xs j then some (reason p w xs j) else none

theorem reviewExact (ok : Ready p) (aligned : p.task.auth = p.frame.2.authorityMask)
    (n : Nat) (s : S) (xs : Log) (j : Journal) :
    (review p w n s xs j).isSome = true ↔ run p w n s xs = j := by
  rw [← exactAudit p w ok aligned]
  unfold review
  split <;> simp_all

theorem reviewTask {sys : Closure19.BoundUnifiedSystem19 f S}
    {inp : Clocked.Input f} {d : JointA.Study S}
    (sim : Simulation (JointA.task sys inp) d.rel) (n : Nat) (j : Journal) :
    (review (JointA.freeze sys inp d) w n (sys.initTaskStateOf inp) [] j).isSome = true ↔
      JointA.execute sys inp d w n = j :=
  reviewExact _ _ ⟨sim,certified _ _⟩ (JointA.aligned sys inp d).1 _ _ _ _

theorem uncoveredNoPlan (ok : Ready p) (n : Nat) (s : S) (xs : Log)
    (h : check p w (n+1) s xs .uncovered = true) : ¬ Plan p.task (n+1) s := by
  simp only [check,Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none] at h
  have d := h.2
  rw [decisionEq] at d
  exact noPlan p.task ok.sim ok.valid n s _ (Bool.eq_false_iff.mp h.1) d

theorem deniedIff (n : Nat) (s : S) (xs : Log) (src : Route) (c : Call) (z : Stop) :
    review p w (n+1) s xs (.denied src c) = some z ↔
    proposal p n s xs src c = true ∧
      ((fresh w .dispatch xs c = false ∧ .dispatch = z) ∨
       (fresh w .dispatch xs c = true ∧ fresh w .commit xs c = false ∧ .commit = z)) := by
  cases a : fresh w .dispatch xs c <;> cases b : fresh w .commit xs c <;>
    cases h : proposal p n s xs src c <;> simp [review,check,reason,a,b,h]

theorem lostIff (n : Nat) (s : S) (xs : Log) (src : Route) (c : Call) (z : Stop) :
    review p w (n+1) s xs (.pending src c none) = some z ↔
    proposal p n s xs src c = true ∧ authorized w xs c = true ∧
    w.exchange xs c = none ∧ .lost = z := by
  simp [review,check,reason,authorized,and_assoc]

-- An exchanged reply can be held only for one of the listed gate failures.
def receiptFailure (xs : Log) (c : Call) (r : Reply) (z : Stop) : Prop :=
  (fresh w .receive xs c = false ∧ .receive = z) ∨
  (fresh w .receive xs c = true ∧ (
    (r.echo ≠ c ∧ .echo = z) ∨
    (r.echo = c ∧ (
      (receiptBindingValid19 p.frame p.expiry r.envelope = false ∧ .envelope = z) ∨
      (receiptBindingValid19 p.frame p.expiry r.envelope = true ∧
        r.envelope.payload ∉ p.task.spec.admissibleReceipts ∧ .payload = z)))))

theorem badReplyIff (n : Nat) (s : S) (xs : Log) (src : Route) (c : Call) (r : Reply) (z : Stop) :
    review p w (n+1) s xs (.pending src c (some r)) = some z ↔
    proposal p n s xs src c = true ∧ authorized w xs c = true ∧
    w.exchange xs c = some r ∧ receiptFailure p w xs c r z := by
  have claim : ((fresh w .receive xs c && bindOK p c r) = false ∧
      reason p w xs (.pending src c (some r)) = z) ↔ receiptFailure p w xs c r z := by
    cases a : fresh w .receive xs c
    · simp [reason,receiptFailure,a]
    · by_cases b : r.echo = c
      · cases d : receiptBindingValid19 p.frame p.expiry r.envelope <;>
          simp [reason,receiptFailure,bindOK,a,b,d]
      · simp [reason,receiptFailure,bindOK,a,b]
  rw [← claim]
  cases h : fresh w .receive xs c <;> simp [review,check,authorized,and_assoc,h]

theorem suffixIff (n : Nat) (s : S) (xs : Log) (src : Route) (c : Call) (r : Reply)
    (t : Journal) (z : Stop) :
    review p w (n+1) s xs (.step src c r t) = some z ↔
    proposal p n s xs src c = true ∧ authorized w xs c = true ∧
    w.exchange xs c = some r ∧ fresh w .receive xs c = true ∧ bindOK p c r = true ∧
    review p w n (p.task.spec.transition s c.tool r.envelope.payload)
      (xs ++ [(c.tool,r.envelope.payload)]) t = some z := by
  simp [review,check,authorized,reason,and_assoc]

theorem simpleStops (n : Nat) (s : S) (xs : Log) (z : Stop) :
    (review p w n s xs .done = some z ↔
      p.task.spec.terminalGoal s = true ∧ .goal = z) ∧
    (review p w n s xs .exhausted = some z ↔
      n = 0 ∧ p.task.spec.terminalGoal s = false ∧ .exhausted = z) ∧
    (review p w (n+1) s xs .uncovered = some z ↔
      p.task.spec.terminalGoal s = false ∧ decideAt p n s xs = none ∧ .uncovered = z) := by
  cases n <;> simp [review,check,reason,and_assoc]

-- Counterexamples use the previous mathematical fixture. The journal alone cannot prove provenance.
private def rootCall := bindCall WitnessA.p 4 [] 0
private def firstReply : Reply := ⟨rootCall,⟨rootCall.matter,rootCall.version,
  rootCall.runId,rootCall.scope,true,0,1⟩⟩
private def silent : World :=
  { WitnessA.service 1 none with exchange := fun _ _ => none }
private def replayed : World :=
  { WitnessA.service 1 none with exchange := fun _ _ => some { firstReply with echo := {rootCall with serial := 9} } }
private def wrongRun : World :=
  { WitnessA.service 1 none with exchange := fun _ _ => some { firstReply with envelope := {firstReply.envelope with runId := rootCall.runId + 1} } }

private theorem allowed :
    lawfulCall WitnessA.p (WitnessA.service 1 none) 1 4 [] .rule rootCall :=
  ⟨rfl,rfl,by decide,by decide,rfl,rfl,rfl⟩

theorem inventedStops :
    let q := WitnessA.p
    let v := WitnessA.service 1 none
    let fake := Journal.denied .rule rootCall
    inspect q v 2 4 [] fake ∧ inspect q v 2 4 [] .uncovered ∧ inspect q v 2 4 [] .exhausted ∧
    review q v 2 4 [] fake = none ∧ review q v 2 4 [] .uncovered = none ∧
    review q v 2 4 [] .exhausted = none := by
  have h : WitnessA.p.task.spec.terminalGoal 4 ≠ true := by decide
  exact ⟨h,h,h,rfl,rfl,rfl⟩

theorem validReplyAsPending :
    let q := WitnessA.p
    let v := WitnessA.service 1 none
    let j := Journal.pending .rule rootCall (some firstReply)
    inspect q v 2 4 [] j ∧ review q v 2 4 [] j = none ∧
    review q v 2 4 [] (WitnessA.trial 1) = some .goal :=
  ⟨⟨allowed,rfl⟩,rfl,rfl⟩

theorem forgedSuffix :
    let q := WitnessA.p
    let v := WitnessA.service 1 none
    let j := Journal.step .rule rootCall firstReply (.denied .model rootCall)
    inspect q v 2 4 [] j ∧ review q v 2 4 [] j = none :=
  ⟨⟨allowed,rfl,rfl,rfl,show WitnessA.p.task.spec.terminalGoal 10 ≠ true by decide⟩,rfl⟩

theorem refusalOrLoss :
    let q := WitnessA.p
    let v := WitnessA.service 1 (some .commit)
    review q v 2 4 [] (.denied .rule rootCall) = some .commit ∧
    review q v 2 4 [] (.denied .model rootCall) = none ∧
    review q v 2 4 [] (.denied .rule {rootCall with gap := 1}) = none ∧
    review q v 2 4 [] (.pending .rule rootCall none) = none ∧
    review q silent 2 4 [] (.pending .rule rootCall none) = some .lost ∧
    review q silent 2 4 [] (.pending .rule rootCall (some firstReply)) = none ∧
    review q silent 2 4 [] (.denied .rule rootCall) = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem badReplyExamples :
    let q := WitnessA.p
    let audit := fun v : World => review q v 2 4 [] (run q v 2 4 [])
    audit (WitnessA.service 1 (some .dispatch)) = some .dispatch ∧
    audit (WitnessA.service 1 (some .receive)) = some .receive ∧
    audit replayed = some .echo ∧ audit wrongRun = some .envelope ∧
    audit (WitnessA.service 2 none) = some .payload ∧
    review q wrongRun 2 4 [] (.pending .rule rootCall none) = none ∧
    review q wrongRun 2 4 [] (WitnessA.trial 1) = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem zeroBudgetAndNoPlan :
    review WitnessA.p (WitnessA.service 1 none) 0 4 [] .exhausted = some .exhausted ∧
    review WitnessA.p (WitnessA.service 1 none) 1 4 [] .uncovered = some .uncovered :=
  ⟨rfl,rfl⟩

end FailureA
