import NetValue

namespace TemporalClosure
open PulseRun PulseCost SeriesChoice LawfulTree RiskValue
open EpochProof (AtEvery Endorse tickets events)
open Frontier17 (World)

def Continuity (t : Trial) (w : World) (p : Plan) (r : Report) :=
  let h := t.task
  let d := h.environment
  let s := h.start
  let b := h.job.c.terms
  let i := (run w p).1
  r.exit = .issue i ∧ r.log = (run w p).2 ∧ r.times.length = r.log.length + 1 ∧
  (ReceiptUse.used (t.prior ++ r.events)).Nodup ∧
  PulseRun.Authorized b i r ∧ Endorse d s p r i ∧
  EventTrack.Audit d s r.events ∧ AtEvery d s r.rows ∧
  (∀ pre tail x u, r.rows = pre ++ (x,u)::tail → ∀ a ∈ tickets pre,
    let before := (TimedLog.replay d s (events pre)).2.base
    let now := (TimedLog.replay d s (events (pre ++ [(x,u)]))).2.base
    fresh d (SeriesWatch.intake d before x.event) x a = true ∧ fresh d now x a = true) ∧
  (∃ rest, h.feed w = r.used ++ rest) ∧
  ∀ tail, scan d b s p [] (r.used ++ tail) = r

theorem continuous (t : Trial) (w : World) (p : Plan)
    (ok : row t w (attempt t.task w p) = true) :
    Continuity t w p (attempt t.task w p) := by
  obtain ⟨issued,log,unique,pass,_⟩ := SeriesChoice.replay t p w ok
  let h := t.task
  let d := h.environment
  let s := h.start
  let b := h.job.c.terms
  have path := PulseRun.checked d b s p [] (h.feed w) _ issued
  obtain ⟨⟨rest,cut,_⟩,closed⟩ := EpochProof.causal d b s p [] (h.feed w)
  refine ⟨issued,log,path.2.2.2,unique,path.2.1,EpochProof.coherent _ _ _ _ _ _ path,
    EventTrack.audit _ _ _,EpochProof.every _ _ _ path.1,?_,⟨rest,cut⟩,
    closed (fun e => by cases e.symm.trans issued)⟩
  intro pre tail x u eq a m
  exact NoGap.both _ _ _ path.1 pass pre tail x u eq a m

def Accounts (t : Trial) (w : World) (p : Plan) (r : Report) :=
  let h := t.task
  let j := h.job
  let i := (run w p).1
  let x := j.c.route i w
  let a := inside h r i
  let b := outside h r
  let tr := PathCharge.allNotes j r.times p
  price t w r ≤ h.cap ∧
  price t w r = PathCharge.ledger x (bill j.c.terms.fee r.log) a +
    (Repair78.sumOf PathCharge.work b + Repair78.sumOf PathCharge.evidence b +
      (Repair78.sumOf keep r.rows + laterUses r.rows)) + auditFee t r ∧
  Choice20.charge x + bill j.c.terms.fee r.log +
    (r.log.length + 1) * (1 + j.d.ids.length) +
    (r.events.length * (1 + h.environment.ids.length) + material r) +
    auditFee t r ≤ price t w r ∧
  PathCharge.overhead a ≤ SeriesWatch.total PathCharge.units tr ∧
  PathCharge.independent tr = SeriesWatch.total PathCharge.units tr + PathCharge.copies tr

theorem accounts (t : Trial) (w : World) (p : Plan)
    (pass : row t w (attempt t.task w p) = true)
    (audit : JointScope.Audit t.task.job (attempt t.task w p).times w
      ((run w p).1,(attempt t.task w p).log)) :
    Accounts t w p (attempt t.task w p) := by
  obtain ⟨e,l,_,_,_,cap⟩ := SeriesChoice.replay t p w pass
  let r := attempt t.task w p
  refine ⟨cap,congrArg (· + auditFee t r) (invoice _ _ _ _ e),
    Nat.add_le_add_right (minimum _ _ _ _ e audit) _,?_,PathCharge.shared _⟩
  have steps := (PathCharge.allocated t.task.job r.times p w).2.1
  have m : inside t.task r (run w p).1 = (PathCharge.onePath t.task.job r.times p w).1 := by
    unfold inside PathCharge.onePath
    change r.log = (run w p).2 at l
    rw [l]
  rw [m]
  exact steps

-- The prior group, command, budget and protocol obligations stay
-- mandatory, although this optimizer can rank feasible actions differently.
theorem joint (t : Trial) (n : Nat) (p : Plan) (win : p ∈ choose t n) :
    let j := t.task.job
    let c := j.c
    FrozenOrders.pinned j.m j.v c j.a = true ∧
    (∀ q, Fit t n q → value t q ≤ value t p) ∧ value t p ≤ worst c p ∧
    ∀ ws ∈ groups c, ws ≠ [] ∧ risk c p ws ≤ c.limit ∧
    Frontier17.verify c.edges c.facts c.stage c.terms.ids ws (acts p ws) = true ∧
    mean t p ws = score c p ws - NetValue.penalty t p ws ∧
    ∀ w ∈ ws,
      let r := attempt t.task w p
      let i := (run w p).1
      let x := c.route i w
      Continuity t w p r ∧
      execute c.terms w p = some (i,r.log) ∧ r.log.length ≤ n ∧
      (∀ v : World, (∀ e ∈ r.log, v e.1 = e.2) → execute c.terms v p = some (i,r.log)) ∧
      order x = c.command i ∧ x.gaps = [] ∧
      Choice20.charge x + bill c.terms.fee r.log ≤ c.budget ∧
      x.delay + bill c.terms.delay r.log ≤ c.time ∧
      (x.work.flatMap Repair78.calls).Pairwise Repair78.Apart ∧
      (∀ a ∈ x.work.flatMap Repair78.calls, Repair78.gate [] a = true) ∧
      (∀ e ∈ x.work, Repair78.budget c.retryMax c.backMax e ∧
        ∃ pre a, Repair78.calls e = pre ++ [a] ∧ a.status = .ok ∧
          ∀ y ∈ pre, y.status ≠ .ok) ∧
      JointScope.Audit j r.times w (i,r.log) ∧ Accounts t w p r := by
  obtain ⟨fit,top⟩ := (SeriesChoice.optimum _ _ _).mp win
  have h := fit.2
  simp only [SeriesChoice.audit,Bool.and_eq_true,List.all_eq_true] at h
  refine ⟨h.1,top,NetValue.ceiling _ _ _ fit,?_⟩
  intro ws m
  have ok := fit.1
  obtain ⟨v,each⟩ := witnessed _ _ _ ok ws m
  refine ⟨(ok.2 _ m).1,(ok.2 _ m).2.2,v,NetValue.group _ _ _ (h.2 _ m),?_⟩
  intro w a
  have pass := h.2 ws m w a
  obtain ⟨_,l,_,_,test,_⟩ := SeriesChoice.replay t p w pass
  have certified := deliver _ _ _ _ h.1 test
  obtain ⟨exe,ord,gaps,inside,fee,time⟩ := each w a
  have clear := (Repair78.allDispatched [] _).mp
    (of_decide_eq_true (Bool.and_eq_true_iff.mp inside).2)
  refine ⟨continuous _ _ _ pass,?_,?_,?_,ord,gaps,?_,?_,clear.2,clear.1,
    episodes _ _ _ ok ws m w a,certified,accounts t w p pass certified⟩
  · rw [l]; exact exe
  · rw [l]; exact (LawfulTree.replay _ _ _ ok.1 w).2.2.1
  · rw [l]
    intro u obs
    exact (LawfulTree.replay _ _ _ ok.1 u).1.trans (congrArg some (readOnly p w u obs))
  · rw [l]; exact fee
  · rw [l]; exact time

end TemporalClosure
