import ActualDepth
import ClockCells

namespace JointScope
open LawfulTree RiskValue LiveChoice ClockCells
open PolicyDiary (Label labels)
open PolicyDiary (matched)
open FieldGate (Permit Bound)

def paired (a : Permit) : List Nat → List Nat → List Label → List Beat
  | t::ts, u::us, l::ls =>
    ⟨t,u,[FieldGate.cell a l],by simp⟩ :: paired a ts us ls
  | _, _, _ => []

theorem project (a : Permit) (ts us : List Nat) (ls : List Label)
    (len : ts.length = us.length) :
    (paired a ts us ls).map Beat.a = TimedLog.stamp a ts ls ∧
    (paired a ts us ls).map Beat.b = TimedLog.stamp a us ls := by
  induction ts generalizing us ls with
  | nil => cases us <;> simp_all [paired,TimedLog.stamp]
  | cons t ts ih =>
    cases us with
    | nil => contradiction
    | cons u us =>
      cases ls with
      | nil => simp [paired,TimedLog.stamp]
      | cons l ls =>
        obtain ⟨h,g⟩ := ih us ls (by simpa using len)
        simp only [paired,List.map_cons,TimedLog.stamp,h,g]
        exact ⟨rfl,rfl⟩

-- Test the very same ordered facts at a second schedule. Even exact
-- agreement of observer reports need not preserve physical deadlines.
def ClockClaim (j : Job) (ts : List Nat) (r : Nat × Log) :=
  ∀ us : List Nat, ts.length = us.length →
    let fs := TimedLog.frames j.c j.a ts r
    let gs := TimedLog.frames j.c j.a us r
    let test := fits j.d j.s j.s.floor (paired j.a ts us (labels j.c r))
    let watch := TimedLog.replay j.d j.s
    (test = true ↔ compared event (watch fs).1 (watch gs).1) ∧
    (test = true → compared report (watch fs).1 (watch gs).1 ∧
      ∀ n, visible j.d (watch (fs.take n)).2 (watch (gs.take n)).2)

theorem clocks (j : Job) (ts : List Nat) (r : Nat × Log) : ClockClaim j ts r := by
  intro us len
  let bs := paired j.a ts us (labels j.c r)
  obtain ⟨a,b⟩ := project j.a ts us (labels j.c r) len
  have h := criterion j.d j.s bs
  have g := prefixes j.d j.s bs
  simp only [leftRun,rightRun,List.map_take,bs,a,b] at h g
  exact ⟨h,g⟩

def Audit (j : Job) (ts : List Nat) (w : Frontier17.World) (r : Nat × Log) :=
  let fs := TimedLog.frames j.c j.a ts r
  let x := TimedLog.replay j.d j.s fs
  matched j.d j.s fs ∧ Bound j.a fs (labels j.c r) ∧
  x.2.base.facts = FieldGate.applyCells j.a j.s.facts (labels j.c r) ∧
  (∀ n, FieldGate.unchanged j.a j.s.facts
    (TimedLog.replay j.d j.s (fs.take n)).2.base.facts) ∧
  (∀ z ∈ x.1, z.advanced = true) ∧
  (∃ t, ts[r.2.length]? = some t ∧
    j.s.floor + bill j.c.terms.delay r.2 + r.2.length ≤ t ∧
    t + (j.c.route r.1 w).delay ≤ j.s.floor + j.c.time) ∧
  (∀ v b g, FrozenOrders.replay j.m v b g fs = some (labels j.c r) ↔
    FrozenOrders.agreement j.v j.c j.a v b g) ∧
  CellIsolation.Equivalent j.d j.a.destination x
    (TimedLog.replay j.d j.s (fs.map (CellIsolation.erase j.a.destination))) ∧
  ClockClaim j ts r

theorem diary (j : Job) (ts : List Nat) (p : Plan) (rdy : ready j ts p = true)
    (ws : List Frontier17.World) (m : ws ∈ groups j.c) (w) (mem : w ∈ ws) :
    Audit j ts w (run w p) := by
  simp only [ready,Bool.and_eq_true,List.all_eq_true] at rdy
  obtain ⟨test,isolated⟩ := rdy.2 ws m w mem
  obtain ⟨h,eq,b,x,pr,adv,time⟩ := TimedLog.audited _ _ _ _ _ _ _ test
  refine ⟨h,b,x,pr,adv,time,?_,CellIsolation.isolate _ _ _ _ isolated,clocks _ _ _⟩
  intro v c a
  rw [FrozenOrders.replayed rdy.1,eq,and_iff_left rfl]

-- The optimizer, feasible group, routed action, payment, receipts,
-- issued command and observer history are all for one and the same run.
theorem joint (j : Job) (ts : List Nat) (n : Nat) (p : Plan)
    (win : p ∈ selectAll j ts n) :
    (∀ q, Fit j ts n q → worst j.c q ≤ worst j.c p) ∧
    FrozenOrders.pinned j.m j.v j.c j.a = true ∧
    ∀ ws ∈ groups j.c, ws ≠ [] ∧ risk j.c p ws ≤ j.c.limit ∧
      Frontier17.verify j.c.edges j.c.facts j.c.stage j.c.terms.ids ws (acts p ws) = true ∧
      ∀ w ∈ ws, let r := run w p
        let x := j.c.route r.1 w
        execute j.c.terms w p = some r ∧ r.2.length ≤ n ∧
        (∀ u : Frontier17.World, (∀ e ∈ r.2, u e.1 = e.2) → execute j.c.terms u p = some r) ∧
        order x = j.c.command r.1 ∧ x.gaps = [] ∧
        Choice20.charge x + bill j.c.terms.fee r.2 ≤ j.c.budget ∧
        x.delay + bill j.c.terms.delay r.2 ≤ j.c.time ∧
        (x.work.flatMap Repair78.calls).Pairwise Repair78.Apart ∧
        (∀ a ∈ x.work.flatMap Repair78.calls, Repair78.gate [] a = true) ∧
        (∀ e ∈ x.work, Repair78.budget j.c.retryMax j.c.backMax e ∧
          ∃ pre a, Repair78.calls e = pre ++ [a] ∧ a.status = .ok ∧
            ∀ y ∈ pre, y.status ≠ .ok) ∧ Audit j ts w r := by
  obtain ⟨⟨ok,h⟩,top⟩ := (exactChoice _ _ _ _).mp win
  refine ⟨top,(Bool.and_eq_true_iff.mp h).1,?_⟩
  intro ws m
  obtain ⟨v,b⟩ := witnessed _ _ _ ok ws m
  refine ⟨(ok.2 _ m).1,(ok.2 _ m).2.2,v,?_⟩
  intro w mw
  obtain ⟨exec,cmd,complete,inside,f,t⟩ := b w mw
  have eq := of_decide_eq_true (Bool.and_eq_true_iff.mp inside).2
  have pair := (Repair78.allDispatched [] _).mp eq
  refine ⟨exec,(LawfulTree.replay _ _ _ ok.1 w).2.2.1,?_,cmd,complete,f,t,pair.2,pair.1,
    episodes _ _ _ ok ws m w mw,diary j ts p h ws m w mw⟩
  intro u obs
  exact (LawfulTree.replay _ _ _ ok.1 u).1.trans (congrArg some (readOnly _ _ _ obs))

end JointScope
