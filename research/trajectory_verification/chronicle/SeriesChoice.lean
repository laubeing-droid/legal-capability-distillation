import PulseCost
import NoGap
import ReceiptUse

namespace SeriesChoice
open PulseRun PulseCost LawfulTree RiskValue
open Frontier17 (World)

-- This history is independently carried, not supplied by a candidate.
-- Only the old receipt identities are needed for the disjointness test.
structure Trial where
  task : Task
  prior : List SeriesWatch.Input

-- Price a second ticket reservation for the pre-consumption checks.
-- Charge one registry position per inspected frame, including prior.
def auditFee (t : Trial) (r : Report) :=
  reserve 0 r.rows + (t.prior.length + r.events.length)

def price (t : Trial) (w : World) (r : Report) :=
  cost t.task w r + auditFee t r

def agrees (w : World) (r : Report) :=
  r.log.all (fun e => decide (w e.1 = e.2))

def journal (j : LiveChoice.Job) (w : World) (r : Report) (i : Nat) :=
  TimedLog.test j.d j.s j.c j.a r.times w (i,r.log) &&
  CellIsolation.safe j.d j.a.destination j.s (TimedLog.frames j.c j.a r.times (i,r.log))

-- A scan proposes an order. No proposal is released by the evaluator.
def row (t : Trial) (w : World) (r : Report) :=
  match r.exit with
  | .issue i =>
    ReceiptUse.clear (t.prior ++ r.events) &&
    NoGap.check t.task.environment t.task.start [] r.rows &&
    agrees w r && journal t.task.job w r i && decide (price t w r ≤ t.task.cap)
  | _ => false

def audit (t : Trial) (p : Plan) :=
  let h := t.task
  let j := h.job
  FrozenOrders.pinned j.m j.v j.c j.a &&
    (groups j.c).all fun ws => ws.all fun w => row t w (attempt h w p)

def Fit (t : Trial) (n : Nat) (p : Plan) :=
  Allowed t.task.job.c n p ∧ audit t p = true

def poolAt (t : Trial) (n : Nat) := (pool t.task.job.c n).filter (audit t)

def revenue (t : Trial) (w : World) (p : Plan) : Rat :=
  let r := attempt t.task w p
  match r.exit with
  | .issue i => ((t.task.job.c.route i w).lo : Rat) - (price t w r : Rat)
  | _ => -(price t w r : Rat)

def mean (t : Trial) (p : Plan) (ws : List World) :=
  Inquiry15.total ws (fun w => revenue t w p) * (ws.length : Rat)⁻¹

def value (t : Trial) (p : Plan) :=
  floorOf (mean t p) t.task.job.c.first t.task.job.c.others

-- Filter by the whole contract before comparison. A single tree must
-- serve every declared group. Retain the distinct equal-valued paths.
def leading (t : Trial) : List Plan → List Plan
  | [] => []
  | p::ps =>
    let cut := floorOf (fun q => -value t q) p ps
    (p::ps).filter fun q => decide (-value t q = cut)

def choose (t : Trial) (n : Nat) := leading t (poolAt t n)

theorem feasible (t : Trial) (n : Nat) (p : Plan) :
    p ∈ poolAt t n ↔ Fit t n p := by
  simp only [poolAt,List.mem_filter,exactPool,Fit]

private theorem leaders (t : Trial) (xs : List Plan) (p : Plan) :
    p ∈ leading t xs ↔ p ∈ xs ∧ ∀ q ∈ xs, value t q ≤ value t p := by
  cases xs with
  | nil => simp [leading]
  | cons a xs =>
    obtain ⟨lower,b,m,eq⟩ := floorSpec (fun q => -value t q) a xs
    rw [leading,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨h,e⟩
      refine ⟨h,?_⟩
      intro q hq
      have := lower q hq
      grind
    · rintro ⟨h,u⟩
      have l := lower _ h
      have r := u b m
      exact ⟨h,by grind⟩

theorem optimum (t : Trial) (n : Nat) (p : Plan) :
    p ∈ choose t n ↔ Fit t n p ∧ ∀ q, Fit t n q → value t q ≤ value t p := by
  simp only [choose,leaders,feasible]

theorem empty (t : Trial) (n : Nat) :
    choose t n = [] ↔ ∀ p, ¬Fit t n p := by
  simp only [← feasible,choose]
  cases poolAt t n with
  | nil => simp [leading]
  | cons a as =>
    obtain ⟨_,p,m,e⟩ := floorSpec (fun q => -value t q) a as
    have x : p ∈ leading t (a::as) := List.mem_filter.mpr ⟨m,decide_eq_true e.symm⟩
    exact iff_of_false (fun h => by rw [h] at x; contradiction) (fun y => y _ m)

theorem replay (t : Trial) (p : Plan) (w : World)
    (pass : row t w (attempt t.task w p) = true) :
    let h := t.task
    let r := attempt h w p
    r.exit = .issue (run w p).1 ∧ r.log = (run w p).2 ∧
    (ReceiptUse.used (t.prior ++ r.events)).Nodup ∧
    NoGap.check h.environment h.start [] r.rows = true ∧
    journal h.job w r (run w p).1 = true ∧ price t w r ≤ h.cap := by
  let h := t.task
  let r := attempt h w p
  change row t w r = true at pass
  unfold row at pass
  split at pass
  · rename_i i e
    simp only [Bool.and_eq_true,ReceiptUse.unique,agrees,List.all_eq_true,decide_eq_true_eq] at pass
    have log := (PulseRun.checked h.environment h.job.c.terms h.start p [] (h.feed w)
      i e).2.2.1 w pass.1.1.2
    rw [log]
    exact ⟨e,rfl,pass.1.1.1.1,pass.1.1.1.2,pass.1.2,pass.2⟩
  · contradiction

theorem deliver (j : LiveChoice.Job) (w : World) (r : Report) (i : Nat)
    (pin : FrozenOrders.pinned j.m j.v j.c j.a = true)
    (pass : journal j w r i = true) :
    JointScope.Audit j r.times w (i,r.log) := by
  obtain ⟨test,isolated⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨a,eq,b,x,pr,adv,time⟩ := TimedLog.audited _ _ _ _ _ _ _ test
  refine ⟨a,b,x,pr,adv,time,?_,CellIsolation.isolate _ _ _ _ isolated,JointScope.clocks _ _ _⟩
  intro v c g
  rw [FrozenOrders.replayed pin,eq,and_iff_left rfl]

end SeriesChoice
