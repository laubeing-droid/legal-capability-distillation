import StopPrice
import TimedLog
import FrozenOrders
import CellIsolation

namespace LiveChoice
open Frontier17 LawfulTree RiskValue

structure Job where
  c : Case
  d : SeriesWatch.Domain
  s : SeriesWatch.Source
  a : FieldGate.Permit
  m : FrozenOrders.Manifest
  v : FrozenOrders.Stamp

-- Same schedule per scenario in a comparison. It is supplied by the
-- environment, not chosen after exposing the realized row.
def ready (j : Job) (ts : List Nat) (p : Plan) :=
  FrozenOrders.pinned j.m j.v j.c j.a && (groups j.c).all fun ws =>
    ws.all fun w =>
      let r := run w p
      TimedLog.test j.d j.s j.c j.a ts w r &&
        CellIsolation.safe j.d j.a.destination j.s (TimedLog.frames j.c j.a ts r)

def Fit (j : Job) (ts : List Nat) (n : Nat) (p : Plan) :=
  Allowed j.c n p ∧ ready j ts p = true

def candidates (j : Job) (ts : List Nat) (n : Nat) :=
  (pool j.c n).filter (ready j ts)

-- Keep all ties. Negating turns maximization into the existing
-- nonempty finite floor, with one score pass to find the cutoff.
def leading (c : Case) : List Plan → List Plan
  | [] => []
  | p::ps =>
    let cut := floorOf (fun q => -worst c q) p ps
    (p::ps).filter fun q => decide (-worst c q = cut)

def selectAll (j : Job) (ts : List Nat) (n : Nat) :=
  leading j.c (candidates j ts n)

theorem accepted (j : Job) (ts : List Nat) (n : Nat) (p : Plan) :
    p ∈ candidates j ts n ↔ Fit j ts n p := by
  simp only [candidates,Fit,List.mem_filter,exactPool]

private theorem leaders (c : Case) (xs : List Plan) (p : Plan) :
    p ∈ leading c xs ↔ p ∈ xs ∧ ∀ q ∈ xs, worst c q ≤ worst c p := by
  cases xs with
  | nil => simp [leading]
  | cons a xs =>
    obtain ⟨lower,b,m,eq⟩ := floorSpec (fun q => -worst c q) a xs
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

theorem exactChoice (j : Job) (ts : List Nat) (n : Nat) (p : Plan) :
    p ∈ selectAll j ts n ↔ Fit j ts n p ∧
      ∀ q, Fit j ts n q → worst j.c q ≤ worst j.c p := by
  simp only [selectAll,leaders,accepted]

theorem noPlan (j : Job) (ts : List Nat) (n : Nat) :
    selectAll j ts n = [] ↔ ∀ p, ¬Fit j ts n p := by
  simp only [← accepted,selectAll]
  cases candidates j ts n with
  | nil => simp [leading]
  | cons p ps =>
    obtain ⟨_,q,m,e⟩ := floorSpec (fun q => -worst j.c q) p ps
    have h : q ∈ leading j.c (p::ps) :=
      List.mem_filter.mpr ⟨m,decide_eq_true e.symm⟩
    exact iff_of_false (fun eq => by rw [eq] at h; contradiction) (fun bad => bad q m)

theorem legacy (j : Job) (ts : List Nat) (n : Nat) (p : Plan)
    (win : p ∈ offer j.c n) (h : ready j ts p = true) :
    p ∈ selectAll j ts n ∧
    ∀ q, q ∈ selectAll j ts n ↔ q ∈ offer j.c n ∧ ready j ts q = true := by
  obtain ⟨allowed,top⟩ := (optimum _ _ _).mp win
  refine ⟨(exactChoice _ _ _ _).mpr ⟨⟨allowed,h⟩,fun q b => top q b.1⟩,?_⟩
  intro q
  rw [exactChoice,optimum]
  constructor
  · rintro ⟨⟨a,b⟩,z⟩
    exact ⟨⟨a,fun r e => Rat.le_trans (top r e) (z p ⟨allowed,h⟩)⟩,b⟩
  · rintro ⟨⟨a,z⟩,b⟩
    exact ⟨⟨a,b⟩,fun r v => z r v.1⟩

theorem depth (j : Job) (ts : List Nat) (m n : Nat) (le : m ≤ n)
    (b : Plan) (best : b ∈ selectAll j ts m) :
    ∃ p ∈ selectAll j ts n, worst j.c b ≤ worst j.c p ∧
      (worst j.c b < worst j.c p ↔ ∃ q, Fit j ts n q ∧
        ¬Safe j.c.terms m q ∧ worst j.c b < worst j.c q) := by
  obtain ⟨ok,z⟩ := (exactChoice _ _ _ _).mp best
  have later : Fit j ts n b := ⟨ObserveValue.reuse _ _ _ _ le ok.1,ok.2⟩
  have ne : selectAll j ts n ≠ [] := fun e => (noPlan _ _ _).mp e _ later
  let p := (selectAll j ts n).head ne
  have mh : p ∈ selectAll j ts n := List.head_mem ne
  obtain ⟨fits,top⟩ := (exactChoice _ _ _ _).mp mh
  refine ⟨p,mh,top _ later,?_⟩
  constructor
  · intro g
    exact ⟨p,fits,fun e => Rat.not_le.mpr g (z p ⟨⟨e,fits.1.2⟩,fits.2⟩),g⟩
  · rintro ⟨q,v,_,g⟩
    have := top q v
    grind

-- Under the new cutoff the incumbent need only win among deliverable
-- zero-question plans, not among nominally admissible commands.
theorem retain (j : Job) (ts : List Nat) (base : Nat) (b : Plan)
    (win : b ∈ selectAll j ts 0) (cut : StopPrice.stop j.c base b = true) (n : Nat) :
    b ∈ selectAll j ts n := by
  obtain ⟨ok,top⟩ := (exactChoice _ _ _ _).mp win
  refine (exactChoice _ _ _ _).mpr
    ⟨⟨ObserveValue.reuse _ _ _ _ (Nat.zero_le _) ok.1,ok.2⟩,?_⟩
  intro q v
  cases q with
  | finish i =>
    have h := v.1.1
    exact top _ ⟨⟨by cases n <;> exact h,v.1.2⟩,v.2⟩
  | ask k y z => exact StopPrice.noGain _ _ _ cut _ _ _ _ v.1

end LiveChoice
