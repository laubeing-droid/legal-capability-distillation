import Mixed42Audit
import Increment38

namespace FifthAxisAudit
open JointOutcomeAudit ManifestAudit37 Cohort40 Mixed42 Mixed42Audit
open MatchedFallbackCost MatchedVolume36

structure PreFallbackMark where
  key : ClassifiedKey
  fallbackUsed : Bool
deriving DecidableEq

def keyOf (k : ClassifiedKey) : Key := ⟨k.task,k.version⟩

def rowKey (r : Row) := r.bill.key

def markedLocal (side : Nat) (b : ClassifiedBatch) (s : System) (m : PreFallbackMark) : Bool :=
  !m.fallbackUsed && decide (m.key.kind = .solvable) &&
  b.solved.any (fun sp => decide (sp.ref.taskId = m.key.task ∧ sp.version = m.key.version) &&
    Cohort40.ok side s.core sp)

def rowObs (side : Nat) (k : Key) (obs : List Observation) : List Ledger :=
  (actual obs).filter (fun l => decide (l.key.side = side ∧ l.key.task = k.task ∧ l.key.version = k.version))

def reg (l : Ledger) (i : Axis) :=
  l.extraction i + l.tools i + l.repair i + l.kernel i + l.evidenceIO i

def regFee (side : Nat) (k : Key) (obs : List Observation) (i : Axis) : Nat :=
  ((rowObs side k obs).map fun l => reg l i).sum

def fallFee (side : Nat) (k : Key) (obs : List Observation) (i : Axis) : Nat :=
  ((rowObs side k obs).map fun l => l.fallback i).sum

-- Immutable mark is independent recorded whether this task actually used fallback;
-- a zero-price fallback may not be silently labelled "not used".
def rowBound (side : Nat) (b : ClassifiedBatch) (s : System)
    (obs : List Observation) (i : Axis) (n : Nat) (marks : List PreFallbackMark) (r : Row) : Bool :=
  (marks.any (fun m => decide (keyOf m.key = rowKey r) &&
      decide (r.solved = markedLocal side b s m))) &&
  decide (r.bill.volume = (n : Int) ∧ r.bill.regular = (regFee side (rowKey r) obs i : Int) ∧
    r.bill.fallback = (fallFee side (rowKey r) obs i : Int) ∧
    0 ≤ r.bill.fixed ∧ 0 ≤ r.bill.maint)

-- Independently frozen roster, no extra or omitted task or duplicated cost rows.
-- Actual fee total is checked separately; allocated fixed and maintenance costs
-- must sum to the actual setup and n times per-batch maintenance once.
def sideBound (side : Nat) (roster : List ClassifiedKey) (b : ClassifiedBatch) (s : System)
    (obs : List Observation) (i : Axis) (n : Nat) (marks : List PreFallbackMark) (rs : List Row) : Bool :=
  decide (0 < n ∧ (roster.map keyOf).Nodup ∧ (marks.map PreFallbackMark.key).Perm roster ∧
    (rs.map rowKey).Perm (roster.map keyOf)) &&
    rs.all (rowBound side b s obs i n marks) &&
    decide (sumRegular (bills rs) + sumFallback (bills rs) =
      (n : Int) * (sumSpend (actual obs) i : Int) ∧
      sumFixed (bills rs) = (s.core.setup i : Int) ∧
      sumMaint (bills rs) = (n : Int) * (s.core.maintain i : Int))

theorem row_bound_local (side : Nat) (b : ClassifiedBatch) (s : System)
    (obs : List Observation) (i : Axis) (n : Nat) (marks : List PreFallbackMark) (r : Row)
    (h : rowBound side b s obs i n marks r = true) :
    ∃ m ∈ marks, keyOf m.key = rowKey r ∧ r.solved = markedLocal side b s m := by
  simp only [rowBound,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at h
  exact h.1

theorem verified_local_not_fallback (side : Nat) (b : ClassifiedBatch) (s : System)
    (m : PreFallbackMark) (h : markedLocal side b s m = true) :
    m.fallbackUsed = false ∧ m.key.kind = .solvable ∧
    ∃ sp ∈ b.solved, sp.ref.taskId = m.key.task ∧ sp.version = m.key.version ∧
      Cohort40.ok side s.core sp = true := by
  simp only [markedLocal,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,List.any_eq_true] at h
  obtain ⟨⟨hf,hk⟩,sp,hm,⟨ht,hv⟩,hp⟩ := h
  exact ⟨hf,hk,sp,hm,ht,hv,hp⟩

theorem side_matches_roster (side : Nat) (roster : List ClassifiedKey) (b : ClassifiedBatch) (s : System)
    (obs : List Observation) (i : Axis) (n : Nat) (marks : List PreFallbackMark) (rs : List Row)
    (h : sideBound side roster b s obs i n marks rs = true) :
    (rs.map rowKey).Perm (roster.map keyOf) ∧ (rs.map rowKey).Nodup ∧
    (marks.map PreFallbackMark.key).Perm roster ∧
    ∀ r ∈ rs, ∃ m ∈ marks, keyOf m.key = rowKey r ∧ r.solved = markedLocal side b s m := by
  simp only [sideBound,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨_,nd,hm,hp⟩,ha⟩,_⟩ := h
  exact ⟨hp,hp.nodup_iff.mpr nd,hm,fun r hr => row_bound_local side b s obs i n marks r (ha r hr)⟩

theorem side_fee_exact (side : Nat) (roster : List ClassifiedKey) (b : ClassifiedBatch) (s : System)
    (obs : List Observation) (i : Axis) (n : Nat) (marks : List PreFallbackMark) (rs : List Row)
    (h : sideBound side roster b s obs i n marks rs = true) :
    totalCost (bills rs) =
      (s.core.setup i : Int) + (n : Int) * ((sumSpend (actual obs) i : Int) + (s.core.maintain i : Int)) := by
  simp only [sideBound,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨_,ht,hf,hm⟩ := h
  unfold totalCost
  rw [ht,hf,hm,Int.mul_add]
  omega

-- Count the denominator from the frozen paired baseline rows, not from
-- the candidate's self-selected successful subset.
def baselineOpen (ps : List Pair) : Nat :=
  (ps.filter (fun p => !p.1.solved)).length

def newCoverage (ps : List Pair) : Option Rat :=
  if baselineOpen ps = 0 then none
  else some ((added ps).length / (baselineOpen ps : Rat))

theorem no_open_no_ratio (ps : List Pair) (h : baselineOpen ps = 0) :
    newCoverage ps = none := by simp [newCoverage,h]

theorem open_ratio_exact (ps : List Pair) (h : baselineOpen ps ≠ 0) :
    newCoverage ps = some (((added ps).length : Rat) / (baselineOpen ps : Rat)) := by
  simp [newCoverage,h]

theorem new_not_old (ps : List Pair) (p : Pair) (h : p ∈ added ps) :
    p ∈ ps ∧ p.1.solved = false ∧ p.2.solved = true := by
  simpa [added,fresh] using h

theorem added_le_open (ps : List Pair) : (added ps).length ≤ baselineOpen ps := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    cases a : p.1.solved <;> cases b : p.2.solved <;>
      simp [added,baselineOpen,fresh,a,b] at ih ⊢ <;> omega

-- Strictly positive net new credit, separately requiring the full incremental
-- non-fallback increase including allocations of setup and maintenance.
def fifthCheck (base candidate : List Row) (δ : Nat) (num den err : Int) : Bool :=
  Increment38.inspect base candidate δ num den err &&
  match MatchedVolume36.audit base candidate with
  | none => false
  | some ps => decide (nonFallbackIncrease (bills base) (bills candidate) < credit (added ps))

theorem fifthCheck_spec (base candidate : List Row) (δ : Nat) (num den err : Int)
    (h : fifthCheck base candidate δ num den err = true) :
    ∃ ps, MatchedVolume36.audit base candidate = some ps ∧
      (∀ p ∈ ps, p.1.solved = true → p.2.solved = true) ∧
      0 < Increment38.won ps ∧
      nonFallbackIncrease (bills base) (bills candidate) < credit (added ps) ∧
      fullCostDiff (bills base) (bills candidate) < -(δ : Int) := by
  simp only [fifthCheck,Bool.and_eq_true] at h
  obtain ⟨ps,hp,_,_,keep,win,_,_,_,_,_,cost⟩ :=
    (Increment38.inspect_spec base candidate δ num den err).mp h.1
  rw [hp] at h
  exact ⟨ps,hp,keep,win,of_decide_eq_true h.2,cost⟩

-- Actual integration: never let better cost/coverage offset any previous red line.
def fiveAxis (roster : List ClassifiedKey) (b : ClassifiedBatch)
    (s t d : System) (so tobs dobs : List Observation) (sh th dh : List Ledger)
    (δ4 : Vector4) (n : Nat) (i : Axis)
    (marksS marksD : List PreFallbackMark) (rowsD rowsS : List Row)
    (δ5 : Nat) (num den err : Int) : Bool :=
  auditedFixed roster b s t d so tobs dobs sh th dh δ4 n &&
  sideBound 0 roster b s so i n marksS rowsS &&
  sideBound 2 roster b d dobs i n marksD rowsD &&
  fifthCheck rowsD rowsS δ5 num den err

theorem fifth_veto (roster : List ClassifiedKey) (b : ClassifiedBatch)
    (s t d : System) (so tobs dobs : List Observation) (sh th dh : List Ledger)
    (δ4 : Vector4) (n : Nat) (i : Axis)
    (marksS marksD : List PreFallbackMark) (rowsD rowsS : List Row)
    (δ5 : Nat) (num den err : Int)
    (h : auditedFixed roster b s t d so tobs dobs sh th dh δ4 n = false ∨
      fifthCheck rowsD rowsS δ5 num den err = false) :
    fiveAxis roster b s t d so tobs dobs sh th dh δ4 n i marksS marksD rowsD rowsS δ5 num den err = false := by
  rcases h with h | h <;> simp [fiveAxis,h]

theorem fiveAxis_no_substitution (roster : List ClassifiedKey) (b : ClassifiedBatch)
    (s t d : System) (so tobs dobs : List Observation) (sh th dh : List Ledger)
    (δ4 : Vector4) (n : Nat) (i : Axis)
    (marksS marksD : List PreFallbackMark) (rowsD rowsS : List Row)
    (δ5 : Nat) (num den err : Int)
    (h : fiveAxis roster b s t d so tobs dobs sh th dh δ4 n i marksS marksD rowsD rowsS δ5 num den err = true) :
    auditedFixed roster b s t d so tobs dobs sh th dh δ4 n = true ∧
    fifthCheck rowsD rowsS δ5 num den err = true ∧
    totalCost (bills rowsS) = (total (priced (withHistory s sh)) n i : Int) ∧
    totalCost (bills rowsD) = (total (priced (withHistory d dh)) n i : Int) := by
  simp only [fiveAxis,Bool.and_eq_true] at h
  have old := h.1.1.1
  have actualEq := auditedFixed_uses_actual roster b s t d so tobs dobs sh th dh δ4 n old i
  have es := side_fee_exact 0 roster b s so i n marksS rowsS h.1.1.2
  have ed := side_fee_exact 2 roster b d dobs i n marksD rowsD h.1.2
  refine ⟨old,h.2,?_,?_⟩
  · rw [es,total,actualEq.1]
    simp [priced,withHistory,Int.mul_add,Int.add_comm,Int.add_left_comm]
  · rw [ed,total,actualEq.2.2]
    simp [priced,withHistory,Int.mul_add,Int.add_comm,Int.add_left_comm]

-- An exact ledger can be cheaper but still lack sufficient new contribution
-- to cover the fixed investment. Old inspect and full-cost decrease alone
-- cannot replace the fifth gate.
def oldRows : List Row := [⟨⟨⟨1,1⟩,0,100,0,0,1⟩,false⟩,
                            ⟨⟨⟨2,1⟩,0,100,0,0,1⟩,false⟩]
def newRows : List Row := [⟨⟨⟨1,1⟩,0,0,110,0,1⟩,true⟩,
                            ⟨⟨⟨2,1⟩,0,0,0,0,1⟩,false⟩]

theorem cost_down_but_fifth_fails :
    Increment38.inspect oldRows newRows 0 100 1 0 = true ∧
      fifthCheck oldRows newRows 0 100 1 0 = false := by decide

def goodRows : List Row := [⟨⟨⟨1,1⟩,0,0,20,0,1⟩,true⟩,
                            ⟨⟨⟨2,1⟩,0,0,0,0,1⟩,false⟩]
theorem genuine_new_gain_passes :
    fifthCheck oldRows goodRows 0 100 1 0 = true := by decide

def demoFallbackSide : System :=
  let d := demoSide 2 0 true
  {d with core := {d.core with charges := [
    ⟨stamp 2,nilCost,nilCost,nilCost,nilCost,nilCost,two 100 0,0⟩]}}

def marksDemo (fall : Bool) : List PreFallbackMark :=
  (frozenRows classExample).map (fun k => ⟨k,fall && decide (k.kind = .solvable)⟩)

def demoRows (isBridge : Bool) : List Row :=
  [⟨⟨⟨1,7⟩,if isBridge then 1 else 0,if isBridge then 0 else 100,0,0,1⟩,isBridge⟩,
   ⟨⟨⟨8,1⟩,0,0,0,0,1⟩,false⟩,⟨⟨⟨9,1⟩,0,0,0,0,1⟩,false⟩]

theorem five_axis_positive_demo :
    let s := demoSide 0 1 true
    let t := demoSide 1 10 false
    let d := demoFallbackSide
    fiveAxis (frozenRows classExample) classExample s t d
      (observedFinals s) (observedFinals t) (observedFinals d) [] [] []
      nilCost 1 0 (marksDemo false) (marksDemo true) (demoRows false) (demoRows true)
      0 100 1 0 = true := by decide +kernel

theorem falsely_claimed_baseline_local_rejected :
    sideBound 2 (frozenRows classExample) classExample demoFallbackSide
      (observedFinals demoFallbackSide) 0 1 (marksDemo false) (demoRows false) = false := by decide +kernel

end FifthAxisAudit
