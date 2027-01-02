import FrozenReuse140
namespace FrozenCost140
open FrozenArithmetic140 FrozenReuse140

def parentCells (n i : Nat) := min (i+1) n

structure Bill where
  nodes : Nat
  parentReads : Nat
  parentCells : Nat
  tableCells : Nat
  appendCells : Nat
deriving DecidableEq

def Bill.plus (a b : Bill) : Bill :=
  ⟨a.nodes+b.nodes,a.parentReads+b.parentReads,a.parentCells+b.parentCells,
    a.tableCells+b.tableCells,a.appendCells+b.appendCells⟩

def specRowBill (frozen : Table) (n : Nat) : Row → Bill
  | .read k | .choose k _ _ => ⟨1,0,0,lookupCells frozen k,n⟩
  | .add i j | .mul i j | .min i j => ⟨1,2,parentCells n i+parentCells n j,0,n⟩
  | .const _ | .copy _ => ⟨1,0,0,0,n⟩

def evalRowBill (env : Table) (n : Nat) : Row → Bill
  | .const _ => ⟨1,0,0,0,n⟩
  | .read k => ⟨1,0,0,lookupCells env k,n⟩
  | .copy i => ⟨1,1,parentCells n i,0,n⟩
  | .add i j | .mul i j | .min i j => ⟨1,2,parentCells n i+parentCells n j,0,n⟩
  | .choose k i j =>
    match lookup env k with
    | some (.bool b) => ⟨1,1,parentCells n (if b then i else j),lookupCells env k,n⟩
    | _ => ⟨1,0,0,lookupCells env k,n⟩

def Bounded (b : Bill) (n m : Nat) : Prop :=
  b.nodes = 1 ∧ b.parentReads ≤ 2 ∧ b.parentCells ≤ 2*n ∧ b.tableCells ≤ m ∧ b.appendCells = n

theorem specRow_bound (frozen : Table) (n : Nat) (r : Row) :
    Bounded (specRowBill frozen n r) n frozen.length := by
  cases r <;> simp [Bounded,specRowBill,parentCells]
  all_goals first | exact lookupCells_bound _ _ | omega

theorem evalRow_bound (env : Table) (n : Nat) (r : Row) :
    Bounded (evalRowBill env n r) n env.length := by
  cases r <;> simp [Bounded,evalRowBill,parentCells]
  all_goals first | exact lookupCells_bound _ _ | omega | skip
  rename_i k i j
  have ht := lookupCells_bound env k
  cases h : lookup env k with
  | none => simp [h,ht]
  | some v => cases v <;> simp [h,ht] <;> omega

def meterSpec (frozen : Table) : List Row → List Row → Bill
  | _,[] => ⟨0,0,0,0,0⟩
  | prior,r::rs =>
    let new := specializeRow frozen prior r
    (specRowBill frozen prior.length r).plus (meterSpec frozen (prior++[new]) rs)

def meterEval (env : Table) : List Result → List Row → Bill
  | _,[] => ⟨0,0,0,0,0⟩
  | vs,r::rs =>
    (evalRowBill env vs.length r).plus (meterEval env (vs++[evalRow env vs r]) rs)

def GlobalBound (b : Bill) (n m init : Nat) : Prop :=
  b.nodes = n ∧ b.parentReads ≤ 2*n ∧ b.parentCells ≤ 2*(n*init+tri n) ∧
    b.tableCells ≤ n*m ∧ b.appendCells = n*init+tri n

theorem global_step (b c : Bill) (n m init : Nat)
    (hb : Bounded b init m) (hc : GlobalBound c n m (init+1)) :
    GlobalBound (b.plus c) (n+1) m init := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := hb
  obtain ⟨c1,c2,c3,c4,c5⟩ := hc
  simp only [GlobalBound,Bill.plus,tri,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at *
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem meterSpec_bound (frozen : Table) (prior rs : List Row) :
    GlobalBound (meterSpec frozen prior rs) rs.length frozen.length prior.length := by
  induction rs generalizing prior with
  | nil => simp [GlobalBound,meterSpec,tri]
  | cons r rs ih =>
    let new := specializeRow frozen prior r
    have b := specRow_bound frozen prior.length r
    have h := ih (prior++[new])
    rw [show (prior++[new]).length = prior.length+1 by simp] at h
    exact global_step _ _ _ _ _ b h

theorem meterEval_bound (env : Table) (vs : List Result) (rs : List Row) :
    GlobalBound (meterEval env vs rs) rs.length env.length vs.length := by
  induction rs generalizing vs with
  | nil => simp [GlobalBound,meterEval,tri]
  | cons r rs ih =>
    let v := evalRow env vs r
    have b := evalRow_bound env vs.length r
    have h := ih (vs++[v])
    rw [show (vs++[v]).length = vs.length+1 by simp] at h
    exact global_step _ _ _ _ _ b h

theorem specialization_unit_cost (frozen : Table) (rs : List Row) :
    let b := meterSpec frozen [] rs
    b.nodes = rs.length ∧ b.parentReads ≤ 2*rs.length ∧ b.parentCells ≤ 2*tri rs.length ∧
    b.tableCells ≤ rs.length*frozen.length ∧ b.appendCells = tri rs.length := by
  simpa [GlobalBound] using meterSpec_bound frozen [] rs

theorem evaluation_unit_cost (env : Table) (rs : List Row) :
    let b := meterEval env [] rs
    b.nodes = rs.length ∧ b.parentReads ≤ 2*rs.length ∧ b.parentCells ≤ 2*tri rs.length ∧
    b.tableCells ≤ rs.length*env.length ∧ b.appendCells = tri rs.length := by
  simpa [GlobalBound] using meterEval_bound env [] rs

theorem tri_closed (n : Nat) : 2*tri n = n*(n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [tri,Nat.succ_sub_one,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at *
      omega

theorem actual_lookup_not_constant :
    lookupCells [(0,.int 2),(1,.int 3),(2,.int 4),(3,.int 5)] 3 = 4 ∧
    parentCells 8 7 = 8 ∧
    (meterSpec freeze [] demo).nodes = 6 ∧ (meterSpec freeze [] demo).appendCells = 15 := by decide

theorem unfrozen_fanout_retained :
    let g : List Row := [.read 0,.const 2,.mul 0 1,.add 2 2,.mul 2 1]
    specialize [] g = g ∧ (meterSpec [] [] g).nodes = 5 ∧
      eval [(0,.int 4)] g = [.ok 4,.ok 2,.ok 8,.ok 16,.ok 16] := by decide
end FrozenCost140
