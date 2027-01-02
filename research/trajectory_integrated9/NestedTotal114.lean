import NestedCost114
namespace NestedTotal114
open TripleFront NestedLayer114 NestedIndex114 NestedSweep114 NestedOutput114 NestedCost114

-- Conservative actual split/read/merge-write cell meter along the same
-- balanced recursive sort shape. The old sortMeter supplies comparisons.
def sortCells {α : Type} (xs : List α) : Nat :=
  match xs with
  | [] => 0
  | [_] => 1
  | x::y::zs =>
    let lr := List.MergeSort.Internal.splitInTwo ⟨x::y::zs,rfl⟩
    4*(x::y::zs).length+sortCells lr.1.1+sortCells lr.2.1
termination_by xs.length
decreasing_by
  all_goals
    have h1 := lr.1.2
    have h2 := lr.2.2
    simp at *
    omega

theorem sortCells_bound {α : Type} (d : Nat) (xs : List α) (h : xs.length≤2^d) :
    sortCells xs≤xs.length*(4*d+1) := by
  induction d generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [sortCells]
    | cons x xs => cases xs with
      | nil => simp [sortCells]
      | cons y ys => simp at h
  | succ d ih =>
    cases xs with
    | nil => simp [sortCells]
    | cons x xs => cases xs with
      | nil => simp [sortCells]
      | cons y ys =>
        let ls := x::y::ys
        let lr := List.MergeSort.Internal.splitInTwo ⟨ls,rfl⟩
        have hl := lr.1.2
        have hr := lr.2.2
        have both : lr.1.1.length+lr.2.1.length=ls.length := by omega
        rw [Nat.pow_succ] at h
        have lh : lr.1.1.length≤2^d := by change ls.length≤2^d*2 at h; omega
        have rh : lr.2.1.length≤2^d := by omega
        have a := ih lr.1.1 lh
        have b := ih lr.2.1 rh
        rw [sortCells]
        change 4*ls.length+sortCells lr.1.1+sortCells lr.2.1≤ls.length*(4*(d+1)+1)
        have mm : lr.1.1.length*(4*d+1)+lr.2.1.length*(4*d+1)=ls.length*(4*d+1) := by
          rw [←Nat.add_mul,both]
        simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at *
        omega

def sortCharge {α : Type} (cmp : α→α→Bool) (xs : List α) : Nat :=
  (sortMeter cmp xs).2 + sortCells xs

theorem sort_charge_bound {α : Type} (cmp : α→α→Bool) (xs : List α) :
    sortCharge cmp xs ≤ 6*xs.length*(xs.length.log2+3) := by
  have a := sortMeter_log_bound cmp xs
  have b := sortCells_bound (xs.length.log2+1) xs (Nat.le_of_lt Nat.lt_log2_self)
  unfold sortCharge
  simp only [Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.mul_assoc] at *
  have h : xs.length*(4*xs.length.log2) = 4*(xs.length*xs.length.log2) := by ac_rfl
  rw [h] at b
  omega

def axesMeter : (k : Nat) → List (Key k) → Nat
  | 0,_ => 0
  | k+1,ps =>
    let xs := ps.map Prod.fst
    2*ps.length+sortCharge (fun a b : Int=>decide (a≤b)) xs+
      adjComparisons (sortMeter (fun a b : Int=>decide (a≤b)) xs).1+
      axesMeter k (ps.map Prod.snd)

theorem axes_meter_bound (k : Nat) (ps : List (Key k)) :
    axesMeter k ps≤k*9*ps.length*(ps.length.log2+3) := by
  induction k with
  | zero => simp [axesMeter]
  | succ k ih =>
    let xs := ps.map Prod.fst
    let C := ps.length*(ps.length.log2+3)
    have la : xs.length=ps.length := by simp [xs]
    have a := sort_charge_bound (fun a b:Int=>decide (a≤b)) xs
    rw [la,Nat.mul_assoc] at a
    change sortCharge _ xs≤6*C at a
    have b := adjComparisons_bound (sortMeter (fun a b:Int=>decide (a≤b)) xs).1
    have bl : (sortMeter (fun a b:Int=>decide (a≤b)) xs).1.length=ps.length := by
      rw [sortMeter_eq,List.length_mergeSort,la]
    rw [bl] at b
    have c := ih (ps.map Prod.snd)
    simp only [List.length_map,Nat.mul_assoc] at c
    change axesMeter k (ps.map Prod.snd)≤k*(9*C) at c
    have nle : ps.length≤C := by
      exact Nat.le_trans (Nat.le_refl _) (by simpa [C] using Nat.mul_le_mul_left ps.length (show 1≤ps.length.log2+3 by omega))
    simp only [axesMeter]
    change 2*ps.length+sortCharge (fun a b:Int=>decide (a≤b)) xs+
      adjComparisons (sortMeter (fun a b:Int=>decide (a≤b)) xs).1+
      axesMeter k (ps.map Prod.snd) ≤ (k+1)*9*ps.length*(ps.length.log2+3)
    have e : (k+1)*9*ps.length*(ps.length.log2+3) = k*(9*C)+9*C := by
      unfold C
      simp [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] <;> ac_rfl
    rw [e]
    omega

def buildCells : Nat → List Int → Nat
  | _,[] => 0
  | _,[_] => 1
  | 0,_::_::_ => 1
  | d+1,x::y::ys =>
    let xs := x::y::ys
    let h := xs.length/2
    3*xs.length+buildCells d (xs.take h)+buildCells d (xs.drop h)

theorem build_cells_bound (d : Nat) (xs : List Int) :
    buildCells d xs≤xs.length*(3*d+1) := by
  induction d generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [buildCells]
    | cons x xs => cases xs <;> simp [buildCells]
  | succ d ih =>
    cases xs with
    | nil => simp [buildCells]
    | cons x xs => cases xs with
      | nil => simp [buildCells]
      | cons y ys =>
        let ls := x::y::ys
        let h := ls.length/2
        have a := ih (ls.take h)
        have b := ih (ls.drop h)
        have sum : (ls.take h).length+(ls.drop h).length=ls.length := by
          rw [←List.length_append,List.take_append_drop]
        have eq : (ls.take h).length*(3*d+1)+(ls.drop h).length*(3*d+1) = ls.length*(3*d+1) := by
          rw [←Nat.add_mul,sum]
        change 3*ls.length+buildCells d (ls.take h)+buildCells d (ls.drop h)≤ls.length*(3*(d+1)+1)
        simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at *
        omega

def attachCells : TripleFront.Tree→Nat
  | .empty=>1
  | .leaf _ _=>2
  | .fork _ _ l r=>2+attachCells l+attachCells r

theorem attach_cells_bound (t : TripleFront.Tree) : attachCells t≤4*nodeCount t+2 := by
  induction t <;> simp [attachCells,nodeCount] <;> omega

def initMeter : (k : Nat) → Axes k → Nat
  | 0,_=>0
  | k+1,a =>
    let tr := buildInitial a.1
    constructionVisits tr+attachCells tr+buildCells (a.1.length.log2+1) a.1+
      initMeter k a.2

theorem init_meter_bound (k : Nat) (a : Axes k) (n : Nat) (hn : n≠0)
    (hs : axesSorted k a) (hl : axesLengthLE k a n) :
    initMeter k a≤k*40*n*(n.log2+3) := by
  induction k with
  | zero => simp [initMeter]
  | succ k ih =>
    obtain ⟨s,st⟩ := hs; obtain ⟨l,lt⟩ := hl
    let t := buildInitial a.1
    have ht := (buildInitial_spec a.1 s).2.2.2
    have hlog := log_mono a.1.length n l
    have bh : height t≤n.log2+2 := by change height t≤_ at ht; omega
    have hp := Nat.pow_le_pow_right (n:=2) (by decide) bh
    have hc := nodeCount_lt_power t
    have pow := Nat.log2_self_le hn
    have hh : 2^(n.log2+2)≤4*n := by
      rw [show n.log2+2=(n.log2+1)+1 by omega,Nat.pow_succ,Nat.pow_succ]
      omega
    have v := constructionVisits_bound t
    have va := attach_cells_bound t
    have b := build_cells_bound (a.1.length.log2+1) a.1
    have bm := Nat.mul_le_mul l (show 3*(a.1.length.log2+1)+1≤3*(n.log2+1)+1 by omega)
    have b' := Nat.le_trans b bm
    have c := ih a.2 st lt
    let C := n*(n.log2+3)
    have nle : n≤C := by
      simpa [C] using Nat.mul_le_mul_left n (show 1≤n.log2+3 by omega)
    have npos := Nat.pos_of_ne_zero hn
    have sumv : constructionVisits t+attachCells t≤35*n := by omega
    have b4 : buildCells (a.1.length.log2+1) a.1≤4*C := by
      apply Nat.le_trans b'
      have z : 3*(n.log2+1)+1≤4*(n.log2+3) := by omega
      have e := Nat.mul_le_mul_left n z
      have e2 : n*(4*(n.log2+3))=4*C := by unfold C; ac_rfl
      rwa [←e2]
    change initMeter k a.2≤k*40*n*(n.log2+3) at c
    have eq : k*40*n*(n.log2+3)=k*(40*C) := by simp [C,Nat.mul_assoc]
    rw [eq] at c
    simp only [initMeter]
    change constructionVisits t+attachCells t+buildCells (a.1.length.log2+1) a.1+
      initMeter k a.2 ≤ (k+1)*40*n*(n.log2+3)
    have e : (k+1)*40*n*(n.log2+3)=k*(40*C)+40*C := by simp [C,Nat.add_mul,Nat.mul_add,Nat.mul_assoc] <;> ac_rfl
    rw [e]
    omega

def fullMeter (k : Nat) (ps : List (Point k)) : Nat :=
  let xs := ps.map Point.key
  let mids := xs.map Prod.snd
  let a := compressAxes k mids
  let ks := sortedKeys (k+1) xs
  let t := emptyIndex k a
  sortCharge (cmp (k+1)) xs+adjComparisons (sortMeter (cmp (k+1)) xs).1+
  axesMeter k mids+initMeter k a+sweepMeter k t ks+
  sortCharge (fun a b : Point k=>cmp (k+1) a.key b.key) ps+
  emitMeter k (NestedSweep114.frontierKeys k xs) (NestedOutput114.sortedPoints k ps)+(NestedOutput114.frontier k ps).length+ps.length

theorem full_meter_bound (k : Nat) (ps : List (Point k)) (hn : ps.length≠0) :
    let n := ps.length
    let L := n.log2+3
    fullMeter k ps≤ (49*k+20)*n*L + n*(1+2*R k (n.log2+2)) := by
  let n := ps.length
  let xs := ps.map Point.key
  let mids := xs.map Prod.snd
  let a := compressAxes k mids
  let ks := sortedKeys (k+1) xs
  let t := emptyIndex k a
  have xlen : xs.length=n := by simp [xs,n]
  have mlen : mids.length=n := by simp [mids,xlen]
  obtain ⟨sort,_⟩ := compress_axes_correct k mids
  have alen := compress_axes_length k mids
  rw [mlen] at alen
  have a1 := sort_charge_bound (cmp (k+1)) xs
  rw [xlen] at a1
  have a2 := adjComparisons_bound (sortMeter (cmp (k+1)) xs).1
  have al : (sortMeter (cmp (k+1)) xs).1.length=n := by rw [sortMeter_eq,List.length_mergeSort,xlen]
  rw [al] at a2
  have a3 := axes_meter_bound k mids
  rw [mlen] at a3
  have a4 := init_meter_bound k a n hn sort alen
  have bh := empty_bound k a n sort alen
  have a5 := sweep_cost_bound k t ks (n.log2+2) bh
  have klen : ks.length≤n := by simpa [ks,xlen] using sorted_keys_length (k+1) xs
  have a5' := Nat.le_trans a5 (Nat.mul_le_mul_right (1+2*R k (n.log2+2)) klen)
  have a6 := sort_charge_bound (fun a b : Point k=>cmp (k+1) a.key b.key) ps
  change sortCharge _ ps ≤ 6*n*(n.log2+3) at a6
  have a7 := emit_cost_bound k (NestedSweep114.frontierKeys k xs) (NestedOutput114.sortedPoints k ps)
  have fwlen : (NestedSweep114.frontierKeys k xs).length≤n := by
    unfold NestedSweep114.frontierKeys
    exact Nat.le_trans (sweep_sublist k ks t).length_le klen
  have splen : (NestedOutput114.sortedPoints k ps).length=n := by simp [NestedOutput114.sortedPoints,sortMeter_eq,n]
  rw [splen] at a7
  have olen : (NestedOutput114.frontier k ps).length≤n := by
    have sl : (NestedOutput114.frontier k ps).Sublist (NestedOutput114.sortedPoints k ps) := emit_sublist _ _ _
    simpa [splen] using sl.length_le
  let C := n*(n.log2+3)
  have nLe : n≤C := by
    simpa [C] using Nat.mul_le_mul_left n (show 1≤n.log2+3 by omega)
  have ea : 6*n*(n.log2+3)=6*C := by simp [C,Nat.mul_assoc]
  rw [ea] at a1 a6
  have e3 : k*9*n*(n.log2+3)=k*(9*C) := by simp [C,Nat.mul_assoc]
  have e4 : k*40*n*(n.log2+3)=k*(40*C) := by simp [C,Nat.mul_assoc]
  rw [e3] at a3; rw [e4] at a4
  have charge : k*(9*C)+k*(40*C)=49*k*C := by
    calc
      k*(9*C)+k*(40*C)=k*((9+40)*C) := by rw [Nat.add_mul,Nat.mul_add]
      _=49*k*C := by rw [←Nat.mul_assoc,Nat.mul_comm k 49]
  change sortCharge (cmp (k+1)) xs+adjComparisons (sortMeter (cmp (k+1)) xs).1+
    axesMeter k mids+initMeter k a+sweepMeter k t ks+
    sortCharge (fun a b : Point k=>cmp (k+1) a.key b.key) ps+
    emitMeter k (NestedSweep114.frontierKeys k xs) (NestedOutput114.sortedPoints k ps)+(NestedOutput114.frontier k ps).length+n ≤
    (49*k+20)*n*(n.log2+3)+n*(1+2*R k (n.log2+2))
  have e : (49*k+20)*n*(n.log2+3)=49*k*C+20*C := by simp [C,Nat.add_mul,Nat.mul_add,Nat.mul_assoc] <;> ac_rfl
  rw [e]
  omega

-- Finite d=k+2, k>=1, nonempty input. Explicit dependence on k retained.
theorem fixed_dimension_bound (k : Nat) (ps : List (Point k)) (hk : 0<k) (hn : ps.length≠0) :
    fullMeter k ps ≤ (60*(k+1))*ps.length*(ps.length.log2+3)^k := by
  let n := ps.length
  let L := n.log2+3
  let B := L^k
  have lB : L≤B := Nat.le_pow hk
  have oneB : 1≤B := by exact Nat.one_le_pow k L (by unfold L; omega)
  have h := full_meter_bound k ps hn
  change fullMeter k ps≤(49*k+20)*n*L+n*(1+2*R k (n.log2+2)) at h
  have rp := power_budget k (n.log2+2)
  have he : n.log2+2+1=L := by unfold L; omega
  rw [he] at rp
  change R k (n.log2+2)≤(1+4*k)*B at rp
  have c1 := Nat.mul_le_mul_left ((49*k+20)*n) lB
  have c2 := Nat.mul_le_mul_left 2 rp
  have c3 : 1+2*R k (n.log2+2) ≤ (3+8*k)*B := by
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at *; omega
  have c4 := Nat.mul_le_mul_left n c3
  calc
    fullMeter k ps≤(49*k+20)*n*L+n*(1+2*R k (n.log2+2)) := h
    _ ≤ (49*k+20)*n*B+n*((3+8*k)*B) := Nat.add_le_add c1 c4
    _ = (57*k+23)*n*B := by
      rw [show n*((3+8*k)*B)=(3+8*k)*n*B by ac_rfl,
        ←Nat.add_mul,←Nat.add_mul]
      congr 2
      omega
    _ ≤ (60*(k+1))*n*B := Nat.mul_le_mul_right B (Nat.mul_le_mul_right n (by omega))
end NestedTotal114
