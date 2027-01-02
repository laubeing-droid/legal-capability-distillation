import IntegerCramer73
import BitPrimitives500
import Mathlib.Data.List.Sublists
import Mathlib.Algebra.BigOperators.Fin

namespace CramerMeter73
open IntegerCramer73 CramerWidth73 RationalVertices73
open scoped BigOperators Matrix

-- Streaming ledger. The execution does not retain a list of intermediate
-- products or fee events. Maximum register/scan scratch is explicit.
structure Work where
  visits : Nat
  bits : Nat
  maxFee : Nat
  maxWidth : Nat
  peakBits : Nat
  addrBits : Nat

def Work.zero : Work := ⟨0,0,0,0,0,0⟩
def Work.one (fee width scratch addr : Nat) : Work := ⟨1,fee,fee,width,scratch,addr⟩
def Work.seq (a b : Work) : Work :=
  ⟨a.visits+b.visits,a.bits+b.bits,max a.maxFee b.maxFee,max a.maxWidth b.maxWidth,
    max a.peakBits b.peakBits,a.addrBits+b.addrBits⟩
def Work.hold (s : Work) (n : Nat) : Work := {s with peakBits:=s.peakBits+n}
def bounded (s : Work) : Prop := s.bits≤s.visits*s.maxFee

theorem one_bound (c w p a : Nat) : bounded (Work.one c w p a) := by simp [bounded,Work.one]
theorem seq_bound {s t : Work} (hs : bounded s) (ht : bounded t) : bounded (s.seq t) := by
  unfold bounded Work.seq at *
  dsimp only
  rw [Nat.add_mul]
  exact Nat.add_le_add (hs.trans (Nat.mul_le_mul_left _ (Nat.le_max_left _ _)))
    (ht.trans (Nat.mul_le_mul_left _ (Nat.le_max_right _ _)))
theorem hold_bound {s : Work} (n : Nat) (h : bounded s) : bounded (s.hold n) := h

structure Measured where
  value : Int
  work : Work

def pureInt (x : Int) : Measured := ⟨x,Work.zero⟩

def width (x : Int) : Nat := x.natAbs.log2+1
def pairWidth (a b : Int) : Nat := max (width a) (width b)

theorem width_span (x : Int) : Binary.span (width x) x := by
  have h : x.natAbs<2^width x := Nat.lt_log2_self
  have h' : (x.natAbs:Int)<2^width x := by exact_mod_cast h
  unfold Binary.span
  omega

theorem span_mono {w v : Nat} {x : Int} (h : w≤v) (hx : Binary.span w x) : Binary.span v x := by
  have e : (2:Int)^w≤2^v := pow_le_pow_right₀ (by decide) h
  unfold Binary.span at *
  omega

def mulM (a b : Int) : Measured :=
  let w:=pairWidth a b
  let p:=Binary.times a w b
  ⟨p.value,Work.one (Binary.scanFee w p.calls) w ((p.calls+2)*128*Binary.frameBits w) 0⟩

def addM (a b : Int) : Measured :=
  let w:=pairWidth a b
  let p:=BitPrimitives500.addScan w a b 0
  ⟨p.value,Work.one (Binary.scanFee w p.calls) w ((p.calls+2)*128*Binary.frameBits w) 0⟩

theorem mulM_exact (a b : Int) :
    (mulM a b).value=a*b ∧ (mulM a b).work.visits=1 ∧
    (mulM a b).work.bits=Binary.scanFee (pairWidth a b) (pairWidth a b+1) ∧
    Binary.timesRoom (2*((2^(pairWidth a b):Int)*2^(pairWidth a b))) a (pairWidth a b) b := by
  let w:=pairWidth a b
  have ha:=span_mono (Nat.le_max_left (width a) (width b)) (width_span a)
  have hb:=span_mono (Nat.le_max_right (width a) (width b)) (width_span b)
  have hb1:=Binary.product_scan a w b hb
  refine ⟨hb1.1,rfl,congrArg (Binary.scanFee w) hb1.2,?_⟩
  apply Binary.product_space
  · exact one_le_pow₀ (by decide)
  · exact ⟨ha.1,ha.2.le⟩
  · exact ⟨hb.1,hb.2.le⟩
  · exact hb

theorem addM_exact (a b : Int) :
    (addM a b).value=a+b ∧ (addM a b).work.visits=1 ∧
    (addM a b).work.bits=Binary.scanFee (pairWidth a b) (pairWidth a b+1) ∧
    BitPrimitives500.AddRoom (4*(2^(pairWidth a b):Int)+4) (pairWidth a b) a b 0 := by
  let w:=pairWidth a b
  have ha:=span_mono (Nat.le_max_left (width a) (width b)) (width_span a)
  have hb:=span_mono (Nat.le_max_right (width a) (width b)) (width_span b)
  have h:=BitPrimitives500.add_scan_exact w a b 0
  refine ⟨by simpa [addM,w] using h.1,rfl,congrArg (Binary.scanFee w) h.2,?_⟩
  exact BitPrimitives500.add_room (2^w) w a b 0 (one_le_pow₀ (by decide))
    ⟨ha.1,ha.2.le⟩ ⟨hb.1,hb.2.le⟩ (by decide) ha hb

theorem mulM_bound (a b : Int) : bounded (mulM a b).work := one_bound _ _ _ _
theorem addM_bound (a b : Int) : bounded (addM a b).work := one_bound _ _ _ _

def mergeAdd (s t : Measured) : Measured :=
  let ax:=addM s.value t.value
  ⟨ax.value,(s.work.seq (t.work.hold (width s.value+1))).seq ax.work⟩

def mergeMul (s t : Measured) : Measured :=
  let ax:=mulM s.value t.value
  ⟨ax.value,(s.work.seq (t.work.hold (width s.value+1))).seq ax.work⟩

theorem mergeAdd_exact (s t : Measured) :
    (mergeAdd s t).value=s.value+t.value ∧
    (mergeAdd s t).work.visits=s.work.visits+t.work.visits+1 := by
  exact ⟨(addM_exact _ _).1,rfl⟩
theorem mergeMul_exact (s t : Measured) :
    (mergeMul s t).value=s.value*t.value ∧
    (mergeMul s t).work.visits=s.work.visits+t.work.visits+1 := by
  exact ⟨(mulM_exact _ _).1,rfl⟩
theorem mergeAdd_bound (s t : Measured) (hs : bounded s.work) (ht : bounded t.work) :
    bounded (mergeAdd s t).work := seq_bound (seq_bound hs (hold_bound _ ht)) (addM_bound _ _)
theorem mergeMul_bound (s t : Measured) (hs : bounded s.work) (ht : bounded t.work) :
    bounded (mergeMul s t).work := seq_bound (seq_bound hs (hold_bound _ ht)) (mulM_bound _ _)

-- Actual streaming sum/product loops, only the current running total retained.
def sumRun {α : Type} (f : α→Measured) : List α→Measured→Measured
  | [],s=>s
  | i::is,s=>sumRun f is (mergeAdd s (f i))
def prodRun {α : Type} (f : α→Measured) : List α→Measured→Measured
  | [],s=>s
  | i::is,s=>prodRun f is (mergeMul s (f i))

theorem sumRun_exact {α : Type} (f : α→Measured) (xs : List α) (s : Measured) :
    (sumRun f xs s).value=s.value+(xs.map fun i=>(f i).value).sum ∧
    (sumRun f xs s).work.visits=s.work.visits+(xs.map fun i=>(f i).work.visits+1).sum := by
  induction xs generalizing s with
  | nil=>simp [sumRun]
  | cons i xs ih=>
    rw [sumRun]
    have q:=ih (mergeAdd s (f i))
    simp only [(mergeAdd_exact _ _).1,(mergeAdd_exact _ _).2,List.map_cons,List.sum_cons] at *
    exact ⟨by linarith [q.1],by omega⟩

theorem prodRun_exact {α : Type} (f : α→Measured) (xs : List α) (s : Measured) :
    (prodRun f xs s).value=s.value*(xs.map fun i=>(f i).value).prod ∧
    (prodRun f xs s).work.visits=s.work.visits+(xs.map fun i=>(f i).work.visits+1).sum := by
  induction xs generalizing s with
  | nil=>simp [prodRun]
  | cons i xs ih=>
    rw [prodRun]
    have q:=ih (mergeMul s (f i))
    simp only [(mergeMul_exact _ _).1,(mergeMul_exact _ _).2,List.map_cons,List.prod_cons,List.sum_cons] at *
    exact ⟨by simpa [mul_assoc] using q.1,by omega⟩

theorem sumRun_bound {α : Type} (f : α→Measured) (xs : List α) (s : Measured)
    (h : ∀ i∈xs,bounded (f i).work) (hs : bounded s.work) : bounded (sumRun f xs s).work := by
  induction xs generalizing s with
  | nil=>exact hs
  | cons i xs ih=>
    exact ih (mergeAdd s (f i)) (fun j hj=>h j (List.mem_cons_of_mem _ hj))
      (mergeAdd_bound _ _ hs (h i List.mem_cons_self))
theorem prodRun_bound {α : Type} (f : α→Measured) (xs : List α) (s : Measured)
    (h : ∀ i∈xs,bounded (f i).work) (hs : bounded s.work) : bounded (prodRun f xs s).work := by
  induction xs generalizing s with
  | nil=>exact hs
  | cons i xs ih=>
    exact ih (mergeMul s (f i)) (fun j hj=>h j (List.mem_cons_of_mem _ hj))
      (mergeMul_bound _ _ hs (h i List.mem_cons_self))

-- An actual bit-encoded row/column lookup in a finite matrix view. The
-- concrete backing table may be an array; index transformations in
-- submatrix views are charged at every recursion level via 'depth'.
def addressWidth (d : Nat) : Nat := (d+1).log2+1
def indexRead {d : Nat} (A : Matrix (Fin d) (Fin d) Int) (i j : Fin d) (depth : Nat) : Measured :=
  let aw:=addressWidth d
  let r:=BitPrimitives500.addressBits aw i.val
  let c:=BitPrimitives500.addressBits aw j.val
  let ri:=BitPrimitives500.decodeBits r
  let ci:=BitPrimitives500.decodeBits c
  let v:=if h:ri<d ∧ ci<d then A ⟨ri,h.1⟩ ⟨ci,h.2⟩ else 0
  let fee:=(depth+1)*4*(aw+1)+width v+1
  ⟨v,Work.one fee (width v) (4*(aw+1)+width v+1) (r.length+c.length+2*depth*(aw+1))⟩

theorem address_capacity (d : Nat) (i : Fin d) : i.val<2^addressWidth d := by
  have h:=Nat.lt_log2_self (n:=d+1)
  unfold addressWidth
  omega

theorem indexRead_exact {d : Nat} (A : Matrix (Fin d) (Fin d) Int) (i j : Fin d) (dep : Nat) :
    (indexRead A i j dep).value=A i j ∧ (indexRead A i j dep).work.visits=1 ∧
    (indexRead A i j dep).work.addrBits=2*addressWidth d+2*dep*(addressWidth d+1) := by
  simp [indexRead,BitPrimitives500.address_roundtrip _ _ (address_capacity d i),
    BitPrimitives500.address_roundtrip _ _ (address_capacity d j),i.isLt,j.isLt,Work.one,
    BitPrimitives500.address_length,Nat.two_mul]

theorem indexRead_bound {d : Nat} (A : Matrix (Fin d) (Fin d) Int) (i j : Fin d) (dep : Nat) :
    bounded (indexRead A i j dep).work := one_bound _ _ _ _

def paritySign (i : Nat) : Int := if i%2=0 then 1 else -1
theorem parity_exact (i : Nat) : paritySign i=(-1:Int)^i := by
  by_cases h:i%2=0
  · rw [paritySign,if_pos h]
    exact (Even.neg_one_pow (Nat.even_iff.mpr h)).symm
  · rw [paritySign,if_neg h]
    exact (Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))).symm

-- One depth-first traversal of the Leibniz permutations via Laplace column
-- expansion. At each node only one subview and running partial determinant
-- live. Sign and products use the actual verified scans.
def detRun : (d : Nat)→Nat→Matrix (Fin d) (Fin d) Int→Measured
  | 0,_,_=>pureInt 1
  | n+1,dep,A=>
    sumRun (fun i : Fin (n+1)=>
      let x:=indexRead A i 0 dep
      let signed:=mergeMul x (pureInt (paritySign i.val))
      let child:=detRun n (dep+1) (A.submatrix i.succAbove Fin.succ)
      let prod:=mergeMul signed child
      ⟨prod.value,prod.work.hold (8*(addressWidth (n+1)+1))⟩)
      (List.finRange (n+1)) (pureInt 0)

theorem detRun_exact (d dep : Nat) (A : Matrix (Fin d) (Fin d) Int) :
    (detRun d dep A).value=A.det := by
  induction d generalizing dep with
  | zero=>simp [detRun,pureInt]
  | succ n ih=>
    rw [detRun,(sumRun_exact _ _ _).1]
    simp only [pureInt,zero_add,(mergeMul_exact _ _).1,(indexRead_exact _ _ _ _).1,parity_exact,ih]
    rw [← List.ofFn_eq_map,List.sum_ofFn,Matrix.det_succ_column_zero]
    apply Finset.sum_congr rfl
    intro i _
    ring

def detVisits : Nat→Nat
  | 0=>0
  | n+1=>(n+1)*(detVisits n+4)

theorem detRun_visits (d dep : Nat) (A : Matrix (Fin d) (Fin d) Int) :
    (detRun d dep A).work.visits=detVisits d := by
  induction d generalizing dep with
  | zero=>rfl
  | succ n ih=>
    rw [detRun,(sumRun_exact _ _ _).2]
    simp only [pureInt,Work.zero,zero_add,Work.hold,(mergeMul_exact _ _).2,
      (indexRead_exact _ _ _ _).2.1,ih,detVisits]
    have xx : 1+0+1+(detVisits n)+1+1=detVisits n+4:=by omega
    change ((List.finRange (n+1)).map (fun _=>1+0+1+(detVisits n)+1+1)).sum=_
    rw [xx,List.map_const',List.sum_replicate_nat,List.length_finRange]

theorem detRun_bound (d dep : Nat) (A : Matrix (Fin d) (Fin d) Int) :
    bounded (detRun d dep A).work := by
  induction d generalizing dep with
  | zero=>exact Nat.zero_le _
  | succ n ih=>
    rw [detRun]
    apply sumRun_bound
    · intro i hi
      exact hold_bound _ (mergeMul_bound _ _
        (mergeMul_bound _ _ (indexRead_bound _ _ _ _) (Nat.zero_le _)) (ih _ _))
    · exact Nat.zero_le _

theorem detVisits_factorial_bound (d : Nat) : detVisits d≤4*d*d.factorial := by
  induction d with
  | zero=>rfl
  | succ n ih=>
    rw [detVisits,Nat.factorial_succ]
    have hfac:1≤n.factorial:=Nat.factorial_pos _
    have h4:=Nat.mul_le_mul_left 4 hfac
    have hs:detVisits n+4≤4*(n+1)*n.factorial:=by
      calc
        _≤4*n*n.factorial+4*n.factorial:=by omega
        _=_:=by ring
    have h:=Nat.mul_le_mul_left (n+1) hs
    simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

theorem determinant_bit_bill (d dep : Nat) (A : Matrix (Fin d) (Fin d) Int) :
    (detRun d dep A).work.bits≤4*d*d.factorial*(detRun d dep A).work.maxFee := by
  exact (detRun_bound d dep A).trans (Nat.mul_le_mul_right _
    (by rw [detRun_visits];exact detVisits_factorial_bound d))

-- Actual denominator clearing, excluding target input denominator as in
-- CramerWidth73. No free Rational multiplication in this preprocessing.
def clearRun {m : Nat} (a : Fin m→ℚ) (j : Fin m) : Measured :=
  prodRun (fun i : Fin m=>pureInt (a i).den)
    ((Finset.univ.erase j).sort (·≤·)) (pureInt (a j).num)

theorem clearRun_exact {m : Nat} (a : Fin m→ℚ) (j : Fin m) :
    (clearRun a j).value=clear a j ∧ (clearRun a j).work.visits=m-1 := by
  have h:((Finset.univ.erase j).sort (·≤·)).toFinset=Finset.univ.erase j:=Finset.sort_toFinset _ _
  rw [clearRun]
  obtain ⟨hv,hc⟩:=prodRun_exact (fun i : Fin m=>pureInt (a i).den)
    ((Finset.univ.erase j).sort (·≤·)) (pureInt (a j).num)
  refine ⟨?_,?_⟩
  · rw [hv]
    simp only [pureInt,clear]
    push_cast
    have e:=List.prod_toFinset (fun i : Fin m=>((a i).den:ℤ)) (Finset.sort_nodup (Finset.univ.erase j) (·≤·))
    rw [h] at e
    rw [e]
  · rw [hc]
    simp only [pureInt,Work.zero,zero_add]
    simp [Finset.length_sort]

def dotRun {d : Nat} (a b : Fin d→Int) : Measured :=
  sumRun (fun j=>mulM (a j) (b j)) (List.finRange d) (pureInt 0)

theorem dotRun_exact {d : Nat} (a b : Fin d→Int) :
    (dotRun a b).value=∑ j,a j*b j ∧ (dotRun a b).work.visits=2*d := by
  obtain ⟨hv,hc⟩:=sumRun_exact (fun j=>mulM (a j) (b j)) (List.finRange d) (pureInt 0)
  refine ⟨?_,?_⟩
  · rw [dotRun,hv]
    simp only [pureInt,zero_add,(mulM_exact _ _).1]
    rw [←List.ofFn_eq_map,List.sum_ofFn]
  · rw [dotRun,hc]
    simp only [pureInt,Work.zero,zero_add,(mulM_exact _ _).2.1]
    rw [List.map_const',List.sum_replicate_nat,List.length_finRange,Nat.mul_comm]


def checkRowRun {d : Nat} (a : Fin d→ℚ) (b : ℚ) (p : RawPoint d) : Bool×Work :=
  let left:=dotRun (intRow a b) p.num
  let right:=mulM (intRhs a b) p.den
  let cost:=Work.one (pairWidth left.value right.value+1) (pairWidth left.value right.value)
    (4*(pairWidth left.value right.value+1)) 0
  (left.value≤right.value,(left.work.seq right.work).seq cost)

theorem checkRowRun_exact {d : Nat} (a : Fin d→ℚ) (b : ℚ) (p : RawPoint d) :
    (checkRowRun a b p).1=true ↔ rowValid a b p := by
  simp [checkRowRun,rowValid,(dotRun_exact _ _).1,(mulM_exact _ _).1]

theorem checkRowRun_visits {d : Nat} (a : Fin d→ℚ) (b : ℚ) (p : RawPoint d) :
    (checkRowRun a b p).2.visits=2*d+2 := by
  simp [checkRowRun,Work.seq,Work.one,(dotRun_exact _ _).2,(mulM_exact _ _).2.1]

def goalRun {d : Nat} (a : Fin d→ℚ) (p : RawPoint d) : Measured×Measured :=
  (dotRun (clear a) p.num,mulM (rowDen a:Int) p.den)

theorem goalRun_exact {d : Nat} (a : Fin d→ℚ) (p : RawPoint d) :
    (goalRun a p).1.value=goalNum a p ∧ (goalRun a p).2.value=goalDen a p :=
  ⟨(dotRun_exact _ _).1,(mulM_exact _ _).1⟩

-- All d+1 actual determinants. The retained numerator vector and common
-- denominator use d+1 integers; no per-vertex Rat gcd.
def cramerRuns {d : Nat} (A : Matrix (Fin d) (Fin d) Int) (b : Fin d→Int) :
    Measured×(Fin d→Measured) :=
  (detRun d 0 A,fun j=>detRun d 0 (A.updateCol j b))

theorem cramerRuns_exact {d : Nat} (A : Matrix (Fin d) (Fin d) Int) (b : Fin d→Int) :
    (cramerRuns A b).1.value=A.det ∧
    (∀ j,((cramerRuns A b).2 j).value=A.cramer b j) := by
  exact ⟨detRun_exact _ _ _,fun j=>by rw [Matrix.cramer_apply];exact detRun_exact _ _ _⟩

def combineWork {α : Type} (f : α→Work) : List α→Work→Work
  | [],s=>s
  | i::is,s=>combineWork f is (s.seq (f i))

theorem combineWork_visits {α : Type} (f : α→Work) (xs : List α) (s : Work) :
    (combineWork f xs s).visits=s.visits+(xs.map fun i=>(f i).visits).sum := by
  induction xs generalizing s with
  | nil=>simp [combineWork]
  | cons i xs ih=>simp only [combineWork,ih,Work.seq,List.map_cons,List.sum_cons];omega

def cramerWork {d : Nat} (A : Matrix (Fin d) (Fin d) Int) (b : Fin d→Int) : Work :=
  combineWork (fun j=>((cramerRuns A b).2 j).work.hold ((d+1)*(width (cramerRuns A b).1.value+1)))
    (List.finRange d) (cramerRuns A b).1.work

theorem cramerWork_visits {d : Nat} (A : Matrix (Fin d) (Fin d) Int) (b : Fin d→Int) :
    (cramerWork A b).visits=(d+1)*detVisits d := by
  rw [cramerWork,combineWork_visits]
  simp only [cramerRuns,Work.hold,detRun_visits]
  rw [List.map_const',List.sum_replicate_nat,List.length_finRange,Nat.add_mul,Nat.one_mul,Nat.add_comm]

end CramerMeter73
