import CramerWidth73
import CombinationVertices73
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace IntegerCramer73
open CramerWidth73 RationalVertices73
open scoped BigOperators Matrix

structure RawPoint (d : Nat) where
  num : Fin d→Int
  den : Int

def decode {d : Nat} (p : RawPoint d) : Fin d→ℚ :=
  fun i=>(p.num i:ℚ)/(p.den:ℚ)

def rowScale {d : Nat} (A : Matrix (Fin d) (Fin d) ℚ) (b : Fin d→ℚ) : Fin d→ℚ :=
  fun i=>(rowDen (augmented A b i):ℚ)

theorem row_scale_pos {d : Nat} (A : Matrix (Fin d) (Fin d) ℚ) (b : Fin d→ℚ) :
    ∀ i,0<rowScale A b i := by
  intro i
  unfold rowScale
  exact_mod_cast rowDen_positive (augmented A b i)

theorem clearA_cast {d : Nat} (A : Matrix (Fin d) (Fin d) ℚ) (b : Fin d→ℚ) :
    (clearA A b).map (Int.castRingHom ℚ) = Matrix.of (fun i j=>rowScale A b i*A i j) := by
  ext i j
  change (clearA A b i j:ℚ)=rowScale A b i*A i j
  rw [clearA,clear_exact]
  simp [rowScale,augmented,Fin.isLt j,mul_comm]

theorem clearB_cast {d : Nat} (A : Matrix (Fin d) (Fin d) ℚ) (b : Fin d→ℚ) (i : Fin d) :
    (clearB A b i:ℚ)=rowScale A b i*b i := by
  rw [clearB,clear_exact]
  simp [rowScale,augmented,mul_comm]

theorem determinant_cast {d : Nat} (A : Matrix (Fin d) (Fin d) ℚ) (b : Fin d→ℚ) :
    ((clearA A b).det:ℚ)=(∏ i,rowScale A b i)*A.det := by
  change (Int.castRingHom ℚ) (clearA A b).det=_
  rw [RingHom.map_det]
  change ((clearA A b).map (Int.castRingHom ℚ)).det=_
  rw [clearA_cast,Matrix.det_mul_column]

theorem cramer_cast {d : Nat} (A : Matrix (Fin d) (Fin d) ℚ) (b : Fin d→ℚ) (k : Fin d) :
    ((clearA A b).cramer (clearB A b) k:ℚ)=(∏ i,rowScale A b i)*A.cramer b k := by
  rw [Matrix.cramer_apply,Matrix.cramer_apply]
  change (Int.castRingHom ℚ) ((clearA A b).updateCol k (clearB A b)).det=_
  rw [RingHom.map_det]
  have e : ((clearA A b).updateCol k (clearB A b)).map (Int.castRingHom ℚ)=
      Matrix.of (fun i j=>rowScale A b i*(A.updateCol k b i j)) := by
    ext i j
    change (((clearA A b).updateCol k (clearB A b) i j):ℚ)=rowScale A b i*(A.updateCol k b i j)
    simp only [Matrix.updateCol_apply]
    by_cases h:j=k
    · simp [h,clearB_cast]
    · simp only [h,if_false]
      have eq:=congrFun (congrFun (clearA_cast A b) i) j
      exact eq
  change (((clearA A b).updateCol k (clearB A b)).map (Int.castRingHom ℚ)).det=_
  rw [e,Matrix.det_mul_column]

theorem clear_nonsingular_iff {d : Nat} (A : Matrix (Fin d) (Fin d) ℚ) (b : Fin d→ℚ) :
    (clearA A b).det=0 ↔ A.det=0 := by
  have hp:0<(∏ i,rowScale A b i):=Finset.prod_pos fun i _=>row_scale_pos A b i
  constructor
  · intro h
    have eq:=determinant_cast A b
    rw [h,Int.cast_zero] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left hp.ne'
  · intro h
    have eq:=determinant_cast A b
    rw [h,mul_zero] at eq
    exact_mod_cast eq

-- Never divide unless the determinant is nonzero. The one signed integer
-- determinant is retained once with a common strictly positive denominator.
def fromDet {d : Nat} (D : Int) (ns : Fin d→Int) : Option (RawPoint d) :=
  if D=0 then none else if D<0 then some ⟨fun j=>-ns j,-D⟩ else some ⟨ns,D⟩

def solveInt {d : Nat} (A : Matrix (Fin d) (Fin d) ℚ) (b : Fin d→ℚ) : Option (RawPoint d) :=
  fromDet (clearA A b).det ((clearA A b).cramer (clearB A b))

theorem fromDet_positive {d : Nat} (D : Int) (ns : Fin d→Int) (p : RawPoint d)
    (h : fromDet D ns=some p) : 0<p.den ∧ ∀ i,decode p i=(ns i:ℚ)/(D:ℚ) := by
  unfold fromDet at h
  split at h
  · contradiction
  · rename_i hz
    split at h
    · rename_i hn
      injection h with he
      subst p
      refine ⟨by change 0< -D; omega,?_⟩
      intro i; simp [decode]
    · rename_i hn
      injection h with he
      subst p
      exact ⟨by change 0<D; omega,fun _=>rfl⟩

theorem solveInt_same {d : Nat} (A : Matrix (Fin d) (Fin d) ℚ) (b : Fin d→ℚ) :
    (solveInt A b).map decode=RationalVertices73.solve A b := by
  by_cases h:A.det=0
  · have hc: (clearA A b).det=0 :=(clear_nonsingular_iff A b).mpr h
    simp [solveInt,fromDet,hc,RationalVertices73.solve,h]
  · have hc: (clearA A b).det≠0 :=fun z=>h ((clear_nonsingular_iff A b).mp z)
    have hp:0<(∏ i,rowScale A b i):=Finset.prod_pos fun i _=>row_scale_pos A b i
    cases e:solveInt A b with
    | none=>simp [solveInt,fromDet,hc] at e; split at e <;> contradiction
    | some p=>
      have ep:fromDet (clearA A b).det ((clearA A b).cramer (clearB A b))=some p:=e
      have hh:=fromDet_positive _ _ p ep
      simp only [Option.map_some,RationalVertices73.solve,if_neg h,Option.some.injEq]
      funext i
      rw [hh.2,cramer_cast,determinant_cast]
      change ((∏ j,rowScale A b j)*A.cramer b i)/((∏ j,rowScale A b j)*A.det)=A.det⁻¹*A.cramer b i
      field_simp [hp.ne',h]

def augRow {d : Nat} (a : Fin d→ℚ) (b : ℚ) : Fin (d+1)→ℚ :=
  fun j=>if h:j.val<d then a ⟨j,h⟩ else b
def intRow {d : Nat} (a : Fin d→ℚ) (b : ℚ) : Fin d→Int :=
  fun j=>clear (augRow a b) j.castSucc
def intRhs {d : Nat} (a : Fin d→ℚ) (b : ℚ) : Int :=
  clear (augRow a b) (Fin.last d)

-- Compare original rational row with positive common determinant by exact
-- integer cross multiplication; no Rat normalization in this inner loop.
def rowValid {d : Nat} (a : Fin d→ℚ) (b : ℚ) (p : RawPoint d) : Prop :=
  (∑ j,intRow a b j*p.num j) ≤ intRhs a b*p.den

theorem row_cross_exact {d : Nat} (a : Fin d→ℚ) (b : ℚ) (p : RawPoint d) (hp : 0<p.den) :
    rowValid a b p ↔ (∑ j,a j*decode p j)≤b := by
  let R : ℚ := (rowDen (augRow a b):ℚ)
  have Rpos : 0<R:=by dsimp [R]; exact_mod_cast rowDen_positive (augRow a b)
  have Ppos : 0<(p.den:ℚ):=by exact_mod_cast hp
  have e : ∀ j,(intRow a b j:ℚ)=a j*R:=by
    intro j;rw [intRow,clear_exact];simp [R,augRow,Fin.isLt j]
  have f : (intRhs a b:ℚ)=b*R:=by rw [intRhs,clear_exact];simp [R,augRow]
  have lhs : (∑ j,(intRow a b j:ℚ)*(p.num j:ℚ))= (∑ j,a j*decode p j)*(R*(p.den:ℚ)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [e,decode]
    field_simp [Ppos.ne']
  have rhs : (intRhs a b:ℚ)*(p.den:ℚ)=b*(R*(p.den:ℚ)):=by rw [f];ring
  have hprod:0<R*(p.den:ℚ):=mul_pos Rpos Ppos
  unfold rowValid
  constructor
  · intro h
    have z : (∑ j,(intRow a b j:ℚ)*(p.num j:ℚ))≤(intRhs a b:ℚ)*(p.den:ℚ):=by exact_mod_cast h
    rw [lhs,rhs] at z
    exact (mul_le_mul_iff_left₀ hprod).mp z
  · intro h
    have z: (∑ j,(intRow a b j:ℚ)*(p.num j:ℚ))≤(intRhs a b:ℚ)*(p.den:ℚ):=by
      rw [lhs,rhs];exact (mul_le_mul_iff_left₀ hprod).mpr h
    exact_mod_cast z

local instance rowValidDecidable {d : Nat} (a : Fin d→ℚ) (b : ℚ) (p : RawPoint d) : Decidable (rowValid a b p) := by
  unfold rowValid
  infer_instance

def validInt {ι : Type} [Fintype ι] {d : Nat} (a : ι→Fin d→ℚ) (b : ι→ℚ) (p : RawPoint d) : Bool :=
  decide (∀ i,rowValid (a i) (b i) p)

theorem all_rows_exact {ι : Type} [Fintype ι] {d : Nat} (a : ι→Fin d→ℚ) (b : ι→ℚ)
    (p : RawPoint d) (hp : 0<p.den) :
    validInt a b p=validRatB a b (decode p) := by
  apply Bool.eq_iff_iff.mpr
  simp only [validInt,validRatB,decide_eq_true_eq]
  exact forall_congr' fun i=>row_cross_exact (a i) (b i) p hp

def candidateInt {ι : Type} [Fintype ι] {d : Nat} (a : ι→Fin d→ℚ) (b : ι→ℚ)
    (pick : Fin d→ι) : Option (RawPoint d) :=
  match solveInt (matrix a pick) (fun i=>b (pick i)) with
  | none=>none
  | some p=>if validInt a b p then some p else none

theorem candidateInt_same {ι : Type} [Fintype ι] {d : Nat} (a : ι→Fin d→ℚ) (b : ι→ℚ)
    (pick : Fin d→ι) :
    (candidateInt a b pick).map decode=candidate a b pick := by
  unfold candidateInt candidate
  have e:=solveInt_same (matrix a pick) (fun i=>b (pick i))
  cases h:solveInt (matrix a pick) (fun i=>b (pick i)) with
  | none=>simp [h] at e ⊢; rw [←e]
  | some p=>
    have hp:0<p.den:=(fromDet_positive _ _ _ h).1
    simp only [h,Option.map_some] at e
    rw [←e]
    change (if validInt a b p then some p else none).map decode=
      if validRatB a b (decode p) then some (decode p) else none
    rw [all_rows_exact a b p hp]
    split <;> rfl

def goalNum {d : Nat} (a : Fin d→ℚ) (p : RawPoint d) : Int :=
  ∑ j,clear a j*p.num j
def goalDen {d : Nat} (a : Fin d→ℚ) (p : RawPoint d) : Int :=
  (rowDen a:Int)*p.den

theorem goal_den_pos {d : Nat} (a : Fin d→ℚ) (p : RawPoint d) (h:0<p.den) :
    0<goalDen a p:=mul_pos (by exact_mod_cast rowDen_positive a) h

theorem goal_ratio_exact {d : Nat} (a : Fin d→ℚ) (p : RawPoint d) (hp : 0<p.den) :
    (goalNum a p:ℚ)/(goalDen a p:ℚ)=∑ j,a j*decode p j := by
  have hd : (rowDen a:ℚ)≠0:=by exact_mod_cast (rowDen_positive a).ne'
  have hp' : (p.den:ℚ)≠0:=by exact_mod_cast hp.ne'
  unfold goalNum goalDen
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  rw [clear_exact,decode]
  field_simp [hd,hp']

theorem goals_compare_exact {d : Nat} (a b : Fin d→ℚ) (p q : RawPoint d)
    (hp : 0<p.den) (hq : 0<q.den) :
    goalNum a p*goalDen b q ≤ goalNum b q*goalDen a p ↔
      (∑ j,a j*decode p j)≤∑ j,b j*decode q j := by
  rw [←goal_ratio_exact a p hp,←goal_ratio_exact b q hq]
  have ha:(0:ℚ)<(goalDen a p:ℚ):=by exact_mod_cast goal_den_pos a p hp
  have hb:(0:ℚ)<(goalDen b q:ℚ):=by exact_mod_cast goal_den_pos b q hq
  rw [div_le_div_iff₀ ha hb]
  exact_mod_cast Iff.rfl 

end IntegerCramer73
