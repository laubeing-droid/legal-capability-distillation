import GainCheck29
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open scoped BigOperators
namespace ActualGain65
open GainCheck29

variable {I : Type} [Fintype I] [DecidableEq I]

def mat {R : Type} [Field R] (A : I→I→R) (x : I→R) (i : I) : R := ∑ j,A i j*x j

theorem mat_linear {R : Type} [Field R] (A : I→I→R) : GainCheck29.Linear (mat A) := by
  intro t x y
  funext i
  simp only [mat,GainCheck29.mix,mul_add,Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun j _=>by ring)

theorem old_dot_list {R : Type} [Field R] (xs : List I) (x y : I→R) :
    GainCheck29.dot xs x y=(xs.map fun i=>x i*y i).sum := by
  induction xs with
  | nil => rfl
  | cons i is ih => simp [GainCheck29.dot,ih]

theorem old_dot_full {R : Type} [Field R] (xs : List I) (nd : xs.Nodup) (full : ∀ i,i∈xs) (x y : I→R) :
    GainCheck29.dot xs x y=∑ i,x i*y i := by
  have he : xs.toFinset=Finset.univ := by ext i; simp [full]
  rw [old_dot_list,←List.sum_toFinset _ nd,he]

def castVec (x : I→ℚ) : I→ℝ := fun i=>x i
def castMat (A : I→I→ℚ) : I→I→ℝ := fun i j=>A i j

theorem mat_cast (A : I→I→ℚ) (x : I→ℚ) (i : I) :
    ((mat A x i:ℚ):ℝ)=mat (castMat A) (castVec x) i := by simp [mat,castMat,castVec,Rat.cast_sum]

theorem dot_cast (xs : List I) (x y : I→ℚ) :
    ((GainCheck29.dot xs x y:ℚ):ℝ)=GainCheck29.dot xs (castVec x) (castVec y) := by
  induction xs with
  | nil => simp [GainCheck29.dot]
  | cons i is ih => simp [GainCheck29.dot,castVec,ih]

theorem diff_cast (xs : List I) (z g : I→ℚ) (a w : ℚ) (A : I→I→ℚ) (x : I→ℚ) :
    castVec (GainCheck29.diff xs z g a w (mat A) x)=
      GainCheck29.diff xs (castVec z) (castVec g) (a:ℝ) (w:ℝ) (mat (castMat A)) (castVec x) := by
  funext i
  unfold castVec GainCheck29.diff
  have he : castVec (mat A x)=mat (castMat A) (castVec x) := funext (mat_cast A x)
  simp only [Rat.cast_mul,Rat.cast_sub,mat_cast,dot_cast,he]
  rfl

theorem mat_continuous (A : I→I→ℝ) (i : I) : Continuous (fun x : I→ℝ=>mat A x i) :=
  continuous_finsetSum _ (fun j _=>continuous_const.mul (continuous_apply j))

theorem diff_continuous (xs : List I) (nd : xs.Nodup) (full : ∀ i,i∈xs)
    (z g : I→ℝ) (a w : ℝ) (A : I→I→ℝ) (i : I) :
    Continuous (fun x : I→ℝ=>GainCheck29.diff xs z g a w (mat A) x i) := by
  unfold GainCheck29.diff
  simp only [old_dot_full xs nd full]
  exact continuous_const.mul ((continuous_const.mul (mat_continuous A i)).sub
    (continuous_const.mul (continuous_const.mul (continuous_finsetSum _ (fun j _=>
      continuous_const.mul (mat_continuous A j))))))

theorem rational_dense_lift (xs : List I) (nd : xs.Nodup) (full : ∀ i,i∈xs)
    (z g : I→ℚ) (b q s : ℚ) (A : I→I→ℚ)
    (h : ∀ x : I→ℚ, GainCheck29.dot xs (GainCheck29.diff xs z g 1 b (mat A) x)
        (GainCheck29.diff xs z g 1 b (mat A) x) ≤ q*s*GainCheck29.dot xs x x) :
    ∀ x : I→ℝ, GainCheck29.dot xs (GainCheck29.diff xs (castVec z) (castVec g) 1 (b:ℝ) (mat (castMat A)) x)
        (GainCheck29.diff xs (castVec z) (castVec g) 1 (b:ℝ) (mat (castMat A)) x) ≤
        (q:ℝ)*s*GainCheck29.dot xs x x := by
  let J := GainCheck29.diff xs (castVec z) (castVec g) 1 (b:ℝ) (mat (castMat A))
  let P := fun x : I→ℝ=> GainCheck29.dot xs (J x) (J x)≤(q:ℝ)*s*GainCheck29.dot xs x x
  have hd : DenseRange (castVec : (I→ℚ)→(I→ℝ)) := DenseRange.piMap (fun _=>Rat.denseRange_cast)
  have hclosed : IsClosed {x | P x} := by
    change IsClosed {x | GainCheck29.dot xs (J x) (J x)≤(q:ℝ)*s*GainCheck29.dot xs x x}
    simp only [old_dot_full xs nd full]
    exact isClosed_le (continuous_finsetSum _ (fun i _=>(diff_continuous xs nd full _ _ _ _ _ i).mul
      (diff_continuous xs nd full _ _ _ _ _ i)))
      (continuous_const.mul (continuous_finsetSum _ (fun i _=>(continuous_apply i).mul (continuous_apply i))))
  intro x
  exact hd.induction_on x hclosed (fun r=>by
    have hr : ((GainCheck29.dot xs (GainCheck29.diff xs z g 1 b (mat A) r)
      (GainCheck29.diff xs z g 1 b (mat A) r):ℚ):ℝ) ≤
      ((q*s*GainCheck29.dot xs r r:ℚ):ℝ) := by exact_mod_cast h r
    rw [dot_cast,diff_cast,Rat.cast_mul,Rat.cast_mul,dot_cast] at hr
    simpa [P,J] using hr)

theorem mat_linear_rat (A : I→I→ℚ) : GainCheck29.Linear (mat A) := by
  intro t x y
  funext i
  change (∑ j,A i j*(t*x j+y j))=t*(∑ j,A i j*x j)+(∑ j,A i j*y j)
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun j _=>by ring)

theorem rational_check_iff_real_square (xs : List I) (nd : xs.Nodup) (full : ∀ i,i∈xs)
    (z g : I→ℚ) (b q s : ℚ) (A : I→I→ℚ) :
    GainCheck29.check (xs.map GainCheck29.unitVec)
      (GainCheck29.gap xs (GainCheck29.diff xs z g 1 b (mat A)) (q*s))=true ↔
    ∀ x : I→ℝ, GainCheck29.dot xs (GainCheck29.diff xs (castVec z) (castVec g) 1 (b:ℝ) (mat (castMat A)) x)
      (GainCheck29.diff xs (castVec z) (castVec g) 1 (b:ℝ) (mat (castMat A)) x)≤
      (q:ℝ)*s*GainCheck29.dot xs x x := by
  have hsharp := GainCheck29.sharp xs nd full z g 1 b (q*s) (mat_linear_rat A)
  dsimp only at hsharp
  rw [hsharp]
  constructor
  · exact rational_dense_lift xs nd full z g b q s A
  · intro h x
    have hh := h (castVec x)
    have he1 := diff_cast xs z g 1 b A x
    rw [←Rat.cast_one,←he1,←dot_cast,←dot_cast,←Rat.cast_mul,←Rat.cast_mul] at hh
    exact_mod_cast hh

noncomputable def l2 (x : I→ℝ) := ‖(WithLp.toLp 2 x : EuclideanSpace ℝ I)‖

theorem l2_sq (x : I→ℝ) : l2 x^2=∑ i,x i^2 := EuclideanSpace.real_norm_sq_eq _

theorem old_dot_l2 (xs : List I) (nd : xs.Nodup) (full : ∀ i,i∈xs) (x : I→ℝ) :
    GainCheck29.dot xs x x=l2 x^2 := by rw [old_dot_full xs nd full,l2_sq]; simp [pow_two]

-- Root-free rational check, true Euclidean norm at the actual positive root.
theorem actual_threshold_iff (xs : List I) (nd : xs.Nodup) (full : ∀ i,i∈xs)
    (z g : I→ℚ) (w s L : ℚ) (A : I→I→ℚ) (hs : 0<s) (hL : 0≤L) :
    let b := w/s
    let q := L*L
    let a := (Real.sqrt (s:ℝ))⁻¹
    let J := GainCheck29.diff xs (castVec z) (castVec g) a (w:ℝ) (mat (castMat A))
    GainCheck29.check (xs.map GainCheck29.unitVec)
      (GainCheck29.gap xs (GainCheck29.diff xs z g 1 b (mat A)) (q*s))=true ↔
      ∀ x : I→ℝ,l2 (J x)≤(L:ℝ)*l2 x := by
  dsimp only
  have hsr : 0<(s:ℝ) := by exact_mod_cast hs
  have hLr : (0:ℝ)≤(L:ℝ) := by exact_mod_cast hL
  let a := (Real.sqrt (s:ℝ))⁻¹
  have hsqr : (Real.sqrt (s:ℝ))^2=(s:ℝ) := Real.sq_sqrt hsr.le
  have hroot : Real.sqrt (s:ℝ)≠0 := (Real.sqrt_pos.mpr hsr).ne'
  have ha : a*a*(s:ℝ)=1 := by unfold a; field_simp; nlinarith
  have hb : (s:ℝ)*((w/s:ℚ):ℝ)=(w:ℝ) := by rw [Rat.cast_div]; field_simp
  rw [rational_check_iff_real_square xs nd full z g (w/s) (L*L) s A]
  have hsharp := GainCheck29.sharp xs nd full (castVec z) (castVec g) 1 ((w/s:ℚ):ℝ)
    (((L*L:ℚ):ℝ)*(s:ℝ)) (mat_linear (castMat A))
  dsimp only at hsharp
  rw [←hsharp]
  rw [GainCheck29.scaledExact xs nd full (castVec z) (castVec g) a (w:ℝ)
    ((L*L:ℚ):ℝ) (s:ℝ) ((w/s:ℚ):ℝ) (mat_linear (castMat A)) hsr ha hb]
  simp only [old_dot_l2 xs nd full,Rat.cast_mul]
  constructor
  · intro h x
    apply (sq_le_sq₀ (show 0≤l2 _ from norm_nonneg _) (mul_nonneg hLr (show 0≤l2 x from norm_nonneg _))).mp
    change l2 (GainCheck29.diff xs (castVec z) (castVec g) a (w:ℝ) (mat (castMat A)) x)^2≤((L:ℝ)*l2 x)^2
    rw [mul_pow]
    simpa [pow_two] using h x
  · intro h x
    have t := (sq_le_sq₀ (show 0≤l2 _ from norm_nonneg _) (mul_nonneg hLr (show 0≤l2 x from norm_nonneg _))).mpr (h x)
    change l2 (GainCheck29.diff xs (castVec z) (castVec g) a (w:ℝ) (mat (castMat A)) x)^2≤((L:ℝ)*(L:ℝ))*l2 x^2
    rw [show (L:ℝ)*(L:ℝ)=((L:ℝ)^2) by ring,←mul_pow]
    exact t

theorem strict_margin_valid (J : (I→ℝ)→(I→ℝ)) (L₀ L : ℝ) (h : L₀<L)
    (hb : ∀ x, l2 (J x)≤L₀*l2 x) (x : I→ℝ) (hx:l2 x>0) :
    l2 (J x)<L*l2 x := (hb x).trans_lt (mul_lt_mul_of_pos_right h hx)

-- Entrywise actual-vs-rational rounding enclosure, via true L2 Cauchy-Schwarz.
theorem entrywise_error_l2 (A B : I→I→ℝ) (δ : ℝ) (hδ : 0≤δ)
    (h : ∀ i j, |A i j-B i j|≤δ) (x : I→ℝ) :
    l2 (mat A x-mat B x)≤(Fintype.card I:ℝ)*δ*l2 x := by
  have he (i : I) : (mat A x-mat B x) i=∑ j,(A i j-B i j)*x j := by
    simp [mat,sub_mul,Finset.sum_sub_distrib]
  have hc (i : I) : ((mat A x-mat B x) i)^2 ≤
      (Fintype.card I:ℝ)*δ^2*(∑ j,x j^2) := by
    rw [he]
    have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j=>A i j-B i j) x
    have hs : (∑ j,(A i j-B i j)^2)≤(Fintype.card I:ℝ)*δ^2 := by
      calc
        _≤∑ _j : I,δ^2 := Finset.sum_le_sum (fun j _=>by
          have hh := (sq_le_sq₀ (abs_nonneg (A i j-B i j)) hδ).2 (h i j)
          simpa [sq_abs] using hh)
        _=_ := by simp
    exact hc.trans (mul_le_mul_of_nonneg_right hs (Finset.sum_nonneg (fun j _=>sq_nonneg (x j))))
  have hs : (∑ i,((mat A x-mat B x) i)^2)≤
     (Fintype.card I:ℝ)*((Fintype.card I:ℝ)*δ^2*(∑ j,x j^2)) := by
    calc
      _≤∑ _i : I,(Fintype.card I:ℝ)*δ^2*(∑ j,x j^2) := Finset.sum_le_sum (fun i _=>hc i)
      _=_ := by simp
  apply (sq_le_sq₀ (show 0≤l2 _ from norm_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ) (show 0≤l2 x from norm_nonneg _))).mp
  rw [l2_sq]
  rw [←l2_sq x] at hs
  convert hs using 1
  ring

theorem l2_triangle (x y : I→ℝ) : l2 (x+y)≤l2 x+l2 y := by
  unfold l2
  rw [WithLp.toLp_add]
  exact norm_add_le _ _

theorem conservative_rounding (A B : I→I→ℝ) (δ Lhat L : ℝ) (hδ : 0≤δ)
    (h : ∀ i j, |A i j-B i j|≤δ) (hB : ∀ x, l2 (mat B x)≤Lhat*l2 x)
    (hmargin : Lhat+(Fintype.card I:ℝ)*δ≤L) :
    ∀ x, l2 (mat A x)≤L*l2 x := by
  intro x
  have he : mat A x=(mat A x-mat B x)+mat B x := by simp
  calc
    l2 (mat A x)=l2 ((mat A x-mat B x)+mat B x) := congrArg l2 he
    _≤l2 (mat A x-mat B x)+l2 (mat B x) := l2_triangle _ _
    _≤(Fintype.card I:ℝ)*δ*l2 x+Lhat*l2 x := add_le_add (entrywise_error_l2 A B δ hδ h x) (hB x)
    _≤L*l2 x := by rw [←add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

end ActualGain65
