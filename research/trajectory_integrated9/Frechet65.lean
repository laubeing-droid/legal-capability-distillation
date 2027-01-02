import NormDiff28
import ActualGain65
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped BigOperators
open Filter
namespace Frechet65
open NormDiff28
variable {I : Type} [Fintype I] [DecidableEq I]

private theorem linear_zero (f : (I→ℝ)→ℝ) (hf : NormDiff28.linear f) : f 0=0 := by
  have h := hf 0 0 1
  simp at h
  change f 0 = f 0+f 0 at h
  linarith

noncomputable def toCLM (f : (I→ℝ)→ℝ) (hf : NormDiff28.linear f) : (I→ℝ)→L[ℝ]ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := f
      map_add' := by
        intro v w
        have h := hf v w 1
        simpa using h
      map_smul' := by
        intro t x
        have h := hf 0 x t
        simpa [linear_zero f hf] using h }

theorem clm_value (f : (I→ℝ)→ℝ) (hf : NormDiff28.linear f) (v : I→ℝ) :
    toCLM f hf v=f v := rfl

theorem pi_box_of_norm (v : I→ℝ) : NormDiff28.box v ‖v‖ := by
  intro i
  have h := norm_le_pi_norm v i
  rw [Real.norm_eq_abs] at h
  exact abs_le.mp h

theorem old_D_gives_actual_frechet (F L : (I→ℝ)→ℝ) (x : I→ℝ) (h : NormDiff28.D F x L) :
    HasFDerivAt F (toCLM L h.lin) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro e he
  obtain ⟨d,hd,hb⟩ := h.frechet e he
  rw [Metric.eventually_nhds_iff]
  refine ⟨d,hd,?_⟩
  intro v hv
  have hsmall : ‖v‖<d := by simpa [dist_zero_right] using hv
  by_cases h0 : ‖v‖=0
  · have hv0 : v=0 := norm_eq_zero.mp h0
    subst v
    simp
  · have hp : 0<‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hh := hb v ‖v‖ hp hsmall (pi_box_of_norm v)
    change -(e*‖v‖)<F (x+v)-F x-L v ∧ F (x+v)-F x-L v<e*‖v‖ at hh
    rw [Real.norm_eq_abs,clm_value]
    exact (abs_lt.mpr hh).le

theorem real_dot_old_equal (xs : List I) (x y : I→ℝ) :
    NormDiff28.dot xs x y=GainCheck29.dot xs x y := by
  induction xs with
  | nil => rfl
  | cons i is ih => simp [NormDiff28.dot,GainCheck29.dot,ih]

theorem real_dot_full (xs : List I) (nd : xs.Nodup) (full : ∀ i,i∈xs) (x y : I→ℝ) :
    NormDiff28.dot xs x y=∑ i,x i*y i := by rw [real_dot_old_equal,ActualGain65.old_dot_full xs nd full]

theorem real_dot_self_nonneg (xs : List I) (x : I→ℝ) : 0≤NormDiff28.dot xs x x := by
  induction xs with
  | nil => simp [NormDiff28.dot]
  | cons i is ih => simp only [NormDiff28.dot]; exact add_nonneg (mul_self_nonneg _) ih

noncomputable def radius (xs : List I) (w eps : ℝ) (hw : 0≤w) (he : 0≤eps) :
    NormDiff28.Radius xs w eps where
  val := fun y=>Real.sqrt (eps+w*NormDiff28.dot xs y y)
  nonneg := fun _=>Real.sqrt_nonneg _
  square := fun y=>by
    have hh : 0≤eps+w*NormDiff28.dot xs y y := add_nonneg he (mul_nonneg hw (real_dot_self_nonneg xs y))
    simpa [pow_two] using Real.sq_sqrt hh

noncomputable def projection (P : (I→ℝ)→L[ℝ](I→ℝ)) : NormDiff28.Projection I ℝ where
  run := P
  row := by
    intro i v w t
    change P (v+t•w) i=P v i+t*P w i
    rw [map_add,map_smul]
    rfl
  cost := ‖P‖+1
  positive := by positivity
  size := by
    intro h p hp hb i
    have hn : ‖h‖≤p := (pi_norm_le_iff_of_nonneg hp.le).2 (fun j=>by
      rw [Real.norm_eq_abs]; exact abs_le.mpr (hb j))
    have hq := (P.le_opNorm h).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
    have hi := (norm_le_pi_norm (P h) i).trans hq
    rw [Real.norm_eq_abs] at hi
    apply abs_le.mp
    exact hi.trans (by nlinarith)

noncomputable def normal (xs : List I) (w eps : ℝ) (hw : 0≤w) (he : 0≤eps)
    (P : (I→ℝ)→L[ℝ](I→ℝ)) (g b : I→ℝ) (x : I→ℝ) : I→ℝ :=
  fun i=>g i*NormDiff28.norm (radius xs w eps hw he) i (P x)+b i

noncomputable def jacAct (xs : List I) (w eps : ℝ) (hw : 0≤w) (he : 0≤eps)
    (P : (I→ℝ)→L[ℝ](I→ℝ)) (g : I→ℝ) (x k : I→ℝ) : I→ℝ :=
  fun i=>g i*NormDiff28.jac (radius xs w eps hw he) i (P x) (P k)

noncomputable def hessAct (xs : List I) (w eps : ℝ) (hw : 0≤w) (he : 0≤eps)
    (P : (I→ℝ)→L[ℝ](I→ℝ)) (g : I→ℝ) (x k h : I→ℝ) : I→ℝ :=
  fun i=>g i*NormDiff28.mixed (radius xs w eps hw he) i (P x) (P k) (P h)

theorem first_actual_frechet (xs : List I) (w eps : ℝ) (hw : 0≤w) (he : 0≤eps)
    (P : (I→ℝ)→L[ℝ](I→ℝ)) (g b x : I→ℝ)
    (hp : 0<(radius xs w eps hw he).val (P x)) :
    ∃ J : (I→ℝ)→L[ℝ](I→ℝ), HasFDerivAt (normal xs w eps hw he P g b) J x ∧
      ∀ h, J h=jacAct xs w eps hw he P g x h := by
  let s := radius xs w eps hw he
  let pr := projection P
  have d (i : I) := (NormDiff28.normalized s pr hp i (g i) (b i) (0:I→ℝ)).1
  let K (i : I) := toCLM (fun h=>g i*NormDiff28.jac s i (P x) (P h)) (d i).lin
  refine ⟨ContinuousLinearMap.pi K,?_,?_⟩
  · exact hasFDerivAt_pi.2 (fun i=>old_D_gives_actual_frechet _ _ _ (d i))
  · intro h; funext i; rfl

theorem second_direction_actual_frechet (xs : List I) (w eps : ℝ) (hw : 0≤w) (he : 0≤eps)
    (P : (I→ℝ)→L[ℝ](I→ℝ)) (g x k : I→ℝ)
    (hp : 0<(radius xs w eps hw he).val (P x)) :
    ∃ H : (I→ℝ)→L[ℝ](I→ℝ), HasFDerivAt (fun y=>jacAct xs w eps hw he P g y k) H x ∧
      ∀ h,H h=hessAct xs w eps hw he P g x k h := by
  let s := radius xs w eps hw he
  let pr := projection P
  have d (i : I) := (NormDiff28.normalized s pr hp i (g i) 0 k).2
  let K (i : I) := toCLM (fun h=>g i*NormDiff28.mixed s i (P x) (P k) (P h)) (d i).lin
  refine ⟨ContinuousLinearMap.pi K,?_,?_⟩
  · exact hasFDerivAt_pi.2 (fun i=>old_D_gives_actual_frechet _ _ _ (d i))
  · intro h; funext i; rfl

theorem radius_positive_neighborhood (xs : List I) (w eps : ℝ) (hw : 0≤w) (he : 0≤eps)
    (P : (I→ℝ)→L[ℝ](I→ℝ)) (x : I→ℝ)
    (hp : 0<(radius xs w eps hw he).val (P x)) :
    ∀ᶠ y in nhds x, 0<(radius xs w eps hw he).val (P y) := by
  have d := NormDiff28.pullD (projection P) (NormDiff28.radiusD (radius xs w eps hw he) hp)
  obtain ⟨m,hm,d,hd,hh⟩ := NormDiff28.stays d hp
  rw [Metric.eventually_nhds_iff]
  refine ⟨d,hd,?_⟩
  intro y hy
  by_cases hz : y=x
  · simpa [hz] using hp
  · let v := y-x
    have hn : 0<‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    have hl : ‖v‖<d := by simpa [v,dist_eq_norm] using hy
    have hh' := hh v ‖v‖ hn hl (pi_box_of_norm v)
    have hv : NormDiff28.shift x v=y := by funext i; simp [NormDiff28.shift,v]
    change m≤(radius xs w eps hw he).val (P (NormDiff28.shift x v)) at hh'
    rw [hv] at hh'
    exact hm.trans_le hh'

theorem full_jacobian_differentiable (xs : List I) (w eps : ℝ) (hw : 0≤w) (he : 0≤eps)
    (P : (I→ℝ)→L[ℝ](I→ℝ)) (g b x : I→ℝ)
    (hp : 0<(radius xs w eps hw he).val (P x)) :
    ∃ H : (I→ℝ)→L[ℝ](I→I→ℝ),
      HasFDerivAt (fun y j=> (fderiv ℝ (normal xs w eps hw he P g b) y) (GainCheck29.unitVec j)) H x ∧
      ∀ h j, H h j=hessAct xs w eps hw he P g x (GainCheck29.unitVec j) h := by
  choose D hD hval using fun j : I=>second_direction_actual_frechet xs w eps hw he P g x (GainCheck29.unitVec j) hp
  have hh := hasFDerivAt_pi.2 hD
  refine ⟨ContinuousLinearMap.pi D,?_,?_⟩
  · apply hh.congr_of_eventuallyEq
    filter_upwards [radius_positive_neighborhood xs w eps hw he P x hp] with y hy
    obtain ⟨J,hJ,hvalJ⟩ := first_actual_frechet xs w eps hw he P g b y hy
    funext j
    rw [hJ.fderiv,hvalJ]
  · intro h j
    exact hval j h

end Frechet65
