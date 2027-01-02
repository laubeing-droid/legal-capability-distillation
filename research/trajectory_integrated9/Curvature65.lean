import Frechet65
import SecantJet
import Mathlib.Tactic.FinCases

open scoped BigOperators
namespace Curvature65
open ActualGain65 Frechet65
variable {I : Type} [Fintype I] [DecidableEq I]

theorem l2_nonneg (x : I→ℝ) : 0≤l2 x := norm_nonneg _
theorem l2_smul (a : ℝ) (x : I→ℝ) : l2 (a•x)= |a| * l2 x := by
  unfold l2
  rw [WithLp.toLp_smul,norm_smul,Real.norm_eq_abs]

theorem l2_zero (x : I→ℝ) (h : l2 x=0) : x=0 := by
  exact WithLp.toLp_injective 2 (by simpa [l2] using h)

theorem old_secant_dot (xs : List I) (x y : I→ℝ) :
    SecantJet.dot xs x y=NormDiff28.dot xs x y := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    simp only [SecantJet.dot,ProperFibres.total,List.map_cons,List.sum_cons,NormDiff28.dot]
    exact congrArg (x i*y i+·) ih

theorem old_secant_norm (xs : List I) (nd : xs.Nodup) (full : ∀ i,i∈xs) (x : I→ℝ) :
    SecantJet.norm2 xs x=l2 x^2 := by
  rw [SecantJet.norm2,old_secant_dot,real_dot_old_equal,old_dot_l2 xs nd full]

noncomputable def Q (xs : List I) (z u : I→ℝ) : I→ℝ :=
  let c:=SecantJet.dot xs u z
  SecantJet.comb u z (-2*c) (3*c*c-1)

theorem dimensionless_bound (xs : List I) (nd : xs.Nodup) (full : ∀ i,i∈xs)
    (z u : I→ℝ) (hz:l2 z^2≤1) (hu:l2 u=1) :
    l2 (Q xs z u)≤2/Real.sqrt 3 := by
  have hz' : SecantJet.norm2 xs z≤1 := by rwa [old_secant_norm xs nd full]
  have hu' : SecantJet.norm2 xs u=1 := by rw [old_secant_norm xs nd full,hu]; norm_num
  have h := SecantJet.curvature xs z u hz' hu'
  change 3*SecantJet.norm2 xs (Q xs z u)≤4 at h
  rw [old_secant_norm xs nd full] at h
  have hr : 0<Real.sqrt (3:ℝ) := by positivity
  have he : (2/Real.sqrt 3:ℝ)^2=4/3 := by
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
    norm_num
  apply (sq_le_sq₀ (l2_nonneg _) (by positivity)).mp
  rw [he]
  linarith

theorem dot_smul_both (xs : List I) (nd : xs.Nodup) (full : ∀ i,i∈xs) (x y : I→ℝ) (a b : ℝ) :
    NormDiff28.dot xs (a•x) (b•y)=a*b*NormDiff28.dot xs x y := by
  rw [real_dot_full xs nd full,real_dot_full xs nd full,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  change (a*x i)*(b*y i)=a*b*(x i*y i)
  ring

-- Scale the actual previously verified mixed derivative to the old dimensionless
-- curvature vector. This is the missing bridge, not a second squared algebra proof.
theorem actual_diagonal_scale (xs : List I) (nd : xs.Nodup) (full : ∀ i,i∈xs)
    (q eps : ℝ) (hq : 0<q) (s : NormDiff28.Radius xs (1/q^2) eps)
    (v a z u : I→ℝ) (t σ : ℝ) (ht:0<t) (hs:0<σ) (hσ:s.val v=σ)
    (hv:v=(q*σ)•z) (ha:a=t•u) (hu:l2 u=1) :
    (fun i=>NormDiff28.mixed s i v a a)=(t^2/(q*σ^2))•Q xs z u := by
  have h1 : NormDiff28.dot xs v a = q*σ*t*SecantJet.dot xs u z := by
    rw [hv,ha,dot_smul_both xs nd full,old_secant_dot,NormDiff28.dotSwap z u xs]
  have h2 : NormDiff28.dot xs a a=t*t := by
    rw [ha,dot_smul_both xs nd full,real_dot_old_equal,old_dot_l2 xs nd full,hu]; ring
  funext i
  have hvi : v i=q*σ*z i := congrFun hv i
  have hai : a i=t*u i := congrFun ha i
  unfold NormDiff28.mixed NormDiff28.dg NormDiff28.gain Q SecantJet.comb
  simp only [hσ,h1,h2,hvi,hai]
  change -(σ⁻¹*σ⁻¹*σ⁻¹)*(1/q^2*(q*σ*t*SecantJet.dot xs u z))*(t*u i)+
      -(σ⁻¹*σ⁻¹*σ⁻¹)*(1/q^2*(q*σ*t*SecantJet.dot xs u z))*(t*u i)+
      q*σ*z i*(3*σ⁻¹*σ⁻¹*σ⁻¹*σ⁻¹*σ⁻¹*(1/q^2*(q*σ*t*SecantJet.dot xs u z))*
      (1/q^2*(q*σ*t*SecantJet.dot xs u z))-σ⁻¹*σ⁻¹*σ⁻¹*(1/q^2*(t*t)))=
      (t^2/(q*σ^2))*(-2*SecantJet.dot xs u z*u i+(3*SecantJet.dot xs u z*SecantJet.dot xs u z-1)*z i)
  field_simp [hq.ne',hs.ne']
  <;> ring

theorem gain_diagonal_norm (g x : I→ℝ) (G : ℝ) (hG : 0≤G) (hg : ∀ i,|g i|≤G) :
    l2 (fun i=>g i*x i)≤G*l2 x := by
  apply (sq_le_sq₀ (l2_nonneg _) (mul_nonneg hG (l2_nonneg _))).mp
  rw [l2_sq,mul_pow,l2_sq,Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg (g i)) hG).2 (hg i)

theorem real_diagonal_curvature (xs : List I) (nd : xs.Nodup) (full : ∀ i,i∈xs)
    (q eps : ℝ) (hq : 0<q) (he : 0≤eps) (s : NormDiff28.Radius xs (1/q^2) eps)
    (v a g : I→ℝ) (G : ℝ) (hG : 0≤G) (hg:∀ i, |g i|≤G) (hp:0<s.val v) :
    l2 (fun i=>g i*NormDiff28.mixed s i v a a) ≤
      (2*G/(Real.sqrt 3*q*(s.val v)^2))*l2 a^2 := by
  let σ := s.val v
  by_cases h0 : l2 a=0
  · have ha := l2_zero a h0
    subst a
    have hzero : (fun i=>g i*NormDiff28.mixed s i v (0:I→ℝ) 0)=(0:I→ℝ) := by
      funext i
      simp [NormDiff28.mixed,NormDiff28.dg,real_dot_full xs nd full]
    rw [hzero,h0]
    simp [l2]
  · let t := l2 a
    have ht : 0<t := lt_of_le_of_ne (l2_nonneg a) (Ne.symm h0)
    let u := (1/t)•a
    let z := (1/(q*σ))•v
    have hqσ : 0<q*σ := mul_pos hq hp
    have hu : l2 u=1 := by
      unfold u
      rw [l2_smul,abs_of_pos (one_div_pos.mpr ht)]
      change 1/t*t=1; field_simp
    have ha : a=t•u := by
      unfold u; funext i
      change a i=t*((1/t)*a i)
      field_simp
    have hv : v=(q*σ)•z := by
      unfold z; funext i
      change v i=(q*σ)*((1/(q*σ))*v i)
      field_simp [hq.ne',show σ≠0 from hp.ne']
    have hz : l2 z^2≤1 := by
      have hr := s.square v
      change σ*σ=eps+(1/q^2)*NormDiff28.dot xs v v at hr
      rw [real_dot_old_equal,old_dot_l2 xs nd full] at hr
      unfold z
      rw [l2_smul,abs_of_pos (one_div_pos.mpr hqσ),mul_pow]
      have hden : (q*σ)^2>0 := by positivity
      rw [div_pow,one_pow,div_mul_eq_mul_div] 
      apply (div_le_iff₀ hden).2
      have hq2 : 0<q^2 := by positivity
      have hhr : q^2*(σ*σ)=q^2*eps+l2 v^2 := by
        field_simp [hq.ne'] at hr
        nlinarith
      nlinarith [mul_nonneg hq2.le he]
    have hscale := actual_diagonal_scale xs nd full q eps hq s v a z u t σ ht hp rfl hv ha hu
    have hqbound := dimensionless_bound xs nd full z u hz hu
    have hscoef : 0≤t^2/(q*σ^2) := by positivity
    calc
      _≤G*l2 (fun i=>NormDiff28.mixed s i v a a) := gain_diagonal_norm g _ G hG hg
      _=G*((t^2/(q*σ^2))*l2 (Q xs z u)) := by rw [hscale,l2_smul,abs_of_nonneg hscoef]
      _≤G*((t^2/(q*σ^2))*(2/Real.sqrt 3)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqbound hscoef) hG
      _=_ := by
        change G*(t^2/(q*σ^2)*(2/Real.sqrt 3))=2*G/(Real.sqrt 3*q*σ^2)*t^2
        have hs3 : Real.sqrt (3:ℝ)≠0 := by positivity
        field_simp [hq.ne',show σ≠0 from hp.ne',hs3]
        <;> ring

theorem orthogonal_projection_l2_contract (xs : List I) (nd : xs.Nodup) (full : ∀ i,i∈xs)
    (P : (I→ℝ)→L[ℝ](I→ℝ)) (hid : ∀ x,P (P x)=P x)
    (hsym : ∀ x y,NormDiff28.dot xs (P x) y=NormDiff28.dot xs x (P y)) (x : I→ℝ) :
    l2 (P x)≤l2 x := by
  have h0 := hsym x (P x)
  rw [hid] at h0
  rw [real_dot_full xs nd full,real_dot_full xs nd full] at h0
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (P x)
  rw [←h0,show (∑ i,P x i*P x i)=∑ i,(P x i)^2 by simp [pow_two],←l2_sq (P x),←l2_sq x] at hc
  by_cases h : l2 (P x)=0
  · rw [h]; exact l2_nonneg x
  · have hp:0<l2 (P x)^2 := sq_pos_of_ne_zero h
    apply (sq_le_sq₀ (l2_nonneg _) (l2_nonneg _)).mp
    have he : (l2 (P x)^2)*(l2 (P x)^2)≤l2 x^2*l2 (P x)^2 := by simpa [pow_two] using hc
    exact le_of_mul_le_mul_right he hp

theorem l2_parallelogram (x y : I→ℝ) :
    l2 (x+y)^2+l2 (x-y)^2=2*(l2 x^2+l2 y^2) := by
  simp only [l2_sq,Pi.add_apply,Pi.sub_apply,←Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _=>by ring)

-- Direct polarization of the actual mixed expression. The unchanged radius is
-- at the same base point v for all four terms.
theorem mixed_polarization (xs : List I) (nd : xs.Nodup) (full : ∀ i,i∈xs)
    (w eps : ℝ) (s : NormDiff28.Radius xs w eps) (v a b : I→ℝ) (i : I) :
    (4:ℝ)*NormDiff28.mixed s i v a b =
      NormDiff28.mixed s i v (a+b) (a+b)-NormDiff28.mixed s i v (a-b) (a-b) := by
  unfold NormDiff28.mixed NormDiff28.dg
  simp only [real_dot_full xs nd full,Pi.add_apply,Pi.sub_apply,mul_add,add_mul,mul_sub,sub_mul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have e : (∑ i,v i*b i)=(∑ i,b i*v i) := Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
  have e' : (∑ i,a i*b i)=(∑ i,b i*a i) := Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
  rw [←e']
  ring

-- Unit input directions plus orthogonal contraction give the identical bilinear
-- bound, not a factor-two loss. The diagonal bound is applied on h±k.
theorem bilinear_bound_unit (H : (I→ℝ)→(I→ℝ)→(I→ℝ)) (C : ℝ) (hC:0≤C)
    (hp : ∀ a b, H a b=(1/4:ℝ)•(H (a+b) (a+b)-H (a-b) (a-b)))
    (hd : ∀ h, l2 (H h h)≤C*l2 h^2) (a b : I→ℝ) (ha:l2 a=1) (hb:l2 b=1) :
    l2 (H a b)≤C := by
  have hsub : ∀ x y:I→ℝ, l2 (x-y)≤l2 x+l2 y := by
    intro x y
    unfold l2
    rw [WithLp.toLp_sub]
    exact norm_sub_le _ _
  have hpar := l2_parallelogram a b
  rw [ha,hb] at hpar
  have e : l2 (a+b)^2+l2 (a-b)^2=4 := by linarith
  calc
    _=(1/4:ℝ)*l2 (H (a+b) (a+b)-H (a-b) (a-b)) := by rw [hp,l2_smul,abs_of_pos (by norm_num : 0<(1/4:ℝ))]
    _≤(1/4:ℝ)*(l2 (H (a+b) (a+b))+l2 (H (a-b) (a-b))) := mul_le_mul_of_nonneg_left (hsub _ _) (by norm_num)
    _≤(1/4:ℝ)*(C*l2 (a+b)^2+C*l2 (a-b)^2) := mul_le_mul_of_nonneg_left (add_le_add (hd _) (hd _)) (by norm_num)
    _=C := by rw [←mul_add,e]; ring

-- Actual fixed orthogonal projection and gain applied to the verified Hessian.
theorem normalized_real_hessian_unit_bound (xs : List I) (nd : xs.Nodup) (full : ∀ i,i∈xs)
    (q eps : ℝ) (hq:0<q) (he:0≤eps) (hw:0≤(1/q^2:ℝ))
    (P : (I→ℝ)→L[ℝ](I→ℝ)) (hid:∀ x,P (P x)=P x)
    (hsym:∀ x y,NormDiff28.dot xs (P x) y=NormDiff28.dot xs x (P y))
    (g x : I→ℝ) (G:ℝ) (hG:0≤G) (hg:∀ i,|g i|≤G)
    (hp:0<(radius xs (1/q^2) eps hw he).val (P x)) (a b : I→ℝ) (ha:l2 a=1) (hb:l2 b=1) :
    l2 (hessAct xs (1/q^2) eps hw he P g x a b)≤
      2*G/(Real.sqrt 3*q*((radius xs (1/q^2) eps hw he).val (P x))^2) := by
  let s := radius xs (1/q^2) eps hw he
  let C := 2*G/(Real.sqrt 3*q*(s.val (P x))^2)
  let H := hessAct xs (1/q^2) eps hw he P g x
  have hc : 0≤C := by unfold C; positivity
  have hd (h : I→ℝ) : l2 (H h h)≤C*l2 h^2 := by
    have h1 := real_diagonal_curvature xs nd full q eps hq he s (P x) (P h) g G hG hg hp
    have h2 := orthogonal_projection_l2_contract xs nd full P hid hsym h
    have h3 := (sq_le_sq₀ (l2_nonneg _) (l2_nonneg _)).2 h2
    exact h1.trans (mul_le_mul_of_nonneg_left h3 hc)
  have hpolar : ∀ a b, H a b=(1/4:ℝ)•(H (a+b) (a+b)-H (a-b) (a-b)) := by
    intro a b
    funext i
    have hh := mixed_polarization xs nd full (1/q^2) eps s (P x) (P a) (P b) i
    change g i*NormDiff28.mixed s i (P x) (P a) (P b)=
        (1/4:ℝ)*(g i*NormDiff28.mixed s i (P x) (P (a+b)) (P (a+b))-
          g i*NormDiff28.mixed s i (P x) (P (a-b)) (P (a-b)))
    rw [map_add,map_sub]
    nlinarith [congrArg (g i*·) hh]
  exact bilinear_bound_unit H C hc hpolar hd a b ha hb

-- The sharp universal coefficient is attained by actual d=3, eps=2/3,
-- identity projection, x=h=e0 and all gains equal one.
def e0 (i : Fin 3) : ℝ := if i=0 then 1 else 0
def three : List (Fin 3) := [0,1,2]
noncomputable def demoRadius : NormDiff28.Radius three (1/3:ℝ) (2/3:ℝ) :=
  radius three (1/3) (2/3) (by norm_num) (by norm_num)

theorem sharp_actual_diagonal :
    demoRadius.val e0=1 ∧ l2 e0=1 ∧
      l2 (fun i=>NormDiff28.mixed demoRadius i e0 e0 e0)=2/3 := by
  have hdot : NormDiff28.dot three e0 e0=1 := by norm_num [three,e0,NormDiff28.dot] <;> decide
  have hr : demoRadius.val e0=1 := by
    unfold demoRadius radius; dsimp only; rw [hdot]; norm_num
  have hfull : ∀ i:Fin 3,i∈three := by intro i; fin_cases i <;> decide
  have hnorm : l2 e0=1 := by
    have hh := old_dot_l2 three (by decide) hfull e0
    rw [←real_dot_old_equal,hdot] at hh
    nlinarith [l2_nonneg e0]
  have he : (fun i=>NormDiff28.mixed demoRadius i e0 e0 e0)=(-2/3:ℝ)•e0 := by
    funext i
    unfold NormDiff28.mixed NormDiff28.dg NormDiff28.gain
    simp only [hr,hdot]
    change _=(-2/3:ℝ)*e0 i
    norm_num
    ring
  exact ⟨hr,hnorm,by rw [he,l2_smul,hnorm]; norm_num⟩

theorem sharp_coefficient_equals_actual :
    l2 (fun i=>NormDiff28.mixed demoRadius i e0 e0 e0)=
      2/(Real.sqrt 3*Real.sqrt 3*(demoRadius.val e0)^2)*l2 e0^2 := by
  obtain ⟨hr,hn,he⟩ := sharp_actual_diagonal
  rw [he,hr,hn]
  have h3 : Real.sqrt (3:ℝ)*Real.sqrt 3=3 := by simpa [pow_two] using Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  rw [h3]; norm_num

end Curvature65
