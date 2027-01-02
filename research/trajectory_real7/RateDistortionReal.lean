import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open scoped BigOperators
open Set
namespace RateDistortionReal

noncomputable def φ (x : ℝ) : ℝ := x*Real.log x
noncomputable def perspective (a c : ℝ) : ℝ := c*φ (a/c)

theorem zero_log_zero : φ 0=0 := by simp [φ]
theorem phi_continuous : Continuous φ := Real.continuous_mul_log

theorem perspective_scale (a c t : ℝ) : perspective (t*a) (t*c)=t*perspective a c := by
  by_cases ht : t=0
  · simp [ht,perspective,φ]
  · by_cases hc : c=0
    · simp [hc,perspective,φ]
    · have he : (t*a)/(t*c)=a/c := by field_simp
      rw [perspective,perspective,he]
      ring

theorem perspective_entropy (a c : ℝ) (ha : 0≤a) (hac : a≤c) :
    perspective a c = φ a-a*Real.log c := by
  by_cases h0:a=0
  · simp [h0,perspective,φ]
  · have hc : c≠0 := ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne ha (Ne.symm h0)) hac)
    unfold perspective φ
    rw [Real.log_div h0 hc]
    have he : c*(a/c)=a := by field_simp
    rw [←mul_assoc,he]
    ring

theorem perspective_convex (a b c d α β : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hac : a≤c) (hbd : b≤d)
    (hα : 0≤α) (hβ : 0≤β) (hs : α+β=1) :
    perspective (α*a+β*b) (α*c+β*d) ≤ α*perspective a c+β*perspective b d := by
  by_cases hc : c=0
  · have ha0 : a=0 := by linarith
    simp [hc,ha0,perspective,φ]
    change perspective (β*b) (β*d) ≤ β*perspective b d
    rw [perspective_scale]
  · by_cases hd : d=0
    · have hb0 : b=0 := by linarith
      simp [hd,hb0,perspective,φ]
      change perspective (α*a) (α*c) ≤ α*perspective a c
      rw [perspective_scale]
    · have hcpos : 0<c := lt_of_le_of_ne (ha.trans hac) (Ne.symm hc)
      have hdpos : 0<d := lt_of_le_of_ne (hb.trans hbd) (Ne.symm hd)
      let z := α*c+β*d
      have hz : 0<z := by
        by_cases h0 : α=0
        · have h1 : β=1 := by linarith
          simp [z,h0,h1,hdpos]
        · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hα (Ne.symm h0)) hcpos) (mul_nonneg hβ hdpos.le)
      let u := α*c/z
      let v := β*d/z
      have hu : 0≤u := div_nonneg (mul_nonneg hα hcpos.le) hz.le
      have hv : 0≤v := div_nonneg (mul_nonneg hβ hdpos.le) hz.le
      have huv : u+v=1 := by
        unfold u v
        rw [←add_div]
        exact div_self hz.ne'
      have hcv := Real.convexOn_mul_log.2 (show a/c∈Ici (0:ℝ) by exact div_nonneg ha hcpos.le)
        (show b/d∈Ici (0:ℝ) by exact div_nonneg hb hdpos.le) hu hv huv
      change φ (u*(a/c)+v*(b/d))≤u*φ (a/c)+v*φ (b/d) at hcv
      have heq : u*(a/c)+v*(b/d)=(α*a+β*b)/z := by
        unfold u v; field_simp
      rw [heq] at hcv
      have hm := mul_le_mul_of_nonneg_left hcv hz.le
      change perspective (α*a+β*b) z≤_ 
      unfold perspective
      have h1 : z*u=α*c := by unfold u; field_simp
      have h2 : z*v=β*d := by unfold v; field_simp
      rw [mul_add,←mul_assoc,h1,←mul_assoc,h2] at hm
      simpa [mul_assoc] using hm

variable {S X Y : Type} [Fintype S] [Fintype X] [Fintype Y]

abbrev Joint (S X Y : Type) := S×X×Y→ℝ

noncomputable def rowMass (j : Joint S X Y) (s : S) (x : X) := ∑ y, j (s,x,y)
noncomputable def colMass (j : Joint S X Y) (s : S) (y : Y) := ∑ x, j (s,x,y)
noncomputable def contextMass (p : S→X→ℝ) (s : S) := ∑ x,p s x

noncomputable def constRate (p : S→X→ℝ) : ℝ :=
  (∑ s, φ (contextMass p s))-(∑ s, ∑ x, φ (p s x))

-- This is conditional mutual information of the joint distribution with
-- fixed source/context marginal p, in nats; 0 log 0 = 0.
noncomputable def rate (p : S→X→ℝ) (j : Joint S X Y) : ℝ :=
  constRate p + ∑ s, ∑ y, ((∑ x, φ (j (s,x,y)))-φ (colMass j s y))

noncomputable def distortion (loss : S→X→Y→ℝ) (j : Joint S X Y) : ℝ :=
  ∑ s, ∑ x, ∑ y, j (s,x,y)*loss s x y

def domain (p : S→X→ℝ) (allowed : S→X→Y→Bool) : Set (Joint S X Y) :=
  {j | (∀ i, j i∈Icc (0:ℝ) 1) ∧
      (∀ s x, rowMass j s x=p s x) ∧
      (∀ s x y, allowed s x y=false →  j (s,x,y)=0)}

def feasible (p : S→X→ℝ) (allowed : S→X→Y→Bool) (loss : S→X→Y→ℝ) (D : ℝ) :
    Set (Joint S X Y) := domain p allowed ∩ {j | distortion loss j≤D}

theorem row_mass_continuous (s : S) (x : X) : Continuous (fun j : Joint S X Y=>rowMass j s x) :=
  continuous_finsetSum _ (fun y _=>continuous_apply (s,x,y))

theorem col_mass_continuous (s : S) (y : Y) : Continuous (fun j : Joint S X Y=>colMass j s y) :=
  continuous_finsetSum _ (fun x _=>continuous_apply (s,x,y))

theorem rate_continuous (p : S→X→ℝ) : Continuous (rate (Y:=Y) p) := by
  unfold rate
  apply continuous_const.add
  exact continuous_finsetSum _ (fun s _=>continuous_finsetSum _ (fun y _=>
    (continuous_finsetSum _ (fun x _=>phi_continuous.comp (continuous_apply (s,x,y)))).sub
      (phi_continuous.comp (col_mass_continuous s y))))

theorem distortion_continuous (loss : S→X→Y→ℝ) : Continuous (distortion loss) :=
  continuous_finsetSum _ (fun s _=>continuous_finsetSum _ (fun x _=>continuous_finsetSum _
    (fun y _=>(continuous_apply (s,x,y)).mul continuous_const)))

theorem domain_compact (p : S→X→ℝ) (allowed : S→X→Y→Bool) : IsCompact (domain p allowed) := by
  have hb : IsCompact {j : Joint S X Y | ∀ i,j i∈Icc (0:ℝ) 1} :=
    isCompact_pi_infinite (fun _=>isCompact_Icc)
  have hr : IsClosed {j : Joint S X Y | ∀ s x,rowMass j s x=p s x} := by
    rw [show {j : Joint S X Y | ∀ s x,rowMass j s x=p s x} = ⋂ s, ⋂ x, {j | rowMass j s x=p s x} by ext j; simp]
    exact isClosed_iInter (fun s=>isClosed_iInter (fun x=>isClosed_eq (row_mass_continuous s x) continuous_const))
  have ha : IsClosed {j : Joint S X Y | ∀ s x y, allowed s x y=false → j (s,x,y)=0} := by
    rw [show {j : Joint S X Y | ∀ s x y, allowed s x y=false → j (s,x,y)=0} =
      ⋂ s,⋂ x,⋂ y,⋂ _ : allowed s x y=false, {j | j (s,x,y)=0} by ext j; simp]
    exact isClosed_iInter (fun s=>isClosed_iInter (fun x=>isClosed_iInter (fun y=>isClosed_iInter
      (fun _=>isClosed_eq (continuous_apply (s,x,y)) continuous_const))))
  exact hb.inter_right (hr.inter ha)

theorem feasible_compact (p : S→X→ℝ) (allowed : S→X→Y→Bool) (loss : S→X→Y→ℝ) (D : ℝ) :
    IsCompact (feasible p allowed loss D) :=
  (domain_compact p allowed).inter_right (isClosed_le (distortion_continuous loss) continuous_const)

theorem finite_rate_min_exists (p : S→X→ℝ) (allowed : S→X→Y→Bool)
    (loss : S→X→Y→ℝ) (D : ℝ) (hn : (feasible p allowed loss D).Nonempty) :
    ∃ j∈feasible p allowed loss D, ∀ k∈feasible p allowed loss D, rate p j≤rate p k :=
  (feasible_compact p allowed loss D).exists_isMinOn hn (rate_continuous p).continuousOn

theorem mean_margins (p : S→X→ℝ) (allowed : S→X→Y→Bool)
    (j k : Joint S X Y) (hj : j∈domain p allowed) (hk : k∈domain p allowed)
    (α β : ℝ) (ha:0≤α) (hb:0≤β) (hab:α+β=1) :
    (fun i=>α*j i+β*k i)∈domain p allowed := by
  refine ⟨?_,?_,?_⟩
  · intro i
    have hj' := hj.1 i
    have hk' := hk.1 i
    refine ⟨add_nonneg (mul_nonneg ha hj'.1) (mul_nonneg hb hk'.1),?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hj'.2 ha,mul_le_mul_of_nonneg_left hk'.2 hb]
  · intro s x
    simp only [rowMass,Finset.sum_add_distrib,←Finset.mul_sum]
    change α*rowMass j s x+β*rowMass k s x=p s x
    rw [hj.2.1 s x,hk.2.1 s x]
    rw [←add_mul,hab,one_mul]
  · intro s x y h
    simp [hj.2.2 s x y h,hk.2.2 s x y h]

theorem dist_mean (loss : S→X→Y→ℝ) (j k : Joint S X Y) (α β : ℝ) :
    distortion loss (fun i=>α*j i+β*k i)=α*distortion loss j+β*distortion loss k := by
  unfold distortion
  simp only [add_mul,mul_assoc,Finset.sum_add_distrib,←Finset.mul_sum]

theorem col_mean (j k : Joint S X Y) (α β : ℝ) (s : S) (y : Y) :
    colMass (fun i=>α*j i+β*k i) s y=α*colMass j s y+β*colMass k s y := by
  simp [colMass,Finset.sum_add_distrib,←Finset.mul_sum]

theorem cell_le_column (p : S→X→ℝ) (allowed : S→X→Y→Bool)
    (j : Joint S X Y) (hj : j∈domain p allowed) (s : S) (x : X) (y : Y) :
    j (s,x,y)≤colMass j s y :=
  Finset.single_le_sum (fun z _=>(hj.1 (s,z,y)).1) (Finset.mem_univ x)

theorem column_perspectives (p : S→X→ℝ) (allowed : S→X→Y→Bool)
    (j : Joint S X Y) (hj : j∈domain p allowed) (s : S) (y : Y) :
    (∑ x, perspective (j (s,x,y)) (colMass j s y))=
      (∑ x,φ (j (s,x,y)))-φ (colMass j s y) := by
  rw [show (∑ x, perspective (j (s,x,y)) (colMass j s y)) =
    ∑ x, (φ (j (s,x,y))-j (s,x,y)*Real.log (colMass j s y)) from
    Finset.sum_congr rfl (fun x _=>perspective_entropy _ _ (hj.1 (s,x,y)).1 (cell_le_column p allowed j hj s x y))]
  rw [Finset.sum_sub_distrib,←Finset.sum_mul]
  rfl

theorem rate_convex_mix (p : S→X→ℝ) (allowed : S→X→Y→Bool) (j k : Joint S X Y)
    (hj : j∈domain p allowed) (hk : k∈domain p allowed) (α β : ℝ)
    (ha:0≤α) (hb:0≤β) (hab:α+β=1) :
    rate p (fun i=>α*j i+β*k i)≤α*rate p j+β*rate p k := by
  have hdomain := mean_margins p allowed j k hj hk α β ha hb hab
  have he : ∀ u∈domain p allowed, rate p u =
      constRate p+∑ s,∑ y,∑ x,perspective (u (s,x,y)) (colMass u s y) := by
    intro u hu
    unfold rate
    congr 1
    exact Finset.sum_congr rfl (fun s _=>Finset.sum_congr rfl (fun y _=>(column_perspectives p allowed u hu s y).symm))
  rw [he _ hdomain, he _ hj,he _ hk]
  have hsum :
      (∑ s,∑ y,∑ x,perspective (α*j (s,x,y)+β*k (s,x,y))
       (colMass (fun i=>α*j i+β*k i) s y))≤
      ∑ s,∑ y,∑ x,(α*perspective (j (s,x,y)) (colMass j s y)+β*perspective (k (s,x,y)) (colMass k s y)) := by
    apply Finset.sum_le_sum; intro s _
    apply Finset.sum_le_sum; intro y _
    apply Finset.sum_le_sum; intro x _
    rw [col_mean]
    exact perspective_convex _ _ _ _ _ _ (hj.1 _).1 (hk.1 _).1 (cell_le_column p allowed j hj s x y)
      (cell_le_column p allowed k hk s x y) ha hb hab
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hsum
  have hconst : α*constRate p+β*constRate p=constRate p := by rw [←add_mul,hab,one_mul]
  linarith

-- Weak dual and exact conditional certificate, for general feasible sets.
theorem weak_dual {A : Type} (K : Set A) (f d : A→ℝ) (D lam : ℝ)
    (hl : 0≤lam) (x : A) (_hxK : x∈K) (hx : d x≤D) :
    f x+lam*(d x-D)≤f x := by nlinarith [mul_nonpos_of_nonneg_of_nonpos hl (sub_nonpos.mpr hx)]

theorem exact_dual_certificate {A : Type} (K : Set A) (f d : A→ℝ) (D lam : ℝ) (x : A)
    (hxK : x∈K) (hD : d x≤D) (hlam : 0≤lam)
    (hmin : ∀ y∈K, f x+lam*(d x-D)≤f y+lam*(d y-D))
    (hcomp : lam*(d x-D)=0) :
    (∀ y∈K, d y≤D→f x≤f y) ∧
    (∀ mu≥0, ∀ b : ℝ, (∀ y∈K,b≤f y+mu*(d y-D))→b≤f x) := by
  constructor
  · intro y hy hdy
    have hh := hmin y hy
    rw [hcomp,add_zero] at hh
    exact hh.trans (weak_dual K f d D lam hlam y hy hdy)
  · intro mu hmu b hb
    exact (hb x hxK).trans (weak_dual K f d D mu hmu x hxK hD)


-- Elementary one-constraint Slater proof. The mixture certificate supplies
-- closure, convex objective, affine distortion. No dual equality is assumed.
def MixCertificate {A : Type} (K : Set A) (f dist : A→ℝ)
    (mix : A→A→ℝ→ℝ→A) : Prop :=
  ∀ x∈K, ∀ y∈K, ∀ a b : ℝ, 0≤a→0≤b→a+b=1→
    mix x y a b∈K ∧ dist (mix x y a b)=a*dist x+b*dist y ∧
      f (mix x y a b)≤a*f x+b*f y

theorem feasible_slope_order {A : Type} (K : Set A) (f dist : A→ℝ)
    (mix : A→A→ℝ→ℝ→A) (hMix : MixCertificate K f dist mix)
    (D fstar : ℝ) (hmin : ∀ x∈K, dist x≤D→fstar≤f x)
    (y z : A) (hyK:y∈K) (hzK:z∈K) (hy:dist y<D) (hz:D<dist z) :
    (fstar-f z)/(dist z-D)≤(f y-fstar)/(D-dist y) := by
  let t := dist z-dist y
  have ht : 0<t := by dsimp [t]; linarith
  let a := (dist z-D)/t
  let b := (D-dist y)/t
  have ha : 0≤a := div_nonneg (sub_nonneg.mpr hz.le) ht.le
  have hb : 0≤b := div_nonneg (sub_nonneg.mpr hy.le) ht.le
  have hab : a+b=1 := by
    unfold a b
    rw [←add_div]
    have e : dist z-D+(D-dist y)=t := by unfold t; ring
    rw [e,div_self ht.ne']
  have hd : a*dist y+b*dist z=D := by
    unfold a b
    field_simp [ht.ne']
    unfold t
    ring
  obtain ⟨hmK,hmD,hmf⟩ := hMix y hyK z hzK a b ha hb hab
  have hf := (hmin _ hmK (by rw [hmD,hd])).trans hmf
  have hm := mul_le_mul_of_nonneg_left hf ht.le
  have hta : t*a=dist z-D := by unfold a; field_simp
  have htb : t*b=D-dist y := by unfold b; field_simp
  rw [mul_add,←mul_assoc,hta,←mul_assoc,htb] at hm
  apply (div_le_div_iff₀ (sub_pos.mpr hz) (sub_pos.mpr hy)).2
  dsimp [t] at hm
  nlinarith

theorem strict_feasible_multiplier {A : Type} (K : Set A) (f dist : A→ℝ)
    (mix : A→A→ℝ→ℝ→A) (hMix : MixCertificate K f dist mix)
    (D : ℝ) (x y₀ : A) (hxK:x∈K) (hx:dist x≤D) (hyK:y₀∈K) (hy:dist y₀<D)
    (hmin : ∀ z∈K, dist z≤D→f x≤f z) :
    ∃ lam : ℝ, 0≤lam ∧ lam*(dist x-D)=0 ∧ ∀ z∈K,
      f x≤f z+lam*(dist z-D) := by
  by_cases hslack : dist x<D
  · refine ⟨0,le_refl _,by simp,?_⟩
    intro z hzK
    simp only [zero_mul,add_zero]
    by_cases hz : dist z≤D
    · exact hmin z hzK hz
    · have hh := feasible_slope_order K f dist mix hMix D (f x) hmin x z hxK hzK hslack (lt_of_not_ge hz)
      rw [sub_self,zero_div] at hh
      have hh' := (div_le_iff₀ (sub_pos.mpr (lt_of_not_ge hz))).1 hh
      exact sub_nonpos.mp (by simpa using hh')
  · have he : dist x=D := le_antisymm hx (le_of_not_gt hslack)
    let slopes : Set ℝ := {r | r=0 ∨ ∃ z∈K, D<dist z ∧ r=(f x-f z)/(dist z-D)}
    have hzero : 0∈slopes := Or.inl rfl
    have hupper (y : A) (hyK:y∈K) (hy:dist y<D) :
        ∀ r∈slopes, r≤(f y-f x)/(D-dist y) := by
      intro r hr
      rcases hr with rfl|⟨z,hzK,hz,rfl⟩
      · exact div_nonneg (sub_nonneg.mpr (hmin y hyK hy.le)) (sub_pos.mpr hy).le
      · exact feasible_slope_order K f dist mix hMix D (f x) hmin y z hyK hzK hy hz
    have hbd : BddAbove slopes := ⟨(f y₀-f x)/(D-dist y₀),hupper y₀ hyK hy⟩
    let lam := sSup slopes
    have hlam : 0≤lam := le_csSup hbd hzero
    refine ⟨lam,hlam,by rw [he,sub_self,mul_zero],?_⟩
    intro z hzK
    rcases lt_trichotomy (dist z) D with hz|hz|hz
    · have hu : lam≤(f z-f x)/(D-dist z) := csSup_le ⟨0,hzero⟩ (hupper z hzK hz)
      have hl := (le_div_iff₀ (sub_pos.mpr hz)).1 hu
      nlinarith
    · rw [hz,sub_self,mul_zero,add_zero]
      exact hmin z hzK (le_of_eq hz)
    · have hl : (f x-f z)/(dist z-D)≤lam := le_csSup hbd (Or.inr ⟨z,hzK,hz,rfl⟩)
      have ht := (div_le_iff₀ (sub_pos.mpr hz)).1 hl
      linarith

theorem conditional_rate_strict_dual (p : S→X→ℝ) (allowed : S→X→Y→Bool)
    (loss : S→X→Y→ℝ) (D : ℝ) (strict : Joint S X Y)
    (hs : strict∈domain p allowed) (hd : distortion loss strict<D) :
    ∃ j∈feasible p allowed loss D, ∃ lam : ℝ, 0≤lam ∧ lam*(distortion loss j-D)=0 ∧
      (∀ k∈domain p allowed, rate p j≤rate p k+lam*(distortion loss k-D)) ∧
      (∀ k∈feasible p allowed loss D, rate p j≤rate p k) := by
  obtain ⟨j,hj,hopt⟩ := finite_rate_min_exists p allowed loss D ⟨strict,hs,hd.le⟩
  let mix : Joint S X Y→Joint S X Y→ℝ→ℝ→Joint S X Y := fun j k a b i=>a*j i+b*k i
  have hMix : MixCertificate (domain p allowed) (rate p) (distortion loss) mix := by
    intro j hj k hk a b ha hb hab
    exact ⟨mean_margins p allowed j k hj hk a b ha hb hab,dist_mean loss j k a b,
      rate_convex_mix p allowed j k hj hk a b ha hb hab⟩
  obtain ⟨lam,hl,hc,hm⟩ := strict_feasible_multiplier _ _ _ mix hMix D j strict hj.1 hj.2 hs hd
    (fun k hk kd=>hopt k ⟨hk,kd⟩)
  exact ⟨j,hj,lam,hl,hc,hm,hopt⟩

-- State the no-gap result directly as equal, attained primal and dual lower
-- bound value. The same domain supplies all legitimate multipliers.
theorem conditional_rate_no_duality_gap (p : S→X→ℝ) (allowed : S→X→Y→Bool)
    (loss : S→X→Y→ℝ) (D : ℝ) (strict : Joint S X Y)
    (hs : strict∈domain p allowed) (hd : distortion loss strict<D) :
    ∃ j∈feasible p allowed loss D, IsLeast (rate p '' feasible p allowed loss D) (rate p j) ∧
      IsGreatest {b : ℝ | ∃ lam : ℝ, 0≤lam ∧ ∀ k∈domain p allowed,
        b≤rate p k+lam*(distortion loss k-D)} (rate p j) := by
  obtain ⟨j,hj,lam,hl,hc,hm,ho⟩ := conditional_rate_strict_dual p allowed loss D strict hs hd
  refine ⟨j,hj,⟨⟨j,hj,rfl⟩,?_⟩,⟨⟨lam,hl,hm⟩,?_⟩⟩
  · intro a ha
    obtain ⟨k,hk,rfl⟩ := ha
    exact ho k hk
  · intro a ha
    obtain ⟨mu,hu,hb⟩ := ha
    exact (hb j hj.1).trans (weak_dual _ _ _ D mu hu j hj.1 hj.2)

theorem zero_source_row_all_cells_zero (p : S→X→ℝ) (allowed : S→X→Y→Bool)
    (j : Joint S X Y) (hj : j∈domain p allowed) (s : S) (x : X) (hp : p s x=0) (y : Y) :
    j (s,x,y)=0 := by
  have hr := hj.2.1 s x
  rw [hp] at hr
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun z _=>(hj.1 (s,x,z)).1)).1 hr y (Finset.mem_univ y)

theorem all_outputs_forbidden_positive_source_infeasible (p : S→X→ℝ) (allowed : S→X→Y→Bool)
    (s : S) (x : X) (hp : 0<p s x) (ha : ∀ y,allowed s x y=false) :
    domain p allowed=∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  intro j hj
  have hr := hj.2.1 s x
  have hv : rowMass j s x=0 := Finset.sum_eq_zero (fun y _=>hj.2.2 s x y (ha y))
  linarith

theorem joint_total_mass (p : S→X→ℝ) (allowed : S→X→Y→Bool)
    (j : Joint S X Y) (hj : j∈domain p allowed) (hp : (∑ s,∑ x,p s x)=1) :
    (∑ s,∑ x,∑ y,j (s,x,y))=1 := by
  rw [←hp]
  exact Finset.sum_congr rfl (fun s _=>Finset.sum_congr rfl (fun x _=>hj.2.1 s x))

-- At the zero-distortion boundary of the uniform binary symmetric example,
-- finite multipliers cannot attain the dual, despite compact primal attainability.
noncomputable def binaryRate (e : ℝ) : ℝ := Real.log 2+φ e+φ (1-e)

theorem binary_boundary_no_finite_multiplier (lam : ℝ) (hl : 0≤lam) :
    ∃ e∈Icc (0:ℝ) 1, binaryRate e+lam*e<binaryRate 0 := by
  let e := Real.exp (-(lam+1))
  have hpos : 0<e := Real.exp_pos _
  have hlt : e<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hphi : φ (1-e)≤0 := by
    unfold φ
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (Real.log_nonpos (by linarith) (by linarith))
  have hloge : Real.log e=-(lam+1) := Real.log_exp _
  have h : φ e=e*(-(lam+1)) := by unfold φ; rw [hloge]
  refine ⟨e,⟨hpos.le,hlt.le⟩,?_⟩
  have hzero : binaryRate 0=Real.log 2 := by simp [binaryRate,φ]
  rw [hzero]
  unfold binaryRate
  rw [h]
  nlinarith

end RateDistortionReal
