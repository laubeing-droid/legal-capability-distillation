import PathTaylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Prod

open Set MeasureTheory Filter intervalIntegral
namespace ACPathBounds
noncomputable section

/-- The lower/upper slope functions are integrated along the actual absolutely
continuous path. Bounds are a.e. with respect to the one-dimensional restricted
measure, not merely the ambient multidimensional measure. -/
theorem AC_integrated_slope (g lo hi : ℝ→ℝ) (a b : ℝ) (hab : a≤b)
    (hf : AbsolutelyContinuousOnInterval g a b)
    (hl : IntervalIntegrable lo volume a b) (hh : IntervalIntegrable hi volume a b)
    (hbound : ∀ᵐ t ∂(volume.restrict (Icc a b)), lo t≤deriv g t ∧ deriv g t≤hi t) :
    (∫ t in a..b, lo t) ≤ g b-g a ∧ g b-g a ≤ (∫ t in a..b, hi t) := by
  have hg := hf.intervalIntegrable_deriv
  have hlow : lo ≤ᵐ[volume.restrict (Icc a b)] deriv g := hbound.mono (fun _ h => h.1)
  have hhigh : deriv g ≤ᵐ[volume.restrict (Icc a b)] hi := hbound.mono (fun _ h => h.2)
  have ht1 := intervalIntegral.integral_mono_ae_restrict hab hl hg hlow
  have ht2 := intervalIntegral.integral_mono_ae_restrict hab hg hh hhigh
  rw [hf.integral_deriv_eq_sub] at ht1 ht2
  exact ⟨ht1,ht2⟩

theorem AC_constant_slope (g : ℝ→ℝ) (a b l u : ℝ) (hab : a≤b)
    (hf : AbsolutelyContinuousOnInterval g a b)
    (hbound : ∀ᵐ t ∂(volume.restrict (Icc a b)), l≤deriv g t ∧ deriv g t≤u) :
    l*(b-a)≤g b-g a ∧ g b-g a≤u*(b-a) := by
  have he := AC_integrated_slope g (fun _=>l) (fun _=>u) a b hab hf
    intervalIntegrable_const intervalIntegrable_const hbound
  simpa [intervalIntegral.integral_const,smul_eq_mul,mul_comm] using he

/-- A possibly non-smooth multivariable calculation may use a directional
expression q only if it agrees with the derivative on this specific path.
The agreement is established by a valid a.e. path chain derivative condition. -/
theorem AC_chain_slope (g q : ℝ→ℝ) (a b l u : ℝ) (hab : a≤b)
    (hf : AbsolutelyContinuousOnInterval g a b)
    (hchain : ∀ᵐ t ∂(volume.restrict (Icc a b)),HasDerivAt g (q t) t)
    (hbound : ∀ᵐ t ∂(volume.restrict (Icc a b)), l≤q t ∧ q t≤u) :
    l*(b-a)≤g b-g a ∧ g b-g a≤u*(b-a) := by
  apply AC_constant_slope g a b l u hab hf
  filter_upwards [hchain,hbound] with t hd hb
  rwa [hd.deriv]

/-- Bounds on the incremental deviation from a common declared slope;
no assumption of independent errors or separate directions. -/
theorem AC_directional_remainder (g q : ℝ→ℝ) (a b c ρ : ℝ)
    (hab : a≤b) (hρ : 0≤ρ)
    (hf : AbsolutelyContinuousOnInterval g a b)
    (hchain : ∀ᵐ t ∂(volume.restrict (Icc a b)),HasDerivAt g (q t) t)
    (hbound : ∀ᵐ t ∂(volume.restrict (Icc a b)), |q t-c|≤ρ) :
    |g b-g a-c*(b-a)|≤ρ*(b-a) := by
  have hh : ∀ᵐ t ∂(volume.restrict (Icc a b)), c-ρ≤q t ∧ q t≤c+ρ := by
    filter_upwards [hbound] with t ht
    obtain ⟨h1,h2⟩ := abs_le.mp ht
    constructor <;> linarith
  obtain ⟨h1,h2⟩ := AC_chain_slope g q a b (c-ρ) (c+ρ) hab hf hchain hh
  rw [abs_le]
  constructor <;> nlinarith

/-- An ambient almost-everywhere description cannot be arbitrarily restricted
to a chosen line. Even for the smooth coordinate projection f(x,y)=x,
a representative of its first derivative may differ on the null line y=0. -/
def badRep (p : ℝ×ℝ) : ℝ := if p.2=0 then 0 else 1

theorem off_line_ae :
    ∀ᵐ p : ℝ×ℝ ∂((volume : Measure ℝ).prod (volume : Measure ℝ)),p.2≠0 := by
  have hmeas : MeasurableSet {p : ℝ×ℝ | p.2≠0} :=
    (measurable_snd (measurableSet_singleton (0:ℝ))).compl
  apply (Measure.ae_prod_iff_ae_ae hmeas).mpr
  exact Filter.Eventually.of_forall (fun _ : ℝ => (volume : Measure ℝ).ae_ne (0:ℝ))

theorem ambient_rep_correct :
    ∀ᵐ p : ℝ×ℝ ∂((volume : Measure ℝ).prod (volume : Measure ℝ)),badRep p = 1 := by
  filter_upwards [off_line_ae] with p hp
  simp [badRep,hp]

theorem actual_partial_ambient_ae :
    ∀ᵐ p : ℝ×ℝ ∂((volume : Measure ℝ).prod (volume : Measure ℝ)),
      HasDerivAt (fun x : ℝ => (x,p.2).1) (badRep p) p.1 := by
  filter_upwards [ambient_rep_correct] with p hp
  rw [hp]
  exact hasDerivAt_id p.1

theorem line_rep_wrong (t : ℝ) :
    badRep (t,0)=0 ∧ deriv (fun x : ℝ => (x,(0:ℝ)).1) t = 1 := by
  simp [badRep]

theorem false_line_substitution :
    (∀ t:ℝ, badRep (t,0)=0) ∧
    ((fun x : ℝ => (x,(0:ℝ)).1) 1 - (fun x : ℝ => (x,(0:ℝ)).1) 0 ≠ ∫ t in (0:ℝ)..1, badRep (t,0)) := by
  constructor
  · intro t; simp [badRep]
  · norm_num [badRep]

end
end ACPathBounds
