import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic

open Set
namespace RealChordBounds

def mix (a b t : ℝ) : ℝ := (1-t)*a+t*b

def chord (f : ℝ → ℝ) (a b t : ℝ) : ℝ := mix (f a) (f b) t

theorem mix_mem {a b t : ℝ} (hab : a≤b) (h0 : 0≤t) (h1 : t≤1) :
    mix a b t ∈ Icc a b := by
  constructor <;> unfold mix <;> nlinarith [mul_nonneg h0 (sub_nonneg.mpr hab),
    mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hab)]

/-- Explicit two-point Lipschitz interpolation error, sharp at the midpoint. -/
theorem lipschitz_chord (f : ℝ → ℝ) {a b t L : ℝ}
    (hab : a≤b) (ht0 : 0≤t) (ht1 : t≤1) (hL : 0≤L)
    (hl : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |f u - f v|≤L*|u-v|) :
    |f (mix a b t)-chord f a b t| ≤ L*(b-a)/2 := by
  let x := mix a b t
  have hx := mix_mem hab ht0 ht1
  have ha : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have hb : b ∈ Icc a b := ⟨hab,le_rfl⟩
  have hla := hl x hx a ha
  have hlb := hl x hx b hb
  rw [abs_of_nonneg (sub_nonneg.mpr hx.1)] at hla
  rw [abs_of_nonpos (sub_nonpos.mpr hx.2)] at hlb
  have hA := mul_le_mul_of_nonneg_left hla (sub_nonneg.mpr ht1)
  have hB := mul_le_mul_of_nonneg_left hlb ht0
  have htri := abs_add_le ((1-t)*(f x-f a)) (t*(f x-f b))
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht1),abs_of_nonneg ht0] at htri
  have hrewrite : f x-chord f a b t = (1-t)*(f x-f a)+t*(f x-f b) := by unfold chord mix; ring
  have hsum : (1-t)*(L*(x-a)) + t*(L* -(x-b)) = 2*L*(b-a)*(t*(1-t)) := by
    unfold x mix; ring
  have hp : t*(1-t)≤1/4 := by nlinarith [sq_nonneg (t-1/2)]
  have hnon : 0≤2*L*(b-a) := by positivity
  have hlast := mul_le_mul_of_nonneg_left hp hnon
  change |f x-chord f a b t| ≤ _
  rw [hrewrite]
  linarith

private theorem quad_deriv (M x : ℝ) :
    HasDerivAt (fun z : ℝ => M/2*z^2) (M*x) x := by
  convert ((hasDerivAt_id x).pow 2).const_mul (M/2) using 1 <;> simp only [id_eq] <;> ring

private theorem quad_dd (M x : ℝ) :
    HasDerivAt (fun z : ℝ => M*z) M x := by
  simpa using (hasDerivAt_id x).const_mul M

/-- Convexity on the interval follows from actual derivatives of the
quadratically modified function, not an assumed remainder bound. -/
theorem convexified (f f' f'' : ℝ → ℝ) (a b M : ℝ)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hM : ∀ x ∈ Icc a b, |f'' x|≤M) :
    ConvexOn ℝ (Icc a b) (fun z => f z+M/2*z^2) ∧
    ConvexOn ℝ (Icc a b) (fun z => M/2*z^2-f z) := by
  have hcont : ContinuousOn f (Icc a b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  constructor
  · apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b)
      (f' := fun z => f' z+M*z) (f'' := fun z => f'' z+M)
    · exact hcont.add (by fun_prop)
    · intro x hx
      exact ((hf x (interior_subset hx)).add (quad_deriv M x)).hasDerivWithinAt
    · intro x hx
      exact ((hf' x (interior_subset hx)).add (quad_dd M x)).hasDerivWithinAt
    · intro x hx
      have hh := abs_le.mp (hM x (interior_subset hx))
      linarith [hh.1]
  · apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b)
      (f' := fun z => M*z-f' z) (f'' := fun z => M-f'' z)
    · exact (by fun_prop : ContinuousOn (fun z : ℝ => M/2*z^2) (Icc a b)).sub hcont
    · intro x hx
      exact ((quad_deriv M x).sub (hf x (interior_subset hx))).hasDerivWithinAt
    · intro x hx
      exact ((quad_dd M x).sub (hf' x (interior_subset hx))).hasDerivWithinAt
    · intro x hx
      have hh := abs_le.mp (hM x (interior_subset hx))
      linarith [hh.2]

theorem curvature_chord_pointwise (f f' f'' : ℝ → ℝ) {a b t M : ℝ}
    (hab : a≤b) (ht0 : 0≤t) (ht1 : t≤1)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hM : ∀ x ∈ Icc a b, |f'' x|≤M) :
    |f (mix a b t)-chord f a b t|≤ M/2*t*(1-t)*(b-a)^2 := by
  obtain ⟨hplus,hminus⟩ := convexified f f' f'' a b M hf hf' hM
  have ha : a∈Icc a b := ⟨le_rfl,hab⟩
  have hb : b∈Icc a b := ⟨hab,le_rfl⟩
  have hh : (1-t)+t=1 := by ring
  have hnon : 0≤1-t := sub_nonneg.mpr ht1
  have h1 := hplus.2 ha hb hnon ht0 hh
  have h2 := hminus.2 ha hb hnon ht0 hh
  change f (mix a b t)+M/2*(mix a b t)^2 ≤
      (1-t)*(f a+M/2*a^2)+t*(f b+M/2*b^2) at h1
  change M/2*(mix a b t)^2-f (mix a b t) ≤
      (1-t)*(M/2*a^2-f a)+t*(M/2*b^2-f b) at h2
  have hid : M/2*((1-t)*a^2+t*b^2-(mix a b t)^2) =
      M/2*t*(1-t)*(b-a)^2 := by unfold mix; ring
  rw [abs_le]
  unfold chord mix at *
  constructor <;> linarith

theorem curvature_chord_uniform (f f' f'' : ℝ → ℝ) {a b t M : ℝ}
    (hab : a≤b) (ht0 : 0≤t) (ht1 : t≤1) (hM0 : 0≤M)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hM : ∀ x ∈ Icc a b, |f'' x|≤M) :
    |f (mix a b t)-chord f a b t|≤ M*(b-a)^2/8 := by
  have h := curvature_chord_pointwise f f' f'' hab ht0 ht1 hf hf' hM
  have hp : t*(1-t)≤1/4 := by nlinarith [sq_nonneg (t-1/2)]
  have hpos : 0≤M/2*(b-a)^2 := by positivity
  have ht := mul_le_mul_of_nonneg_left hp hpos
  calc
    _ ≤ M/2*t*(1-t)*(b-a)^2 := h
    _ ≤ M*(b-a)^2/8 := by linarith

/-- The continuous curvature bound really gives the discrete equal-grid
second difference, with coefficient 1 rather than a spurious factor 2. -/
theorem equal_grid_second_difference (f f' f'' : ℝ → ℝ) {x h M : ℝ}
    (hh : 0≤h) (hm : 0≤M)
    (hf : ∀ z ∈ Icc (x-h) (x+h), HasDerivAt f (f' z) z)
    (hf' : ∀ z ∈ Icc (x-h) (x+h), HasDerivAt f' (f'' z) z)
    (hM : ∀ z ∈ Icc (x-h) (x+h), |f'' z|≤M) :
    |f (x+h)-2*f x+f (x-h)|≤M*h^2 := by
  have hb : x-h≤x+h := by linarith
  have hbnd := curvature_chord_uniform f f' f'' (t:=1/2) hb (by norm_num) (by norm_num) hm hf hf' hM
  have he : mix (x-h) (x+h) (1/2) = x := by unfold mix; ring
  rw [he] at hbnd
  have he' : f (x+h)-2*f x+f (x-h) = -2*(f x-chord f (x-h) (x+h) (1/2)) := by
    unfold chord mix; ring
  rw [he',abs_mul]
  norm_num
  nlinarith

/-- Error of interpolation between certified node heights adds no factor m. -/
theorem node_error_mix (fa fb ya yb t η : ℝ)
    (ht0 : 0≤t) (ht1 : t≤1) (ha : |ya-fa|≤η) (hb : |yb-fb|≤η) :
    |mix ya yb t - mix fa fb t|≤η := by
  have he : mix ya yb t - mix fa fb t = (1-t)*(ya-fa)+t*(yb-fb) := by unfold mix; ring
  rw [he]
  have ht := abs_add_le ((1-t)*(ya-fa)) (t*(yb-fb))
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht1),abs_of_nonneg ht0] at ht
  have h1 := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht1)
  have h2 := mul_le_mul_of_nonneg_left hb ht0
  linarith

theorem assembled_chord_error (f : ℝ → ℝ) (a b t ya yb η E : ℝ)
    (ht0 : 0≤t) (ht1 : t≤1)
    (ha : |ya-f a|≤η) (hb : |yb-f b|≤η)
    (hc : |f (mix a b t)-chord f a b t|≤E) :
    |mix ya yb t-f (mix a b t)|≤η+E := by
  have hnodes := node_error_mix (f a) (f b) ya yb t η ht0 ht1 ha hb
  have hsym : |chord f a b t-f (mix a b t)|≤E := by rwa [abs_sub_comm]
  have he : mix ya yb t-f (mix a b t) =
      (mix ya yb t-chord f a b t)+(chord f a b t-f (mix a b t)) := by ring
  rw [he]
  have ht := abs_add_le (mix ya yb t-chord f a b t) (chord f a b t-f (mix a b t))
  exact le_trans ht (add_le_add hnodes hsym)

end RealChordBounds
