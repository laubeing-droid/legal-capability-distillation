import RealChordBounds
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic

open Set
open scoped BigOperators
namespace RealGridEnclosure
open RealChordBounds

noncomputable def nearest (x : ℝ) : ℤ := ⌊x + 1/2⌋

theorem nearest_error (x : ℝ) : |(nearest x : ℝ)-x| ≤ 1/2 := by
  have h1 := Int.floor_le (x+1/2)
  have h2 := Int.lt_floor_add_one (x+1/2)
  change (nearest x : ℝ)≤x+1/2 at h1
  change x+1/2<(nearest x : ℝ)+1 at h2
  rw [abs_le]
  constructor <;> linarith

/-- Exact half-open inverse image, including the representable right endpoint
only up to half a cell. -/
theorem nearest_interval_iff (x : ℝ) (k l : ℤ) :
    k≤nearest x ∧ nearest x≤l ↔ (k:ℝ)-1/2≤x ∧ x<(l:ℝ)+1/2 := by
  unfold nearest
  rw [Int.le_floor,Int.floor_le_iff]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem scaled_projection_error (S x : ℝ) (hS : 0<S) :
    |(nearest (S*x) : ℝ)/S - x|≤1/(2*S) := by
  have he : (nearest (S*x) : ℝ)/S-x = ((nearest (S*x) : ℝ)-S*x)/S := by
    field_simp
  rw [he,abs_div,abs_of_pos hS]
  have hh := div_le_div_of_nonneg_right (nearest_error (S*x)) hS.le
  convert hh using 1 <;> ring

theorem node_rounding_bound (S f L U b : ℝ) (hS : 0<S)
    (hL : L≤f) (hU : f≤U) (hb : (U-L)/2≤b) :
    |(nearest (S*((L+U)/2)) : ℝ)/S - f|≤b+1/(2*S) := by
  have hm : |(L+U)/2-f|≤b := by
    rw [abs_le]
    constructor <;> linarith
  have hp := scaled_projection_error S ((L+U)/2) hS
  have he : (nearest (S*((L+U)/2)) : ℝ)/S-f =
      ((nearest (S*((L+U)/2)) : ℝ)/S-(L+U)/2)+((L+U)/2-f) := by ring
  rw [he]
  exact le_trans (abs_add_le _ _) (by linarith)

/-- The actual integer rounded interpolated numerator at a valid segment. -/
def segmentInt (d : ℕ) (y z : ℤ) (r : ℕ) : ℤ :=
  ((d:ℤ)*y+(z-y)*(r:ℤ)+(d/2:ℕ)) / (d:ℤ)

/-- The real floor and the Euclidean integer division with half-divisor agree;
this holds for negative numerators as well as positive ones. -/
theorem nearest_div_eq (n : ℤ) (d : ℕ) (hd : 0<d) :
    nearest ((n:ℝ)/(d:ℝ)) = (n+(d/2:ℕ))/(d:ℤ) := by
  let q : ℤ := (n+(d/2:ℕ))/(d:ℤ)
  have hdp : (0:ℤ)<d := by exact_mod_cast hd
  have hdr : (0:ℝ)<d := by exact_mod_cast hd
  have hlo : q*(d:ℤ) ≤ n+(d/2:ℕ) := (Int.le_ediv_iff_mul_le hdp).mp (by dsimp [q]; omega)
  have hup : n+(d/2:ℕ) < (q+1)*(d:ℤ) :=
    (Int.ediv_lt_iff_lt_mul hdp).mp (by dsimp [q]; omega)
  have halflo : 2*(d/2)≤d := by omega
  have halfhi : d≤2*(d/2)+1 := by omega
  have halflo' : (2:ℝ)*((d/2:ℕ):ℝ)≤(d:ℝ) := by exact_mod_cast halflo
  have halfhi' : (d:ℝ)≤(2:ℝ)*((d/2:ℕ):ℝ)+1 := by exact_mod_cast halfhi
  have hloreal : (q:ℝ)*(d:ℝ) ≤ (n:ℝ)+((d/2:ℕ):ℝ) := by
    have hh : ((q*(d:ℤ):ℤ):ℝ) ≤ ((n+(d/2:ℕ):ℤ):ℝ) := by exact_mod_cast hlo
    push_cast at hh
    exact hh
  have hupInt : n+(d/2:ℕ) ≤ (q+1)*(d:ℤ)-1 := by omega
  have hupreal : (n:ℝ)+((d/2:ℕ):ℝ) ≤ ((q:ℝ)+1)*(d:ℝ)-1 := by
    have hh : ((n+(d/2:ℕ):ℤ):ℝ) ≤ (((q+1)*(d:ℤ)-1:ℤ):ℝ) := by exact_mod_cast hupInt
    push_cast at hh
    exact hh
  have h1 : (q:ℝ)*(d:ℝ) ≤ (n:ℝ)+(d:ℝ)/2 := by linarith
  have h2 : (n:ℝ)+(d:ℝ)/2 < ((q:ℝ)+1)*(d:ℝ) := by linarith
  have he : ((n:ℝ)+(d:ℝ)/2)/(d:ℝ) = (n:ℝ)/(d:ℝ)+1/2 := by
    field_simp
  have hql := (le_div_iff₀ hdr).mpr h1
  have hqu := (div_lt_iff₀ hdr).mpr h2
  rw [he] at hql hqu
  exact (Int.floor_eq_iff).mpr ⟨hql,hqu⟩

theorem segment_real_bridge (d r : ℕ) (y z : ℤ) (hd : 0<d) :
    segmentInt d y z r = nearest (mix (y:ℝ) (z:ℝ) ((r:ℝ)/(d:ℝ))) := by
  have hdn : (d:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have he : mix (y:ℝ) (z:ℝ) ((r:ℝ)/(d:ℝ)) =
      (((d:ℤ)*y+(z-y)*(r:ℤ):ℤ):ℝ)/(d:ℝ) := by
    unfold mix
    push_cast
    field_simp
    <;> ring
  rw [he,nearest_div_eq _ d hd]
  rfl

/-- From genuine endpoint enclosures and the actual rounded integer segment,
derive the full input error; alpha is the actual grid fraction. -/
theorem inverse_grid_error (f : ℝ → ℝ) (a b x S L η E : ℝ)
    (y z : ℤ) (d r : ℕ)
    (hd : 0<d) (hr : r≤d) (hS : 0<S) (hL : 0≤L)
    (ha : |(y:ℝ)/S-f a|≤η) (hb : |(z:ℝ)/S-f b|≤η)
    (hx : |mix a b ((r:ℝ)/(d:ℝ))-x|≤1/(2*S))
    (hl : |f (mix a b ((r:ℝ)/(d:ℝ)))-f x|≤L*|mix a b ((r:ℝ)/(d:ℝ))-x|)
    (hc : |f (mix a b ((r:ℝ)/(d:ℝ)))-chord f a b ((r:ℝ)/(d:ℝ))|≤E) :
    |(segmentInt d y z r : ℝ)/S - f x|≤η+E+1/(2*S)+L/(2*S) := by
  let t : ℝ := (r:ℝ)/(d:ℝ)
  have hdp : (0:ℝ)<d := by exact_mod_cast hd
  have ht0 : 0≤t := by unfold t; positivity
  have ht1 : t≤1 := (div_le_iff₀ hdp).mpr (by rw [one_mul]; exact_mod_cast hr)
  have hi := assembled_chord_error f a b t ((y:ℝ)/S) ((z:ℝ)/S) η E ht0 ht1 ha hb hc
  have hscale : mix ((y:ℝ)/S) ((z:ℝ)/S) t = mix (y:ℝ) (z:ℝ) t/S := by
    unfold mix
    ring
  rw [hscale] at hi
  have hR := nearest_error (mix (y:ℝ) (z:ℝ) t)
  have hdR := div_le_div_of_nonneg_right hR hS.le
  have heq : (nearest (mix (y:ℝ) (z:ℝ) t):ℝ)/S - mix (y:ℝ) (z:ℝ) t/S =
      ((nearest (mix (y:ℝ) (z:ℝ) t):ℝ)-mix (y:ℝ) (z:ℝ) t)/S := by ring
  have hR' : |(nearest (mix (y:ℝ) (z:ℝ) t):ℝ)/S - mix (y:ℝ) (z:ℝ) t/S|≤1/(2*S) := by
    rw [heq,abs_div,abs_of_pos hS]
    convert hdR using 1 <;> ring
  have hX := le_trans hl (mul_le_mul_of_nonneg_left hx hL)
  change |f (mix a b t)-f x|≤ L*(1/(2*S)) at hX
  have hxR : L*(1/(2*S))=L/(2*S) := by ring
  rw [hxR] at hX
  have he : (nearest (mix (y:ℝ) (z:ℝ) t):ℝ)/S-f x =
      ((nearest (mix (y:ℝ) (z:ℝ) t):ℝ)/S-mix (y:ℝ) (z:ℝ) t/S) +
      (mix (y:ℝ) (z:ℝ) t/S-f (mix a b t)) +
      (f (mix a b t)-f x) := by ring
  rw [segment_real_bridge d r y z hd]
  change |(nearest (mix (y:ℝ) (z:ℝ) t):ℝ)/S-f x|≤_
  rw [he]
  have hh := abs_add_le
      ((nearest (mix (y:ℝ) (z:ℝ) t):ℝ)/S-mix (y:ℝ) (z:ℝ) t/S +
        (mix (y:ℝ) (z:ℝ) t/S-f (mix a b t))) (f (mix a b t)-f x)
  have hh' := abs_add_le
      ((nearest (mix (y:ℝ) (z:ℝ) t):ℝ)/S-mix (y:ℝ) (z:ℝ) t/S)
      (mix (y:ℝ) (z:ℝ) t/S-f (mix a b t))
  linarith [hh,hh',hR',hi,hX]

theorem scaled_inverse_iff (S x : ℝ) (k l : ℤ) (hS : 0<S) :
    k≤nearest (S*x) ∧ nearest (S*x)≤l ↔
    ((k:ℝ)-1/2)/S≤x ∧ x<((l:ℝ)+1/2)/S := by
  rw [nearest_interval_iff,div_le_iff₀ hS,lt_div_iff₀ hS,mul_comm x S]

/-- Actual grid coordinates, not an assumed exact binary encoding of an
arbitrary real endpoint. -/
theorem segment_projection_point (S x : ℝ) (k : ℤ) (d r : ℕ) (hd : 0<d) (hS : 0<S)
    (hi : nearest (S*x)=k+(r:ℕ)) :
    |mix ((k:ℝ)/S) (((k:ℝ)+(d:ℝ))/S) ((r:ℝ)/(d:ℝ))-x|≤1/(2*S) := by
  have hdp : (d:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have he : mix ((k:ℝ)/S) (((k:ℝ)+(d:ℝ))/S) ((r:ℝ)/(d:ℝ)) = ((k:ℝ)+(r:ℝ))/S := by
    unfold mix
    field_simp
    <;> ring
  rw [he]
  have hh := scaled_projection_error S x hS
  rw [hi] at hh
  push_cast at hh
  exact hh

theorem grid_right_endpoint (S a b : ℝ) (k : ℤ) (m d : ℕ)
    (hS : 0<S) (ha : S*a=(k:ℝ)) (hd : S*(b-a)=(m:ℝ)*d) :
    ((k:ℝ)+(m:ℝ)*d)/S=b := by
  apply (div_eq_iff (ne_of_gt hS)).mpr
  linarith

end RealGridEnclosure
