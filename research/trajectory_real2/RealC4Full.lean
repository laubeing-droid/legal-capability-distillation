import RealGridVariation

open Set
namespace RealC4Full
open RealChordBounds RealGridEnclosure RealGridVariation

/-- The true inclusive final node uses the preceding segment with remainder d. -/
def selectSegment (m d δ : ℕ) : ℕ × ℕ :=
  if δ=m*d then (m-1,d) else (δ/d,δ%d)

theorem selectSegment_correct (m d δ : ℕ) (hm : 0<m) (hd : 0<d) (hδ : δ≤m*d) :
    let j := (selectSegment m d δ).1
    let r := (selectSegment m d δ).2
    j<m ∧ r≤d ∧ δ=j*d+r := by
  by_cases he : δ=m*d
  · simp [selectSegment,he]
    have h1 : m-1<m := by omega
    have heq : m*d = (m-1)*d+d := by
      conv_lhs => rw [show m = (m-1)+1 by omega]
      rw [Nat.add_mul,Nat.one_mul]
    exact ⟨hm,heq⟩
  · simp only [selectSegment,he,if_false]
    have hl : δ<m*d := by omega
    have hj : δ/d<m := (Nat.div_lt_iff_lt_mul hd).mpr hl
    have hr := Nat.mod_lt δ hd
    have hs := Nat.div_add_mod δ d
    exact ⟨hj,hr.le,by simpa [Nat.mul_comm] using hs.symm⟩

noncomputable def index (S x : ℝ) (k : ℤ) : ℕ :=
  (nearest (S*x)-k).toNat

noncomputable def H (S : ℝ) (k : ℤ) (m d : ℕ) (y : ℕ→ℤ) (x : ℝ) : ℤ :=
  let jr := selectSegment m d (index S x k)
  segmentInt d (y jr.1) (y (jr.1+1)) jr.2

noncomputable def knot (S : ℝ) (k : ℤ) (d j : ℕ) : ℝ := ((k:ℝ)+(j:ℝ)*d)/S

theorem knot_succ (S : ℝ) (k : ℤ) (d j : ℕ) :
    knot S k d (j+1)=knot S k d j+(d:ℝ)/S := by
  unfold knot; push_cast; ring

theorem knot_mono {S : ℝ} {k : ℤ} {d j l : ℕ} (hS : 0<S) (hjl : j≤l) :
    knot S k d j≤knot S k d l := by
  have hcast : (j:ℝ)≤l := by exact_mod_cast hjl
  have hh := mul_le_mul_of_nonneg_right hcast (show (0:ℝ)≤d by positivity)
  unfold knot
  exact div_le_div_of_nonneg_right (by linarith) hS.le

theorem index_in_range (S x : ℝ) (k : ℤ) (m d : ℕ)
    (h0 : k≤nearest (S*x)) (h1 : nearest (S*x)≤k+(m*d:ℕ)) :
    index S x k≤m*d ∧ nearest (S*x) = k+(index S x k:ℕ) := by
  have hn : 0≤nearest (S*x)-k := by omega
  have he : ((index S x k:ℕ):ℤ)=nearest (S*x)-k := by
    unfold index
    exact Int.toNat_of_nonneg hn
  constructor <;> omega

theorem selected_mix_eq_grid (S x : ℝ) (k : ℤ) (m d : ℕ)
    (hS : 0<S) (hm : 0<m) (hd : 0<d)
    (h0 : k≤nearest (S*x)) (h1 : nearest (S*x)≤k+(m*d:ℕ)) :
    let jr := selectSegment m d (index S x k)
    |mix (knot S k d jr.1) (knot S k d (jr.1+1)) ((jr.2:ℝ)/(d:ℝ))-x|≤1/(2*S) := by
  obtain ⟨hδ,hkey⟩ := index_in_range S x k m d h0 h1
  let jr := selectSegment m d (index S x k)
  obtain ⟨hj,hr,hde⟩ := selectSegment_correct m d _ hm hd hδ
  have he : nearest (S*x) = k+((jr.1*d:ℕ):ℤ)+(jr.2:ℕ) := by
    rw [hkey,hde]
    push_cast
    ring
  have hh := segment_projection_point S x (k+((jr.1*d:ℕ):ℤ)) d jr.2 hd hS he
  change |mix (knot S k d jr.1) (knot S k d (jr.1+1)) ((jr.2:ℝ)/(d:ℝ))-x|≤_
  unfold knot
  push_cast at hh ⊢
  convert hh using 2 <;> push_cast <;> ring

/-- Uniform actual-integer inverse-image theorem. The assumptions explicitly
bind continuous function, aligned grid, actual projected input and all node heights. -/
theorem C4_full_from_chord (f : ℝ→ℝ) (S x L E η : ℝ) (k : ℤ) (m d : ℕ)
    (y : ℕ→ℤ) (hS : 0<S) (hm : 0<m) (hd : 0<d) (hL : 0≤L)
    (h0 : k≤nearest (S*x)) (h1 : nearest (S*x)≤k+(m*d:ℕ))
    (hLip : ∀ u∈Icc (knot S k d 0-1/(2*S)) (knot S k d m+1/(2*S)),
            ∀ v∈Icc (knot S k d 0-1/(2*S)) (knot S k d m+1/(2*S)),
            |f u-f v|≤L*|u-v|)
    (hChord : ∀ j<m, ∀ t∈Icc (0:ℝ) 1,
      |f (mix (knot S k d j) (knot S k d (j+1)) t)-
        chord f (knot S k d j) (knot S k d (j+1)) t|≤E)
    (hy : ∀ j≤m, |(y j:ℝ)/S-f (knot S k d j)|≤η) :
    |(H S k m d y x:ℝ)/S-f x|≤η+E+1/(2*S)+L/(2*S) := by
  obtain ⟨hδ,_⟩ := index_in_range S x k m d h0 h1
  let jr := selectSegment m d (index S x k)
  obtain ⟨hj,hr,_⟩ := selectSegment_correct m d _ hm hd hδ
  change jr.1<m at hj
  change jr.2≤d at hr
  let a := knot S k d jr.1
  let b := knot S k d (jr.1+1)
  let t : ℝ := (jr.2:ℝ)/(d:ℝ)
  have hjm : jr.1+1≤m := by omega
  have hab : a≤b := knot_mono hS (by omega)
  have hxproj := selected_mix_eq_grid S x k m d hS hm hd h0 h1
  have hext : ∀ u∈Icc a b, u∈Icc (knot S k d 0) (knot S k d m) := by
    intro u hu
    exact ⟨le_trans (knot_mono hS (by omega)) hu.1,le_trans hu.2 (knot_mono hS hjm)⟩
  have hdp : (0:ℝ)<d := by exact_mod_cast hd
  have ht0 : 0≤t := by unfold t; positivity
  have ht1 : t≤1 := (div_le_iff₀ hdp).mpr (by rw [one_mul]; exact_mod_cast hr)
  have hcurv := hChord jr.1 hj t ⟨ht0,ht1⟩
  have hu := hext _ (mix_mem hab ht0 ht1)
  have hpos : 0≤1/(2*S) := by positivity
  have hu_ext : mix a b t ∈ Icc (knot S k d 0-1/(2*S)) (knot S k d m+1/(2*S)) :=
    ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hX := (scaled_inverse_iff S x k (k+(m*d:ℕ)) hS).mp ⟨h0,h1⟩
  have hX' : x∈Icc (knot S k d 0-1/(2*S)) (knot S k d m+1/(2*S)) := by
    unfold knot
    have h1e : (k:ℝ)/S-1/(2*S)=((k:ℝ)-1/2)/S := by ring
    have h2e : ((k:ℝ)+(m:ℝ)*d)/S+1/(2*S)=((k:ℝ)+(m:ℝ)*d+1/2)/S := by ring
    push_cast at hX
    constructor
    · simp only [Nat.cast_zero,zero_mul,add_zero]
      rw [h1e]
      exact hX.1
    · change x≤((k:ℝ)+(m:ℝ)*d)/S+1/(2*S)
      rw [h2e]
      exact le_of_lt hX.2
  have hLip' := hLip _ hu_ext x hX'
  have hall := inverse_grid_error f a b x S L η E
      (y jr.1) (y (jr.1+1)) d jr.2 hd hr hS hL (hy _ (by omega)) (hy _ hjm)
      hxproj hLip' hcurv
  exact hall


theorem C4_full_curvature (f f' f'' : ℝ→ℝ) (S x L M η : ℝ) (k : ℤ) (m d : ℕ)
    (y : ℕ→ℤ) (hS : 0<S) (hm : 0<m) (hd : 0<d) (hL : 0≤L) (hM0 : 0≤M)
    (h0 : k≤nearest (S*x)) (h1 : nearest (S*x)≤k+(m*d:ℕ))
    (hLip : ∀ u∈Icc (knot S k d 0-1/(2*S)) (knot S k d m+1/(2*S)),
            ∀ v∈Icc (knot S k d 0-1/(2*S)) (knot S k d m+1/(2*S)),
            |f u-f v|≤L*|u-v|)
    (hf : ∀ u∈Icc (knot S k d 0) (knot S k d m),HasDerivAt f (f' u) u)
    (hf' : ∀ u∈Icc (knot S k d 0) (knot S k d m),HasDerivAt f' (f'' u) u)
    (hM : ∀ u∈Icc (knot S k d 0) (knot S k d m), |f'' u|≤M)
    (hy : ∀ j≤m, |(y j:ℝ)/S-f (knot S k d j)|≤η) :
    |(H S k m d y x:ℝ)/S-f x|≤η+M*((d:ℝ)/S)^2/8+1/(2*S)+L/(2*S) := by
  apply C4_full_from_chord f S x L _ η k m d y hS hm hd hL h0 h1 hLip ?_ hy
  intro j hj t ht
  have hsub : Icc (knot S k d j) (knot S k d (j+1)) ⊆ Icc (knot S k d 0) (knot S k d m) := by
    intro u hu
    exact ⟨le_trans (knot_mono hS (by omega)) hu.1,le_trans hu.2 (knot_mono hS (by omega))⟩
  have hh := curvature_chord_uniform f f' f'' (knot_mono hS (by omega : j≤j+1)) ht.1 ht.2 hM0
    (fun u hu=>hf u (hsub hu)) (fun u hu=>hf' u (hsub hu)) (fun u hu=>hM u (hsub hu))
  rw [knot_succ] at hh
  have he : knot S k d j+(d:ℝ)/S-knot S k d j=(d:ℝ)/S := by ring
  rw [he] at hh
  -- keep the same endpoint expressions in goal and in the bound
  simpa only [knot_succ] using hh

theorem C4_full_lipschitz (f : ℝ→ℝ) (S x L η : ℝ) (k : ℤ) (m d : ℕ)
    (y : ℕ→ℤ) (hS : 0<S) (hm : 0<m) (hd : 0<d) (hL : 0≤L)
    (h0 : k≤nearest (S*x)) (h1 : nearest (S*x)≤k+(m*d:ℕ))
    (hLip : ∀ u∈Icc (knot S k d 0-1/(2*S)) (knot S k d m+1/(2*S)),
            ∀ v∈Icc (knot S k d 0-1/(2*S)) (knot S k d m+1/(2*S)),
            |f u-f v|≤L*|u-v|)
    (hy : ∀ j≤m, |(y j:ℝ)/S-f (knot S k d j)|≤η) :
    |(H S k m d y x:ℝ)/S-f x|≤η+L*((d:ℝ)/S)/2+1/(2*S)+L/(2*S) := by
  apply C4_full_from_chord f S x L _ η k m d y hS hm hd hL h0 h1 hLip ?_ hy
  intro j hj t ht
  have hp : 0≤1/(2*S) := by positivity
  have hsub : Icc (knot S k d j) (knot S k d (j+1)) ⊆
      Icc (knot S k d 0-1/(2*S)) (knot S k d m+1/(2*S)) := by
    intro u hu
    have h1 := le_trans (knot_mono hS (by omega : 0≤j)) hu.1
    have h2 := le_trans hu.2 (knot_mono hS (by omega : j+1≤m))
    exact ⟨by linarith,by linarith⟩
  have hh := lipschitz_chord f (knot_mono hS (by omega : j≤j+1)) ht.1 ht.2 hL
    (fun u hu v hv=>hLip u (hsub hu) v (hsub hv))
  rw [knot_succ] at hh
  have he : knot S k d j+(d:ℝ)/S-knot S k d j=(d:ℝ)/S := by ring
  rw [he] at hh
  simpa only [knot_succ] using hh

/-- Choosing h = W/m and S aligned at a dyadic grid makes the variation
condition stable; do not promise every real endpoint can be made dyadic. -/
theorem gain_stable (m : ℕ) (W M L S b V : ℝ)
    (hm : 0<m) (hW : 0<W) (hS : 0<S)
    (hb : b≤1/(2*S))
    (hsize : (2*(m:ℝ)-1) ≤ S*W/(m:ℝ))
    (hbnd : V ≤ L+M*W+(4*(m:ℝ)-2)*(b+1/(2*S))/ (W/(m:ℝ))) :
    V≤L+M*W+2 := by
  have hmp : (0:ℝ)<m := by exact_mod_cast hm
  have hmp1 : (1:ℝ)≤m := by exact_mod_cast (show 1≤m by omega)
  have hA : 0≤4*(m:ℝ)-2 := by linarith
  have hhalf : 1/(2*S)+1/(2*S)=1/S := by ring
  have hbcap := mul_le_mul_of_nonneg_left (show b+1/(2*S)≤1/S by linarith) hA
  have hWm : 0<W/(m:ℝ) := by positivity
  have hs := div_le_div_of_nonneg_right hbcap hWm.le
  have hsize' := (le_div_iff₀ hmp).mp hsize
  have h2 : (4*(m:ℝ)-2)*(1/S)/(W/(m:ℝ))≤2 := by
    apply (div_le_iff₀ hWm).mpr
    have ha : (4*(m:ℝ)-2)≤(2*(W/(m:ℝ)))*S := by
      have ht := mul_le_mul_of_nonneg_right hsize (show (0:ℝ)≤2 by norm_num)
      have he : (S*W/(m:ℝ))*2=(2*(W/(m:ℝ)))*S := by ring
      rw [he] at ht
      linarith
    have ht := (div_le_iff₀ hS).mpr ha
    convert ht using 1 <;> ring
  linarith

end RealC4Full
