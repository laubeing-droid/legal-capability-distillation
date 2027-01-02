import RawRounding67

namespace LocalSectors67
open SeriesBitKernel67 SeriesRecurrence67 RationalApprox67 RealDyadicAnalytic IntegerDyadic67 RawCompose67
open scoped BigOperators

-- Fixed local upper scale L (rather than automatic sector selection).
-- The support domain of the original octave hat satisfies L/4≤z≤L.
def localInverse (L z eps : ℚ) : Raw :=
  let C:=1/L
  times (ofRat C) (rawSeries .inv (normalize (ofRat L) (ofRat z)) (intOrder C eps))

theorem localInverse_error (L z eps : ℚ) (hp:0<L) (lo:L/4≤z) (hi:z≤L) (he:0<eps) :
    positive (localInverse L z eps) ∧ |1/(z:ℝ)-(Q (localInverse L z eps):ℝ)|≤eps := by
  let C:=1/L
  have pl:0<(L:ℝ):=by exact_mod_cast hp
  obtain ⟨a,b⟩:=normalize_exact (ofRat L) (ofRat z) (ofRat_positive _) (ofRat_positive _) (by simpa [ofRat_Q] using hp)
  obtain ⟨c,d⟩:=rawSeries_exact .inv _ (intOrder C eps) a
  obtain ⟨e,f⟩:=times_exact (ofRat C) _ (ofRat_positive _) c
  have out : Q (localInverse L z eps)=C*qInvSeries (qnorm L z) (intOrder C eps) := by
    unfold localInverse; dsimp only; rw [f,d,b]; simp [seriesSpec,ofRat_Q]
  obtain ⟨h0,h1,eq⟩:=normalization (L:ℝ) (z:ℝ) pl (by exact_mod_cast lo) (by exact_mod_cast hi)
  have err:=sector_inverse_error (L:ℝ) (normalized (L:ℝ) (z:ℝ)) (intOrder C eps) pl h0 h1
  rw [←eq] at err
  have n:=order_bound C eps (by unfold C;positivity) he
  rw [show (C:ℝ)=1/(L:ℝ) by simp [C]] at n
  refine ⟨e,?_⟩
  rw [out,Rat.cast_mul,cast_qInv,cast_qnorm]
  simpa [C] using err.trans n

theorem root_series_cap (t : ℝ) (n : ℕ) (h0:0≤t) (h1:t≤cutoff) :
    0≤rootApprox t n ∧ rootApprox t n≤4 := by
  have ht:t<1:=by unfold cutoff at h1;linarith
  have p : 0<1-t := by linarith
  have nonneg : 0≤rootApprox t n := by
    unfold rootApprox
    exact Finset.sum_nonneg (fun i _=>mul_nonneg (coeff_nonneg i) (pow_nonneg h0 i))
  have le : rootApprox t n ≤ inverseSeries t n := by
    unfold rootApprox inverseSeries
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_of_le_one_left (pow_nonneg h0 i) (coeff_le_one i)
  have g:=geometric_exact t n ht
  have lower : 0≤t^(n+1)/(1-t):=by positivity
  have u : 1/(1-t)≤4 := by
    apply (div_le_iff₀ p).mpr
    unfold cutoff at h1
    linarith
  exact ⟨nonneg,by linarith⟩

private theorem sqrt_inverse_bound (L : ℝ) (h:0<L) :
    1/Real.sqrt L≤1+1/L := by
  have p : 0<Real.sqrt L:=Real.sqrt_pos.2 h
  by_cases e:1≤L
  · have s : 1≤Real.sqrt L := (Real.le_sqrt (by norm_num) h.le).mpr (by nlinarith)
    have a : 1/Real.sqrt L≤1 := (div_le_iff₀ p).mpr (by linarith)
    have z : 0≤1/L := by positivity
    linarith
  · have s : Real.sqrt L≤1 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by push_neg at e;linarith⟩
    have eq:=Real.sq_sqrt h.le
    have mul := mul_le_mul_of_nonneg_left s p.le
    have l : L≤Real.sqrt L:=by nlinarith
    have a : 1/Real.sqrt L≤1/L := div_le_div_of_nonneg_left (by norm_num) h l
    linarith

-- Odd octave upper exponent may have irrational 1/sqrt L; do not assume
-- a rational exact constant. Compute it with the prior certified even-scale algorithm,
-- charging its real raw series as part of the local calculation.
def localRoot (L z eps : ℚ) : Raw :=
  let cap:=1+1/L
  let C:=rawRoot L (eps/8)
  times C (rawSeries .root (normalize (ofRat L) (ofRat z)) (intOrder cap (eps/2)))

theorem localRoot_error (L z eps : ℚ) (hp:0<L) (lo:L/4≤z) (hi:z≤L) (he:0<eps) :
    positive (localRoot L z eps) ∧ |1/Real.sqrt (z:ℝ)-(Q (localRoot L z eps):ℝ)|≤eps := by
  let cap:=1+1/L
  let C:=rawRoot L (eps/8)
  let n:=intOrder cap (eps/2)
  let t:=normalized (L:ℝ) (z:ℝ)
  have pl:0<(L:ℝ):=by exact_mod_cast hp
  obtain ⟨a,b⟩:=normalize_exact (ofRat L) (ofRat z) (ofRat_positive _) (ofRat_positive _) (by simpa [ofRat_Q] using hp)
  obtain ⟨c,d⟩:=rawSeries_exact .root _ n a
  obtain ⟨e,f⟩:=rawRoot_exact L (eps/8)
  obtain ⟨g,u⟩:=times_exact C _ e c
  have out : (Q (localRoot L z eps):ℝ)=(Q C:ℝ)*rootApprox t n := by
    have out : Q (localRoot L z eps)=Q C*qRootSeries (qnorm L z) n := by
      unfold localRoot;dsimp only; rw [u,d,b]; simp [seriesSpec,ofRat_Q]
    rw [out,Rat.cast_mul,cast_qRoot,cast_qnorm]
  obtain ⟨h0,h1,eq⟩:=normalization (L:ℝ) (z:ℝ) pl (by exact_mod_cast lo) (by exact_mod_cast hi)
  have err:=sector_root_error (L:ℝ) t n pl h0 h1
  change |1/Real.sqrt ((L:ℝ)*(1-normalized (L:ℝ) (z:ℝ)))-(1/Real.sqrt (L:ℝ))*rootApprox t n|≤_ at err
  rw [←eq] at err
  have capBound : 1/Real.sqrt (L:ℝ)≤(cap:ℝ) := by
    rw [show (cap:ℝ)=1+1/(L:ℝ) by simp [cap]]
    exact sqrt_inverse_bound _ pl
  have nBound:=order_bound cap (eps/2) (by unfold cap;positivity) (by positivity)
  have eTail : |1/Real.sqrt (z:ℝ)-(1/Real.sqrt (L:ℝ))*rootApprox t n|≤(eps:ℝ)/2 := by
    refine err.trans ((mul_le_mul_of_nonneg_right capBound (by unfold cutoff;positivity)).trans ?_)
    simpa [n] using nBound
  have eConst:=qRoot_actual L (eps/8) hp (by positivity)
  have cBound : |1/Real.sqrt (L:ℝ)-(Q C:ℝ)|≤(eps:ℝ)/8 := by
    change Q C=qRoot L (eps/8) at f
    rw [f]
    simpa using eConst
  obtain ⟨r0,r4⟩:=root_series_cap t n h0 h1
  have eScale : |(1/Real.sqrt (L:ℝ))*rootApprox t n-(Q C:ℝ)*rootApprox t n|≤(eps:ℝ)/2 := by
    rw [← sub_mul,abs_mul,abs_of_nonneg r0]
    have ep : 0<(eps:ℝ):=by exact_mod_cast he
    calc
      _≤((eps:ℝ)/8)*rootApprox t n:=mul_le_mul_of_nonneg_right cBound r0
      _≤((eps:ℝ)/8)*4:=mul_le_mul_of_nonneg_left r4 (by positivity)
      _=(eps:ℝ)/2:=by ring
  refine ⟨g,?_⟩
  rw [out]
  have tri:=abs_sub_le (1/Real.sqrt (z:ℝ)) ((1/Real.sqrt (L:ℝ))*rootApprox t n) ((Q C:ℝ)*rootApprox t n)
  linarith

def localLog (k : ℤ) (z eps : ℚ) : Raw :=
  let L:ℚ:=(2:ℚ)^k
  let E:=eps/(2*(|(k:ℚ)|+1))
  minus (times ⟨k,1,0⟩ (rawLogSeries (ofRat (1/2)) (intOrder 1 E)))
    (rawLogSeries (normalize (ofRat L) (ofRat z)) (intOrder 1 (eps/2)))

theorem localLog_error (k : ℤ) (z eps : ℚ)
    (lo:((2:ℚ)^k)/4≤z) (hi:z≤(2:ℚ)^k) (he:0<eps) :
    positive (localLog k z eps) ∧ |(Q (localLog k z eps):ℝ)-Real.log (z:ℝ)|≤eps := by
  let L:ℚ:=(2:ℚ)^k
  let E:=eps/(2*(|(k:ℚ)|+1))
  have hp:0<L:=by unfold L;positivity
  have epos : 0<E:=by unfold E;positivity
  obtain ⟨a,b⟩:=normalize_exact (ofRat L) (ofRat z) (ofRat_positive _) (ofRat_positive _) (by simpa [ofRat_Q] using hp)
  obtain ⟨c,d⟩:=rawLogSeries_exact _ (intOrder 1 (eps/2)) a
  obtain ⟨e,f⟩:=rawLogSeries_exact (ofRat (1/2)) (intOrder 1 E) (ofRat_positive _)
  obtain ⟨g,h⟩:=times_exact ⟨k,1,0⟩ _ (by norm_num [positive]) e
  obtain ⟨i,j⟩:=minus_exact _ _ g c
  have eQ : Q (localLog k z eps)=(k:ℚ)*logConst E-qLogSeries (qnorm L z) (intOrder 1 (eps/2)) := by
    unfold localLog;dsimp only;rw [j,h,f,d,b];simp only [ofRat_Q];simp [Q,logConst]
  have lp:0<(L:ℝ):=by exact_mod_cast hp
  obtain ⟨h0,h1,eq⟩:=normalization (L:ℝ) (z:ℝ) lp (by exact_mod_cast lo) (by exact_mod_cast hi)
  have ec:=logConst_actual E epos
  have err:=sector_log_error k (normalized (L:ℝ) (z:ℝ)) (logConst E:ℝ) (E:ℝ) (intOrder 1 (eps/2)) h0 h1 ec
  have lcast : (L:ℝ)=(2:ℝ)^k:=by simp [L]
  rw [←lcast,←eq] at err
  have hB:=order_bound 1 (eps/2) (by norm_num) (by positivity)
  norm_num at hB
  have hE : |(k:ℝ)| *(E:ℝ)≤(eps:ℝ)/2 := by
    unfold E
    push_cast
    have den : 0<2*(|(k:ℝ)|+1):=by positivity
    rw [←mul_div_assoc]
    apply (div_le_iff₀ den).mpr
    have ep : 0<(eps:ℝ):=by exact_mod_cast he
    nlinarith [abs_nonneg (k:ℝ)]
  refine ⟨i,?_⟩
  rw [eQ,Rat.cast_sub,Rat.cast_mul,Rat.cast_intCast,cast_qLog,cast_qnorm]
  exact err.trans (by linarith)

end LocalSectors67
