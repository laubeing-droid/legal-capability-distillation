import SeriesTotal67
import BinaryRounded67

namespace RawCompose67
open SeriesBitKernel67 SeriesRecurrence67 RationalApprox67
open scoped BigOperators

structure Raw where
  num : ℤ
  den : ℤ
  fee : ℕ

def Q (r : Raw) : ℚ := (r.num:ℚ)/r.den

def positive (r : Raw) := 0<r.den

def ofRat (r : ℚ) : Raw := ⟨r.num,r.den,0⟩

def fromRun (r : Run) : Raw := ⟨r.state.total,r.state.den,r.fee⟩

def one : Raw := ⟨1,1,0⟩
def zero : Raw := ⟨0,1,0⟩

theorem ofRat_Q (r : ℚ) : Q (ofRat r)=r := by
  simpa [Q,ofRat] using r.num_div_den

theorem ofRat_positive (r : ℚ) : positive (ofRat r) := by
  change (0:ℤ)<(r.den:ℤ)
  exact_mod_cast r.den_pos

theorem fromRun_Q (r : Run) : Q (fromRun r)=totalQ r.state := rfl

def times (x y : Raw) : Raw :=
  ⟨(product x.num y.num).value,(product x.den y.den).value,
    x.fee+y.fee+productFee x.num y.num+productFee x.den y.den⟩

def plus (x y : Raw) : Raw :=
  let u:=product x.num y.den
  let v:=product y.num x.den
  ⟨u.value+v.value,(product x.den y.den).value,
    x.fee+y.fee+productFee x.num y.den+productFee y.num x.den+
      productFee x.den y.den+addFee u.value v.value⟩

def negate (x : Raw) : Raw := ⟨-x.num,x.den,x.fee+128*Binary.frameBits (width x.num)⟩
def minus (x y : Raw) : Raw := plus x (negate y)

-- Only positive nonzero operands are inverted. No gcd normalization.
def inverse (x : Raw) : Raw := ⟨x.den,x.num,x.fee⟩

theorem times_exact (x y : Raw) (hx:positive x) (hy:positive y) :
    positive (times x y) ∧ Q (times x y)=Q x*Q y := by
  have a : (x.den:ℚ)≠0 := by exact_mod_cast (ne_of_gt hx)
  have b : (y.den:ℚ)≠0 := by exact_mod_cast (ne_of_gt hy)
  simp only [positive,times,Q,(product_exact _ _).1,Int.cast_mul]
  exact ⟨Int.mul_pos hx hy,by field_simp⟩

theorem plus_exact (x y : Raw) (hx:positive x) (hy:positive y) :
    positive (plus x y) ∧ Q (plus x y)=Q x+Q y := by
  have a : (x.den:ℚ)≠0 := by exact_mod_cast (ne_of_gt hx)
  have b : (y.den:ℚ)≠0 := by exact_mod_cast (ne_of_gt hy)
  simp only [positive,plus,Q,(product_exact _ _).1,Int.cast_mul,Int.cast_add]
  exact ⟨Int.mul_pos hx hy,by field_simp⟩

theorem negate_exact (x : Raw) : positive (negate x)=positive x ∧ Q (negate x)= -Q x := by
  simp [positive,negate,Q,neg_div]

theorem minus_exact (x y : Raw) (hx:positive x) (hy:positive y) :
    positive (minus x y) ∧ Q (minus x y)=Q x-Q y := by
  have h:=plus_exact x (negate y) hx hy
  simpa [minus,(negate_exact y).2,sub_eq_add_neg] using h

theorem inverse_exact (x : Raw) (hx:positive x) (h:0<Q x) :
    positive (inverse x) ∧ Q (inverse x)=(Q x)⁻¹ := by
  have den : 0<(x.den:ℚ) := by exact_mod_cast hx
  have num : 0<(x.num:ℚ) := by
    change 0<(x.num:ℚ)/(x.den:ℚ) at h
    exact (div_pos_iff_of_pos_right den).mp h
  exact ⟨by exact_mod_cast num,by simp [inverse,Q]⟩

-- For raw normalization of an existing positive scale, use just products and
-- additions; no rational gcd in the loop or in the compositional value.
def normalize (L z : Raw) := minus one (times z (inverse L))

theorem normalize_exact (L z : Raw) (hL:positive L) (hz:positive z) (hp:0<Q L) :
    positive (normalize L z) ∧ Q (normalize L z)=qnorm (Q L) (Q z) := by
  obtain ⟨hI,e⟩:=inverse_exact L hL hp
  obtain ⟨hZ,v⟩:=times_exact z (inverse L) hz hI
  obtain ⟨hN,t⟩:=minus_exact one (times z (inverse L)) (by norm_num [positive,one]) hZ
  exact ⟨hN,by unfold normalize; rw [t,v,e]; simp [Q,one,qnorm,div_eq_mul_inv]⟩

def rawSeries (k : Kind) (x : Raw) (n : ℕ) : Raw :=
  let r := fromRun (run k x.num x.den n)
  {r with fee:=x.fee+r.fee}

theorem rawSeries_exact (k : Kind) (x : Raw) (n : ℕ) (h:positive x) :
    positive (rawSeries k x n) ∧ Q (rawSeries k x n)=seriesSpec k (Q x) n := by
  obtain ⟨d,_,e,_⟩:=run_exact k x.num x.den n h
  exact ⟨d,e⟩

def rawLogSeries (x : Raw) : ℕ → Raw
  | 0 => {zero with fee:=x.fee}
  | n+1 => rawSeries .log x n

theorem rawLogSeries_exact (x : Raw) (n : ℕ) (h:positive x) :
    positive (rawLogSeries x n) ∧ Q (rawLogSeries x n)=qLogSeries (Q x) n := by
  cases n with
  | zero => simp [positive,rawLogSeries,zero,Q,qLogSeries]
  | succ n => exact rawSeries_exact .log x n h

-- Explicit outer-operation bit widths and local charges. All intermediate
-- products reuse the same old Binary.times proof, no constant-time Rat.
def RawFits (w : ℕ) (r : Raw) := Fits w r.num ∧ Fits w r.den

theorem times_bound (x y : Raw) (u v : ℕ) (hu:0<u) (hv:0<v)
    (hx:RawFits u x) (hy:RawFits v y) :
    RawFits (u+v) (times x y) ∧
    (times x y).fee≤x.fee+y.fee+2*Binary.scanFee (u+v) (u+v+1) := by
  have p:=product_fee_bound (u+v) x.num y.num (by omega)
    (fits_mono hx.1 (by omega)) (fits_mono hy.1 (by omega))
  have q:=product_fee_bound (u+v) x.den y.den (by omega)
    (fits_mono hx.2 (by omega)) (fits_mono hy.2 (by omega))
  refine ⟨⟨product_width hx.1 hy.1,product_width hx.2 hy.2⟩,?_⟩
  simp only [times]
  omega

theorem plus_bound (x y : Raw) (u v : ℕ) (hu:0<u) (hv:0<v)
    (hx:RawFits u x) (hy:RawFits v y) :
    RawFits (u+v+1) (plus x y) ∧
    (plus x y).fee≤x.fee+y.fee+3*Binary.scanFee (u+v+1) (u+v+2)+128*Binary.frameBits (u+v+1) := by
  let H:=u+v+1
  have a:=product_width hx.1 hy.2
  have b:=product_width hy.1 hx.2
  have c:=product_width hx.2 hy.2
  have bb : Fits (u+v) (product y.num x.den).value := by simpa [Nat.add_comm] using b
  have p:=product_fee_bound H x.num y.den (by omega)
    (fits_mono hx.1 (by omega)) (fits_mono hy.2 (by omega))
  have q:=product_fee_bound H y.num x.den (by omega)
    (fits_mono hy.1 (by omega)) (fits_mono hx.2 (by omega))
  have r:=product_fee_bound H x.den y.den (by omega)
    (fits_mono hx.2 (by omega)) (fits_mono hy.2 (by omega))
  have t:=add_fee_bound H (product x.num y.den).value (product y.num x.den).value (by omega)
    (fits_mono a (by omega)) (fits_mono bb (by omega))
  refine ⟨⟨fits_add a bb,fits_mono c (by omega)⟩,?_⟩
  simp only [plus]
  change _≤x.fee+y.fee+3*Binary.scanFee H (H+1)+128*Binary.frameBits H
  omega

theorem series_bound (k : Kind) (x : Raw) (n : ℕ) (h:positive x) :
    let H:=stateWidth x.num x.den n n
    RawFits H (rawSeries k x n) ∧ (rawSeries k x n).fee≤x.fee+2048*n*(H+3)^2 := by
  obtain ⟨_,_,fit,_,fee⟩:=SeriesTotal67.actual_total k x.num x.den n h
  exact ⟨⟨fit.2.1,fit.2.2⟩,Nat.add_le_add_left fee _⟩

-- Actual outer evaluation for the existing inverse, root, and logarithm
-- definitions, reusing the already established choice of scale and order.
-- Scale/order selection remains a distinct previously proved preprocessing stage.
def rawInverse (z eps : ℚ) : Raw :=
  let L:=IntegerDyadic67.rationalScale z
  let C:=1/L
  times (ofRat C) (rawSeries .inv (normalize (ofRat L) (ofRat z)) (IntegerDyadic67.intOrder C eps))

def rawRoot (z eps : ℚ) : Raw :=
  let v:=IntegerDyadic67.rootScale z
  let C:=1/v
  let L:=times (ofRat v) (ofRat v)
  times (ofRat C) (rawSeries .root (normalize L (ofRat z)) (IntegerDyadic67.intOrder C eps))

def rawLog (z eps : ℚ) : Raw :=
  let k:=IntegerDyadic67.rationalExponent z
  let L:=IntegerDyadic67.rationalScale z
  let E:=logBudget z eps
  minus (times ⟨k,1,0⟩ (rawLogSeries (ofRat (1/2)) (IntegerDyadic67.intOrder 1 E)))
    (rawLogSeries (normalize (ofRat L) (ofRat z)) (IntegerDyadic67.intOrder 1 (eps/2)))

theorem rawInverse_exact (z eps : ℚ) : positive (rawInverse z eps) ∧ Q (rawInverse z eps)=qInverse z eps := by
  let L:=IntegerDyadic67.rationalScale z
  let C:=1/L
  have hp:0<L:=by unfold L IntegerDyadic67.rationalScale;positivity
  obtain ⟨a,b⟩:=normalize_exact (ofRat L) (ofRat z) (ofRat_positive _) (ofRat_positive _) (by simpa [ofRat_Q] using hp)
  obtain ⟨c,d⟩:=rawSeries_exact .inv (normalize (ofRat L) (ofRat z)) (IntegerDyadic67.intOrder C eps) a
  obtain ⟨e,f⟩:=times_exact (ofRat C) _ (ofRat_positive _) c
  exact ⟨e,by unfold rawInverse; dsimp only; rw [f,d,b]; simp [seriesSpec,ofRat_Q,qInverse,L,C]⟩

theorem rawRoot_exact (z eps : ℚ) : positive (rawRoot z eps) ∧ Q (rawRoot z eps)=qRoot z eps := by
  let v:=IntegerDyadic67.rootScale z
  let C:=1/v
  let L:=times (ofRat v) (ofRat v)
  have hp:0<v:=by unfold v IntegerDyadic67.rootScale;positivity
  obtain ⟨a,b⟩:=times_exact (ofRat v) (ofRat v) (ofRat_positive _) (ofRat_positive _)
  have p:0<Q L:=by rw [b,ofRat_Q]; positivity
  obtain ⟨c,d⟩:=normalize_exact L (ofRat z) a (ofRat_positive _) p
  obtain ⟨e,f⟩:=rawSeries_exact .root (normalize L (ofRat z)) (IntegerDyadic67.intOrder C eps) c
  obtain ⟨g,h⟩:=times_exact (ofRat C) _ (ofRat_positive _) e
  exact ⟨g,by unfold rawRoot; dsimp only; rw [h,f,d,b]; simp [seriesSpec,ofRat_Q,qRoot,v,C,pow_two]⟩

theorem rawLog_exact (z eps : ℚ) : positive (rawLog z eps) ∧ Q (rawLog z eps)=qLog z eps := by
  let k:=IntegerDyadic67.rationalExponent z
  let L:=IntegerDyadic67.rationalScale z
  let E:=logBudget z eps
  have hp:0<L:=by unfold L IntegerDyadic67.rationalScale;positivity
  obtain ⟨a,b⟩:=normalize_exact (ofRat L) (ofRat z) (ofRat_positive _) (ofRat_positive _) (by simpa [ofRat_Q] using hp)
  obtain ⟨c,d⟩:=rawLogSeries_exact (normalize (ofRat L) (ofRat z)) (IntegerDyadic67.intOrder 1 (eps/2)) a
  obtain ⟨e,f⟩:=rawLogSeries_exact (ofRat (1/2)) (IntegerDyadic67.intOrder 1 E) (ofRat_positive _)
  obtain ⟨g,h⟩:=times_exact ⟨k,1,0⟩ _ (by norm_num [positive]) e
  obtain ⟨i,j⟩:=minus_exact _ _ g c
  exact ⟨i,by unfold rawLog; dsimp only; rw [j,h,f,d,b]; simp only [ofRat_Q]; simp [Q,qLog,logConst,L,k,E]⟩

end RawCompose67
