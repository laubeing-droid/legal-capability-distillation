import RawCompose67

namespace RawRounding67
open SeriesBitKernel67 RawCompose67
open BinaryRounded67 (scale scaledNum quantizedInt actual_width)

def rawScale (bits : ℕ) : ℤ := (scale bits:ℤ)
def rawScaledNum (x : Raw) (bits : ℕ) := (product x.num (rawScale bits)).value
def rawW (x : Raw) (bits : ℕ) := mulWidth x.den (rawScaledNum x bits)

def rawInt (x : Raw) (bits : ℕ) := Binary.nearest (rawW x bits) x.den (rawScaledNum x bits)

def roundedRaw (x : Raw) (bits : ℕ) : Raw :=
  let A := rawScaledNum x bits
  let w := rawW x bits
  let s := rawScale bits
  ⟨rawInt x bits,s,x.fee+(bits+1)+productFee x.num s+
    Binary.scanFee w (Binary.divide x.den (w+1) (A+x.den/2)).calls⟩

theorem raw_width (x : Raw) (bits : ℕ) (h : positive x) :
    0<x.den ∧ x.den<(2:ℤ)^rawW x bits ∧
    -(2:ℤ)^rawW x bits<rawScaledNum x bits ∧ rawScaledNum x bits<(2:ℤ)^rawW x bits := by
  let w:=rawW x bits
  have a : Fits w x.den := fits_mono (width_fits _) (Nat.le_max_left _ _)
  have b : Fits w (rawScaledNum x bits) := fits_mono (width_fits _) (Nat.le_max_right _ _)
  unfold Fits at a b
  have a' : (x.den.natAbs:ℤ)<(2:ℤ)^w := by exact_mod_cast a
  have b' : ((rawScaledNum x bits).natAbs:ℤ)<(2:ℤ)^w := by exact_mod_cast b
  rcases Int.natAbs_eq x.den with hd|hd <;>
    rcases Int.natAbs_eq (rawScaledNum x bits) with ha|ha <;>
    change 0<x.den at h <;>
    change 0<x.den ∧ x.den<(2:ℤ)^w ∧ -(2:ℤ)^w<rawScaledNum x bits ∧ rawScaledNum x bits<(2:ℤ)^w <;> omega

private theorem centeredFrac (d a q : ℤ) (hd:0<d)
    (lo : -d≤2*(a-d*q)) (hi:2*(a-d*q)<d) :
    -(1/2:ℚ)≤(a:ℚ)/d-q ∧ (a:ℚ)/d-q<1/2 := by
  have p:0<(d:ℚ):=by exact_mod_cast hd
  have l : -(d:ℚ)≤2*((a:ℚ)-d*q) := by exact_mod_cast lo
  have u : 2*((a:ℚ)-d*q)<d := by exact_mod_cast hi
  have e : (a:ℚ)/d-q=((a:ℚ)-d*q)/d := by field_simp
  rw [e]
  constructor
  · apply (le_div_iff₀ p).mpr
    linarith
  · apply (div_lt_iff₀ p).mpr
    linarith

theorem raw_same_integer (x : Raw) (bits : ℕ) (h:positive x) :
    rawInt x bits=quantizedInt (Q x) bits := by
  obtain ⟨d,large,lo,hi⟩:=raw_width x bits h
  have c:=Binary.centered (rawW x bits) x.den (rawScaledNum x bits)
    ⟨d,large⟩ ⟨lo,hi⟩
  have fr:=centeredFrac x.den (rawScaledNum x bits) (rawInt x bits) d c.1 c.2
  let y:=Q x
  have qd : 0<(y.den:ℤ) := by exact_mod_cast y.den_pos
  have v:=actual_width y bits
  have c2:=Binary.centered (BinaryRounded67.width y bits) y.den (scaledNum y bits) v.1 v.2
  have fs:=centeredFrac y.den (scaledNum y bits) (quantizedInt y bits) qd c2.1 c2.2
  have eq1 : ((rawScaledNum x bits:ℤ):ℚ)/(x.den:ℚ)=y*(scale bits:ℚ) := by
    unfold rawScaledNum rawScale
    rw [(product_exact _ _).1,Int.cast_mul]
    simp [y,Q];ring
  have eq2 : ((scaledNum y bits:ℤ):ℚ)/(y.den:ℚ)=y*(scale bits:ℚ) := by
    unfold scaledNum
    have e:=y.num_div_den
    push_cast
    -- numerator order is commutative
    rw [mul_comm (y.num:ℚ),mul_div_assoc,e,mul_comm]
  rw [eq1] at fr
  simp only [Int.cast_natCast] at fs
  rw [eq2] at fs
  change rawInt x bits=quantizedInt y bits
  by_contra ne
  rcases lt_or_gt_of_ne ne with hlt|hgt
  · have q : ((rawInt x bits:ℤ):ℚ)+1≤((quantizedInt y bits:ℤ):ℚ) := by exact_mod_cast (show rawInt x bits+1≤quantizedInt y bits by omega)
    linarith
  · have q : ((quantizedInt y bits:ℤ):ℚ)+1≤((rawInt x bits:ℤ):ℚ) := by exact_mod_cast (show quantizedInt y bits+1≤rawInt x bits by omega)
    linarith

theorem rounded_raw_exact (x : Raw) (bits : ℕ) (h:positive x) :
    positive (roundedRaw x bits) ∧ Q (roundedRaw x bits)=BinaryRounded67.rounded (Q x) bits := by
  refine ⟨?_,?_⟩
  · unfold positive roundedRaw rawScale scale
    positivity
  · simp only [Q,roundedRaw,rawScale,Int.cast_natCast]
    change ((rawInt x bits:ℤ):ℚ)/(scale bits:ℚ)=_
    rw [raw_same_integer x bits h]
    rfl

theorem rounded_raw_error (x : Raw) (bits : ℕ) (h:positive x) :
    |(Q (roundedRaw x bits):ℝ)-(Q x:ℝ)|≤1/(2*(2:ℝ)^bits) := by
  rw [(rounded_raw_exact x bits h).2]
  rw [abs_sub_comm]
  simpa [scale] using BinaryRounded67.rounded_error (Q x) bits

theorem raw_round_fee (x : Raw) (bits : ℕ) (h:positive x) :
    (roundedRaw x bits).fee=x.fee+(bits+1)+productFee x.num (rawScale bits)+
      Binary.scanFee (rawW x bits) (rawW x bits+2) := by
  obtain ⟨d,large,lo,hi⟩:=raw_width x bits h
  have s : Binary.span (rawW x bits+1) (rawScaledNum x bits+x.den/2) := by
    unfold Binary.span;rw [Int.pow_succ];omega
  have t:=(Binary.division_scan x.den (rawW x bits+1) _ d s).2.2.2
  simp [roundedRaw,t]

end RawRounding67
