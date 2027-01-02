import Std

namespace HingeSignedWidth

abbrev Hinge := Int × Int  -- knot, weight

def variation : List Hinge → Nat
  | [] => 0
  | h::hs => h.2.natAbs + variation hs

def positivePart (x : Int) : Int := if x<0 then 0 else x

def activation (i : Int) (h : Hinge) : Int := positivePart (i-h.1)

def product (i : Int) (h : Hinge) : Int := h.2 * activation i h

theorem activation_bound (i : Int) (h : Hinge) (A K : Nat)
    (hi : i.natAbs≤A) (hk : h.1.natAbs≤K) :
    (i-h.1).natAbs≤A+K ∧ (activation i h).natAbs≤A+K := by
  have hb := Int.natAbs_sub_le i h.1
  have hdiff : (i-h.1).natAbs≤A+K := by omega
  refine ⟨hdiff,?_⟩
  unfold activation positivePart
  split
  · simp
  · exact hdiff

theorem product_bound (i : Int) (h : Hinge) (A K : Nat)
    (hi : i.natAbs≤A) (hk : h.1.natAbs≤K) :
    (product i h).natAbs ≤ h.2.natAbs*(A+K) := by
  rw [product,Int.natAbs_mul]
  exact Nat.mul_le_mul_left _ (activation_bound i h A K hi hk).2

/-- Exact implementation of the sequential integer scan. -/
def accumulate (i : Int) : Int → List Hinge → Int
  | a,[] => a
  | a,h::hs => accumulate i (a+product i h) hs

theorem accumulate_bound (i a : Int) (hs : List Hinge) (A K B : Nat)
    (hi : i.natAbs≤A) (ha : a.natAbs≤B) (hk : ∀ h∈hs,h.1.natAbs≤K) :
    (accumulate i a hs).natAbs ≤ B + variation hs*(A+K) := by
  induction hs generalizing a B with
  | nil => simpa [accumulate,variation] using ha
  | cons h hs ih =>
    have hp := product_bound i h A K hi (hk h (by simp))
    have hab := Int.natAbs_add_le a (product i h)
    have hnext : (a+product i h).natAbs ≤ B+h.2.natAbs*(A+K) := by omega
    have hr := ih (a+product i h) (B+h.2.natAbs*(A+K)) hnext
      (fun u hu => hk u (List.mem_cons_of_mem _ hu))
    simpa [accumulate,variation,Nat.add_mul,Nat.add_assoc] using hr

/-- Collect actual per-hinge intermediates, including pre-clamp subtraction
even for zero weight. No hidden narrow temporary is omitted. -/
def scanIntermediates (i : Int) : Int → List Hinge → List Int
  | a,[] => [a]
  | a,h::hs =>
    let delta := i-h.1
    let active := activation i h
    let prod := product i h
    let next := a+prod
    [a,i,h.1,h.2,delta,active,prod,next] ++ scanIntermediates i next hs

def scanCap (A K B V : Nat) : Nat := max (B+V*(A+K)) (max (A+K) V)

theorem scan_trace_bound (i a : Int) (hs : List Hinge) (A K B : Nat)
    (hi : i.natAbs≤A) (ha : a.natAbs≤B) (hk : ∀ h∈hs,h.1.natAbs≤K) :
    ∀ z ∈ scanIntermediates i a hs,z.natAbs ≤ scanCap A K B (variation hs) := by
  induction hs generalizing a B with
  | nil =>
    intro z hz
    have he : z=a := by simpa [scanIntermediates] using hz
    subst z
    exact Nat.le_trans ha (by simpa [scanCap,variation] using Nat.le_max_left B (A+K))
  | cons h hs ih =>
    let C := A+K
    let V := variation (h::hs)
    let M := scanCap A K B V
    have hV : h.2.natAbs ≤ V := by simp [V,variation]
    have hVr : variation hs ≤ V := by simp [V,variation]
    have hM1 : B+V*C ≤ M := Nat.le_max_left _ _
    have hM2 : C ≤ M := Nat.le_trans (Nat.le_max_left C V) (Nat.le_max_right _ _)
    have hM3 : V ≤ M := Nat.le_trans (Nat.le_max_right C V) (Nat.le_max_right _ _)
    have hk' := hk h (by simp)
    have ⟨hd,ha'⟩ := activation_bound i h A K hi hk'
    have hp := product_bound i h A K hi hk'
    change (product i h).natAbs ≤ h.2.natAbs*C at hp
    have hab := Int.natAbs_add_le a (product i h)
    have hsmall : (a+product i h).natAbs≤ B+h.2.natAbs*C := Nat.le_trans hab (Nat.add_le_add ha hp)
    have hn : B+h.2.natAbs*C ≤ B+V*C :=
      Nat.add_le_add_left (Nat.mul_le_mul_right C hV) B
    have htail := ih (a+product i h) (B+h.2.natAbs*C) hsmall
      (fun u hu => hk u (List.mem_cons_of_mem _ hu))
    have hcap : scanCap A K (B+h.2.natAbs*C) (variation hs) ≤ M := by
      change max (B+h.2.natAbs*C+variation hs*C) (max C (variation hs)) ≤ M
      have hVeq : V = h.2.natAbs + variation hs := rfl
      rw [hVeq,Nat.add_mul] at hM1
      exact Nat.max_le.mpr ⟨by omega,Nat.max_le.mpr ⟨hM2,Nat.le_trans hVr hM3⟩⟩
    intro z hz
    change z.natAbs ≤ M
    change z ∈ [a,i,h.1,h.2,i-h.1,activation i h,product i h,a+product i h] ++ _ at hz
    rcases List.mem_append.mp hz with hz | hz
    · simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Nat.le_trans ha (by omega)
      · exact Nat.le_trans hi (by omega)
      · exact Nat.le_trans hk' (by omega)
      · exact Nat.le_trans hV hM3
      · exact Nat.le_trans hd hM2
      · exact Nat.le_trans ha' hM2
      · exact Nat.le_trans hp (Nat.le_trans (Nat.mul_le_mul_right C hV) (by omega))
      · exact Nat.le_trans hsmall (Nat.le_trans hn hM1)
    · exact Nat.le_trans (htail z hz) hcap

def accCap (d By A K V : Nat) : Nat := d*By+V*(A+K)+d/2

def fullCap (d By A K V : Nat) : Nat :=
  max (accCap d By A K V) (max (A+K) (max V (max d (4*By))))

def bias (d : Nat) (y0 : Int) : Int := (d:Int)*y0

def numerator (i : Int) (d : Nat) (y0 : Int) (hs : List Hinge) : Int :=
  accumulate i (bias d y0) hs + (d/2 : Nat)

def rounded (i : Int) (d : Nat) (y0 : Int) (hs : List Hinge) : Int :=
  numerator i d y0 hs / (d:Int)

theorem bias_bound (d By : Nat) (y0 : Int) (hy : y0.natAbs≤By) :
    (bias d y0).natAbs ≤ d*By := by
  rw [bias,Int.natAbs_mul]
  simpa using Nat.mul_le_mul_left d hy

theorem numerator_bound (i y0 : Int) (hs : List Hinge) (d By A K : Nat)
    (hi : i.natAbs≤A) (hy : y0.natAbs≤By) (hk : ∀ h∈hs,h.1.natAbs≤K) :
    (numerator i d y0 hs).natAbs ≤ accCap d By A K (variation hs) := by
  have ha := accumulate_bound i (bias d y0) hs A K (d*By) hi (bias_bound d By y0 hy) hk
  have hh := Int.natAbs_add_le (accumulate i (bias d y0) hs) (d/2 : Nat)
  change (numerator i d y0 hs).natAbs ≤ (accumulate i (bias d y0) hs).natAbs + d/2 at hh
  unfold accCap
  omega

theorem scan_full_bound (i y0 : Int) (hs : List Hinge) (d By A K : Nat)
    (hi : i.natAbs≤A) (hy : y0.natAbs≤By) (hk : ∀ h∈hs,h.1.natAbs≤K) :
    ∀ z ∈ scanIntermediates i (bias d y0) hs,z.natAbs ≤ fullCap d By A K (variation hs) := by
  intro z hz
  have h := scan_trace_bound i (bias d y0) hs A K (d*By) hi (bias_bound d By y0 hy) hk z hz
  apply Nat.le_trans h
  unfold scanCap fullCap accCap
  omega

theorem abs_le_int_pair (x : Int) (M : Nat) :
    x.natAbs≤M ↔ -(M:Int)≤x ∧ x≤(M:Int) := by
  cases x <;> simp <;> omega

theorem rounded_bound (i y0 : Int) (hs : List Hinge) (d By A K : Nat)
    (hd : 0<d) (hi : i.natAbs≤A) (hy : y0.natAbs≤By) (hk : ∀ h∈hs,h.1.natAbs≤K) :
    (rounded i d y0 hs).natAbs ≤ accCap d By A K (variation hs) := by
  let M := accCap d By A K (variation hs)
  have h := (abs_le_int_pair _ M).mp (numerator_bound i y0 hs d By A K hi hy hk)
  have hd' : (0:Int)<d := by omega
  have hm : (0:Int)≤M := by omega
  have hm1 : (M:Int)*1 ≤ (M:Int)*(d:Int) := Int.mul_le_mul_of_nonneg_left (by omega) hm
  have hm2 : -(M:Int)*(d:Int) ≤ -(M:Int)*1 :=
    Int.mul_le_mul_of_nonpos_left (by omega) (by omega)
  apply (abs_le_int_pair _ M).mpr
  exact ⟨Int.le_ediv_of_mul_le hd' (by omega),Int.ediv_le_of_le_mul hd' (by omega)⟩

/-- If height coefficients are generated, successive differences and second
differences need their own storage, independent of accumulator cancellation. -/
theorem coefficient_width (a b c : Int) (By : Nat)
    (ha : a.natAbs≤By) (hb : b.natAbs≤By) (hc : c.natAbs≤By) :
    (b-a).natAbs≤2*By ∧ ((c-b)-(b-a)).natAbs≤4*By := by
  have h1 := Int.natAbs_sub_le b a
  have h2 := Int.natAbs_sub_le c b
  have h3 := Int.natAbs_sub_le (c-b) (b-a)
  omega

def magnitudeBits (M : Nat) : Nat := if M=0 then 0 else M.log2+1

theorem magnitude_fits (M : Nat) : M < 2^(magnitudeBits M) := by
  unfold magnitudeBits
  split
  · rename_i h; simp [h]
  · exact Nat.lt_log2_self

theorem magnitude_minimal (M b : Nat) (h : M<2^b) : magnitudeBits M ≤ b := by
  unfold magnitudeBits
  split
  · omega
  · rename_i hm
    have hl := (Nat.log2_lt hm).mpr h
    omega

/-- The minimal symmetric bound uses one sign bit beyond the magnitude bits.
Actual BitVec decoding, not merely an assumed safe arithmetic interval. -/
def signedWidth (M : Nat) := magnitudeBits M+1

theorem signed_roundtrip (M : Nat) (x : Int) (hx : x.natAbs≤M) :
    (BitVec.ofInt (signedWidth M) x).toInt=x := by
  have hp : M<2^magnitudeBits M := magnitude_fits M
  have hb := (abs_le_int_pair x M).mp hx
  have hp' : (M:Int) < (2:Int)^magnitudeBits M := by
    have ht : (M:Int) < ((2^magnitudeBits M : Nat) : Int) := Int.ofNat_lt.mpr hp
    simpa [Int.natCast_pow] using ht
  apply BitVec.toInt_ofInt_eq_self
  · simp [signedWidth]
  · simp [signedWidth,Int.natCast_pow] at *
    omega
  · simp [signedWidth,Int.natCast_pow] at *
    omega

theorem every_scan_intermediate_roundtrip (i y0 : Int) (hs : List Hinge) (d By A K : Nat)
    (hi : i.natAbs≤A) (hy : y0.natAbs≤By) (hk : ∀ h∈hs,h.1.natAbs≤K) :
    ∀ z ∈ scanIntermediates i (bias d y0) hs,
      (BitVec.ofInt (signedWidth (fullCap d By A K (variation hs))) z).toInt=z :=
  fun z hz => signed_roundtrip _ z (scan_full_bound i y0 hs d By A K hi hy hk z hz)

theorem rounding_roundtrip (i y0 : Int) (hs : List Hinge) (d By A K : Nat)
    (hd : 0<d) (hi : i.natAbs≤A) (hy : y0.natAbs≤By) (hk : ∀ h∈hs,h.1.natAbs≤K) :
    let W := signedWidth (fullCap d By A K (variation hs))
    (BitVec.ofInt W (numerator i d y0 hs)).toInt = numerator i d y0 hs ∧
    (BitVec.ofInt W (rounded i d y0 hs)).toInt = rounded i d y0 hs ∧
    (BitVec.ofInt W (d:Int)).toInt=(d:Int) := by
  let M := fullCap d By A K (variation hs)
  have hcap : accCap d By A K (variation hs)≤M := Nat.le_max_left _ _
  have hD : d≤M := by unfold M fullCap; omega
  exact ⟨signed_roundtrip M _ (Nat.le_trans (numerator_bound i y0 hs d By A K hi hy hk) hcap),
    signed_roundtrip M _ (Nat.le_trans (rounded_bound i y0 hs d By A K hd hi hy hk) hcap),
    signed_roundtrip M _ (by simpa using hD)⟩

/-- The prior accumulator-only expression is insufficient for the subtraction
when the corresponding coefficient is zero. -/
theorem zero_weight_subtraction_counterexample :
    let M := accCap 1 1 11 11 (variation [(-11,0)])
    (11-(-11):Int).natAbs>M ∧ (product 11 (-11,0)).natAbs≤M := by decide

end HingeSignedWidth
