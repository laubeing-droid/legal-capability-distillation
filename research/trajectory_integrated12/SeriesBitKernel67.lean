import RationalApprox67
import Binary

namespace SeriesBitKernel67

-- Signed magnitude width, including one bit for zero. Binary's scan has separately
-- certified sign-extension and product scratch.
def width (x : ℤ) : ℕ := x.natAbs.log2+1

def Fits (w : ℕ) (x : ℤ) := x.natAbs < 2^w

theorem width_fits (x : ℤ) : Fits (width x) x := by
  unfold Fits width
  by_cases h:x.natAbs=0
  · simp [h]
  · exact (Nat.log2_lt h).mp (by omega)

theorem fits_width (w : ℕ) (x : ℤ) (hw:0<w) (h : Fits w x) : width x≤w := by
  unfold Fits at h
  unfold width
  by_cases z:x.natAbs=0
  · simp [z]; omega
  · exact Nat.succ_le_of_lt ((Nat.log2_lt z).mpr h)

theorem fits_mono {u v : ℕ} {x : ℤ} (h : Fits u x) (le:u≤v) : Fits v x :=
  lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) le)

theorem fits_mul {u v : ℕ} {a b : ℤ} (ha : Fits u a) (hb : Fits v b) :
    Fits (u+v) (a*b) := by
  unfold Fits at *
  rw [Int.natAbs_mul,Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le ha (Nat.le_of_lt hb) (by positivity)

theorem fits_add {w : ℕ} {a b : ℤ} (ha : Fits w a) (hb : Fits w b) :
    Fits (w+1) (a+b) := by
  unfold Fits at *
  rw [Nat.pow_succ]
  have t:=Int.natAbs_add_le a b
  omega

theorem span_of_fits (w : ℕ) (x : ℤ) (h : Fits w x) : Binary.span w x := by
  unfold Fits at h
  unfold Binary.span
  have p : (x.natAbs:ℤ)<(2:ℤ)^w := by exact_mod_cast h
  omega

def mulWidth (a b : ℤ) := max (width a) (width b)

def product (a b : ℤ) := Binary.times a (mulWidth a b) b

def productFee (a b : ℤ) := Binary.scanFee (mulWidth a b) (product a b).calls

theorem product_exact (a b : ℤ) :
    (product a b).value=a*b ∧ (product a b).calls=mulWidth a b+1 := by
  apply Binary.product_scan
  exact span_of_fits _ _ (fits_mono (width_fits b) (Nat.le_max_right _ _))

theorem product_space (a b : ℤ) :
    Binary.timesRoom (2*((2:ℤ)^mulWidth a b*(2:ℤ)^mulWidth a b)) a (mulWidth a b) b := by
  let w:=mulWidth a b
  have h1:=span_of_fits w a (fits_mono (width_fits a) (Nat.le_max_left _ _))
  have h2:=span_of_fits w b (fits_mono (width_fits b) (Nat.le_max_right _ _))
  change Binary.timesRoom (2*((2:ℤ)^w*(2:ℤ)^w)) a w b
  apply Binary.product_space
  · have p : (0:ℤ)<2^w := by positivity
    omega
  · unfold Binary.box Binary.span at *; omega
  · unfold Binary.box Binary.span at *; omega
  · exact h2

theorem product_width {u v : ℕ} {a b:ℤ} (ha:Fits u a) (hb:Fits v b) :
    Fits (u+v) (product a b).value := by rw [(product_exact a b).1]; exact fits_mul ha hb

theorem scanFee_mono {u v a b : ℕ} (hu:u≤v) (hc:a≤b) :
    Binary.scanFee u a≤Binary.scanFee v b := by
  unfold Binary.scanFee Binary.frameBits
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))

theorem product_fee_bound (H : ℕ) (a b : ℤ) (hH:0<H) (ha:Fits H a) (hb:Fits H b) :
    productFee a b ≤ Binary.scanFee H (H+1) := by
  have w:mulWidth a b≤H:=max_le (fits_width H a hH ha) (fits_width H b hH hb)
  unfold productFee
  rw [(product_exact a b).2]
  exact scanFee_mono w (by omega)

-- All direct signed additions (and small coefficient arithmetic) are charged
-- at the old binary frame width, not as a free rational operation.
def addFee (a b : ℤ) := 128*Binary.frameBits (mulWidth a b)

theorem add_fee_bound (H : ℕ) (a b : ℤ) (hH:0<H) (ha:Fits H a) (hb:Fits H b) :
    addFee a b ≤ 128*Binary.frameBits H := by
  have w:mulWidth a b≤H:=max_le (fits_width H a hH ha) (fits_width H b hH hb)
  unfold addFee Binary.frameBits
  exact Nat.mul_le_mul_left _ (by omega)

structure State where
  term : ℤ
  total : ℤ
  den : ℤ

def StateFits (w : ℕ) (s : State) := Fits w s.term ∧ Fits w s.total ∧ Fits w s.den

def termQ (s : State) : ℚ := (s.term:ℚ)/(s.den:ℚ)
def totalQ (s : State) : ℚ := (s.total:ℚ)/(s.den:ℚ)

structure Step where
  state : State
  fee : ℕ
  mulCalls : ℕ

-- One actual common-denominator update. No gcd/normalization or rational
-- arithmetic is executed in the loop. Every product is the existing Binary.times.
def step (p q a b : ℤ) (s : State) : Step :=
  let c := product p a
  let d := product q b
  let t := product s.term c.value
  let l := product s.total d.value
  let e := product s.den d.value
  ⟨⟨t.value,l.value+t.value,e.value⟩,
    productFee p a+productFee q b+productFee s.term c.value+
      productFee s.total d.value+productFee s.den d.value+addFee l.value t.value,
    c.calls+d.calls+t.calls+l.calls+e.calls⟩

theorem step_fields (p q a b : ℤ) (s : State) :
    (step p q a b s).state = ⟨s.term*(p*a),s.total*(q*b)+s.term*(p*a),s.den*(q*b)⟩ := by
  simp only [step,(product_exact _ _).1]

theorem step_positive (p q a b : ℤ) (s : State) (hq:0<q) (hb:0<b) (hd:0<s.den) :
    0<(step p q a b s).state.den := by rw [step_fields]; dsimp; positivity

theorem step_semantics (p q a b : ℤ) (s : State) (hq:0<q) (hb:0<b) (hd:0<s.den) :
    termQ (step p q a b s).state=termQ s*((p:ℚ)/q)*((a:ℚ)/b) ∧
    totalQ (step p q a b s).state=totalQ s+termQ (step p q a b s).state := by
  rw [step_fields]
  have hq' : (q:ℚ)≠0 := by exact_mod_cast (ne_of_gt hq)
  have hb' : (b:ℚ)≠0 := by exact_mod_cast (ne_of_gt hb)
  have hd' : (s.den:ℚ)≠0 := by exact_mod_cast (ne_of_gt hd)
  simp only [termQ,totalQ,Int.cast_mul,Int.cast_add]
  constructor <;> field_simp <;> ring

theorem step_width (p q a b : ℤ) (s : State) (W L C : ℕ)
    (hp:Fits L p) (hq:Fits L q) (ha:Fits C a) (hb:Fits C b) (hs:StateFits W s) :
    StateFits (W+L+C+1) (step p q a b s).state := by
  rw [step_fields]
  have c:=fits_mul hp ha
  have d:=fits_mul hq hb
  obtain ⟨ht,hl,he⟩:=hs
  have t:=fits_mul ht c
  have l:=fits_mul hl d
  have e:=fits_mul he d
  change Fits _ _ ∧ Fits _ _ ∧ Fits _ _
  rw [← Nat.add_assoc W L C] at *
  exact ⟨fits_mono t (by omega),fits_add l t,fits_mono e (by omega)⟩

def stepFeeBound (H : ℕ) := 5*Binary.scanFee H (H+1)+128*Binary.frameBits H

theorem step_fee (p q a b : ℤ) (s : State) (W L C : ℕ)
    (hp:Fits L p) (hq:Fits L q) (ha:Fits C a) (hb:Fits C b) (hs:StateFits W s) :
    (step p q a b s).fee≤stepFeeBound (W+L+C+1) := by
  let H:=W+L+C+1
  have pos:0<H:=by dsimp [H];omega
  obtain ⟨ht,hl,he⟩:=hs
  have c:=product_width hp ha
  have d:=product_width hq hb
  have t:=product_width ht c
  have l:=product_width hl d
  have ep:=product_fee_bound H p a pos (fits_mono hp (by dsimp [H];omega))
    (fits_mono ha (by dsimp [H];omega))
  have eq:=product_fee_bound H q b pos (fits_mono hq (by dsimp [H];omega))
    (fits_mono hb (by dsimp [H];omega))
  have et:=product_fee_bound H s.term (product p a).value pos
    (fits_mono ht (by dsimp [H];omega)) (fits_mono c (by dsimp [H];omega))
  have el:=product_fee_bound H s.total (product q b).value pos
    (fits_mono hl (by dsimp [H];omega)) (fits_mono d (by dsimp [H];omega))
  have ee:=product_fee_bound H s.den (product q b).value pos
    (fits_mono he (by dsimp [H];omega)) (fits_mono d (by dsimp [H];omega))
  have ea:=add_fee_bound H (product s.total (product q b).value).value
    (product s.term (product p a).value).value pos
    (fits_mono l (by dsimp [H];omega)) (fits_mono t (by dsimp [H];omega))
  change _ ≤ stepFeeBound H
  simp only [step,stepFeeBound]
  omega

end SeriesBitKernel67
