import GroupB19

namespace CoverTent462

def absQ (x : Rat) : Rat := max x (-x)
def relu (x : Rat) : Rat := max 0 x

def distInf : Nat → (Nat → Rat) → (Nat → Rat) → Rat
  | 0, _, _ => 0
  | n+1, a,b => max (distInf n a b) (absQ (a n-b n))

theorem dist_nonneg (d : Nat) (a b : Nat → Rat) :
    0 ≤ distInf d a b := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [distInf]
    grind

theorem dist_self (d : Nat) (a : Nat → Rat) :
    distInf d a a = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [distInf, ih, absQ]
    grind

theorem dist_sym (d : Nat) (a b : Nat → Rat) :
    distInf d a b = distInf d b a := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [distInf, ih, absQ]
    grind

theorem dist_triangle (d : Nat) (a b c : Nat → Rat) :
    distInf d a c ≤ distInf d a b + distInf d b c := by
  induction d with
  | zero => simp [distInf] <;> grind
  | succ d ih =>
    simp only [distInf,absQ]
    grind

theorem coordinate_le (d : Nat) (a b : Nat → Rat) {j : Nat} (h : j < d) :
    absQ (a j-b j) ≤ distInf d a b := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hj : j = d
    · subst j
      unfold distInf
      grind
    · have ht := ih (by omega : j < d)
      unfold distInf
      grind

theorem reverse_triangle (d : Nat) (a b c : Nat → Rat) :
    absQ (distInf d a c-distInf d b c) ≤ distInf d a b := by
  have h1 := dist_triangle d a b c
  have h2 := dist_triangle d b a c
  rw [dist_sym d b a] at h2
  unfold absQ
  grind

-- The existing exact finite pigeonhole proof is imported verbatim.
theorem fixed_observation_code_capacity (d M bits : Nat)
    (targets : Fin M → Nat → Rat) (decode : Fin (2^bits) → Nat → Rat)
    (encode : Fin M → Fin (2^bits)) (epsilon : Rat)
    (separate : ∀ i j, i ≠ j → 2*epsilon < distInf d (targets i) (targets j))
    (covers : ∀ i, distInf d (targets i) (decode (encode i)) ≤ epsilon) :
    M ≤ 2^bits := by
  apply GroupB19.finiteInjectionBound19 encode
  intro i j heq
  by_cases hs : i = j
  · exact hs
  · have ht := separate i j hs
    have h1 := covers i
    have h2 := covers j
    rw [←heq] at h2
    have hT := dist_triangle d (targets i) (decode (encode i)) (targets j)
    rw [dist_sym d (decode (encode i)) (targets j)] at hT
    have hf : False := by grind
    exact hf.elim

-- Explicit ReLU program for the L∞ norm and two tent operators.
def reluAbs (x : Rat) : Rat := relu x + relu (-x)
def reluMax (a b : Rat) : Rat := a + relu (b-a)

theorem relu_abs_exact (x : Rat) : reluAbs x = absQ x := by
  unfold reluAbs relu absQ
  grind
theorem relu_max_exact (a b : Rat) : reluMax a b = max a b := by
  unfold reluMax relu
  grind

def normCircuit : Nat → (Nat → Rat) → (Nat → Rat) → Rat × Nat
  | 0, _, _ => (0,0)
  | n+1,a,b =>
     let prev := normCircuit n a b
     (reluMax prev.1 (reluAbs (a n-b n)), prev.2+3)

theorem norm_circuit_exact (d : Nat) (a b : Nat → Rat) :
    (normCircuit d a b).1 = distInf d a b ∧
    (normCircuit d a b).2 = 3*d := by
  induction d with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    constructor
    · change reluMax (normCircuit d a b).1 (reluAbs (a d-b d)) =
        max (distInf d a b) (absQ (a d-b d))
      rw [relu_max_exact,relu_abs_exact,ih.1]
    · change (normCircuit d a b).2+3 = 3*(d+1)
      rw [ih.2]
      omega

def tent (d : Nat) (L r : Rat) (center x : Nat → Rat) : Rat :=
    relu (L*r - L*(normCircuit d x center).1)
def tentNegative (d : Nat) (L r : Rat) (center x : Nat → Rat) : Rat := -tent d L r center x
def tentGates (d : Nat) : Nat := 3*d+1

theorem tent_gate_exact (d : Nat) (center x : Nat → Rat) :
    (normCircuit d x center).2+1 = tentGates d := by
  rw [(norm_circuit_exact d x center).2]
  rfl

theorem tent_center (d : Nat) (L r : Rat) (center : Nat → Rat)
    (hL : 0 ≤ L) (hr : 0 ≤ r) :
    tent d L r center center = L*r ∧ tentNegative d L r center center = -(L*r) := by
  unfold tentNegative tent relu
  rw [(norm_circuit_exact d center center).1,dist_self]
  have h := Rat.mul_nonneg hL hr
  grind

theorem tent_zero_outside (d : Nat) (L r : Rat) (center x : Nat → Rat)
    (hL : 0 ≤ L) (hr : r ≤ distInf d x center) :
    tent d L r center x = 0 ∧ tentNegative d L r center x = 0 := by
  unfold tentNegative tent relu
  rw [(norm_circuit_exact d x center).1]
  have h := Rat.mul_le_mul_of_nonneg_left hr hL
  grind

private theorem relu_lipschitz (a b : Rat) :
    absQ (relu a-relu b) ≤ absQ (a-b) := by
  unfold relu absQ
  grind

private theorem abs_neg (x : Rat) : absQ (-x) = absQ x := by
  unfold absQ
  grind

private theorem abs_scale (a x : Rat) (ha : 0 ≤ a) :
    absQ (a*x) = a*absQ x := by
  unfold absQ
  by_cases hx : x ≤ -x
  · have h := Rat.mul_le_mul_of_nonneg_left hx ha
    have hh : a*(-x) = -(a*x) := by grind
    rw [hh] at h
    rw [Rat.max_def, if_pos h, Rat.max_def, if_pos hx]
    grind
  · have hx' : -x ≤ x := by grind
    have h := Rat.mul_le_mul_of_nonneg_left hx' ha
    have hh : a*(-x) = -(a*x) := by grind
    rw [hh] at h
    by_cases he : a*x ≤ -(a*x)
    · rw [Rat.max_def, if_pos he, Rat.max_def, if_neg hx]
      grind
    · rw [Rat.max_def, if_neg he, Rat.max_def, if_neg hx]

theorem tent_lipschitz (d : Nat) (L r : Rat) (center x y : Nat → Rat)
    (hL : 0 ≤ L) :
    absQ (tent d L r center x - tent d L r center y) ≤ L*distInf d x y := by
  unfold tent
  rw [(norm_circuit_exact d x center).1,(norm_circuit_exact d y center).1]
  have h := relu_lipschitz (L*r-L*distInf d x center) (L*r-L*distInf d y center)
  have hr := reverse_triangle d x y center
  have hm : L*r-L*distInf d x center-(L*r-L*distInf d y center) =
      -(L*(distInf d x center-distInf d y center)) := by grind
  rw [hm,abs_neg,abs_scale L _ hL] at h
  exact Rat.le_trans h (Rat.mul_le_mul_of_nonneg_left hr hL)

theorem negative_tent_lipschitz (d : Nat) (L r : Rat) (center x y : Nat → Rat)
    (hL : 0 ≤ L) :
    absQ (tentNegative d L r center x - tentNegative d L r center y) ≤ L*distInf d x y := by
  unfold tentNegative
  have h := tent_lipschitz d L r center x y hL
  unfold absQ at *
  grind

theorem identical_calibration (d : Nat) (L r : Rat)
    (center : Nat → Rat) (samples : List (Nat → Rat))
    (hL : 0 ≤ L) (hgap : ∀ x, x ∈ samples → r ≤ distInf d x center) :
    samples.map (fun x => (x, tent d L r center x)) =
    samples.map (fun x => (x, tentNegative d L r center x)) := by
  induction samples with
  | nil => rfl
  | cons x xs ih =>
    have hz := tent_zero_outside d L r center x hL (hgap x (by simp))
    have ht : ∀ y, y ∈ xs → r ≤ distInf d y center := fun y hy => hgap y (by simp [hy])
    simp only [List.map_cons, hz.1, hz.2, ih ht]

theorem worst_case_at_center (d : Nat) (L r : Rat) (center : Nat → Rat) (v : Rat)
    (hL : 0 ≤ L) (hr : 0 ≤ r) :
    L*r ≤ max (absQ (v - tent d L r center center))
      (absQ (v - tentNegative d L r center center)) := by
  rw [(tent_center d L r center hL hr).1,(tent_center d L r center hL hr).2]
  unfold absQ
  grind

theorem sample_only_error_floor (d : Nat) (L r : Rat)
    (center : Nat → Rat) (samples : List (Nat → Rat))
    (fit : List ((Nat → Rat) × Rat) → (Nat → Rat) → Rat)
    (hL : 0 ≤ L) (hr : 0 ≤ r)
    (hgap : ∀ x, x ∈ samples → r ≤ distInf d x center) :
    let ap := fit (samples.map fun x => (x, tent d L r center x)) center
    let am := fit (samples.map fun x => (x, tentNegative d L r center x)) center
    ap = am ∧ L*r ≤ max (absQ (ap - tent d L r center center))
      (absQ (am - tentNegative d L r center center)) := by
  dsimp only
  rw [←identical_calibration d L r center samples hL hgap]
  exact ⟨rfl,worst_case_at_center d L r center _ hL hr⟩

-- Finite-grid covering witness. For every positive n with n^d > M, the
-- grid {0,1/n,...,(n-1)/n}^d contains a point at least 1/(2n) away.
def digit (n raw : Nat) : Nat → Nat
  | 0 => raw%n
  | j+1 => digit n (raw/n) j

def gridPoint (n raw : Nat) (j : Nat) : Rat :=
  (digit n raw j : Rat) / (n : Rat)

theorem digit_lt {n : Nat} (hn : 0 < n) (raw j : Nat) :
    digit n raw j < n := by
  induction j generalizing raw with
  | zero => exact Nat.mod_lt _ hn
  | succ j ih => exact ih (raw/n)

theorem grid_domain {n : Nat} (hn : 0 < n) (raw j : Nat) :
    0 ≤ gridPoint n raw j ∧ gridPoint n raw j < 1 := by
  have hnq := Rat.natCast_pos.mpr hn
  have hd := Rat.natCast_lt_natCast.mpr (digit_lt hn raw j)
  have hp := Rat.natCast_nonneg (a:=digit n raw j)
  unfold gridPoint
  constructor
  · change 0 ≤ (digit n raw j : Rat)*(n : Rat)⁻¹
    exact Rat.mul_nonneg hp (Rat.le_of_lt (Rat.inv_pos.mpr hnq))
  · apply (Rat.div_lt_iff hnq).2
    grind

theorem digits_injective_on_bound {n : Nat} (hn : 0 < n) (d i j : Nat)
    (hi : i < n^d) (hj : j < n^d)
    (h : ∀ k, k < d → digit n i k = digit n j k) :
    i = j := by
  induction d generalizing i j with
  | zero => simp only [Nat.pow_zero] at hi hj; omega
  | succ d ih =>
    have h0 := h 0 (by omega)
    have he : i % n = j % n := h0
    have h1 : ∀ k, k < d → digit n (i/n) k = digit n (j/n) k := by
      intro k hk
      exact h (k+1) (by omega)
    have hdi : i/n < n^d := (Nat.div_lt_iff_lt_mul hn).2 (by simpa [Nat.pow_succ] using hi)
    have hdj : j/n < n^d := (Nat.div_lt_iff_lt_mul hn).2 (by simpa [Nat.pow_succ] using hj)
    have hdiv := ih (i/n) (j/n) hdi hdj h1
    calc
      i = i%n+n*(i/n) := (Nat.mod_add_div i n).symm
      _ = j%n+n*(j/n) := by rw [he,hdiv]
      _ = j := Nat.mod_add_div j n

theorem grid_separated {n : Nat} (hn : 0 < n) (d : Nat)
    (i j : Fin (n^d)) (hij : i ≠ j) :
    1/(n : Rat) ≤ distInf d (gridPoint n i.val) (gridPoint n j.val) := by
  classical
  have hdiff : ∃ k, k < d ∧ digit n i.val k ≠ digit n j.val k := by
    by_cases hs : ∃ k, k < d ∧ digit n i.val k ≠ digit n j.val k
    · exact hs
    · have he : ∀ k, k < d → digit n i.val k = digit n j.val k := by
        intro k hk
        by_cases hh : digit n i.val k = digit n j.val k
        · exact hh
        · exact (hs ⟨k,hk,hh⟩).elim
      exact (hij (Fin.ext (digits_injective_on_bound hn d i.val j.val i.isLt j.isLt he))).elim
  obtain ⟨k,hk,hkNe⟩ := hdiff
  have hcoord := coordinate_le d (gridPoint n i.val) (gridPoint n j.val) hk
  have hnq := Rat.natCast_pos.mpr hn
  have hgap : 1/(n : Rat) ≤ absQ (gridPoint n i.val k-gridPoint n j.val k) := by
    rcases Nat.lt_or_gt_of_ne hkNe with hlt | hgt
    · have hNat : digit n i.val k + 1 ≤ digit n j.val k := by omega
      have hq := Rat.natCast_le_natCast.mpr hNat
      rw [Rat.natCast_add,Rat.natCast_ofNat] at hq
      unfold gridPoint absQ
      have hi := Rat.mul_le_mul_of_nonneg_right hq (Rat.le_of_lt (Rat.inv_pos.mpr hnq))
      grind
    · have hNat : digit n j.val k + 1 ≤ digit n i.val k := by omega
      have hq := Rat.natCast_le_natCast.mpr hNat
      rw [Rat.natCast_add,Rat.natCast_ofNat] at hq
      unfold gridPoint absQ
      have hi := Rat.mul_le_mul_of_nonneg_right hq (Rat.le_of_lt (Rat.inv_pos.mpr hnq))
      grind
  grind

theorem finite_grid_cover_gap (n d M : Nat) (hn : 0 < n) (hBig : M < n^d)
    (samples : Fin M → Nat → Rat) :
    ∃ i : Fin (n^d), ∀ j : Fin M,
      1/(2*(n : Rat)) ≤ distInf d (gridPoint n i.val) (samples j) := by
  classical
  by_cases he : ∃ i : Fin (n^d), ∀ j : Fin M,
      1/(2*(n : Rat)) ≤ distInf d (gridPoint n i.val) (samples j)
  · exact he
  · have hc : ∀ i : Fin (n^d), ∃ j : Fin M,
        distInf d (gridPoint n i.val) (samples j) < 1/(2*(n : Rat)) := by
      intro i
      by_cases hi : ∃ j : Fin M, distInf d (gridPoint n i.val) (samples j) < 1/(2*(n : Rat))
      · exact hi
      · have hh : ∀ j : Fin M, 1/(2*(n : Rat)) ≤ distInf d (gridPoint n i.val) (samples j) := by
          intro j
          by_cases hlt : distInf d (gridPoint n i.val) (samples j) < 1/(2*(n : Rat))
          · exact (hi ⟨j,hlt⟩).elim
          · grind
        exact (he ⟨i,hh⟩).elim
    let enc : Fin (n^d) → Fin M := fun i => Classical.choose (hc i)
    obtain ⟨i,j,hNe,hEq⟩ := GroupB19.finitePigeonholeCollision19 hBig enc
    have hci := Classical.choose_spec (hc i)
    have hcj := Classical.choose_spec (hc j)
    change distInf d (gridPoint n i.val) (samples (enc i)) < _ at hci
    change distInf d (gridPoint n j.val) (samples (enc j)) < _ at hcj
    rw [←hEq] at hcj
    have htri := dist_triangle d (gridPoint n i.val) (samples (enc i)) (gridPoint n j.val)
    rw [dist_sym d (samples (enc i)) (gridPoint n j.val)] at htri
    have hsep := grid_separated hn d i j hNe
    have hnq := Rat.natCast_pos.mpr hn
    have hn0 : (n : Rat) ≠ 0 := by grind
    have h2n0 : (2*(n : Rat)) ≠ 0 := by grind
    have hInv : (1/(2*(n : Rat)))+(1/(2*(n : Rat))) = 1/(n : Rat) := by
      have h1 := Rat.mul_inv_cancel (a := (n : Rat)) hn0
      have h2 := Rat.mul_inv_cancel (a := 2*(n : Rat)) h2n0
      grind
    have hcon : False := by grind
    exact hcon.elim

end CoverTent462
