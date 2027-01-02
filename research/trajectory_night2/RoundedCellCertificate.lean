import Std

namespace RoundedCellCertificate

structure Term where
  coef : Int
  lo : Int
  hi : Int

def Term.minContribution (t : Term) : Int :=
  if 0 ≤ t.coef then t.coef * t.lo else t.coef * t.hi

def Term.maxContribution (t : Term) : Int :=
  if 0 ≤ t.coef then t.coef * t.hi else t.coef * t.lo

def minSum : List Term → Int
  | [] => 0
  | t :: ts => t.minContribution + minSum ts

def maxSum : List Term → Int
  | [] => 0
  | t :: ts => t.maxContribution + maxSum ts

def rawSum : List Term → List Int → Int
  | [], _ => 0
  | t :: ts, x :: xs => t.coef * x + rawSum ts xs
  | _ :: _, [] => 0

inductive Valid : List Term → List Int → Prop
  | nil : Valid [] []
  | cons (t : Term) (ts : List Term) (x : Int) (xs : List Int)
      (hlo : t.lo ≤ x) (hhi : x ≤ t.hi) (htail : Valid ts xs) :
      Valid (t :: ts) (x :: xs)

def AllNonempty : List Term → Prop
  | [] => True
  | t :: ts => t.lo ≤ t.hi ∧ AllNonempty ts

def minCornerValues : List Term → List Int
  | [] => []
  | t :: ts => (if 0 ≤ t.coef then t.lo else t.hi) :: minCornerValues ts

def maxCornerValues : List Term → List Int
  | [] => []
  | t :: ts => (if 0 ≤ t.coef then t.hi else t.lo) :: maxCornerValues ts

def floorDiv : Int → Nat → Int
  | Int.ofNat n, d => Int.ofNat (n / d)
  | Int.negSucc n, d => - Int.ofNat ((n + d) / d)

def roundDiv (m : Int) (d : Nat) : Int :=
  floorDiv (2 * m + (d : Int)) (2 * d)

theorem nat_div_bounds (n d : Nat) (hd : 0 < d) :
    (n / d) * d ≤ n ∧ n < (n / d + 1) * d := by
  have hmod : n % d < d := Nat.mod_lt n hd
  have hdecomp := Nat.div_add_mod n d
  have hcomm : (n / d) * d = d * (n / d) := Nat.mul_comm (n / d) d
  have hsucc : (n / d + 1) * d = (n / d) * d + d := Nat.succ_mul (n / d) d
  constructor
  · omega
  · rw [hsucc]
    omega

theorem floorDiv_spec (a : Int) (d : Nat) (hd : 0 < d) :
    floorDiv a d * (d : Int) ≤ a ∧
      a < (floorDiv a d + 1) * (d : Int) := by
  cases a with
  | ofNat n =>
      change ((n / d : Nat) : Int) * (d : Int) ≤ (n : Int) ∧
        (n : Int) < (((n / d : Nat) : Int) + 1) * (d : Int)
      have hb := nat_div_bounds n d hd
      have hmul : ((n / d : Nat) : Int) * (d : Int) =
          (((n / d) * d : Nat) : Int) := by rfl
      have hsum : (((n / d : Nat) : Int) + 1) =
          ((n / d + 1 : Nat) : Int) := by rfl
      have hle : (((n / d) * d : Nat) : Int) ≤ (n : Int) :=
        Int.ofNat_le.mpr hb.1
      have hlt : (n : Int) < (((n / d + 1) * d : Nat) : Int) :=
        Int.ofNat_lt.mpr hb.2
      constructor
      · rw [hmul]
        exact hle
      · rw [hsum]
        exact hlt
  | negSucc n =>
      let q : Nat := (n + d) / d
      change (- (q : Int)) * (d : Int) ≤ - ((n + 1 : Nat) : Int) ∧
        - ((n + 1 : Nat) : Int) < (- (q : Int) + 1) * (d : Int)
      have hb := nat_div_bounds (n + d) d hd
      have hb1 : q * d ≤ n + d := by
        exact hb.1
      have hb2 : n + d < (q + 1) * d := by
        exact hb.2
      have hn_lt : n < q * d := by
        have hs : (q + 1) * d = q * d + d := by
          rw [Nat.succ_mul]
        rw [hs] at hb2
        omega
      have hn1_le : n + 1 ≤ q * d := by omega
      have hqd_le : q * d ≤ n + d := hb1
      have hmulInt : (q : Int) * (d : Int) = ((q * d : Nat) : Int) := by rfl
      have hleftInt : ((n + 1 : Nat) : Int) ≤ ((q * d : Nat) : Int) :=
        Int.ofNat_le.mpr hn1_le
      have hrightInt : ((q * d : Nat) : Int) ≤ ((n + d : Nat) : Int) :=
        Int.ofNat_le.mpr hqd_le
      have hnegq : (- (q : Int)) * (d : Int) = - ((q * d : Nat) : Int) := by
        have h1 : (- (q : Int)) * (d : Int) = - ((q : Int) * (d : Int)) := by
          exact Int.neg_mul _ _
        rw [h1, hmulInt]
      have hrhs : (- (q : Int) + 1) * (d : Int) =
          - ((q * d : Nat) : Int) + (d : Int) := by
        have h1 : (- (q : Int) + 1) * (d : Int) =
            - ((q : Int) * (d : Int)) + (d : Int) := by
          rw [Int.add_mul, Int.neg_mul, Int.one_mul]
        rw [h1, hmulInt]
      constructor
      · rw [hnegq]
        omega
      · rw [hrhs]
        have hAD : ((n + 1 : Nat) : Int) + (d : Int) =
            ((n + d : Nat) : Int) + 1 := by
          have hnat : n + 1 + d = n + d + 1 := by omega
          calc
            ((n + 1 : Nat) : Int) + (d : Int) = ((n + 1 + d : Nat) : Int) := rfl
            _ = ((n + d + 1 : Nat) : Int) := by rw [hnat]
            _ = ((n + d : Nat) : Int) + 1 := rfl
        have hQlt : ((q * d : Nat) : Int) <
            ((n + 1 : Nat) : Int) + (d : Int) := by
          rw [hAD]
          omega
        omega

theorem floorDiv_unique (a : Int) (d : Nat) (hd : 0 < d)
    (q₁ q₂ : Int)
    (h₁lo : q₁ * (d : Int) ≤ a) (h₁hi : a < (q₁ + 1) * (d : Int))
    (h₂lo : q₂ * (d : Int) ≤ a) (h₂hi : a < (q₂ + 1) * (d : Int)) :
    q₁ = q₂ := by
  have hDnonneg : (0 : Int) ≤ (d : Int) := by
    have hp : (0 : Int) < (d : Int) := Int.ofNat_lt.mpr hd
    omega
  by_cases hne : q₁ = q₂
  · exact hne
  · have hcases : q₁ < q₂ ∨ q₂ < q₁ := by omega
    cases hcases with
    | inl hlt =>
        have hle : q₁ + 1 ≤ q₂ := by omega
        have hmul : (q₁ + 1) * (d : Int) ≤ q₂ * (d : Int) := by
          have hcomm1 : (q₁ + 1) * (d : Int) = (d : Int) * (q₁ + 1) :=
            Int.mul_comm (q₁ + 1) (d : Int)
          have hcomm2 : q₂ * (d : Int) = (d : Int) * q₂ :=
            Int.mul_comm q₂ (d : Int)
          rw [hcomm1, hcomm2]
          exact Int.mul_le_mul_of_nonneg_left hle hDnonneg
        omega
    | inr hlt =>
        have hle : q₂ + 1 ≤ q₁ := by omega
        have hmul : (q₂ + 1) * (d : Int) ≤ q₁ * (d : Int) := by
          have hcomm1 : (q₂ + 1) * (d : Int) = (d : Int) * (q₂ + 1) :=
            Int.mul_comm (q₂ + 1) (d : Int)
          have hcomm2 : q₁ * (d : Int) = (d : Int) * q₁ :=
            Int.mul_comm q₁ (d : Int)
          rw [hcomm1, hcomm2]
          exact Int.mul_le_mul_of_nonneg_left hle hDnonneg
        omega

theorem floorDiv_eq_iff (a : Int) (d : Nat) (hd : 0 < d) (q : Int) :
    floorDiv a d = q ↔ q * (d : Int) ≤ a ∧ a < (q + 1) * (d : Int) := by
  constructor
  · intro h
    rw [← h]
    exact floorDiv_spec a d hd
  · intro h
    have hs := floorDiv_spec a d hd
    have hu := floorDiv_unique a d hd q (floorDiv a d) h.1 h.2 hs.1 hs.2
    exact hu.symm

theorem roundDiv_eq_iff (m : Int) (d : Nat) (hd : 0 < d) (k : Int) :
    roundDiv m d = k ↔
      (2 * k - 1) * (d : Int) ≤ 2 * m ∧
      2 * m < (2 * k + 1) * (d : Int) := by
  have hd2 : 0 < 2 * d := by omega
  have hiff := floorDiv_eq_iff (2 * m + (d : Int)) (2 * d) hd2 k
  have h2d : ((2 * d : Nat) : Int) = 2 * (d : Int) := by rfl
  change floorDiv (2 * m + (d : Int)) (2 * d) = k ↔
    (2 * k - 1) * (d : Int) ≤ 2 * m ∧
      2 * m < (2 * k + 1) * (d : Int)
  rw [hiff]
  constructor
  · intro h
    have hl := h.1
    have hr := h.2
    constructor
    · have heq : (2 * k - 1) * (d : Int) =
          k * ((2 * d : Nat) : Int) - (d : Int) := by
        rw [h2d]
        rw [Int.sub_mul, Int.one_mul, Int.mul_assoc, Int.mul_left_comm k 2]
      rw [heq]
      omega
    · have heq : (2 * k + 1) * (d : Int) =
          (k + 1) * ((2 * d : Nat) : Int) - (d : Int) := by
        rw [h2d]
        simp only [Int.add_mul, Int.one_mul, Int.mul_assoc, Int.mul_left_comm] <;> omega
      rw [heq]
      omega
  · intro h
    have hl := h.1
    have hr := h.2
    constructor
    · have heq : k * ((2 * d : Nat) : Int) =
          (2 * k - 1) * (d : Int) + (d : Int) := by
        rw [h2d]
        simp only [Int.sub_mul, Int.one_mul, Int.mul_assoc, Int.mul_left_comm] <;> omega
      rw [heq]
      omega
    · have heq : (k + 1) * ((2 * d : Nat) : Int) =
          (2 * k + 1) * (d : Int) + (d : Int) := by
        rw [h2d]
        simp only [Int.add_mul, Int.one_mul, Int.mul_assoc, Int.mul_left_comm] <;> omega
      rw [heq]
      omega

theorem minContribution_le (t : Term) (x : Int)
    (hlo : t.lo ≤ x) (hhi : x ≤ t.hi) :
    t.minContribution ≤ t.coef * x := by
  unfold Term.minContribution
  by_cases hc : 0 ≤ t.coef
  · rw [if_pos hc]
    exact Int.mul_le_mul_of_nonneg_left hlo hc
  · rw [if_neg hc]
    have hcneg : t.coef ≤ 0 := by omega
    exact Int.mul_le_mul_of_nonpos_left hcneg hhi

theorem le_maxContribution (t : Term) (x : Int)
    (hlo : t.lo ≤ x) (hhi : x ≤ t.hi) :
    t.coef * x ≤ t.maxContribution := by
  unfold Term.maxContribution
  by_cases hc : 0 ≤ t.coef
  · rw [if_pos hc]
    exact Int.mul_le_mul_of_nonneg_left hhi hc
  · rw [if_neg hc]
    have hcneg : t.coef ≤ 0 := by omega
    exact Int.mul_le_mul_of_nonpos_left hcneg hlo

theorem minSum_le_rawSum (ts : List Term) (xs : List Int) (hv : Valid ts xs) :
    minSum ts ≤ rawSum ts xs := by
  induction hv with
  | nil => simp [minSum, rawSum]
  | cons t ts x xs hlo hhi htail ih =>
      have hc := minContribution_le t x hlo hhi
      simp only [minSum, rawSum]
      omega

theorem rawSum_le_maxSum (ts : List Term) (xs : List Int) (hv : Valid ts xs) :
    rawSum ts xs ≤ maxSum ts := by
  induction hv with
  | nil => simp [maxSum, rawSum]
  | cons t ts x xs hlo hhi htail ih =>
      have hc := le_maxContribution t x hlo hhi
      simp only [maxSum, rawSum]
      omega

theorem minCorner_valid : ∀ (ts : List Term),
    AllNonempty ts → Valid ts (minCornerValues ts) := by
  intro ts
  induction ts with
  | nil =>
      intro _
      exact Valid.nil
  | cons t ts ih =>
      intro h
      have hlo : t.lo ≤ t.hi := h.1
      have htail : Valid ts (minCornerValues ts) := ih h.2
      change Valid (t :: ts) ((if 0 ≤ t.coef then t.lo else t.hi) :: minCornerValues ts)
      by_cases hc : 0 ≤ t.coef
      · rw [if_pos hc]
        exact Valid.cons t ts t.lo (minCornerValues ts) (Int.le_refl t.lo) hlo htail
      · rw [if_neg hc]
        exact Valid.cons t ts t.hi (minCornerValues ts) hlo (Int.le_refl t.hi) htail

theorem maxCorner_valid : ∀ (ts : List Term),
    AllNonempty ts → Valid ts (maxCornerValues ts) := by
  intro ts
  induction ts with
  | nil =>
      intro _
      exact Valid.nil
  | cons t ts ih =>
      intro h
      have hlo : t.lo ≤ t.hi := h.1
      have htail : Valid ts (maxCornerValues ts) := ih h.2
      change Valid (t :: ts) ((if 0 ≤ t.coef then t.hi else t.lo) :: maxCornerValues ts)
      by_cases hc : 0 ≤ t.coef
      · rw [if_pos hc]
        exact Valid.cons t ts t.hi (maxCornerValues ts) hlo (Int.le_refl t.hi) htail
      · rw [if_neg hc]
        exact Valid.cons t ts t.lo (maxCornerValues ts) (Int.le_refl t.lo) hlo htail

theorem rawSum_minCornerValues (ts : List Term) :
    rawSum ts (minCornerValues ts) = minSum ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      change rawSum (t :: ts) ((if 0 ≤ t.coef then t.lo else t.hi) :: minCornerValues ts)
        = minSum (t :: ts)
      by_cases hc : 0 ≤ t.coef
      · rw [if_pos hc]
        change t.coef * t.lo + rawSum ts (minCornerValues ts) =
          t.minContribution + minSum ts
        rw [ih]
        simp [Term.minContribution, hc]
      · rw [if_neg hc]
        change t.coef * t.hi + rawSum ts (minCornerValues ts) =
          t.minContribution + minSum ts
        rw [ih]
        simp [Term.minContribution, hc]

theorem rawSum_maxCornerValues (ts : List Term) :
    rawSum ts (maxCornerValues ts) = maxSum ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      change rawSum (t :: ts) ((if 0 ≤ t.coef then t.hi else t.lo) :: maxCornerValues ts)
        = maxSum (t :: ts)
      by_cases hc : 0 ≤ t.coef
      · rw [if_pos hc]
        change t.coef * t.hi + rawSum ts (maxCornerValues ts) =
          t.maxContribution + maxSum ts
        rw [ih]
        simp [Term.maxContribution, hc]
      · rw [if_neg hc]
        change t.coef * t.lo + rawSum ts (maxCornerValues ts) =
          t.maxContribution + maxSum ts
        rw [ih]
        simp [Term.maxContribution, hc]

theorem all_round_eq_iff (base : Int) (ts : List Term) (d : Nat) (k : Int)
    (hd : 0 < d) (hNE : AllNonempty ts) :
    (∀ (xs : List Int), Valid ts xs → roundDiv (base + rawSum ts xs) d = k) ↔
      ((2 * k - 1) * (d : Int) ≤ 2 * (base + minSum ts) ∧
       2 * (base + maxSum ts) < (2 * k + 1) * (d : Int)) := by
  constructor
  · intro hall
    have hminv : Valid ts (minCornerValues ts) := minCorner_valid ts hNE
    have hmaxv : Valid ts (maxCornerValues ts) := maxCorner_valid ts hNE
    have hminRound : roundDiv (base + rawSum ts (minCornerValues ts)) d = k :=
      hall (minCornerValues ts) hminv
    have hmaxRound : roundDiv (base + rawSum ts (maxCornerValues ts)) d = k :=
      hall (maxCornerValues ts) hmaxv
    have hminEq : base + rawSum ts (minCornerValues ts) = base + minSum ts := by
      rw [rawSum_minCornerValues ts]
    have hmaxEq : base + rawSum ts (maxCornerValues ts) = base + maxSum ts := by
      rw [rawSum_maxCornerValues ts]
    rw [hminEq] at hminRound
    rw [hmaxEq] at hmaxRound
    have hminCond := (roundDiv_eq_iff (base + minSum ts) d hd k).mp hminRound
    have hmaxCond := (roundDiv_eq_iff (base + maxSum ts) d hd k).mp hmaxRound
    exact ⟨hminCond.1, hmaxCond.2⟩
  · intro hbounds xs hv
    have hlow : minSum ts ≤ rawSum ts xs := minSum_le_rawSum ts xs hv
    have hhigh : rawSum ts xs ≤ maxSum ts := rawSum_le_maxSum ts xs hv
    have hcond : (2 * k - 1) * (d : Int) ≤ 2 * (base + rawSum ts xs) ∧
        2 * (base + rawSum ts xs) < (2 * k + 1) * (d : Int) := by
      constructor <;> omega
    exact (roundDiv_eq_iff (base + rawSum ts xs) d hd k).mpr hcond

def exampleTerm : Term :=
  { coef := 1, lo := 1, hi := 5 }

theorem example_samePositiveBranch_roundingDiffers :
    Valid [exampleTerm] [1] ∧ Valid [exampleTerm] [5] ∧
    0 ≤ exampleTerm.coef ∧
    0 < rawSum [exampleTerm] [1] ∧ 0 < rawSum [exampleTerm] [5] ∧
    roundDiv (rawSum [exampleTerm] [1]) 2 = 1 ∧
    roundDiv (rawSum [exampleTerm] [5]) 2 = 3 := by
  constructor
  · exact Valid.cons exampleTerm [] 1 [] (by decide) (by decide) Valid.nil
  constructor
  · exact Valid.cons exampleTerm [] 5 [] (by decide) (by decide) Valid.nil
  constructor
  · decide
  constructor
  · decide
  constructor
  · decide
  constructor
  · decide
  · decide

end RoundedCellCertificate
