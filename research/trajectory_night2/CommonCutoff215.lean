import Std
namespace CommonCutoff215

structure Accrual where
  day : Nat
  interest : Int
deriving DecidableEq

def beforeAt (t : Nat) (rs : List Accrual) := rs.filter (fun r => decide (r.day ≤ t))
def afterAt (t : Nat) (rs : List Accrual) := rs.filter (fun r => decide (t < r.day))
def fees (rs : List Accrual) : Int := (rs.map Accrual.interest).sum

theorem before_member (t : Nat) (rs : List Accrual) (r : Accrual) :
    r ∈ beforeAt t rs ↔ r ∈ rs ∧ r.day ≤ t := by simp [beforeAt]

theorem after_member (t : Nat) (rs : List Accrual) (r : Accrual) :
    r ∈ afterAt t rs ↔ r ∈ rs ∧ t < r.day := by simp [afterAt]

theorem disjoint_cutoff (t : Nat) (rs : List Accrual) (r : Accrual) :
    ¬ (r ∈ beforeAt t rs ∧ r ∈ afterAt t rs) := by
  simp [before_member,after_member]
  omega

theorem cutoff_conserves (t : Nat) (rs : List Accrual) :
    fees (beforeAt t rs) + fees (afterAt t rs) = fees rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : r.day ≤ t
    · have hn : ¬ t < r.day := by omega
      simp [fees,beforeAt,afterAt,h,hn] at ih ⊢
      omega
    · have hp : t < r.day := by omega
      simp [fees,beforeAt,afterAt,h,hp] at ih ⊢
      omega

def comparisonAmount (principal : Int) (cutoff : Nat) (rs : List Accrual) :=
  principal + fees (beforeAt cutoff rs)

def laterAmount (cutoff : Nat) (rs : List Accrual) := fees (afterAt cutoff rs)

theorem amount_exact (principal : Int) (cutoff : Nat) (rs : List Accrual) :
    comparisonAmount principal cutoff rs + laterAmount cutoff rs = principal + fees rs := by
  have h := cutoff_conserves cutoff rs
  unfold comparisonAmount laterAmount
  omega

theorem cutoff_equal_before (r : Accrual) (t : Nat) (h : r.day = t) :
    beforeAt t [r] = [r] ∧ afterAt t [r] = [] := by simp [beforeAt,afterAt,h]

theorem cutoff_comparison_reversal :
    let rows : List Accrual := [⟨1,11⟩,⟨2,19⟩]
    comparisonAmount 185 1 rows = 196 ∧
    laterAmount 1 rows = 19 ∧ comparisonAmount 185 1 rows < 200 ∧
    200 < 185 + fees rows := by decide

-- Exact discrete segment with independently supplied principal and daily rate.
structure RateSpan where
  first : Nat
  days : Nat
  principal : Rat
  dailyRate : Rat

def prefixDays (s : RateSpan) (cutoff : Nat) : Nat := min s.days (cutoff + 1 - s.first)
def suffixDays (s : RateSpan) (cutoff : Nat) : Nat := s.days - prefixDays s cutoff

theorem prefix_day_iff (s : RateSpan) (t j : Nat) (h : j < s.days) :
    j < prefixDays s t ↔ s.first + j ≤ t := by
  unfold prefixDays
  omega

theorem day_count_conserves (s : RateSpan) (t : Nat) :
    prefixDays s t + suffixDays s t = s.days := by
  unfold suffixDays prefixDays
  omega

def amountFor (s : RateSpan) (days : Nat) : Rat :=
  s.principal * s.dailyRate * (days : Rat)

theorem segment_amount_conserves (s : RateSpan) (t : Nat) :
    amountFor s (prefixDays s t) + amountFor s (suffixDays s t) = amountFor s s.days := by
  have h := day_count_conserves s t
  unfold amountFor
  rw [← Rat.mul_add, ← Rat.natCast_add, h]

end CommonCutoff215
