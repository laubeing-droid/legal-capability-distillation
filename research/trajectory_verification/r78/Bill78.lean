import Init

namespace Bill78

-- A finite population, with multiplicities. All dimensions have the same
-- population and the same fallback event. Use an integral unit per dimension.
inductive Axis where
  | ops | traffic | elapsed
  deriving DecidableEq

structure Case where
  mass : Nat
  fallback : Bool
  direct : Axis → Nat
  main : Axis → Nat
  extra : Axis → Nat

def total (xs : List Case) (f : Case → Nat) := (xs.map (fun x => x.mass * f x)).sum
def population (xs : List Case) := total xs (fun _ => 1)
def called (xs : List Case) := total xs (fun x => if x.fallback then 1 else 0)
def refBill (xs : List Case) (d : Axis) := total xs (fun x => x.direct d)
def first (xs : List Case) (d : Axis) := total xs (fun x => x.main d)
def incurred (xs : List Case) (d : Axis) :=
  total xs (fun x => if x.fallback then x.extra d else 0)

def run (xs : List Case) (d : Axis) :=
  total xs (fun x => if x.fallback then x.main d + x.extra d else x.main d)

theorem split (xs : List Case) (d : Axis) :
    run xs d = first xs d + incurred xs d := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold run first incurred total at *
    cases h : x.fallback <;> simp only [List.map_cons,List.sum_cons,h,Bool.false_eq_true,
      if_true,if_false,Nat.mul_add,Nat.mul_zero,ih] <;> omega

theorem noneCharged (xs : List Case) (h : called xs = 0) (d : Axis) :
    incurred xs d = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [called,total,List.map_cons,List.sum_cons,Nat.add_eq_zero_iff] at h
    have z := ih h.2
    unfold incurred total at *
    simp only [List.map_cons,List.sum_cons,z,Nat.add_zero]
    cases e : x.fallback <;> simp [e] at h ⊢
    simp [h.1]

-- Clear the denominators of the proposed expression and of the
-- observed conditional increment respectively. No division at zero.
def printed (xs : List Case) (d : Axis) :=
  first xs d * population xs + called xs * refBill xs d
def fits (xs : List Case) :=
  ∀ d, printed xs d < refBill xs d * population xs
def cheaper (xs : List Case) :=
  ∀ d, run xs d < refBill xs d

theorem exactCondition (xs : List Case) (d : Axis) :
    run xs d * population xs = printed xs d ↔
      incurred xs d * population xs = called xs * refBill xs d := by
  rw [split, Nat.add_mul, printed, Nat.add_left_cancel_iff]

theorem validSpecialCase (xs : List Case) (positive : 0 < population xs)
    (equalMeans : ∀ d, incurred xs d * population xs = called xs * refBill xs d) :
    cheaper xs ↔ fits xs := by
  apply forall_congr'
  intro d
  rw [← (exactCondition xs d).mpr (equalMeans d)]
  exact (Nat.mul_lt_mul_right positive).symm

-- At least one tick of residual per dimension iff there is strict expected
-- dominance. An individual dimension with zero reference cannot pass.
def gap (xs : List Case) (d : Axis) := refBill xs d - (first xs d + incurred xs d)
def minimumGap (xs : List Case) :=
  min (gap xs .ops) (min (gap xs .traffic) (gap xs .elapsed))

theorem joint (xs : List Case) : cheaper xs ↔ 0 < minimumGap xs := by
  simp only [cheaper,minimumGap,gap,split]
  constructor
  · intro h
    have a := h .ops
    have b := h .traffic
    have c := h .elapsed
    omega
  · intro h d
    cases d <;> omega

-- If the total construction burden is fixed, a strictly positive
-- integral slack pays for it after finitely many identical batches.
def amortized (xs : List Case) (fixed : Axis → Nat) (n : Nat) :=
  ∀ d, fixed d + n * run xs d < n * refBill xs d

theorem finiteBatches (xs : List Case) (fixed : Axis → Nat) :
    (∃ N, ∀ n, N ≤ n → amortized xs fixed n) ↔ 0 < minimumGap xs := by
  rw [← joint]
  constructor
  · rintro ⟨n,h⟩ d
    have a := h n (Nat.le_refl _) d
    exact Nat.lt_of_not_ge fun bad => by
      have b := Nat.mul_le_mul_left n bad
      omega
  · intro cheaper'
    refine ⟨1 + fixed .ops + fixed .traffic + fixed .elapsed,?_⟩
    intro n hn d
    have f : fixed d < n := by cases d <;> omega
    have e := Nat.mul_le_mul_left n (show run xs d + 1 ≤ refBill xs d from cheaper' d)
    rw [Nat.mul_add, Nat.mul_one] at e
    omega

-- With no trustworthy mean equality, a pathwise upper bound on the
-- extra cost supplies a conservative sufficient condition.
theorem capped (xs : List Case) (d : Axis) (k : Nat)
    (cap : ∀ x ∈ xs, x.fallback = true → x.extra d ≤ k) :
    incurred xs d ≤ called xs * k := by
  induction xs with
  | nil => simp [incurred,total]
  | cons x xs ih =>
    have b := ih (fun y hy => cap y (List.mem_cons_of_mem _ hy))
    have c := cap x (by simp)
    simp only [incurred,called,total,List.map_cons,List.sum_cons,Nat.add_mul] at b ⊢
    apply Nat.add_le_add _ b
    cases h : x.fallback
    · simp
    · simp only [if_true,Nat.mul_one]
      exact Nat.mul_le_mul_left _ (c h)

def fixture (hard : Bool) (base : Nat) : List Case :=
  [⟨1,!hard,fun _ => 1,fun _ => base,fun _ => 1⟩,
   ⟨1, hard,fun _ => 9,fun _ => base,fun _ => 9⟩]

theorem falsePositive :
    fits (fixture true 1) ∧ ¬cheaper (fixture true 1) ∧
    ∀ d, run (fixture true 1) d = 11 ∧ refBill (fixture true 1) d = 10 ∧
      printed (fixture true 1) d = 14 ∧ refBill (fixture true 1) d * population (fixture true 1) = 20 := by
  exact ⟨fun _ => (show 14 < 20 by decide), fun h => (show ¬11 < 10 by decide) (h .ops),
    fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩

theorem falseNegative :
    ¬fits (fixture false 3) ∧ cheaper (fixture false 3) ∧
    ∀ d, run (fixture false 3) d = 7 ∧ printed (fixture false 3) d = 22 := by
  exact ⟨fun h => (show ¬22 < 20 by decide) (h .ops), fun _ => (show 7 < 10 by decide),
    fun _ => ⟨rfl,rfl⟩⟩

end Bill78
