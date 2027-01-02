import Std
import EqualTier

namespace EqualTierActualSum

open EqualTier

/-- Exact nonnegative fraction addition, without normalization.
The common denominator is the product, so no integer division or rounding occurs. -/
def addShare (a b : Share) : Share :=
  (a.1 * b.2 + b.1 * a.2, a.2 * b.2)

/-- The actual rational sum of a finite list of shares, independent of requests. -/
def sumShares : List Share → Share
  | [] => (0,1)
  | s :: ss => addShare s (sumShares ss)

/-- The represented value of the actual sum is the integer amount A. -/
def TotalEquals (A : Nat) (ss : List Share) : Prop :=
  (sumShares ss).2 > 0 ∧ (sumShares ss).1 = A * (sumShares ss).2

theorem addShare_den_pos (a b : Share) (ha : a.2 > 0) (hb : b.2 > 0) :
    (addShare a b).2 > 0 := Nat.mul_pos ha hb

theorem sumShares_cons (s : Share) (ss : List Share) :
    sumShares (s :: ss) = addShare s (sumShares ss) := rfl

/-- Actual fold denominator is positive and its numerator has precisely the
cross-multiplied common-rate value of the sum of the aligned requests. -/
theorem sum_of_allRate (ρn ρd : Nat) (rs : List Nat) (ss : List Share)
    (hr : AllRate ρn ρd rs ss) :
    (sumShares ss).2 > 0 ∧
    (sumShares ss).1 * ρd = ρn * sumReq rs * (sumShares ss).2 := by
  induction rs generalizing ss with
  | nil =>
    cases ss with
    | nil => simp [sumShares,sumReq]
    | cons s ss => exact False.elim hr
  | cons r rs ih =>
    cases ss with
    | nil => exact False.elim hr
    | cons s ss =>
      rcases hr with ⟨hsd,hsrate,hrest⟩
      rcases ih ss hrest with ⟨htd,htrate⟩
      refine ⟨addShare_den_pos s (sumShares ss) hsd htd,?_⟩
      change (s.1 * (sumShares ss).2 + (sumShares ss).1 * s.2) * ρd =
        ρn * (r + sumReq rs) * (s.2 * (sumShares ss).2)
      calc
        _ = (s.1 * ρd) * (sumShares ss).2 + ((sumShares ss).1 * ρd) * s.2 := by
          rw [Nat.add_mul, mul_shuffle s.1 (sumShares ss).2 ρd,
            mul_shuffle (sumShares ss).1 s.2 ρd]
        _ = (ρn * r * s.2) * (sumShares ss).2 +
            (ρn * sumReq rs * (sumShares ss).2) * s.2 := by
          rw [hsrate,htrate]
        _ = _ := by
          simp only [Nat.mul_add,Nat.add_mul]
          congr 1 <;> ac_rfl

/-- The rate shortcut in the old allocUnique is exactly equivalent to
conservation of the independently computed actual aggregate fraction. -/
theorem totalEquals_iff_rate_sum (ρn ρd A : Nat) (rs : List Nat) (ss : List Share)
    (hρd : ρd > 0) (hr : AllRate ρn ρd rs ss) :
    TotalEquals A ss ↔ ρn * sumReq rs = A * ρd := by
  rcases sum_of_allRate ρn ρd rs ss hr with ⟨hd,hs⟩
  have hd0 : (sumShares ss).2 ≠ 0 := Nat.ne_of_gt hd
  have hρd0 : ρd ≠ 0 := Nat.ne_of_gt hρd
  constructor
  · rintro ⟨_,he⟩
    have hkey : (ρn * sumReq rs) * (sumShares ss).2 = (A * ρd) * (sumShares ss).2 := by
      rw [← hs,he,mul_shuffle A (sumShares ss).2 ρd]
    exact cancelR hd0 hkey
  · intro he
    refine ⟨hd,?_⟩
    have hkey : (sumShares ss).1 * ρd = (A * (sumShares ss).2) * ρd := by
      rw [hs,he,mul_shuffle A ρd (sumShares ss).2]
    exact cancelR hρd0 hkey

/-- With actual exact aggregate amount A (not the old rate shortcut as
a hypothesis), each valid same-rate alternative has the old allocation value. -/
theorem allocUnique_actual_sum (rs : List Nat) (A : Nat) (other : List Share)
    (hT : sumReq rs > 0) (hless : A < sumReq rs)
    (hs : TotalEquals A other)
    (hρ : ∃ ρn ρd : Nat, ρd > 0 ∧ AllRate ρn ρd rs other) :
    RatEq other (shareListWith A (sumReq rs) rs) := by
  rcases hρ with ⟨ρn,ρd,hd,hr⟩
  have hsum := (totalEquals_iff_rate_sum ρn ρd A rs other hd hr).mp hs
  exact allocUnique rs A other hT hless ⟨ρn,ρd,hd,hsum,hr⟩

/-- In a deficient group the concrete producer conserves the actual fold. -/
theorem actual_allocation_conserves (rs : List Nat) (A : Nat) (hT : sumReq rs > 0) :
    TotalEquals A (shareListWith A (sumReq rs) rs) := by
  have hr := shareListWith_allRate A (sumReq rs) hT rs
  exact (totalEquals_iff_rate_sum A (sumReq rs) A rs
    (shareListWith A (sumReq rs) rs) hT hr).mpr rfl

theorem insuffGroupUnique_actual_sum (rem : Nat) (g : Group) (hless : rem < sumReq g)
    (other : List Share) (hs : TotalEquals rem other)
    (hρ : ∃ ρn ρd : Nat, ρd > 0 ∧ AllRate ρn ρd g other) :
    RatEq other (shareList (groupTake rem (sumReq g)) g) := by
  rw [groupTake_eq_rem (Nat.le_of_lt hless)]
  exact allocUnique_actual_sum g rem other (by omega) hless hs hρ

/-- Distinct positive denominators really combine into one exact value.
Two halves written 2/4 and 3/6 have the product denominator 24 and sum 24/24. -/
theorem heterogeneous_denominator_sum : sumShares [(2,4),(3,6)] = (24,24) := by decide

theorem heterogeneous_denominator_unique :
    RatEq [(2,4),(3,6)] (shareListWith 1 (sumReq [1,1]) [1,1]) := by
  have ht : sumReq [1,1] > 0 := by decide
  have hl : 1 < sumReq [1,1] := by decide
  have hs : TotalEquals 1 [(2,4),(3,6)] := by
    unfold TotalEquals
    rw [heterogeneous_denominator_sum]
    decide
  have hr : AllRate 1 2 [1,1] [(2,4),(3,6)] := by
    simp [AllRate]
  exact allocUnique_actual_sum [1,1] 1 [(2,4),(3,6)] ht hl hs ⟨1,2,by decide,hr⟩

end EqualTierActualSum
