import Init

namespace Cal78

-- A false tag stands for zero, a true tag for the single positive
-- normalized residual 200 / exceptionalScale. Sort the tags, not estimates.
def zeros (xs : List Bool) := xs.length - xs.count true
def sorted (xs : List Bool) :=
  List.replicate (zeros xs) false ++ List.replicate (xs.count true) true

theorem permuted (xs : List Bool) : (sorted xs).Perm xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    have le : xs.count true ≤ xs.length := List.count_le_length
    cases x
    · have h : zeros (false::xs) = zeros xs + 1 := by
        simp [zeros]
        omega
      rw [sorted,h,List.replicate_succ]
      simp
      exact ih
    · have h : zeros (true::xs) = zeros xs := by simp [zeros]
      rw [sorted,h]
      simp only [List.count_cons_self,List.replicate_succ]
      exact List.perm_middle.trans (.cons _ ih)

-- One-based (n+1-k)th order statistic. Out of range is not a zero tag.
def quantile (xs : List Bool) (k : Nat) : Option Bool :=
  if 1 ≤ k ∧ k ≤ xs.length then (sorted xs)[xs.length-k]? else none

theorem boundary (xs : List Bool) (k : Nat) (lo : 1 ≤ k) (hi : k ≤ xs.length) :
    quantile xs k = some (decide (k ≤ xs.count true)) := by
  have le : xs.count true ≤ xs.length := List.count_le_length
  rw [quantile, if_pos ⟨lo,hi⟩,sorted]
  by_cases h : k ≤ xs.count true
  · rw [List.getElem?_append_right (by simp [zeros]; omega)]
    simp only [List.length_replicate,List.getElem?_replicate,zeros,decide_eq_true h]
    rw [if_pos (by omega)]
  · rw [List.getElem?_append_left (by simp [zeros]; omega)]
    rw [List.getElem?_replicate,if_pos (by unfold zeros; omega),decide_eq_false h]

def radius (tag : Bool) (scale exc : Nat) :=
  if tag then (200*scale + exc - 1) / exc else 0

def gate (center r : Nat) : Option Bool :=
  if center+r ≤ 200 then some true
  else if 200 < center-r then some false else none

def wrap (xs : List Bool) (k std exc : Nat) : Option (Option Bool × Option Bool) := do
  let tag ← quantile xs k
  return (gate 100 (radius tag std exc), gate 300 (radius tag exc exc))

theorem radiusBoundary (s e : Nat) (pos : 0 < e) :
    (101 ≤ radius true s e ↔ e < 2*s) ∧ radius true e e = 200 := by
  simp only [radius,if_true]
  rw [Nat.le_div_iff_mul_le pos]
  exact ⟨by omega,Nat.div_eq_of_lt_le (by omega) (by omega)⟩

theorem dichotomy (xs : List Bool) (k s e : Nat)
    (lo : 1 ≤ k) (hi : k ≤ xs.length) (pos : 0 < e) (small : e < 2*s) :
    wrap xs k s e = some (if k ≤ xs.count true then (none,none)
                         else (some true,some false)) := by
  have a := ((radiusBoundary s e pos).1).mpr small
  have b := (radiusBoundary s e pos).2
  unfold wrap
  rw [boundary xs k lo hi]
  by_cases high : k ≤ xs.count true
  · simp only [decide_eq_true high,if_pos high,Option.bind_eq_bind,Option.bind_some,
      pure,b,gate]
    split <;> first | omega | (simp; omega)
  · rw [decide_eq_false high,if_neg high]
    rfl

theorem scaleEdge (xs : List Bool) (k s e : Nat)
    (lo : 1 ≤ k) (hi : k ≤ xs.length) (pos : 0 < e) (large : 2*s ≤ e)
    (high : k ≤ xs.count true) :
    wrap xs k s e = some (some true,none) := by
  have a := (radiusBoundary s e pos).1
  have b := (radiusBoundary s e pos).2
  have r : 100 + radius true s e ≤ 200 := by omega
  unfold wrap
  rw [boundary xs k lo hi,decide_eq_true high]
  have g : gate 100 (radius true s e) = some true := if_pos r
  simp [g,b]
  rfl

theorem centerError (r : Nat) : gate 300 r ≠ some true := by
  unfold gate
  split
  · omega
  · split <;> simp

end Cal78
