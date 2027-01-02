import MatchedVolume36

namespace Increment38

open MatchedVolume36 MatchedFallbackCost

-- Local outcomes before fallback. A key is homogeneous at its recorded volume.
def units : List Row → Int
  | [] => 0
  | r :: rs => (if r.solved then r.bill.volume else 0) + units rs

def won : List Pair → Int
  | [] => 0
  | p :: ps => (if fresh p then p.1.bill.volume else 0) + won ps

def missed : List Pair → Int
  | [] => 0
  | p :: ps => (if p.1.solved && !p.2.solved then p.1.bill.volume else 0) + missed ps

theorem perm_units (xs ys : List Row) (h : xs.Perm ys) : units xs = units ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [units, units, ih]
  | swap x y t => simp only [units]; omega
  | trans _ _ i j => exact i.trans j

theorem balance (ps : List Pair)
    (eq : ∀ p ∈ ps, p.1.bill.volume = p.2.bill.volume) :
    units (ps.map Prod.snd) + missed ps = units (ps.map Prod.fst) + won ps := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have head := eq p (by simp)
    have tail := ih (fun q h => eq q (List.mem_cons_of_mem _ h))
    cases l : p.1.solved <;> cases r : p.2.solved <;>
      simp [units, missed, won, fresh, l, r] <;> omega

theorem loss_zero (ps : List Pair) (pos : ∀ p ∈ ps, 0 < p.1.bill.volume) :
    0 ≤ missed ps ∧
    (missed ps = 0 ↔ ∀ p ∈ ps, p.1.solved = true → p.2.solved = true) := by
  induction ps with
  | nil => simp [missed]
  | cons p ps ih =>
    have head := pos p (by simp)
    obtain ⟨nn, iff0⟩ := ih (fun q h => pos q (List.mem_cons_of_mem _ h))
    have nz : p.1.bill.volume + missed ps ≠ 0 := by omega
    have nonneg : 0 ≤ p.1.bill.volume + missed ps := by omega
    cases l : p.1.solved <;> cases r : p.2.solved <;>
      simp [missed, l, r, nn, nz, nonneg, iff0]

-- A mere nondecrease of solved volume would allow replacements.
theorem preservation (xs ys : List Row) (ps : List Pair) (h : audit xs ys = some ps) :
    units ys = units xs + won ps ↔
      ∀ p ∈ ps, p.1.solved = true → p.2.solved = true := by
  obtain ⟨_,hl,hr,_,_,hf⟩ := same_batch xs ys ps h
  have eq := balance ps (fun p hp => (hf p hp).2.1)
  have hz := loss_zero ps (fun p hp => (hf p hp).2.2)
  rw [hl, ← perm_units ys _ hr] at eq
  rw [← hz.2]
  omega

-- Regular costs must isolate the proposal and checking channel on both sides.
-- Other channels still enter the complete original bill through prefer.
def bridgeDelta (xs ys : List Row) :=
  sumRegular (bills ys) - sumRegular (bills xs)

def raw (r : Row) : Bool :=
  decide (0 ≤ r.bill.regular ∧ 0 ≤ r.bill.fallback ∧
          0 ≤ r.bill.fixed ∧ 0 ≤ r.bill.maint)

-- num/den: price per newly solved unit, not per key. err/den: tolerance per unit.
def inspect (xs ys : List Row) (δ : Nat) (num den err : Int) : Bool :=
  match audit xs ys with
  | none => false
  | some ps =>
    decide (xs.all raw = true ∧ ys.all raw = true ∧
      units ys = units xs + won ps ∧ 0 < won ps ∧ 0 < den ∧ 0 ≤ err ∧
      absInt (den * credit (added ps) - num * won ps) ≤ err * won ps ∧
      0 < credit (added ps) ∧ bridgeDelta xs ys < credit (added ps) ∧ prefer xs ys δ = true)

theorem inspect_spec (xs ys : List Row) (δ : Nat) (num den err : Int) :
    inspect xs ys δ num den err = true ↔
    ∃ ps, audit xs ys = some ps ∧
      (∀ x ∈ xs, raw x = true) ∧ (∀ y ∈ ys, raw y = true) ∧
      (∀ p ∈ ps, p.1.solved = true → p.2.solved = true) ∧
      0 < won ps ∧ 0 < den ∧ 0 ≤ err ∧
      absInt (den * credit (added ps) - num * won ps) ≤ err * won ps ∧
      0 < credit (added ps) ∧ bridgeDelta xs ys < credit (added ps) ∧
      fullCostDiff (bills xs) (bills ys) < -(δ : Int) := by
  unfold inspect
  cases h : audit xs ys with
  | none => simp
  | some ps =>
    have cost : prefer xs ys δ = true ↔ fullCostDiff (bills xs) (bills ys) < -(δ : Int) := by
      simp only [prefer, h, decide_eq_true_eq, (both_sides xs ys ps h).2.2]
    simp only [decide_eq_true_eq, Option.some.injEq, exists_eq_left', List.all_eq_true,
      preservation xs ys ps h, cost]

-- In this one channel the old whole-batch estimator is exact, but for the wrong population.
theorem cancellation :
    let xs := [row 1 1 0 1 false, row 2 1 0 101 false]
    let ys := [row 1 1 2 0 true, row 2 1 0 1 false]
    within xs ys 101 1 0 = true ∧ prefer xs ys 0 = true ∧
      fullCostDiff (bills xs) (bills ys) = -99 ∧
      inspect xs ys 0 101 1 0 = false ∧ inspect xs ys 0 1 1 0 = false := by decide

theorem replacement :
    let xs := [row 1 1 2 0 true, row 2 3 0 4 false]
    let ys := [row 1 1 0 1 false, row 2 3 0 0 true]
    units xs < units ys ∧ prefer xs ys 0 = true ∧ inspect xs ys 0 4 1 0 = false := by decide

theorem two_scales :
    let xs := [row 1 1 0 2 false, row 2 3 0 4 false]
    let ys := [row 2 3 1 0 true, row 1 1 1 0 true]
    within xs ys 7 1 0 = true ∧ inspect xs ys 0 7 1 0 = false ∧
      inspect xs ys 0 7 2 0 = true ∧ inspect xs ys 10 7 2 0 = false := by decide

-- Strictly better than a negative increase need not mean positive fallback savings.
-- This is a stricter positive-savings test, not an equivalence with that inequality.
theorem negative_credit :
    let x := row 1 1 3 1 false
    let y := row 1 1 0 2 true
    bridgeDelta [x] [y] < saved (x,y) ∧ saved (x,y) < 0 ∧
      prefer [x] [y] 0 = true ∧ inspect [x] [y] 0 (-1) 1 0 = false := by decide

end Increment38
