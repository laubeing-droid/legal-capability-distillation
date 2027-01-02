import Std

namespace MatchedFallbackCost

structure Key where
  task : Nat
  version : Nat
  deriving DecidableEq

structure Entry where
  key : Key
  regular : Int
  fallback : Int
  fixed : Int
  maint : Int
  volume : Int
  deriving DecidableEq

def keyCount (k : Key) (xs : List Entry) : Nat :=
  (xs.filter (fun e => decide (e.key = k))).length

def keysUnique (xs : List Entry) : Bool :=
  xs.all (fun e => keyCount e.key xs == 1)

def volumesPositive (xs : List Entry) : Bool :=
  xs.all (fun e => decide (0 < e.volume))

def keysMatched (xs ys : List Entry) : Bool :=
  keysUnique xs && keysUnique ys &&
    (xs.all (fun e => keyCount e.key ys == 1)) &&
    (ys.all (fun e => keyCount e.key xs == 1))

def checkLedgers (xs ys : List Entry) : Bool :=
  volumesPositive xs && volumesPositive ys && keysMatched xs ys

def sumEntry (f : Entry → Int) : List Entry → Int
  | [] => 0
  | e :: es => f e + sumEntry f es

def sumRegular (xs : List Entry) : Int :=
  sumEntry (fun e => e.volume * e.regular) xs

def sumFallback (xs : List Entry) : Int :=
  sumEntry (fun e => e.volume * e.fallback) xs

def sumFixed (xs : List Entry) : Int :=
  sumEntry (fun e => e.fixed) xs

def sumMaint (xs : List Entry) : Int :=
  sumEntry (fun e => e.maint) xs

def totalCost (xs : List Entry) : Int :=
  sumRegular xs + sumFallback xs + sumFixed xs + sumMaint xs

def nonFallbackCost (xs : List Entry) : Int :=
  sumRegular xs + sumFixed xs + sumMaint xs

def fullCostDiff (base rewrite : List Entry) : Int :=
  totalCost rewrite - totalCost base

def nonFallbackIncrease (base rewrite : List Entry) : Int :=
  nonFallbackCost rewrite - nonFallbackCost base

def netFallbackAvoided (base rewrite : List Entry) : Int :=
  sumFallback base - sumFallback rewrite

def duplicatedFallbackDiff (base rewrite : List Entry) : Int :=
  nonFallbackIncrease base rewrite - 2 * netFallbackAvoided base rewrite

def selectIfMatched (base rewrite : List Entry) : Bool :=
  keysMatched base rewrite && decide (fullCostDiff base rewrite < 0)

def selectRewriteDuplicated (base rewrite : List Entry) : Bool :=
  keysMatched base rewrite && decide (duplicatedFallbackDiff base rewrite < 0)

def naiveSelect (base candidate : List Entry) : Bool :=
  decide (base.length = candidate.length) &&
    decide (totalCost candidate < totalCost base)

theorem full_cost_diff_rewrite
    (base rewrite : List Entry) :
    fullCostDiff base rewrite =
      nonFallbackIncrease base rewrite - netFallbackAvoided base rewrite := by
  unfold fullCostDiff
  unfold nonFallbackIncrease
  unfold netFallbackAvoided
  unfold totalCost
  unfold nonFallbackCost
  omega

theorem fallback_rewrite_unique
    (other a b : Int)
    (h : ∀ baseFallback rewriteFallback : Int,
      other + (rewriteFallback - baseFallback) =
        other - (a * baseFallback - b * rewriteFallback)) :
    a = 1 ∧ b = 1 := by
  have h1 := h 1 0
  have h2 := h 0 1
  simp at h1 h2
  constructor <;> omega

theorem fallback_rewrite_unique_all_tables
    (a b : Int)
    (h : ∀ other baseFallback rewriteFallback : Int,
      other + (rewriteFallback - baseFallback) =
        other - (a * baseFallback - b * rewriteFallback)) :
    a = 1 ∧ b = 1 := by
  exact fallback_rewrite_unique 0 a b
    (fun baseFallback rewriteFallback => h 0 baseFallback rewriteFallback)

theorem fallback_rewrite_iff_unit_coefficients
    (other a b : Int) :
    (∀ baseFallback rewriteFallback : Int,
      other + (rewriteFallback - baseFallback) =
        other - (a * baseFallback - b * rewriteFallback)) ↔
      a = 1 ∧ b = 1 := by
  constructor
  · intro h
    exact fallback_rewrite_unique other a b h
  · intro h
    rcases h with ⟨ha, hb⟩
    intro baseFallback rewriteFallback
    rw [ha, hb]
    omega

theorem fallback_single_coefficient
    (other k : Int)
    (h : ∀ baseFallback rewriteFallback : Int,
      other + (rewriteFallback - baseFallback) =
        other - k * (baseFallback - rewriteFallback)) :
    k = 1 := by
  have h1 := h 1 0
  simp at h1
  omega

theorem double_fallback_deduction_fails_identity (other : Int) :
    ¬ (∀ baseFallback rewriteFallback : Int,
      other + (rewriteFallback - baseFallback) =
        other - 2 * (baseFallback - rewriteFallback)) := by
  intro h
  have hk : (2 : Int) = 1 := fallback_single_coefficient other 2 h
  omega

def absInt (x : Int) : Int :=
  if x < 0 then -x else x

theorem absInt_nonneg (x : Int) : 0 ≤ absInt x := by
  unfold absInt
  by_cases h : x < 0
  · simp [h]
    omega
  · simp [h]
    omega

theorem absInt_triangle (x y : Int) :
    absInt (x + y) ≤ absInt x + absInt y := by
  unfold absInt
  by_cases hxy : x + y < 0
  · simp [hxy]
    by_cases hx : x < 0 <;> by_cases hy : y < 0 <;>
      simp [hx, hy] <;> omega
  · simp [hxy]
    by_cases hx : x < 0 <;> by_cases hy : y < 0 <;>
      simp [hx, hy] <;> omega

abbrev LedgerPair := Entry × Entry

def entryTotal (e : Entry) : Int :=
  e.volume * e.regular + e.volume * e.fallback + e.fixed + e.maint

def pairDelta (p : LedgerPair) : Int :=
  entryTotal p.2 - entryTotal p.1

def sumDelta : List LedgerPair → Int
  | [] => 0
  | p :: ps => pairDelta p + sumDelta ps

def outsideResidual
    (allPairs newPairs : List LedgerPair) : Int :=
  sumDelta allPairs - sumDelta newPairs

def keyIn (k : Key) (ks : List Key) : Bool :=
  ks.any (fun x => decide (x = k))

def newlySolvedPairs
    (newKeys : List Key) (pairs : List LedgerPair) : List LedgerPair :=
  pairs.filter (fun p => keyIn p.1.key newKeys)

def meanTotal (mean : Int) (n : Nat) : Int :=
  mean * (n : Int)

def meanWithinTolerance
    (tol full mean : Int) (n : Nat) : Bool :=
  if n = 0 then
    decide (absInt full ≤ tol)
  else
    decide (absInt (full - meanTotal mean n) ≤ tol)

theorem meanTotal_zero (mean : Int) : meanTotal mean 0 = 0 := by
  simp [meanTotal]

theorem meanWithinTolerance_empty
    (tol full mean : Int) :
    meanWithinTolerance tol full mean 0 = decide (absInt full ≤ tol) := by
  unfold meanWithinTolerance
  rw [if_pos rfl]

theorem meanWithinTolerance_nonempty
    (tol full mean : Int) (n : Nat) (hn : n ≠ 0) :
    meanWithinTolerance tol full mean n =
      decide (absInt (full - meanTotal mean n) ≤ tol) := by
  unfold meanWithinTolerance
  rw [if_neg hn]

theorem newly_solved_average_exact
    (allPairs newPairs : List LedgerPair) (claimedTotal : Int)
    (_hNonempty : 0 < newPairs.length)
    (hMean : sumDelta newPairs = claimedTotal)
    (hOutside : outsideResidual allPairs newPairs = 0) :
    sumDelta allPairs = claimedTotal := by
  unfold outsideResidual at hOutside
  omega

theorem newly_solved_average_exact_iff_outside
    (allPairs newPairs : List LedgerPair) (claimedTotal : Int)
    (hMean : sumDelta newPairs = claimedTotal) :
    sumDelta allPairs = claimedTotal ↔
      outsideResidual allPairs newPairs = 0 := by
  unfold outsideResidual
  constructor
  · intro hAll
    omega
  · intro hOut
    omega

theorem newly_solved_average_forces_outside_zero
    (allPairs newPairs : List LedgerPair) (claimedTotal : Int)
    (hAll : sumDelta allPairs = claimedTotal)
    (hMean : sumDelta newPairs = claimedTotal) :
    outsideResidual allPairs newPairs = 0 := by
  unfold outsideResidual
  omega

theorem newly_solved_average_tolerance
    (allPairs newPairs : List LedgerPair) (claimedTotal : Int)
    (tolNew tolOutside : Int)
    (hNew : absInt (sumDelta newPairs - claimedTotal) ≤ tolNew)
    (hOutside : absInt (outsideResidual allPairs newPairs) ≤ tolOutside) :
    absInt (sumDelta allPairs - claimedTotal) ≤ tolNew + tolOutside := by
  have hSplit : sumDelta allPairs - claimedTotal =
      (sumDelta newPairs - claimedTotal) +
        outsideResidual allPairs newPairs := by
    unfold outsideResidual
    omega
  rw [hSplit]
  have hTri := absInt_triangle
    (sumDelta newPairs - claimedTotal)
    (outsideResidual allPairs newPairs)
  omega

theorem newly_solved_average_tolerance_gate
    (allPairs newPairs : List LedgerPair) (claimedTotal : Int)
    (tol tolNew tolOutside : Int)
    (hBudget : tolNew + tolOutside ≤ tol)
    (hNew : absInt (sumDelta newPairs - claimedTotal) ≤ tolNew)
    (hOutside : absInt (outsideResidual allPairs newPairs) ≤ tolOutside) :
    absInt (sumDelta allPairs - claimedTotal) ≤ tol := by
  have h := newly_solved_average_tolerance
    allPairs newPairs claimedTotal tolNew tolOutside hNew hOutside
  omega

theorem newly_solved_average_exact_mean
    (allPairs newPairs : List LedgerPair) (mean : Int)
    (hNonempty : 0 < newPairs.length)
    (hMean : sumDelta newPairs = meanTotal mean newPairs.length)
    (hOutside : outsideResidual allPairs newPairs = 0) :
    sumDelta allPairs = meanTotal mean newPairs.length := by
  exact newly_solved_average_exact allPairs newPairs
    (meanTotal mean newPairs.length) hNonempty hMean hOutside

theorem newly_solved_average_tolerance_mean
    (allPairs newPairs : List LedgerPair) (mean : Int)
    (tol tolNew tolOutside : Int)
    (hBudget : tolNew + tolOutside ≤ tol)
    (hNew : absInt (sumDelta newPairs - meanTotal mean newPairs.length) ≤ tolNew)
    (hOutside : absInt (outsideResidual allPairs newPairs) ≤ tolOutside) :
    absInt (sumDelta allPairs - meanTotal mean newPairs.length) ≤ tol := by
  exact newly_solved_average_tolerance_gate allPairs newPairs
    (meanTotal mean newPairs.length) tol tolNew tolOutside
    hBudget hNew hOutside

theorem newly_solved_average_empty
    (allPairs newPairs : List LedgerPair) (mean tol : Int)
    (hEmpty : newPairs = []) :
    (absInt (sumDelta allPairs - meanTotal mean newPairs.length) ≤ tol ↔
      absInt (sumDelta allPairs) ≤ tol) := by
  rw [hEmpty]
  simp [meanTotal]

theorem newly_solved_average_empty_rejects
    (allPairs newPairs : List LedgerPair) (mean tol : Int)
    (hEmpty : newPairs = [])
    (hFull : tol < absInt (sumDelta allPairs)) :
    ¬ (absInt (sumDelta allPairs - meanTotal mean newPairs.length) ≤ tol) := by
  intro hClaim
  have hAbs :=
    (newly_solved_average_empty allPairs newPairs mean tol hEmpty).mp hClaim
  omega

theorem newly_solved_average_exact_on_keys
    (allPairs : List LedgerPair) (newKeys : List Key) (claimedTotal : Int)
    (hNonempty : 0 < (newlySolvedPairs newKeys allPairs).length)
    (hMean : sumDelta (newlySolvedPairs newKeys allPairs) = claimedTotal)
    (hOutside :
      outsideResidual allPairs (newlySolvedPairs newKeys allPairs) = 0) :
    sumDelta allPairs = claimedTotal := by
  exact newly_solved_average_exact allPairs
    (newlySolvedPairs newKeys allPairs) claimedTotal hNonempty hMean hOutside

def sampleBase : List Entry :=
  [ { key := { task := 1, version := 1 },
      regular := 10, fallback := 20, fixed := 1, maint := 2, volume := 1 },
    { key := { task := 2, version := 2 },
      regular := 30, fallback := 40, fixed := 3, maint := 4, volume := 2 } ]

def sampleRewrite : List Entry :=
  [ { key := { task := 1, version := 1 },
      regular := 11, fallback := 19, fixed := 1, maint := 2, volume := 1 },
    { key := { task := 2, version := 2 },
      regular := 29, fallback := 41, fixed := 3, maint := 4, volume := 2 } ]

def sampleDuplicate : List Entry :=
  [ { key := { task := 1, version := 1 },
      regular := 11, fallback := 19, fixed := 1, maint := 2, volume := 1 },
    { key := { task := 1, version := 1 },
      regular := 11, fallback := 19, fixed := 1, maint := 2, volume := 1 },
    { key := { task := 2, version := 2 },
      regular := 29, fallback := 41, fixed := 3, maint := 4, volume := 2 } ]

def sampleMissing : List Entry :=
  [ { key := { task := 1, version := 1 },
      regular := 11, fallback := 19, fixed := 1, maint := 2, volume := 1 } ]

def sampleVersionChanged : List Entry :=
  [ { key := { task := 1, version := 1 },
      regular := 11, fallback := 19, fixed := 1, maint := 2, volume := 1 },
    { key := { task := 2, version := 3 },
      regular := 29, fallback := 41, fixed := 3, maint := 4, volume := 2 } ]

theorem keycheck_accepts_complete_match :
    checkLedgers sampleBase sampleRewrite = true := by
  decide

theorem keycheck_rejects_duplicate :
    checkLedgers sampleBase sampleDuplicate = false := by
  decide

theorem keycheck_rejects_missing :
    checkLedgers sampleBase sampleMissing = false := by
  decide

theorem keycheck_rejects_version_change_without_record :
    checkLedgers sampleBase sampleVersionChanged = false := by
  decide

def sameCountBase : List Entry :=
  [ { key := { task := 1, version := 1 },
      regular := 0, fallback := 100, fixed := 0, maint := 0, volume := 1 } ]

def sameCountOtherTask : List Entry :=
  [ { key := { task := 2, version := 1 },
      regular := 0, fallback := 50, fixed := 0, maint := 0, volume := 1 } ]

def sameCountValid : List Entry :=
  [ { key := { task := 1, version := 1 },
      regular := 0, fallback := 90, fixed := 0, maint := 0, volume := 1 } ]

theorem same_count_different_task_reverses_selection :
    sameCountBase.length = sameCountOtherTask.length ∧
    naiveSelect sameCountBase sameCountOtherTask = true ∧
    naiveSelect sameCountBase sameCountValid = true ∧
    totalCost sameCountOtherTask < totalCost sameCountValid ∧
    selectIfMatched sameCountBase sameCountOtherTask = false ∧
    selectIfMatched sameCountBase sameCountValid = true := by
  decide

def duplicateBase : List Entry :=
  [ { key := { task := 7, version := 1 },
      regular := 0, fallback := 100, fixed := 0, maint := 0, volume := 1 } ]

def duplicateRewrite : List Entry :=
  [ { key := { task := 7, version := 1 },
      regular := 150, fallback := 0, fixed := 0, maint := 0, volume := 1 } ]

theorem duplicate_deduction_reverses_selection :
    checkLedgers duplicateBase duplicateRewrite = true ∧
    fullCostDiff duplicateBase duplicateRewrite = 50 ∧
    duplicatedFallbackDiff duplicateBase duplicateRewrite = -50 ∧
    selectIfMatched duplicateBase duplicateRewrite = false ∧
    selectRewriteDuplicated duplicateBase duplicateRewrite = true := by
  decide

end MatchedFallbackCost
