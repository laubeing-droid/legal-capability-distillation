import Std

namespace TerminalRiskTree

structure Row where
  weight : Nat
  reply : Nat → Bool
  lossFalse : Nat
  lossTrue : Nat

inductive Tree where
  | leaf (action : Bool)
  | node (test : Nat) (onFalse : Tree) (onTrue : Tree)

structure Result where
  cost : Nat
  tree : Tree

def removeTest (t : Nat) : List Nat → List Nat
  | [] => []
  | u :: us => if u = t then removeTest t us else u :: removeTest t us

def rowsFalse (t : Nat) : List Row → List Row
  | [] => []
  | r :: rs => if r.reply t then rowsFalse t rs else r :: rowsFalse t rs

def rowsTrue (t : Nat) : List Row → List Row
  | [] => []
  | r :: rs => if r.reply t then r :: rowsTrue t rs else rowsTrue t rs

def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

def weightSum (rows : List Row) : Nat :=
  sumNat (rows.map (fun r => r.weight))

def rowLoss (r : Row) (a : Bool) : Nat :=
  if a then r.lossTrue else r.lossFalse

def weightedLoss (rows : List Row) (a : Bool) : Nat :=
  sumNat (rows.map (fun r => r.weight * rowLoss r a))

def totalCost (fee : Nat → Nat) (rows : List Row) : Tree → Nat
  | Tree.leaf a => weightedLoss rows a
  | Tree.node t left right =>
      weightSum rows * fee t
        + totalCost fee (rowsFalse t rows) left
        + totalCost fee (rowsTrue t rows) right

def rowExecCost (fee : Nat → Nat) (r : Row) : Tree → Nat
  | Tree.leaf a => rowLoss r a
  | Tree.node t left right =>
      fee t + (if r.reply t then rowExecCost fee r right else rowExecCost fee r left)

def rowAction (r : Row) : Tree → Bool
  | Tree.leaf a => a
  | Tree.node t left right =>
      if r.reply t then rowAction r right else rowAction r left

def rowCost (fee : Nat → Nat) (r : Row) (tr : Tree) : Nat :=
  r.weight * rowExecCost fee r tr

def rowSumCost (fee : Nat → Nat) (rows : List Row) (tr : Tree) : Nat :=
  sumNat (rows.map (fun r => rowCost fee r tr))

inductive Legal : List Nat → Nat → Tree → Prop where
  | leaf (avail : List Nat) (d : Nat) (a : Bool) : Legal avail d (Tree.leaf a)
  | node {avail : List Nat} {d : Nat} {t : Nat} {left right : Tree} :
      t ∈ avail →
      Legal (removeTest t avail) d left →
      Legal (removeTest t avail) d right →
      Legal avail (d + 1) (Tree.node t left right)

def minResult (a b : Result) : Result :=
  if a.cost ≤ b.cost then a else b

def terminalResult (rows : List Row) (a : Bool) : Result :=
  { cost := weightedLoss rows a, tree := Tree.leaf a }

def terminalBest (rows : List Row) : Result :=
  minResult (terminalResult rows false) (terminalResult rows true)

def scanCandidates (cand : Nat → Result) : List Nat → Result → Result
  | [], acc => acc
  | t :: ts, acc => scanCandidates cand ts (minResult acc (cand t))

def combineCandidate (feePart : Nat) (t : Nat) (left right : Result) : Result :=
  { cost := feePart + left.cost + right.cost,
    tree := Tree.node t left.tree right.tree }

def candidate (fee : Nat → Nat) (prev : List Row → List Nat → Result)
    (rows : List Row) (avail : List Nat) (t : Nat) : Result :=
  let rest := removeTest t avail
  let left := prev (rowsFalse t rows) rest
  let right := prev (rowsTrue t rows) rest
  combineCandidate (weightSum rows * fee t) t left right

def solveStep (fee : Nat → Nat) (prev : List Row → List Nat → Result)
    (rows : List Row) (avail : List Nat) : Result :=
  scanCandidates (candidate fee prev rows avail) avail (terminalBest rows)

def solveLevel (fee : Nat → Nat) : Nat → List Row → List Nat → Result :=
  Nat.rec (motive := fun _ => List Row → List Nat → Result)
    (fun rows _avail => terminalBest rows)
    (fun _d prev rows avail => solveStep fee prev rows avail)

def solve (fee : Nat → Nat) (rows : List Row) (d : Nat) (avail : List Nat) : Result :=
  solveLevel fee d rows avail

def rowWrong (r : Row) (a : Bool) : Bool :=
  decide (0 < rowLoss r a)

def errorCount (rows : List Row) (tr : Tree) : Nat :=
  sumNat (rows.map (fun r => if rowWrong r (rowAction r tr) then 1 else 0))

def exampleFee : Nat → Nat := fun _ => 60

def exampleRows : List Row :=
  [{ weight := 1, reply := fun _ => false, lossFalse := 0, lossTrue := 100 },
   { weight := 1, reply := fun _ => true, lossFalse := 100, lossTrue := 0 }]

def exampleTree : Tree :=
  Tree.node 0 (Tree.leaf false) (Tree.leaf true)

theorem minResult_preserves {P : Result → Prop} (a b : Result)
    (ha : P a) (hb : P b) : P (minResult a b) := by
  unfold minResult
  by_cases h : a.cost ≤ b.cost
  · rw [if_pos h]
    exact ha
  · rw [if_neg h]
    exact hb

theorem minResult_cost_le_left (a b : Result) :
    (minResult a b).cost ≤ a.cost := by
  unfold minResult
  by_cases h : a.cost ≤ b.cost
  · rw [if_pos h]
    exact Nat.le_refl a.cost
  · rw [if_neg h]
    omega

theorem minResult_cost_le_right (a b : Result) :
    (minResult a b).cost ≤ b.cost := by
  unfold minResult
  by_cases h : a.cost ≤ b.cost
  · rw [if_pos h]
    exact h
  · rw [if_neg h]
    exact Nat.le_refl b.cost

theorem sumNat_map_congr {α : Type} (f g : α → Nat) (xs : List α)
    (h : ∀ x, f x = g x) :
    sumNat (xs.map f) = sumNat (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change f x + sumNat (xs.map f) = g x + sumNat (xs.map g)
      rw [h x, ih]

theorem sumNat_map_add {α : Type} (f g : α → Nat) (xs : List α) :
    sumNat (xs.map (fun x => f x + g x))
      = sumNat (xs.map f) + sumNat (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change (f x + g x) + sumNat (xs.map (fun x => f x + g x))
        = (f x + sumNat (xs.map f)) + (g x + sumNat (xs.map g))
      rw [ih]
      omega

theorem sumNat_weight_mul_const (rows : List Row) (c : Nat) :
    sumNat (rows.map (fun r => r.weight * c)) = weightSum rows * c := by
  unfold weightSum
  induction rows with
  | nil => simp [sumNat]
  | cons r rs ih =>
      change r.weight * c + sumNat (rs.map (fun r => r.weight * c))
        = (r.weight + sumNat (rs.map (fun r => r.weight))) * c
      rw [ih, Nat.add_mul]

theorem sumNat_branch (t : Nat) (f g : Row → Nat) (rows : List Row) :
    sumNat (rows.map (fun r => if r.reply t then f r else g r))
      = sumNat ((rowsTrue t rows).map f) + sumNat ((rowsFalse t rows).map g) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
      cases h : r.reply t <;> simp [rowsTrue, rowsFalse, h, sumNat, ih] <;> omega

theorem terminalBest_cost (fee : Nat → Nat) (rows : List Row) :
    (terminalBest rows).cost = totalCost fee rows (terminalBest rows).tree := by
  unfold terminalBest
  exact minResult_preserves (P := fun res => res.cost = totalCost fee rows res.tree)
    (terminalResult rows false) (terminalResult rows true) rfl rfl

theorem terminalBest_legal (rows : List Row) (avail : List Nat) (d : Nat) :
    Legal avail d (terminalBest rows).tree := by
  unfold terminalBest
  exact minResult_preserves (P := fun res => Legal avail d res.tree)
    (terminalResult rows false) (terminalResult rows true)
    (Legal.leaf avail d false) (Legal.leaf avail d true)

theorem terminalBest_cost_le_false (rows : List Row) :
    (terminalBest rows).cost ≤ weightedLoss rows false := by
  change (minResult (terminalResult rows false) (terminalResult rows true)).cost
      ≤ (terminalResult rows false).cost
  exact minResult_cost_le_left (terminalResult rows false) (terminalResult rows true)

theorem terminalBest_cost_le_true (rows : List Row) :
    (terminalBest rows).cost ≤ weightedLoss rows true := by
  change (minResult (terminalResult rows false) (terminalResult rows true)).cost
      ≤ (terminalResult rows true).cost
  exact minResult_cost_le_right (terminalResult rows false) (terminalResult rows true)

theorem terminalBest_cost_le_action (rows : List Row) (a : Bool) :
    (terminalBest rows).cost ≤ weightedLoss rows a := by
  cases a with
  | false => exact terminalBest_cost_le_false rows
  | true => exact terminalBest_cost_le_true rows

theorem rowSumCost_node (fee : Nat → Nat) (rows : List Row) (t : Nat)
    (left right : Tree) :
    rowSumCost fee rows (Tree.node t left right)
      = weightSum rows * fee t
        + rowSumCost fee (rowsFalse t rows) left
        + rowSumCost fee (rowsTrue t rows) right := by
  dsimp only [rowSumCost, rowCost]
  have hpoint : ∀ r : Row,
      r.weight * rowExecCost fee r (Tree.node t left right)
        = r.weight * fee t
          + (if r.reply t then r.weight * rowExecCost fee r right
             else r.weight * rowExecCost fee r left) := by
    intro r
    change r.weight * (fee t
        + (if r.reply t then rowExecCost fee r right
           else rowExecCost fee r left))
      = r.weight * fee t
        + (if r.reply t then r.weight * rowExecCost fee r right
           else r.weight * rowExecCost fee r left)
    rw [Nat.mul_add]
    cases h : r.reply t <;> simp
  rw [sumNat_map_congr
    (fun r : Row => r.weight * rowExecCost fee r (Tree.node t left right))
    (fun r : Row => r.weight * fee t
      + (if r.reply t then r.weight * rowExecCost fee r right
         else r.weight * rowExecCost fee r left))
    rows hpoint]
  rw [sumNat_map_add
    (fun r : Row => r.weight * fee t)
    (fun r : Row => if r.reply t then r.weight * rowExecCost fee r right
      else r.weight * rowExecCost fee r left)
    rows]
  rw [sumNat_weight_mul_const rows (fee t)]
  rw [sumNat_branch t
    (fun r : Row => r.weight * rowExecCost fee r right)
    (fun r : Row => r.weight * rowExecCost fee r left)
    rows]
  omega

theorem totalCost_eq_rowSumCost (fee : Nat → Nat) (rows : List Row) (tr : Tree) :
    totalCost fee rows tr = rowSumCost fee rows tr := by
  induction tr generalizing rows with
  | leaf a => rfl
  | node t left right ihLeft ihRight =>
      change weightSum rows * fee t
          + totalCost fee (rowsFalse t rows) left
          + totalCost fee (rowsTrue t rows) right
        = rowSumCost fee rows (Tree.node t left right)
      rw [rowSumCost_node fee rows t left right]
      rw [ihLeft (rowsFalse t rows), ihRight (rowsTrue t rows)]

theorem scanCandidates_cost_le_init (cand : Nat → Result) :
    ∀ (ts : List Nat) (acc : Result),
      (scanCandidates cand ts acc).cost ≤ acc.cost := by
  intro ts
  induction ts with
  | nil =>
      intro acc
      change acc.cost ≤ acc.cost
      exact Nat.le_refl acc.cost
  | cons u us ih =>
      intro acc
      change (scanCandidates cand us (minResult acc (cand u))).cost ≤ acc.cost
      exact Nat.le_trans (ih (minResult acc (cand u)))
        (minResult_cost_le_left acc (cand u))

theorem scanCandidates_cost_le_candidate (cand : Nat → Result) :
    ∀ (ts : List Nat) (acc : Result) (t : Nat), t ∈ ts →
      (scanCandidates cand ts acc).cost ≤ (cand t).cost := by
  intro ts
  induction ts with
  | nil =>
      intro acc t ht
      cases ht
  | cons u us ih =>
      intro acc t ht
      change (scanCandidates cand us (minResult acc (cand u))).cost ≤ (cand t).cost
      rw [List.mem_cons] at ht
      rcases ht with hEq | htTail
      · rw [hEq]
        exact Nat.le_trans
          (scanCandidates_cost_le_init cand us (minResult acc (cand u)))
          (minResult_cost_le_right acc (cand u))
      · exact ih (minResult acc (cand u)) t htTail

theorem scanCandidates_preserves (cand : Nat → Result) :
    ∀ (ts : List Nat) (acc : Result) (P : Result → Prop),
      P acc → (∀ t, t ∈ ts → P (cand t)) →
      P (scanCandidates cand ts acc) := by
  intro ts
  induction ts with
  | nil =>
      intro acc P hacc hcand
      exact hacc
  | cons u us ih =>
      intro acc P hacc hcand
      change P (scanCandidates cand us (minResult acc (cand u)))
      have hu : u ∈ u :: us := by
        rw [List.mem_cons]
        exact Or.inl rfl
      have htail : ∀ t, t ∈ us → t ∈ u :: us := by
        intro t ht
        rw [List.mem_cons]
        exact Or.inr ht
      apply ih (minResult acc (cand u)) P
      · exact minResult_preserves (P := P) acc (cand u) hacc (hcand u hu)
      · intro t ht
        exact hcand t (htail t ht)

theorem legal_node_inv {avail : List Nat} {d t : Nat} {left right : Tree}
    (h : Legal avail (d + 1) (Tree.node t left right)) :
    t ∈ avail
      ∧ (Legal (removeTest t avail) d left
          ∧ Legal (removeTest t avail) d right) := by
  cases h with
  | node hmem hl hr =>
      exact And.intro hmem (And.intro hl hr)

theorem candidate_sound (fee : Nat → Nat)
    (prev : List Row → List Nat → Result)
    (rows : List Row) (avail : List Nat) (t : Nat)
    (hprev : ∀ (rs : List Row) (ts : List Nat),
      (prev rs ts).cost = totalCost fee rs (prev rs ts).tree) :
    (candidate fee prev rows avail t).cost
      = totalCost fee rows (candidate fee prev rows avail t).tree := by
  dsimp only [candidate, combineCandidate]
  change weightSum rows * fee t
      + (prev (rowsFalse t rows) (removeTest t avail)).cost
      + (prev (rowsTrue t rows) (removeTest t avail)).cost
    = weightSum rows * fee t
      + totalCost fee (rowsFalse t rows) (prev (rowsFalse t rows) (removeTest t avail)).tree
      + totalCost fee (rowsTrue t rows) (prev (rowsTrue t rows) (removeTest t avail)).tree
  rw [hprev (rowsFalse t rows) (removeTest t avail),
      hprev (rowsTrue t rows) (removeTest t avail)]

theorem candidate_legal (fee : Nat → Nat)
    (prev : List Row → List Nat → Result)
    (d : Nat) (rows : List Row) (avail : List Nat) (t : Nat)
    (hmem : t ∈ avail)
    (hprev : ∀ (rs : List Row) (ts : List Nat),
      Legal ts d (prev rs ts).tree) :
    Legal avail (d + 1) (candidate fee prev rows avail t).tree := by
  dsimp only [candidate, combineCandidate]
  change Legal avail (d + 1)
    (Tree.node t
      (prev (rowsFalse t rows) (removeTest t avail)).tree
      (prev (rowsTrue t rows) (removeTest t avail)).tree)
  exact Legal.node (d := d) hmem
    (hprev (rowsFalse t rows) (removeTest t avail))
    (hprev (rowsTrue t rows) (removeTest t avail))

theorem candidate_cost_le_node (fee : Nat → Nat) (d : Nat)
    (prev : List Row → List Nat → Result)
    (rows : List Row) (avail : List Nat) (t : Nat)
    (leftTree rightTree : Tree)
    (hl : Legal (removeTest t avail) d leftTree)
    (hr : Legal (removeTest t avail) d rightTree)
    (hprev : ∀ (rs : List Row) (ts : List Nat) (tr : Tree),
      Legal ts d tr → (prev rs ts).cost ≤ totalCost fee rs tr) :
    (candidate fee prev rows avail t).cost
      ≤ totalCost fee rows (Tree.node t leftTree rightTree) := by
  dsimp only [candidate, combineCandidate]
  change weightSum rows * fee t
      + (prev (rowsFalse t rows) (removeTest t avail)).cost
      + (prev (rowsTrue t rows) (removeTest t avail)).cost
    ≤ weightSum rows * fee t
      + totalCost fee (rowsFalse t rows) leftTree
      + totalCost fee (rowsTrue t rows) rightTree
  have h1 := hprev (rowsFalse t rows) (removeTest t avail) leftTree hl
  have h2 := hprev (rowsTrue t rows) (removeTest t avail) rightTree hr
  omega

theorem solveStep_sound_and_legal (fee : Nat → Nat) (d : Nat)
    (prev : List Row → List Nat → Result)
    (hsound : ∀ (rs : List Row) (ts : List Nat),
      (prev rs ts).cost = totalCost fee rs (prev rs ts).tree)
    (hlegal : ∀ (rs : List Row) (ts : List Nat),
      Legal ts d (prev rs ts).tree)
    (rows : List Row) (avail : List Nat) :
    (solveStep fee prev rows avail).cost
        = totalCost fee rows (solveStep fee prev rows avail).tree
      ∧ Legal avail (d + 1) (solveStep fee prev rows avail).tree := by
  unfold solveStep
  exact scanCandidates_preserves (candidate fee prev rows avail) avail (terminalBest rows)
    (fun res =>
      res.cost = totalCost fee rows res.tree
        ∧ Legal avail (d + 1) res.tree)
    (And.intro (terminalBest_cost fee rows)
      (terminalBest_legal rows avail (d + 1)))
    (fun t ht =>
      And.intro (candidate_sound fee prev rows avail t hsound)
        (candidate_legal fee prev d rows avail t ht hlegal))

theorem solveStep_optimal (fee : Nat → Nat) (d : Nat)
    (prev : List Row → List Nat → Result)
    (hprev : ∀ (rs : List Row) (ts : List Nat) (tr : Tree),
      Legal ts d tr → (prev rs ts).cost ≤ totalCost fee rs tr)
    (rows : List Row) (avail : List Nat) (tr : Tree)
    (htr : Legal avail (d + 1) tr) :
    (solveStep fee prev rows avail).cost ≤ totalCost fee rows tr := by
  cases tr with
  | leaf a =>
      change (solveStep fee prev rows avail).cost ≤ weightedLoss rows a
      have hscan : (solveStep fee prev rows avail).cost ≤ (terminalBest rows).cost := by
        unfold solveStep
        exact scanCandidates_cost_le_init (candidate fee prev rows avail) avail
          (terminalBest rows)
      exact Nat.le_trans hscan (terminalBest_cost_le_action rows a)
  | node t leftTree rightTree =>
      have hinv := legal_node_inv (avail := avail) (d := d) (t := t)
        (left := leftTree) (right := rightTree) htr
      have hmem := hinv.1
      have hl := hinv.2.1
      have hr := hinv.2.2
      have hscan : (solveStep fee prev rows avail).cost
          ≤ (candidate fee prev rows avail t).cost := by
        unfold solveStep
        exact scanCandidates_cost_le_candidate (candidate fee prev rows avail) avail
          (terminalBest rows) t hmem
      exact Nat.le_trans hscan
        (candidate_cost_le_node fee d prev rows avail t leftTree rightTree hl hr hprev)

theorem solveLevel_sound_and_legal (fee : Nat → Nat) :
    ∀ (d : Nat) (rows : List Row) (avail : List Nat),
      (solveLevel fee d rows avail).cost =
          totalCost fee rows (solveLevel fee d rows avail).tree
        ∧ Legal avail d (solveLevel fee d rows avail).tree := by
  intro d
  induction d with
  | zero =>
      intro rows avail
      exact And.intro (terminalBest_cost fee rows)
        (terminalBest_legal rows avail 0)
  | succ d ih =>
      intro rows avail
      have hsound : ∀ (rs : List Row) (ts : List Nat),
          (solveLevel fee d rs ts).cost =
            totalCost fee rs (solveLevel fee d rs ts).tree := by
        intro rs ts
        exact (ih rs ts).1
      have hlegal : ∀ (rs : List Row) (ts : List Nat),
          Legal ts d (solveLevel fee d rs ts).tree := by
        intro rs ts
        exact (ih rs ts).2
      change (solveStep fee (solveLevel fee d) rows avail).cost =
          totalCost fee rows (solveStep fee (solveLevel fee d) rows avail).tree
        ∧ Legal avail (d + 1) (solveStep fee (solveLevel fee d) rows avail).tree
      exact solveStep_sound_and_legal fee d (solveLevel fee d) hsound hlegal rows avail

theorem solveLevel_optimal (fee : Nat → Nat) :
    ∀ (d : Nat) (rows : List Row) (avail : List Nat) (tr : Tree),
      Legal avail d tr →
      (solveLevel fee d rows avail).cost ≤ totalCost fee rows tr := by
  intro d
  induction d with
  | zero =>
      intro rows avail tr htr
      cases tr with
      | leaf a =>
          change (terminalBest rows).cost ≤ weightedLoss rows a
          exact terminalBest_cost_le_action rows a
      | node t leftTree rightTree =>
          cases htr
  | succ d ih =>
      intro rows avail tr htr
      have hprev : ∀ (rs : List Row) (ts : List Nat) (tr : Tree),
          Legal ts d tr →
            (solveLevel fee d rs ts).cost ≤ totalCost fee rs tr := by
        intro rs ts tr h
        exact ih rs ts tr h
      change (solveStep fee (solveLevel fee d) rows avail).cost ≤ totalCost fee rows tr
      exact solveStep_optimal fee d (solveLevel fee d) hprev rows avail tr htr

theorem solve_sound (fee : Nat → Nat) (rows : List Row) (d : Nat) (avail : List Nat) :
    (solve fee rows d avail).cost = totalCost fee rows (solve fee rows d avail).tree :=
  (solveLevel_sound_and_legal fee d rows avail).1

theorem solve_legal (fee : Nat → Nat) (rows : List Row) (d : Nat) (avail : List Nat) :
    Legal avail d (solve fee rows d avail).tree :=
  (solveLevel_sound_and_legal fee d rows avail).2

theorem solve_optimal (fee : Nat → Nat) (rows : List Row) (d : Nat)
    (avail : List Nat) (tr : Tree) (htr : Legal avail d tr) :
    (solve fee rows d avail).cost ≤ totalCost fee rows tr :=
  solveLevel_optimal fee d rows avail tr htr

theorem solve_cost_eq_rowExecution (fee : Nat → Nat) (rows : List Row) (d : Nat)
    (avail : List Nat) :
    (solve fee rows d avail).cost =
      rowSumCost fee rows (solve fee rows d avail).tree :=
  Eq.trans (solve_sound fee rows d avail)
    (totalCost_eq_rowSumCost fee rows (solve fee rows d avail).tree)

theorem solve_optimal_rowExecution (fee : Nat → Nat) (rows : List Row) (d : Nat)
    (avail : List Nat) (tr : Tree) (htr : Legal avail d tr) :
    (solve fee rows d avail).cost ≤ rowSumCost fee rows tr := by
  have h := solve_optimal fee rows d avail tr htr
  have htc := totalCost_eq_rowSumCost fee rows tr
  rw [htc] at h
  exact h

theorem example_tree_legal : Legal [0] 1 exampleTree := by
  change Legal [0] 1 (Tree.node 0 (Tree.leaf false) (Tree.leaf true))
  have hmem : 0 ∈ [0] := by
    rw [List.mem_cons]
    exact Or.inl rfl
  exact Legal.node (d := 0) hmem
    (Legal.leaf (removeTest 0 [0]) 0 false)
    (Legal.leaf (removeTest 0 [0]) 0 true)

theorem example_no_test_cost :
    totalCost exampleFee exampleRows (Tree.leaf false) = 100 := by
  decide

theorem example_with_test_cost :
    totalCost exampleFee exampleRows exampleTree = 120 := by
  decide

theorem example_no_test_errors :
    errorCount exampleRows (Tree.leaf false) = 1 := by
  decide

theorem example_with_test_errors :
    errorCount exampleRows exampleTree = 0 := by
  decide

theorem example_more_testing_reduces_errors_but_raises_loss :
    errorCount exampleRows exampleTree < errorCount exampleRows (Tree.leaf false)
      ∧ totalCost exampleFee exampleRows (Tree.leaf false)
          < totalCost exampleFee exampleRows exampleTree := by
  decide

theorem example_solver_cost_depth_one :
    (solve exampleFee exampleRows 1 [0]).cost = 100 := by
  decide

end TerminalRiskTree
