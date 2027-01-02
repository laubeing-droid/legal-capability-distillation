import MatchedFallbackCost

namespace MatchedVolume36

open MatchedFallbackCost

-- The Boolean is a local resolution, before any fallback.
structure Row where
  bill : Entry
  solved : Bool
  deriving DecidableEq

abbrev Pair := Row × Row

def bills (xs : List Row) := xs.map Row.bill

def fits (x y : Row) : Bool :=
  decide (x.bill.key = y.bill.key ∧ x.bill.volume = y.bill.volume ∧ 0 < x.bill.volume)

def align : List Row → List Row → Option (List Pair)
  | [], ys => if ys = [] then some [] else none
  | x :: xs, ys =>
    match ys.find? (fits x) with
    | none => none
    | some y => (align xs (ys.erase y)).map (fun ps => (x, y) :: ps)

def audit (xs ys : List Row) : Option (List Pair) :=
  if xs ≠ [] ∧ ys ≠ [] ∧ checkLedgers (bills xs) (bills ys) = true
  then align xs ys else none

theorem alignment (xs ys : List Row) (ps : List Pair) (h : align xs ys = some ps) :
    ps.map Prod.fst = xs ∧ ys.Perm (ps.map Prod.snd) ∧
    ∀ p ∈ ps, fits p.1 p.2 = true := by
  induction xs generalizing ys ps with
  | nil =>
    rw [align] at h
    split at h
    · rename_i he
      subst ys
      cases h
      exact ⟨rfl, .nil, by simp⟩
    · contradiction
  | cons x xs ih =>
    rw [align] at h
    cases e : ys.find? (fits x) with
    | none => simp [e] at h
    | some y =>
      rw [e] at h
      cases r : align xs (ys.erase y) with
      | none => simp [r] at h
      | some t =>
        simp only [r, Option.map_some, Option.some.injEq] at h
        subst ps
        obtain ⟨hl, hr, hf⟩ := ih (ys.erase y) t r
        refine ⟨?_, ?_, ?_⟩
        · rw [List.map_cons, hl]
        · exact (List.perm_cons_erase (List.mem_of_find?_eq_some e)).trans
            (List.Perm.cons y hr)
        · intro p hp
          rcases List.mem_cons.mp hp with eq | mem
          · subst p
            exact List.find?_some e
          · exact hf p mem

theorem checked (xs ys : List Row) (ps : List Pair) (h : audit xs ys = some ps) :
    xs ≠ [] ∧ ys ≠ [] ∧ checkLedgers (bills xs) (bills ys) = true ∧
    align xs ys = some ps := by
  rw [audit] at h
  split at h
  · rename_i cond
    exact ⟨cond.1, cond.2.1, cond.2.2, h⟩
  · contradiction

theorem same_batch (xs ys : List Row) (ps : List Pair) (h : audit xs ys = some ps) :
    ps ≠ [] ∧ ps.map Prod.fst = xs ∧ ys.Perm (ps.map Prod.snd) ∧
    (∀ e ∈ bills xs, keyCount e.key (bills xs) = 1) ∧
    (∀ e ∈ bills ys, keyCount e.key (bills ys) = 1) ∧
    ∀ p ∈ ps, p.1.bill.key = p.2.bill.key ∧
      p.1.bill.volume = p.2.bill.volume ∧ 0 < p.1.bill.volume := by
  obtain ⟨hx, _, hc, ha⟩ := checked xs ys ps h
  obtain ⟨hl, hr, hf⟩ := alignment xs ys ps ha
  simp only [checkLedgers, keysMatched, keysUnique, Bool.and_eq_true,
    List.all_eq_true, beq_iff_eq] at hc
  refine ⟨?_, hl, hr, hc.2.1.1.1, hc.2.1.1.2, ?_⟩
  · intro hp
    subst ps
    exact hx hl.symm
  · intro p hp
    simpa only [fits, decide_eq_true_eq] using hf p hp

theorem reorder (f : Entry → Int) (xs ys : List Row) (h : xs.Perm ys) :
    sumEntry f (bills xs) = sumEntry f (bills ys) := by
  unfold bills
  induction h with
  | nil => rfl
  | cons x _ ih => rw [List.map_cons, List.map_cons, sumEntry, sumEntry, ih]
  | swap x y t => simp only [List.map_cons, sumEntry]; omega
  | trans _ _ i j => exact i.trans j

theorem prices (xs ys : List Row) (h : xs.Perm ys) :
    totalCost (bills xs) = totalCost (bills ys) := by
  unfold totalCost sumRegular sumFallback sumFixed sumMaint
  rw [reorder _ xs ys h, reorder _ xs ys h, reorder _ xs ys h, reorder _ xs ys h]

def old (ps : List Pair) := bills (ps.map Prod.fst)
def revised (ps : List Pair) := bills (ps.map Prod.snd)
def entries (ps : List Pair) : List LedgerPair := ps.map (fun p => (p.1.bill, p.2.bill))

theorem totals (ps : List Pair) :
    sumDelta (entries ps) = totalCost (revised ps) - totalCost (old ps) := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    simp only [entries, old, revised, bills, List.map_cons, sumDelta, pairDelta, entryTotal,
      totalCost, sumRegular, sumFallback, sumFixed, sumMaint, sumEntry] at ih ⊢
    omega

theorem both_sides (xs ys : List Row) (ps : List Pair) (h : audit xs ys = some ps) :
    totalCost (old ps) = totalCost (bills xs) ∧
    totalCost (revised ps) = totalCost (bills ys) ∧
    sumDelta (entries ps) = fullCostDiff (bills xs) (bills ys) := by
  obtain ⟨hl, hr, _⟩ := alignment xs ys ps (checked xs ys ps h).2.2.2
  have l : totalCost (old ps) = totalCost (bills xs) := by rw [old, hl]
  have r : totalCost (revised ps) = totalCost (bills ys) := (prices _ _ hr).symm
  exact ⟨l, r, by rw [totals, l, r, fullCostDiff]⟩

def fresh (p : Pair) : Bool := !p.1.solved && p.2.solved

def saved (p : Pair) : Int :=
  p.1.bill.volume * p.1.bill.fallback - p.2.bill.volume * p.2.bill.fallback

def credit : List Pair → Int
  | [] => 0
  | p :: t => saved p + credit t

def added (ps : List Pair) := ps.filter fresh
def outside (ps : List Pair) := ps.filter (fun p => !(fresh p))

theorem split_credit (ps : List Pair) :
    credit ps = credit (added ps) + credit (outside ps) := by
  unfold added outside
  induction ps with
  | nil => decide
  | cons p ps ih =>
    cases e : fresh p <;> simp [credit, e] <;> omega

theorem credit_total (ps : List Pair) :
    credit ps = sumFallback (old ps) - sumFallback (revised ps) := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    simp only [credit, saved, sumFallback, old, revised, bills, List.map_cons, sumEntry] at ih ⊢
    omega

theorem account (xs ys : List Row) (ps : List Pair) (h : audit xs ys = some ps) :
    fullCostDiff (bills xs) (bills ys) =
      nonFallbackIncrease (bills xs) (bills ys) - credit (added ps) - credit (outside ps) := by
  obtain ⟨hl, hr, _⟩ := alignment xs ys ps (checked xs ys ps h).2.2.2
  have r : sumFallback (bills ys) = sumFallback (revised ps) :=
    reorder (fun e => e.volume * e.fallback) _ _ hr
  have s := credit_total ps
  rw [old, hl, ← r, split_credit] at s
  rw [full_cost_diff_rewrite, netFallbackAvoided]
  omega

theorem added_only (xs ys : List Row) (ps : List Pair) (h : audit xs ys = some ps) :
    fullCostDiff (bills xs) (bills ys) =
      nonFallbackIncrease (bills xs) (bills ys) - credit (added ps) ↔
    credit (outside ps) = 0 := by
  rw [account xs ys ps h]
  omega

def mean (ps : List Pair) : Option Rat :=
  if (added ps).length = 0 then none
  else some ((credit (added ps) : Rat) / ((added ps).length : Rat))

theorem nonempty_mean (ps : List Pair) (n : (added ps).length ≠ 0) :
    ∃ u, mean ps = some u ∧ u * ((added ps).length : Rat) = (credit (added ps) : Rat) := by
  rw [mean, if_neg n]
  exact ⟨_, rfl, Rat.div_mul_cancel (fun h => n (Rat.natCast_eq_zero_iff.mp h))⟩

theorem exact_mean_iff (xs ys : List Row) (ps : List Pair) (h : audit xs ys = some ps)
    (n : (added ps).length ≠ 0) :
    ∃ u, mean ps = some u ∧
      ((fullCostDiff (bills xs) (bills ys) : Rat) =
        (nonFallbackIncrease (bills xs) (bills ys) : Rat) - u * ((added ps).length : Rat) ↔
        credit (outside ps) = 0) := by
  obtain ⟨u, hu, hm⟩ := nonempty_mean ps n
  refine ⟨u, hu, ?_⟩
  rw [hm, ← Rat.intCast_sub, Rat.intCast_inj]
  exact added_only xs ys ps h

theorem empty_mean (xs ys : List Row) (ps : List Pair) (h : audit xs ys = some ps)
    (e : added ps = []) :
    mean ps = none ∧ fullCostDiff (bills xs) (bills ys) =
      nonFallbackIncrease (bills xs) (bills ys) - credit (outside ps) := by
  rw [account xs ys ps h]
  simp [mean, e, credit]

-- A proposed mean num/den is compared by cross multiplication, not rounding.
def within (xs ys : List Row) (num den tol : Int) : Bool :=
  match audit xs ys with
  | none => false
  | some ps =>
    decide (0 < den ∧ 0 ≤ tol ∧
      absInt (den * (nonFallbackIncrease (bills xs) (bills ys) -
        fullCostDiff (bills xs) (bills ys)) - num * (added ps).length) ≤ den * tol)

theorem tolerance (xs ys : List Row) (ps : List Pair) (h : audit xs ys = some ps)
    (num den tol : Int) :
    within xs ys num den tol = true ↔ 0 < den ∧ 0 ≤ tol ∧
    absInt (den * credit (added ps) - num * (added ps).length +
      den * credit (outside ps)) ≤ den * tol := by
  have s : nonFallbackIncrease (bills xs) (bills ys) -
      fullCostDiff (bills xs) (bills ys) = credit (added ps) + credit (outside ps) := by
    rw [account xs ys ps h]
    omega
  simp only [within, h, decide_eq_true_eq]
  rw [s, Int.mul_add]
  rw [show den * credit (added ps) + den * credit (outside ps) - num * (added ps).length =
    den * credit (added ps) - num * (added ps).length + den * credit (outside ps) by omega]

def prefer (xs ys : List Row) (δ : Nat) : Bool :=
  match audit xs ys with
  | none => false
  | some ps => decide (sumDelta (entries ps) < -(δ : Int))

theorem strict_gate (xs ys : List Row) (δ : Nat) :
    prefer xs ys δ = true ↔ ∃ ps, audit xs ys = some ps ∧
      nonFallbackIncrease (bills xs) (bills ys) + (δ : Int) <
        credit (added ps) + credit (outside ps) := by
  unfold prefer
  cases h : audit xs ys with
  | none => simp
  | some ps =>
    simp only [decide_eq_true_eq, Option.some.injEq, exists_eq_left']
    rw [(both_sides xs ys ps h).2.2, account xs ys ps h]
    omega

-- No exchange rates. The four copies of each side must use the same row order.
def schedule (xs : List Row) := xs.map (fun x => (x.bill.key, x.bill.volume, x.solved))

abbrev Batch := Fin 4 → List Row

def gate4 (x y : Batch) (δ : Fin 4 → Nat) : Bool :=
  ((List.finRange 4).all fun i =>
    decide (schedule (x i) = schedule (x 0) ∧ schedule (y i) = schedule (y 0)) &&
    (audit (x i) (y i)).isSome &&
    decide (fullCostDiff (bills (x i)) (bills (y i)) ≤ 0)) &&
  (List.finRange 4).any (fun i => prefer (x i) (y i) (δ i))

theorem four_axes (x y : Batch) (δ : Fin 4 → Nat) :
    gate4 x y δ = true ↔
    (∀ i, ((schedule (x i) = schedule (x 0) ∧ schedule (y i) = schedule (y 0)) ∧
      (audit (x i) (y i)).isSome = true) ∧
      fullCostDiff (bills (x i)) (bills (y i)) ≤ 0) ∧
    ∃ i ps, audit (x i) (y i) = some ps ∧
      nonFallbackIncrease (bills (x i)) (bills (y i)) + (δ i : Int) <
        credit (added ps) + credit (outside ps) := by
  simp only [gate4, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    List.mem_finRange, true_and, true_implies, decide_eq_true_eq, strict_gate]

def row (k : Nat) (q reg fb : Int) (s : Bool) : Row :=
  ⟨⟨⟨k, 1⟩, reg, fb, 0, 0, q⟩, s⟩

theorem old_false_positive :
    let x := [row 1 2 10 0 true]
    let y := [row 1 1 15 0 true]
    checkLedgers (bills x) (bills y) = true ∧
    selectIfMatched (bills x) (bills y) = true ∧ audit x y = none ∧
    prefer x y 0 = false ∧ prefer x [row 1 2 15 0 true] 0 = false ∧
    audit [] [] = none := by decide

theorem outside_reverses :
    let a := row 1 1 0 100 false
    let b := row 2 2 0 0 false
    let c := row 1 1 40 0 true
    let d := row 2 2 0 35 false
    audit [a,b] [d,c] = some [(a,c),(b,d)] ∧
    pairDelta (a.bill,c.bill) = -60 ∧ saved (a,c) = 100 ∧
    credit (outside [(a,c),(b,d)]) = -70 ∧
    within [a,b] [d,c] 100 1 69 = false ∧ within [a,b] [d,c] 100 1 70 = true ∧
    prefer [a,b] [d,c] 0 = false := by decide

theorem strict_pass :
    let a := row 1 1 0 1 false
    let b := row 2 1 0 0 false
    let c := row 1 1 0 0 true
    let d := row 2 1 0 0 true
    audit [a,b] [d,c] = some [(a,c),(b,d)] ∧
    mean [(a,c),(b,d)] = some (1/2) ∧
    prefer [a,b] [d,c] 0 = true ∧ prefer [a,b] [d,c] 1 = false := by
  dsimp only
  exact ⟨by decide, by rfl, by decide, by decide⟩

theorem no_trade :
    let x : Batch := fun _ => [row 1 1 100 0 true]
    let y : Batch := fun i => [row 1 1 (if i = 0 then 0 else 101) 0 true]
    prefer (x 0) (y 0) 0 = true ∧ gate4 x y (fun _ => 0) = false := by decide

end MatchedVolume36
