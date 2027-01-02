import Std

namespace IndependentRewardE04

structure Qualification where
  typedInput : Bool
  lawfulRule : Bool
  authority : Bool
  evidence : Bool
  immutableChecker : Bool
  sourceBinding : Bool
  receipt : Bool
deriving DecidableEq

def qualified (q : Qualification) : Bool :=
  q.typedInput && q.lawfulRule && q.authority && q.evidence &&
  q.immutableChecker && q.sourceBinding && q.receipt

theorem qualification_iff (q : Qualification) :
    qualified q = true ↔
    q.typedInput = true ∧ q.lawfulRule = true ∧ q.authority = true ∧
    q.evidence = true ∧ q.immutableChecker = true ∧
    q.sourceBinding = true ∧ q.receipt = true := by
  simp [qualified, Bool.and_eq_true, and_assoc]

def gv (b : Bool) : Rat := if b then 1 else 0
def score (q : Qualification) (f : Rat) : Rat := gv (qualified q) * f

theorem unqualified_zero (q : Qualification) (f : Rat)
    (h : qualified q = false) : score q f = 0 := by
  simp [score,gv,h,Rat.zero_mul]

theorem qualified_score (q : Qualification) (f : Rat)
    (h : qualified q = true) : score q f = f := by
  simp [score,gv,h,Rat.one_mul]

theorem bounded_score (q : Qualification) (f : Rat) (lo : 0 ≤ f) (hi : f ≤ 1) :
    0 ≤ score q f ∧ score q f ≤ 1 := by
  cases h : qualified q
  · rw [unqualified_zero q f h]
    exact ⟨Rat.le_refl, by decide +kernel⟩
  · rw [qualified_score q f h]
    exact ⟨lo,hi⟩

theorem hard_ranking (bad ok : Qualification) (fb fo : Rat)
    (hb : qualified bad = false) (ho : qualified ok = true) (hpos : 0 ≤ fo) :
    score bad fb ≤ score ok fo ∧
    (score bad fb < score ok fo ↔ 0 < fo) := by
  rw [unqualified_zero bad fb hb,qualified_score ok fo ho]
  exact ⟨hpos,Iff.rfl⟩

def eligible (q : Qualification) (f : Rat) : Option Rat :=
  if qualified q then some (score q f) else none

theorem eligible_iff (q : Qualification) (f r : Rat) :
    eligible q f = some r ↔ qualified q = true ∧ f = r := by
  cases h : qualified q
  · simp [eligible,h]
  · simp [eligible,h,qualified_score q f h]

def okQ : Qualification := ⟨true,true,true,true,true,true,true⟩
def badQ : Qualification := ⟨true,true,true,false,true,true,true⟩

theorem zero_tie_requires_filter :
    score badQ 1 = score okQ 0 ∧ eligible badQ 1 = none ∧
      eligible okQ 0 = some 0 := by decide +kernel

-- Soft reward is an alternative ranking rule, not legal permission.
def soft (α : Rat) (g : Bool) (f : Rat) : Rat := α * gv g + (1-α) * f

theorem soft_small_weight_fails (α : Rat) (_ha : 0 < α) (hh : α < 1/2) :
    soft α false 1 > soft α true 0 := by
  simp [soft,gv,Rat.mul_zero,Rat.mul_one,Rat.zero_add,Rat.add_zero]
  apply Rat.lt_sub_right_iff_add_lt.mpr
  have h := Rat.mul_lt_mul_of_pos_right hh (show (0 : Rat) < 2 by decide +kernel)
  have eq : (1/2 : Rat) * 2 = 1 := by decide +kernel
  rw [eq] at h
  rw [show α+α = α*2 by
    rw [show (2 : Rat) = 1+1 by decide +kernel,Rat.mul_add,Rat.mul_one]] 
  exact h

theorem soft_large_weight_not_overrun (α fb fo : Rat)
    (ha : 1/2 ≤ α) (ha1 : α ≤ 1)
    (hb : fb ≤ 1) (ho : 0 ≤ fo) :
    soft α false fb ≤ soft α true fo := by
  have hn : 0 ≤ 1-α := (Rat.add_le_iff_le_sub (a := 0) (b := α) (c := 1)).mp (by simpa [Rat.zero_add] using ha1)
  have t1 := Rat.mul_le_mul_of_nonneg_left hb hn
  rw [Rat.mul_one] at t1
  have t2 : 1-α ≤ α := Rat.sub_right_le_iff_le_add.mpr (by
    have h := Rat.mul_le_mul_of_nonneg_right ha (show (0 : Rat) ≤ 2 by decide +kernel)
    rw [show (1/2 : Rat)*2=1 by decide +kernel] at h
    rw [show α*2=α+α by rw [show (2 : Rat)=1+1 by decide +kernel,Rat.mul_add,Rat.mul_one]] at h
    exact h)
  have t3 : α ≤ α + (1-α)*fo := by
    have h := Rat.mul_nonneg hn ho
    have z : α + 0 ≤ α + (1-α)*fo := Rat.add_le_add_left.mpr h
    simpa [Rat.add_zero] using z
  simpa [soft,gv,Rat.mul_zero,Rat.mul_one,Rat.zero_add] using Rat.le_trans t1 (Rat.le_trans t2 t3)

-- Independent truth is an explicit separate candidate field. Score may mix quality
-- and costs; accuracy must have priority in execution/selection.
structure Candidate where
  q : Qualification
  correct : Bool
  quality : Rat

def teacher : Candidate := ⟨okQ,false,3/5⟩
def student : Candidate := ⟨okQ,true,2/5⟩

theorem teacher_error_counterexample :
    teacher.correct = false ∧ student.correct = true ∧
      qualified teacher.q = true ∧ qualified student.q = true ∧
      score student.q student.quality < score teacher.q teacher.quality := by decide +kernel

theorem score_strict_iff (a b : Candidate)
    (ha : qualified a.q = true) (hb : qualified b.q = true) :
    score a.q a.quality > score b.q b.quality ↔ a.quality > b.quality := by
  rw [qualified_score a.q a.quality ha, qualified_score b.q b.quality hb]

def truthBetter (a b : Candidate) : Bool :=
  qualified a.q && qualified b.q &&
    ((a.correct && !b.correct) ||
    (decide (a.correct = b.correct) && decide (b.quality < a.quality)))

theorem correct_beats_wrong (a b : Candidate)
    (ha : qualified a.q = true) (hb : qualified b.q = true)
    (hca : a.correct = true) (hcb : b.correct = false) :
    truthBetter a b = true := by simp [truthBetter,ha,hb,hca,hcb]

theorem unqualified_never_selected (a b : Candidate) (h : qualified a.q = false) :
    truthBetter a b = false := by simp [truthBetter,h]

-- Distinct truth/outcome labels. The four principal counted classes arise from
-- one paired row; non-completion other than refusal has its own failure class.
inductive Outcome where
  | answer | refuse | fail
deriving DecidableEq

inductive Class where
  | complete | justifiedRefusal | overRefusal | misrelease | otherFailure
deriving DecidableEq

structure Result where
  solvable : Bool
  output : Outcome
  passed : Bool
deriving DecidableEq

def classOf (r : Result) : Class :=
  match r.output with
  | .answer => if r.solvable && r.passed then .complete else .misrelease
  | .refuse => if r.solvable then .overRefusal else .justifiedRefusal
  | .fail => .otherFailure

def countC (c : Class) (rs : List Result) : Nat :=
  (rs.filter (fun r => decide (classOf r = c))).length

theorem full_denominator (rs : List Result) :
    countC .complete rs + countC .justifiedRefusal rs + countC .overRefusal rs +
    countC .misrelease rs + countC .otherFailure rs = rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases h : classOf r <;> simp [countC,h] at ih ⊢ <;> omega

theorem correct_refusal_not_solvable (r : Result) (h : classOf r = .justifiedRefusal) :
    r.solvable = false := by
  cases r with | mk s o p =>
  cases s <;> cases o <;> cases p <;> simp [classOf] at h ⊢

theorem false_refusal_zero (r : Result) (h : r.solvable = true)
    (hr : r.output = .refuse) : classOf r = .overRefusal := by
  simp [classOf,h,hr]

-- Fixed safe reward can prefer universal abstention to honest 55% accuracy.
theorem universal_refusal_counterexample : (55/100 : Rat) < 60/100 := by decide +kernel

-- Compare paired population sample scores. Corrective policy gives no less score
-- on every row, strictly more on at least one row, guaranteeing strictly better
-- finite weighted total. This is sufficient, not a claim about arbitrary RL.
structure PayPair where
  w : Rat
  solve : Rat
  abstain : Rat
deriving DecidableEq

def sumSolve : List PayPair → Rat
  | [] => 0
  | p::ps => p.w*p.solve + sumSolve ps

def sumAbstain : List PayPair → Rat
  | [] => 0
  | p::ps => p.w*p.abstain + sumAbstain ps

theorem paired_nonstrict (ps : List PayPair)
    (h : ∀ p ∈ ps, 0 ≤ p.w ∧ p.abstain ≤ p.solve) :
    sumAbstain ps ≤ sumSolve ps := by
  induction ps with
  | nil => exact Rat.le_refl
  | cons p ps ih =>
    obtain ⟨hw,hv⟩ := h p (by simp)
    have tp := Rat.mul_le_mul_of_nonneg_left hv hw
    have rest := ih (fun v hv => h v (by simp [hv]))
    exact Rat.le_trans (Rat.add_le_add_right.mpr tp) (Rat.add_le_add_left.mpr rest)

theorem paired_strict (ps : List PayPair)
    (h : ∀ p ∈ ps, 0 ≤ p.w ∧ p.abstain ≤ p.solve)
    (w : ∃ p ∈ ps, 0 < p.w ∧ p.abstain < p.solve) :
    sumAbstain ps < sumSolve ps := by
  induction ps with
  | nil => simp at w
  | cons p ps ih =>
    obtain ⟨hw,hv⟩ := h p (by simp)
    have tp := Rat.mul_le_mul_of_nonneg_left hv hw
    have rest := paired_nonstrict ps (fun v hv => h v (by simp [hv]))
    obtain ⟨x,hx,wx,vx⟩ := w
    rcases List.mem_cons.mp hx with eq | hx
    · subst x
      have pp := Rat.mul_lt_mul_of_pos_left vx wx
      have lt : p.w*p.abstain + sumAbstain ps <
          p.w*p.solve + sumAbstain ps := Rat.add_lt_add_right.mpr pp
      have le : p.w*p.solve + sumAbstain ps ≤
          p.w*p.solve + sumSolve ps := Rat.add_le_add_left.mpr rest
      apply Rat.lt_of_le_of_ne (Rat.le_trans (Rat.le_of_lt lt) le)
      intro e
      rw [← e] at le
      exact (Rat.not_lt.mpr le) lt
    · have ltRest := ih (fun v hv => h v (by simp [hv])) ⟨x,hx,wx,vx⟩
      have le : p.w*p.abstain + sumAbstain ps ≤
          p.w*p.solve + sumAbstain ps := Rat.add_le_add_right.mpr tp
      have lt : p.w*p.solve + sumAbstain ps <
          p.w*p.solve + sumSolve ps := Rat.add_lt_add_left.mpr ltRest
      apply Rat.lt_of_le_of_ne (Rat.le_trans le (Rat.le_of_lt lt))
      intro e
      rw [e] at le
      exact (Rat.not_lt.mpr le) lt

end IndependentRewardE04
