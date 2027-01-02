import Std

namespace ObservableReplyCosts

structure ActionCost where
  action : Nat
  cost : Nat

structure PlanRow where
  reply : Nat
  firstCost : Nat
  actions : List ActionCost

abbrev PlanTable := List PlanRow

abbrev ReplyPlan := Nat → Nat

theorem bool_eq_false_of_not_true (b : Bool) (h : ¬ b = true) : b = false := by
  revert h
  cases b with
  | false =>
      intro h
      rfl
  | true =>
      intro h
      exact absurd rfl h

def hasAction (B : Nat) (firstCost a : Nat) : List ActionCost → Bool
  | [] => false
  | ac :: rest =>
      if ac.action = a ∧ firstCost + ac.cost ≤ B then
        true
      else
        hasAction B firstCost a rest

def affordable (B : Nat) (row : PlanRow) (a : Nat) : Bool :=
  hasAction B row.firstCost a row.actions

theorem hasAction_eq_true_iff (B : Nat) (firstCost a : Nat)
    (xs : List ActionCost) :
    hasAction B firstCost a xs = true ↔
      ∃ ac ∈ xs, ac.action = a ∧ firstCost + ac.cost ≤ B := by
  induction xs with
  | nil =>
      constructor
      · intro h
        have h0 : hasAction B firstCost a [] = false := rfl
        rw [h0] at h
        cases h
      · intro hex
        rcases hex with ⟨ac, hmem, _⟩
        cases hmem
  | cons ac rest ih =>
      by_cases h : ac.action = a ∧ firstCost + ac.cost ≤ B
      · have hleft : hasAction B firstCost a (ac :: rest) = true := by
          simp [hasAction, h]
        constructor
        · intro _
          exact ⟨ac, List.mem_cons.mpr (Or.inl rfl), h⟩
        · intro _
          exact hleft
      · have hleft : hasAction B firstCost a (ac :: rest) =
            hasAction B firstCost a rest := by
          simp [hasAction, h]
        rw [hleft, ih]
        constructor
        · intro hex
          rcases hex with ⟨ac', hmem, hp⟩
          exact ⟨ac', List.mem_cons.mpr (Or.inr hmem), hp⟩
        · intro hex
          rcases hex with ⟨ac', hmem, hp⟩
          rcases List.mem_cons.mp hmem with hEq | htail
          · subst ac'
            exact absurd hp h
          · exact ⟨ac', htail, hp⟩

theorem affordable_eq_true_iff (B : Nat) (row : PlanRow) (a : Nat) :
    affordable B row a = true ↔
      ∃ ac ∈ row.actions, ac.action = a ∧ row.firstCost + ac.cost ≤ B := by
  simpa [affordable] using hasAction_eq_true_iff B row.firstCost a row.actions

def anyAffordable (B : Nat) (firstCost : Nat) : List ActionCost → Bool
  | [] => false
  | ac :: rest =>
      if firstCost + ac.cost ≤ B then
        true
      else
        anyAffordable B firstCost rest

def rowSolvable (B : Nat) (row : PlanRow) : Bool :=
  anyAffordable B row.firstCost row.actions

theorem anyAffordable_eq_true_iff (B : Nat) (firstCost : Nat)
    (xs : List ActionCost) :
    anyAffordable B firstCost xs = true ↔
      ∃ ac ∈ xs, firstCost + ac.cost ≤ B := by
  induction xs with
  | nil =>
      constructor
      · intro h
        have h0 : anyAffordable B firstCost [] = false := rfl
        rw [h0] at h
        cases h
      · intro hex
        rcases hex with ⟨ac, hmem, _⟩
        cases hmem
  | cons ac rest ih =>
      by_cases h : firstCost + ac.cost ≤ B
      · have hleft : anyAffordable B firstCost (ac :: rest) = true := by
          simp [anyAffordable, h]
        constructor
        · intro _
          exact ⟨ac, List.mem_cons.mpr (Or.inl rfl), h⟩
        · intro _
          exact hleft
      · have hleft : anyAffordable B firstCost (ac :: rest) =
            anyAffordable B firstCost rest := by
          simp [anyAffordable, h]
        rw [hleft, ih]
        constructor
        · intro hex
          rcases hex with ⟨ac', hmem, hp⟩
          exact ⟨ac', List.mem_cons.mpr (Or.inr hmem), hp⟩
        · intro hex
          rcases hex with ⟨ac', hmem, hp⟩
          rcases List.mem_cons.mp hmem with hEq | htail
          · subst ac'
            exact absurd hp h
          · exact ⟨ac', htail, hp⟩

theorem rowSolvable_eq_true_iff (B : Nat) (row : PlanRow) :
    rowSolvable B row = true ↔
      ∃ ac ∈ row.actions, row.firstCost + ac.cost ≤ B := by
  simpa [rowSolvable] using anyAffordable_eq_true_iff B row.firstCost row.actions

def allRows (p : PlanRow → Bool) : PlanTable → Bool
  | [] => true
  | row :: rest =>
      match p row with
      | true => allRows p rest
      | false => false

theorem allRows_eq_true_iff (p : PlanRow → Bool) (T : PlanTable) :
    allRows p T = true ↔ ∀ row ∈ T, p row = true := by
  induction T with
  | nil =>
      constructor
      · intro _ row hmem
        cases hmem
      · intro _
        rfl
  | cons row rest ih =>
      by_cases h : p row = true
      · have hunfold : allRows p (row :: rest) = allRows p rest := by
          simp [allRows, h]
        rw [hunfold, ih]
        constructor
        · intro hrest x hx
          rcases List.mem_cons.mp hx with hxrow | hxtail
          · subst x
            exact h
          · exact hrest x hxtail
        · intro hall x hxtail
          exact hall x (List.mem_cons.mpr (Or.inr hxtail))
      · have hf : p row = false :=
          bool_eq_false_of_not_true (p row) h
        have hunfold : allRows p (row :: rest) = false := by
          simp [allRows, hf]
        rw [hunfold]
        constructor
        · intro hfalse
          cases hfalse
        · intro hall
          have hrow : p row = true :=
            hall row (List.mem_cons.mpr (Or.inl rfl))
          exact False.elim (h hrow)

def allForReply (B : Nat) (T : PlanTable) (r a : Nat) : Bool :=
  allRows (fun row => if row.reply = r then affordable B row a else true) T

theorem allForReply_eq_true_iff (B : Nat) (T : PlanTable) (r a : Nat) :
    allForReply B T r a = true ↔
      ∀ row ∈ T, row.reply = r → affordable B row a = true := by
  unfold allForReply
  rw [allRows_eq_true_iff]
  constructor
  · intro h row hrow hreply
    have hh := h row hrow
    simpa [hreply] using hh
  · intro h row hrow
    by_cases hreply : row.reply = r
    · have ha := h row hrow hreply
      simpa [hreply] using ha
    · simp [hreply]

def actionsForReply (T : PlanTable) (r : Nat) : List ActionCost :=
  match T with
  | [] => []
  | row :: rest =>
      if row.reply = r then row.actions else actionsForReply rest r

theorem exists_row_of_actionsForReply (T : PlanTable) (r : Nat)
    (h : ∃ row ∈ T, row.reply = r) :
    ∃ row ∈ T, row.reply = r ∧ actionsForReply T r = row.actions := by
  revert h
  induction T with
  | nil =>
      intro h
      rcases h with ⟨row, hmem, _⟩
      cases hmem
  | cons head tail ih =>
      intro h
      by_cases hr : head.reply = r
      · refine ⟨head, ?_, hr, ?_⟩
        · exact List.mem_cons.mpr (Or.inl rfl)
        · simp [actionsForReply, hr]
      · rcases h with ⟨row, hmem, hreply⟩
        rcases List.mem_cons.mp hmem with hEq | htail
        · subst row
          exact absurd hreply hr
        · have hrest : ∃ row ∈ tail, row.reply = r := ⟨row, htail, hreply⟩
          rcases ih hrest with ⟨w, hw, hwr, hact⟩
          refine ⟨w, ?_, hwr, ?_⟩
          · exact List.mem_cons.mpr (Or.inr hw)
          · have hunfold : actionsForReply (head :: tail) r =
                actionsForReply tail r := by
              simp [actionsForReply, hr]
            rw [hunfold]
            exact hact

def firstCommonAction (B : Nat) (T : PlanTable) (r : Nat) :
    List ActionCost → Nat
  | [] => 0
  | ac :: rest =>
      match allForReply B T r ac.action with
      | true => ac.action
      | false => firstCommonAction B T r rest

theorem firstCommonAction_spec (B : Nat) (T : PlanTable) (r : Nat)
    (xs : List ActionCost)
    (h : ∃ ac ∈ xs, allForReply B T r ac.action = true) :
    allForReply B T r (firstCommonAction B T r xs) = true := by
  revert h
  induction xs with
  | nil =>
      intro h
      rcases h with ⟨ac, hmem, _⟩
      cases hmem
  | cons ac rest ih =>
      intro h
      by_cases hc : allForReply B T r ac.action = true
      · simp [firstCommonAction, hc]
      · have hcf : allForReply B T r ac.action = false :=
          bool_eq_false_of_not_true (allForReply B T r ac.action) hc
        have hrest : ∃ ac' ∈ rest, allForReply B T r ac'.action = true := by
          rcases h with ⟨ac', hmem, hp⟩
          rcases List.mem_cons.mp hmem with hEq | htail
          · subst ac'
            rw [hcf] at hp
            cases hp
          · exact ⟨ac', htail, hp⟩
        simpa [firstCommonAction, hcf] using ih hrest

def commonActionFor (B : Nat) (T : PlanTable) (r : Nat) : Nat :=
  firstCommonAction B T r (actionsForReply T r)

def canonicalPlan (B : Nat) (T : PlanTable) : ReplyPlan :=
  fun r => commonActionFor B T r

theorem allForReply_commonActionFor (B : Nat) (T : PlanTable) (r : Nat)
    (h : ∃ a : Nat, ∀ row ∈ T, row.reply = r → affordable B row a = true) :
    allForReply B T r (commonActionFor B T r) = true := by
  by_cases hne : ∃ row ∈ T, row.reply = r
  · rcases h with ⟨a, ha⟩
    have hall_a : allForReply B T r a = true :=
      (allForReply_eq_true_iff B T r a).2 ha
    rcases exists_row_of_actionsForReply T r hne with
      ⟨row0, hrow0, hr0, hact⟩
    have haff0 : affordable B row0 a = true := ha row0 hrow0 hr0
    rcases (affordable_eq_true_iff B row0 a).1 haff0 with
      ⟨ac, hmem, hac, _⟩
    have hmem' : ac ∈ actionsForReply T r := by
      rw [hact]
      exact hmem
    have hcand : ∃ ac' ∈ actionsForReply T r,
        allForReply B T r ac'.action = true := by
      refine ⟨ac, hmem', ?_⟩
      rw [hac]
      exact hall_a
    exact firstCommonAction_spec B T r (actionsForReply T r) hcand
  · apply (allForReply_eq_true_iff B T r (commonActionFor B T r)).2
    intro row hrow hr
    exact absurd ⟨row, hrow, hr⟩ hne

def orderWorks (B : Nat) (T : PlanTable) : Bool :=
  allRows (fun row => affordable B row (canonicalPlan B T row.reply)) T

theorem orderWorks_eq_true_iff (B : Nat) (T : PlanTable) :
    orderWorks B T = true ↔
      ∀ row ∈ T,
        affordable B row (canonicalPlan B T row.reply) = true := by
  unfold orderWorks
  exact allRows_eq_true_iff
    (fun row => affordable B row (canonicalPlan B T row.reply)) T

def Feasible (B : Nat) (T : PlanTable) : Prop :=
  ∃ plan : ReplyPlan, ∀ row ∈ T, affordable B row (plan row.reply) = true

def GroupwiseFeasible (B : Nat) (T : PlanTable) : Prop :=
  ∀ r : Nat, (∃ row ∈ T, row.reply = r) →
    ∃ a : Nat, ∀ row ∈ T, row.reply = r → affordable B row a = true

theorem orderWorks_iff_groupwise (B : Nat) (T : PlanTable) :
    orderWorks B T = true ↔ GroupwiseFeasible B T := by
  constructor
  · intro hw r hne
    refine ⟨canonicalPlan B T r, ?_⟩
    intro row hrow hreply
    have haff := (orderWorks_eq_true_iff B T).1 hw row hrow
    simpa [hreply] using haff
  · intro hg
    apply (orderWorks_eq_true_iff B T).2
    intro row hrow
    have hne : ∃ row' ∈ T, row'.reply = row.reply := ⟨row, hrow, rfl⟩
    have hgrp := hg row.reply hne
    have hall := allForReply_commonActionFor B T row.reply hgrp
    have haff :=
      (allForReply_eq_true_iff B T row.reply (commonActionFor B T row.reply)).1
        hall row hrow rfl
    simpa [canonicalPlan] using haff

theorem feasible_iff_groupwise (B : Nat) (T : PlanTable) :
    Feasible B T ↔ GroupwiseFeasible B T := by
  constructor
  · intro h r hne
    rcases h with ⟨plan, hplan⟩
    refine ⟨plan r, ?_⟩
    intro row hrow hreply
    have haff := hplan row hrow
    simpa [hreply] using haff
  · intro hg
    refine ⟨canonicalPlan B T, ?_⟩
    intro row hrow
    have hne : ∃ row' ∈ T, row'.reply = row.reply := ⟨row, hrow, rfl⟩
    have hgrp := hg row.reply hne
    have hall := allForReply_commonActionFor B T row.reply hgrp
    have haff :=
      (allForReply_eq_true_iff B T row.reply (commonActionFor B T row.reply)).1
        hall row hrow rfl
    simpa [canonicalPlan] using haff

def everyRowSolvable (B : Nat) (T : PlanTable) : Bool :=
  allRows (fun row => rowSolvable B row) T

theorem everyRowSolvable_eq_true_iff (B : Nat) (T : PlanTable) :
    everyRowSolvable B T = true ↔
      ∀ row ∈ T, rowSolvable B row = true := by
  unfold everyRowSolvable
  exact allRows_eq_true_iff (fun row => rowSolvable B row) T

structure Solution where
  order : Bool
  plan : ReplyPlan

def ValidSolution (B : Nat) (T0 T1 : PlanTable) (sol : Solution) : Prop :=
  match sol.order with
  | false => ∀ row ∈ T0, affordable B row (sol.plan row.reply) = true
  | true => ∀ row ∈ T1, affordable B row (sol.plan row.reply) = true

def solve (B : Nat) (T0 T1 : PlanTable) : Option Solution :=
  match orderWorks B T0 with
  | true => some ⟨false, canonicalPlan B T0⟩
  | false =>
      match orderWorks B T1 with
      | true => some ⟨true, canonicalPlan B T1⟩
      | false => none

theorem solve_sound (B : Nat) (T0 T1 : PlanTable) (sol : Solution)
    (h : solve B T0 T1 = some sol) :
    ValidSolution B T0 T1 sol := by
  by_cases h0 : orderWorks B T0 = true
  · have hsome :
        (some ⟨false, canonicalPlan B T0⟩ : Option Solution) = some sol := by
      simpa [solve, h0] using h
    have hEq : (⟨false, canonicalPlan B T0⟩ : Solution) = sol := by
      exact Option.some.inj hsome
    rw [← hEq]
    simpa [ValidSolution] using (orderWorks_eq_true_iff B T0).1 h0
  · have h0f : orderWorks B T0 = false :=
      bool_eq_false_of_not_true (orderWorks B T0) h0
    by_cases h1 : orderWorks B T1 = true
    · have hsome :
          (some ⟨true, canonicalPlan B T1⟩ : Option Solution) = some sol := by
        simpa [solve, h0f, h1] using h
      have hEq : (⟨true, canonicalPlan B T1⟩ : Solution) = sol := by
        exact Option.some.inj hsome
      rw [← hEq]
      simpa [ValidSolution] using (orderWorks_eq_true_iff B T1).1 h1
    · have h1f : orderWorks B T1 = false :=
        bool_eq_false_of_not_true (orderWorks B T1) h1
      have hfalse : False := by
        simp [solve, h0f, h1f] at h
      exact False.elim hfalse

theorem solve_some_iff_orderWorks (B : Nat) (T0 T1 : PlanTable) :
    (∃ sol, solve B T0 T1 = some sol) ↔
      orderWorks B T0 = true ∨ orderWorks B T1 = true := by
  constructor
  · intro hex
    rcases hex with ⟨sol, hsol⟩
    by_cases h0 : orderWorks B T0 = true
    · exact Or.inl h0
    · by_cases h1 : orderWorks B T1 = true
      · exact Or.inr h1
      · have h0f : orderWorks B T0 = false :=
          bool_eq_false_of_not_true (orderWorks B T0) h0
        have h1f : orderWorks B T1 = false :=
          bool_eq_false_of_not_true (orderWorks B T1) h1
        have hfalse : False := by
          simp [solve, h0f, h1f] at hsol
        exact False.elim hfalse
  · intro h
    rcases h with h0 | h1
    · exact ⟨⟨false, canonicalPlan B T0⟩, by simp [solve, h0]⟩
    · by_cases hw0 : orderWorks B T0 = true
      · exact ⟨⟨false, canonicalPlan B T0⟩, by simp [solve, hw0]⟩
      · have hw0f : orderWorks B T0 = false :=
          bool_eq_false_of_not_true (orderWorks B T0) hw0
        exact ⟨⟨true, canonicalPlan B T1⟩, by simp [solve, hw0f, h1]⟩

theorem solve_some_iff_groupwise (B : Nat) (T0 T1 : PlanTable) :
    (∃ sol, solve B T0 T1 = some sol) ↔
      GroupwiseFeasible B T0 ∨ GroupwiseFeasible B T1 := by
  constructor
  · intro h
    rcases (solve_some_iff_orderWorks B T0 T1).1 h with h0 | h1
    · exact Or.inl ((orderWorks_iff_groupwise B T0).1 h0)
    · exact Or.inr ((orderWorks_iff_groupwise B T1).1 h1)
  · intro h
    apply (solve_some_iff_orderWorks B T0 T1).2
    rcases h with h0 | h1
    · exact Or.inl ((orderWorks_iff_groupwise B T0).2 h0)
    · exact Or.inr ((orderWorks_iff_groupwise B T1).2 h1)

theorem solve_success_iff_feasible (B : Nat) (T0 T1 : PlanTable) :
    (∃ sol, solve B T0 T1 = some sol) ↔ Feasible B T0 ∨ Feasible B T1 := by
  constructor
  · intro h
    rcases (solve_some_iff_groupwise B T0 T1).1 h with h0 | h1
    · exact Or.inl ((feasible_iff_groupwise B T0).2 h0)
    · exact Or.inr ((feasible_iff_groupwise B T1).2 h1)
  · intro h
    apply (solve_some_iff_groupwise B T0 T1).2
    rcases h with h0 | h1
    · exact Or.inl ((feasible_iff_groupwise B T0).1 h0)
    · exact Or.inr ((feasible_iff_groupwise B T1).1 h1)

theorem solve_none_iff (B : Nat) (T0 T1 : PlanTable) :
    solve B T0 T1 = none ↔
      ¬ (GroupwiseFeasible B T0 ∨ GroupwiseFeasible B T1) := by
  constructor
  · intro hnone hg
    rcases (solve_some_iff_groupwise B T0 T1).2 hg with ⟨sol, hsol⟩
    rw [hnone] at hsol
    cases hsol
  · intro hnot
    cases h : solve B T0 T1 with
    | none => rfl
    | some sol =>
        exact False.elim (hnot ((solve_some_iff_groupwise B T0 T1).1 ⟨sol, h⟩))

theorem solve_correct (B : Nat) (T0 T1 : PlanTable) :
    ((∃ sol, solve B T0 T1 = some sol) ↔
        GroupwiseFeasible B T0 ∨ GroupwiseFeasible B T1) ∧
      (∀ sol, solve B T0 T1 = some sol → ValidSolution B T0 T1 sol) := by
  exact ⟨solve_some_iff_groupwise B T0 T1, solve_sound B T0 T1⟩

def counterBudget : Nat := 5

def counterGood : PlanTable :=
  [ { reply := 9, firstCost := 2, actions := [{ action := 0, cost := 3 }] },
    { reply := 9, firstCost := 2, actions := [{ action := 0, cost := 3 }] } ]

def counterBad : PlanTable :=
  [ { reply := 9, firstCost := 2, actions := [{ action := 0, cost := 3 }] },
    { reply := 9, firstCost := 1, actions := [{ action := 1, cost := 4 }] } ]

theorem counterexample_rows_solvable_only_good_uniform :
    (∀ row ∈ counterGood, rowSolvable counterBudget row = true) ∧
    (∀ row ∈ counterBad, rowSolvable counterBudget row = true) ∧
    Feasible counterBudget counterGood ∧
    ¬ Feasible counterBudget counterBad := by
  have hgood : GroupwiseFeasible counterBudget counterGood :=
    (orderWorks_iff_groupwise counterBudget counterGood).1 (by decide)
  have hbad : ¬ GroupwiseFeasible counterBudget counterBad := by
    intro hb
    have hw : orderWorks counterBudget counterBad = true :=
      (orderWorks_iff_groupwise counterBudget counterBad).2 hb
    have hf : orderWorks counterBudget counterBad = false := by decide
    rw [hf] at hw
    have hfalse : False := by simp at hw
    exact False.elim hfalse
  have hrowGood : everyRowSolvable counterBudget counterGood = true := by decide
  have hrowBad : everyRowSolvable counterBudget counterBad = true := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (everyRowSolvable_eq_true_iff counterBudget counterGood).1 hrowGood
  · exact (everyRowSolvable_eq_true_iff counterBudget counterBad).1 hrowBad
  · exact (feasible_iff_groupwise counterBudget counterGood).2 hgood
  · intro hf
    exact hbad ((feasible_iff_groupwise counterBudget counterBad).1 hf)

end ObservableReplyCosts
