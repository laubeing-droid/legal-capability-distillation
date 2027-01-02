import Std
namespace IPAlternatives225

def scope (literal equivalent dedication estoppel : List Nat) : List Nat :=
  (literal ++ equivalent.filter (fun x => decide (x ∉ dedication ∧ x ∉ estoppel))).eraseDups

theorem scope_iff (literal equivalent dedication estoppel : List Nat) (x : Nat) :
    x ∈ scope literal equivalent dedication estoppel ↔
      x ∈ literal ∨ (x ∈ equivalent ∧ x ∉ dedication ∧ x ∉ estoppel) := by
  simp [scope]

theorem literal_not_lost (l e d s : List Nat) (x : Nat) (h : x ∈ l) :
    x ∈ scope l e d s := (scope_iff l e d s x).mpr (Or.inl h)

theorem excluded_equivalent_not_claimed (l e d s : List Nat) (x : Nat)
    (hn : x ∉ l) (h : x ∈ d ∨ x ∈ s) : x ∉ scope l e d s := by
  intro hx
  have p := (scope_iff l e d s x).mp hx
  rcases p with a | a
  · exact hn a
  · rcases h with hd | hs
    · exact a.2.1 hd
    · exact a.2.2 hs

-- A basis is given only when independently established. Statutory total
-- has no input multiplier. Expenses are always a separate summand.
inductive Basis where
  | proved (base : Nat)
  | statutoryOnly (award : Nat)
  | unknown
deriving DecidableEq

inductive Mode where
  | compensatory
  | punitiveTotal (totalMultiplier : Nat)
  | punitiveAdditional (addMultiplier : Nat)
  | statutory
deriving DecidableEq

structure Award where
  baseOrAward : Nat
  punitiveAddition : Nat
  expenses : Nat
deriving DecidableEq

def total (a : Award) := a.baseOrAward + a.punitiveAddition + a.expenses

def calculate (basis : Basis) (mode : Mode) (punitiveAuthorized : Bool)
    (expenses : Nat) : Option Award :=
  match basis,mode with
  | .proved b,.compensatory => some ⟨b,0,expenses⟩
  | .proved b,.punitiveTotal k =>
      if punitiveAuthorized && decide (1 ≤ k) then some ⟨b,b*(k-1),expenses⟩ else none
  | .proved b,.punitiveAdditional k =>
      if punitiveAuthorized then some ⟨b,b*k,expenses⟩ else none
  | .statutoryOnly a,.statutory => some ⟨a,0,expenses⟩
  | _,_ => none

theorem statutory_no_multiplier (a exp k : Nat) (authorized : Bool) :
    calculate (.statutoryOnly a) (.punitiveTotal k) authorized exp = none ∧
    calculate (.statutoryOnly a) (.punitiveAdditional k) authorized exp = none ∧
    calculate (.statutoryOnly a) .statutory authorized exp = some ⟨a,0,exp⟩ := by simp [calculate]

theorem total_multiplier_calculation (base k exp : Nat) (h : 1 ≤ k) :
    ∃ a, calculate (.proved base) (.punitiveTotal k) true exp = some a ∧
      a.expenses = exp ∧ total a = base*k + exp := by
  refine ⟨⟨base,base*(k-1),exp⟩,by simp [calculate,h],rfl,?_⟩
  have eq : base * (k-1) + base = base*k := by
    rw [← Nat.mul_succ,show (k-1).succ=k by omega]
  simp [total]; omega

theorem additional_multiplier_calculation (base k exp : Nat) :
    ∃ a, calculate (.proved base) (.punitiveAdditional k) true exp = some a ∧
      a.expenses = exp ∧ total a = base*(k+1) + exp := by
  refine ⟨⟨base,base*k,exp⟩,by simp [calculate],rfl,?_⟩
  simp [total,Nat.mul_succ,Nat.add_comm,Nat.add_left_comm]

theorem punitive_authorization_required (basis : Basis) (k exp : Nat) :
    calculate basis (.punitiveTotal k) false exp = none ∧
    calculate basis (.punitiveAdditional k) false exp = none := by cases basis <;> simp [calculate]

theorem multiplier_meaning_counterexample :
    (calculate (.proved 100) (.punitiveTotal 3) true 20).map total = some 320 ∧
    (calculate (.proved 100) (.punitiveAdditional 3) true 20).map total = some 420 := by decide

-- A procedural rejection can leave later refiling a live candidate; it is
-- not modeled as a permanent substantive non-infringement adjudication.
inductive CivilState where
  | live
  | dismissedProcedural
  | meritsRejected
deriving DecidableEq

def refilingPossible (s : CivilState) (newAdministrativeResult authorized : Bool) : Bool :=
  (s == .dismissedProcedural) && newAdministrativeResult && authorized

theorem procedural_not_merits (lawful : Bool) :
    refilingPossible .meritsRejected true lawful = false ∧
    refilingPossible .dismissedProcedural true true = true := by simp [refilingPossible]

structure MultiplierLimits where
  minTotal : Nat
  maxTotal : Nat
  minAdditional : Nat
  maxAdditional : Nat

def inRange (limits : MultiplierLimits) (mode : Mode) : Bool :=
  match mode with
  | .punitiveTotal k => decide (limits.minTotal ≤ k ∧ k ≤ limits.maxTotal)
  | .punitiveAdditional k => decide (limits.minAdditional ≤ k ∧ k ≤ limits.maxAdditional)
  | _ => true

def checkedCalculate (limits : MultiplierLimits) (basis : Basis) (mode : Mode)
    (authorized : Bool) (expenses : Nat) : Option Award :=
  if inRange limits mode then calculate basis mode authorized expenses else none

theorem disallowed_multiplier_rejected (limits : MultiplierLimits) (basis : Basis) (mode : Mode)
    (authorized : Bool) (expenses : Nat) (h : inRange limits mode = false) :
    checkedCalculate limits basis mode authorized expenses = none := by simp [checkedCalculate,h]

theorem explicitly_gated_multiplier_example :
    checkedCalculate ⟨1,5,0,4⟩ (.proved 100) (.punitiveTotal 6) true 20 = none ∧
    (checkedCalculate ⟨1,5,0,4⟩ (.proved 100) (.punitiveTotal 5) true 20).map total = some 520 := by decide

end IPAlternatives225
