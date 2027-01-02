import VestingCalendar
import Continuity

namespace VestingPortfolio
open VestingCalendar Bridges3

-- The choice of bridge, notice and reentry authority precedes this ledger.
-- A missing decision cannot be turned into consent by a cash payment.
structure Entry where
  observation : Continuity.Point
  cap : Nat
  ceiling : Option Nat
  authority : Option Bool

def project (e : Entry) : Checkpoint :=
  ⟨e.observation.floor.amount,e.observation.held.amount,e.cap,e.ceiling⟩

def protectedAt (e : Entry) (credit : Nat) : Prop :=
  above e.observation.floor
    ⟨e.observation.held.amount + credit,e.observation.held.rights⟩

def permissions (e : Entry) :=
  decide (e.authority = some true) &&
    e.observation.floor.rights.all (fun i => decide (i ∈ e.observation.held.rights))

def respects : Nat → List Entry → List Nat → Prop
  | _, [], [] => True
  | b, e :: es, p :: ps =>
    e.authority = some true ∧ p ≤ e.cap ∧ protectedAt e (next (project e) b p) ∧
      respects (next (project e) b p) es ps
  | _, _, _ => False

theorem splitTest (es : List Entry) (b : Nat) (ps : List Nat) :
    respects b es ps ↔ es.all permissions = true ∧ Safe b (es.map project) ps := by
  induction es generalizing b ps with
  | nil => cases ps <;> simp [respects,Safe]
  | cons e es ih =>
    cases ps with
    | nil => simp [respects,Safe]
    | cons p ps =>
      simp only [respects,protectedAt,above,ih,List.all_cons,Bool.and_eq_true,permissions,
        decide_eq_true_eq,List.all_eq_true,List.map_cons,Safe,project]
      grind

theorem missingProtection {es : List Entry} {e : Entry} (mem : e ∈ es)
    (bad : e.authority ≠ some true ∨
      ∃ r, r ∈ e.observation.floor.rights ∧ r ∉ e.observation.held.rights) :
    ∀ b ps, ¬ respects b es ps := by
  intro b ps h
  have u := List.all_eq_true.mp ((splitTest es b ps).mp h).1 e mem
  simp only [permissions,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at u
  grind

variable {n : Nat}
structure Book (n : Nat) where
  horizon : Nat
  initial : Fin n → Nat
  entries : Fin n → List Entry
  funds : Nat → Nat

abbrev Payments (n : Nat) := Fin n → List Nat

def spent (ps : Payments n) (k : Nat) :=
  ((List.finRange n).map (fun i => ((ps i).take k).sum)).sum

def affordable (a : Book n) (ps : Payments n) :=
  ∀ k, k ≤ a.horizon → spent ps k ≤ a.funds k

def legitimate (a : Book n) (ps : Payments n) :=
  (∀ i, (a.entries i).length = a.horizon ∧ respects (a.initial i) (a.entries i) (ps i)) ∧
    affordable a ps

def generated (a : Book n) : Payments n :=
  fun i => plan (a.initial i) ((a.entries i).map project)

def precheck (a : Book n) :=
  (List.finRange n).all fun i =>
    let es := a.entries i
    let xs := es.map project
    decide (es.length = a.horizon) && es.all permissions && possible xs &&
      decide (need xs ≤ a.initial i)

def fundCheck (a : Book n) (ps : Payments n) :=
  (List.range (a.horizon + 1)).all (fun k => decide (spent ps k ≤ a.funds k))

def issue (a : Book n) : Option (Payments n) :=
  if precheck a && fundCheck a (generated a) then some (generated a) else none

theorem release (a : Book n) :
    precheck a = true ↔
      ∀ i, (a.entries i).length = a.horizon ∧
        respects (a.initial i) (a.entries i) (generated a i) := by
  simp only [precheck,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.mem_finRange,
    forall_const,splitTest]
  constructor
  · intro h i
    obtain ⟨⟨⟨time,rights⟩,ok⟩,room⟩ := h i
    exact ⟨time,rights,sufficiency ok room⟩
  · intro h i
    obtain ⟨time,rights,s⟩ := h i
    exact ⟨⟨⟨time,rights⟩,(necessity s).1⟩,(necessity s).2⟩

theorem enoughFunds (a : Book n) (ps : Payments n) :
    fundCheck a ps = true ↔ affordable a ps := by
  simp only [fundCheck,List.all_eq_true,List.mem_range,decide_eq_true_eq,
    Nat.lt_succ_iff,affordable]

theorem eachAccount {a : Book n} {ps : Payments n} (h : legitimate a ps) (i : Fin n) (k : Nat) :
    ((generated a i).take k).sum ≤ ((ps i).take k).sum := by
  have u := ((splitTest _ _ _).mp (h.1 i).2).2
  exact Nat.le_of_add_le_add_right (VestingCalendar.compare (Nat.le_refl _) u k)

theorem portfolio {a : Book n} {ps : Payments n} (h : legitimate a ps) (k : Nat) :
    spent (generated a) k ≤ spent ps k := by
  unfold spent
  induction List.finRange n with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (eachAccount h i k) ih

theorem exactIssue (a : Book n) :
    issue a = some (generated a) ↔ ∃ ps, legitimate a ps := by
  have test : issue a = some (generated a) ↔
      precheck a = true ∧ fundCheck a (generated a) = true := by
    unfold issue
    rw [← Bool.and_eq_true]
    split <;> simp_all
  rw [test,release,enoughFunds]
  constructor
  · intro h
    exact ⟨generated a,h⟩
  · rintro ⟨ps,h⟩
    refine ⟨?_,fun k hk => Nat.le_trans (portfolio h k) (h.2 k hk)⟩
    intro i
    obtain ⟨time,r⟩ := h.1 i
    obtain ⟨keys,safe⟩ := (splitTest _ _ _).mp r
    have ne := necessity safe
    exact ⟨time,(splitTest _ _ _).mpr ⟨keys,sufficiency ne.1 ne.2⟩⟩

theorem rejected (a : Book n) : issue a = none ↔ ¬ ∃ ps, legitimate a ps := by
  rw [← exactIssue]
  unfold issue
  split <;> simp

theorem minimum {a : Book n} {ps : Payments n} (ok : issue a = some ps) :
    legitimate a ps ∧ ∀ ys, legitimate a ys → ∀ k, spent ps k ≤ spent ys k := by
  unfold issue at ok
  split at ok
  · rename_i u
    cases ok
    obtain ⟨r,b⟩ := Bool.and_eq_true_iff.mp u
    exact ⟨⟨(release _).mp r,(enoughFunds _ _).mp b⟩,fun _ h => portfolio h⟩
  · contradiction

end VestingPortfolio
