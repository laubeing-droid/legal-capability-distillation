import Std
import SuspensionClockUnion

namespace Route4Clocks223
open SuspensionClockUnion

inductive Role where
  | discovery | handling | transfer | other (code : Nat)
  deriving DecidableEq, Repr

structure Key where
  matter : Nat
  procedure : Nat
  role : Role
  deriving DecidableEq, Repr

structure Clock where
  key : Key
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

structure Pause where
  key : Key
  receiptId : Nat
  start : Nat
  stop : Nat
  authorized : Bool
  deriving DecidableEq, Repr

structure Outcome where
  matter : Nat
  procedure : Nat
  disposition : Nat
  grounds : Nat
  payment : Nat
  deriving DecidableEq, Repr

inductive Event where
  | pause (p : Pause)
  | result (o : Outcome)
  deriving DecidableEq, Repr

def eligible (c : Clock) (p : Pause) : Bool :=
  decide (p.key = c.key) && p.authorized && decide (p.start < p.stop)

def admittedPauses (c : Clock) : List Event → List Pause
  | [] => []
  | .result _::es => admittedPauses c es
  | .pause p::es => if eligible c p then p::admittedPauses c es else admittedPauses c es

def project (p : Pause) : Suspension := ⟨p.key.matter,p.key.procedure,p.start,p.stop⟩
def rows (c : Clock) (es : List Event) : List Suspension := (admittedPauses c es).map project

def days (c : Clock) (es : List Event) : Nat :=
  effectiveDays c.start c.stop (fun _ _ => true) (rows c es)

def dayCheck (c : Clock) (es : List Event) : Nat :=
  dayByDayEffective c.start c.stop (fun _ _ => true) (rows c es)

theorem admitted_iff (c : Clock) (es : List Event) (p : Pause) :
    p ∈ admittedPauses c es ↔ Event.pause p ∈ es ∧ eligible c p = true := by
  induction es with
  | nil => simp [admittedPauses]
  | cons e es ih =>
    cases e with
    | result o => simp [admittedPauses,ih]
    | pause q =>
      cases h : eligible c q <;> simp [admittedPauses,h,ih]
      · intro eq he; subst q; simp_all
      · constructor
        · intro he; rcases he with rr | ⟨mem,ok⟩
          · subst q; exact ⟨Or.inl rfl,h⟩
          · exact ⟨Or.inr mem,ok⟩
        · rintro ⟨eq|mem,ok⟩
          · exact Or.inl eq
          · exact Or.inr ⟨mem,ok⟩

theorem admitted_exact_clock (c : Clock) (es : List Event) (p : Pause)
    (h : p ∈ admittedPauses c es) : p.key = c.key ∧ p.authorized = true ∧ p.start < p.stop := by
  have a := ((admitted_iff c es p).mp h).2
  simpa [eligible,and_assoc] using a

theorem merge_equals_daily (c : Clock) (es : List Event) (valid : c.start ≤ c.stop) :
    days c es = dayCheck c es := effectiveDays_eq_dayByDay _ _ valid _ _

theorem wrong_key_no_deduction (c : Clock) (es : List Event) (p : Pause) (h : p.key ≠ c.key) :
    days c (.pause p::es) = days c es := by simp [days,rows,admittedPauses,eligible,h]

theorem wrong_role_no_deduction (c : Clock) (es : List Event) (p : Pause) (h : p.key.role ≠ c.key.role) :
    days c (.pause p::es) = days c es := by
  apply wrong_key_no_deduction c es p
  intro eq; exact h (congrArg Key.role eq)

theorem unauthorized_no_deduction (c : Clock) (es : List Event) (p : Pause) (h : p.authorized = false) :
    days c (.pause p::es) = days c es := by simp [days,rows,admittedPauses,eligible,h]

theorem malformed_no_deduction (c : Clock) (es : List Event) (p : Pause) (h : p.stop ≤ p.start) :
    days c (.pause p::es) = days c es := by
  simp [days,rows,admittedPauses,eligible,show ¬p.start < p.stop by omega]

theorem result_no_deduction (c : Clock) (es : List Event) (o : Outcome) :
    days c (.result o::es) = days c es := rfl

theorem perm_days (c : Clock) (es fs : List Event) (valid : c.start ≤ c.stop) (h : es.Perm fs) :
    days c es = days c fs := by
  unfold days
  apply effectiveDays_congr_of_mem_iff _ _ valid
  intro r
  simp only [rows,List.mem_map,admitted_iff]
  constructor
  · rintro ⟨p,⟨hp,ok⟩,pr⟩
    exact ⟨p,⟨h.mem_iff.mp hp,ok⟩,pr⟩
  · rintro ⟨p,⟨hp,ok⟩,pr⟩
    exact ⟨p,⟨h.mem_iff.mpr hp,ok⟩,pr⟩

def within (c : Clock) (day : Nat) : Bool := decide (c.start ≤ day ∧ day < c.stop)

theorem within_iff (c : Clock) (day : Nat) :
    within c day = true ↔ c.start ≤ day ∧ day < c.stop := by simp [within]

def triple (discovery handling transfer : Clock) (es : List Event) : Nat × Nat × Nat :=
  (days discovery es,days handling es,days transfer es)

theorem only_target_role_changes (d h t : Clock) (es : List Event) (p : Pause)
    (nh : p.key.role ≠ h.key.role) (nt : p.key.role ≠ t.key.role) :
    (triple d h t (.pause p::es)).2 = (triple d h t es).2 := by
  simp [triple,wrong_role_no_deduction h es p nh,wrong_role_no_deduction t es p nt]

def resultChanged (a b : Outcome) : Bool :=
  decide (a.disposition ≠ b.disposition ∨ a.payment ≠ b.payment)
def groundsChanged (a b : Outcome) : Bool := decide (a.grounds ≠ b.grounds)

theorem result_and_grounds_independent (a b : Outcome)
    (h : a.disposition ≠ b.disposition) : resultChanged a b = true := by simp [resultChanged,h]

def discovery : Clock := ⟨⟨1,1,.discovery⟩,0,10⟩
def handling : Clock := ⟨⟨1,1,.handling⟩,5,9⟩
def transfer : Clock := ⟨⟨1,1,.transfer⟩,1,12⟩
def p1 : Pause := ⟨handling.key,1,5,8,true⟩
def p2 : Pause := ⟨handling.key,2,7,9,true⟩

theorem example_separate_roles :
    within discovery 3 = true ∧ within handling 3 = false ∧
    triple discovery handling transfer [.pause p1,.pause p2] = (10,0,11) ∧
    resultChanged ⟨1,1,1,0,0⟩ ⟨1,1,2,0,0⟩ = true ∧
    groundsChanged ⟨1,1,1,0,0⟩ ⟨1,1,2,0,0⟩ = false := by decide

end Route4Clocks223
