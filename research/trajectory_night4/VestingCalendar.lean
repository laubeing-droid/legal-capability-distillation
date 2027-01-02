import Std

namespace VestingCalendar

-- One nontransferable account. The ceiling limits recognition of earlier
-- supplements at this checkpoint. No payment can be withdrawn.
structure Checkpoint where
  floor : Nat
  held : Nat
  cap : Nat
  ceiling : Option Nat
  deriving DecidableEq

def carry (e : Checkpoint) (b : Nat) :=
  match e.ceiling with
  | none => b
  | some k => min b k

def next (e : Checkpoint) (b p : Nat) := carry e b + p

-- Specification uses the original checkpoint amounts and actual payments.
def Safe : Nat → List Checkpoint → List Nat → Prop
  | _, [], [] => True
  | b, e :: es, p :: ps =>
    p ≤ e.cap ∧ e.floor ≤ e.held + next e b p ∧ Safe (next e b p) es ps
  | _, _, _ => False

-- Least opening credit, subject to independent feasibility at carry limits.
def need : List Checkpoint → Nat
  | [] => 0
  | e :: es => max (e.floor - e.held) (need es) - e.cap

def target (e : Checkpoint) (es : List Checkpoint) :=
  max (e.floor - e.held) (need es)

def possible : List Checkpoint → Bool
  | [] => true
  | e :: es =>
    decide (need (e :: es) ≤ carry e (need (e :: es))) && possible es

def pay (e : Checkpoint) (es : List Checkpoint) (b : Nat) :=
  target e es - carry e b

def plan : Nat → List Checkpoint → List Nat
  | _, [] => []
  | b, e :: es => pay e es b :: plan (next e b (pay e es b)) es

def run (b : Nat) (es : List Checkpoint) : Option (List Nat) :=
  if possible es && decide (need es ≤ b) then some (plan b es) else none

theorem carryBounds (e : Checkpoint) {b c : Nat} (h : b ≤ c) :
    carry e b ≤ carry e c ∧ carry e c + b ≤ carry e b + c := by
  unfold carry
  split <;> omega

theorem carryGate (e : Checkpoint) (d b : Nat) :
    d ≤ carry e b ↔ d ≤ carry e d ∧ d ≤ b := by
  unfold carry
  split <;> omega

theorem necessity {es : List Checkpoint} {b : Nat} {ps : List Nat}
    (h : Safe b es ps) : possible es = true ∧ need es ≤ b := by
  induction es generalizing b ps with
  | nil => simp [possible,need]
  | cons e es ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      obtain ⟨hp,hf,hs⟩ := h
      obtain ⟨ok,req⟩ := ih hs
      have v : need (e :: es) ≤ carry e b := by
        unfold next at hf req
        rw [need]
        omega
      obtain ⟨u,t⟩ := (carryGate e _ _).mp v
      exact ⟨by simp [possible,u,ok],t⟩

theorem sufficiency {es : List Checkpoint} {b : Nat}
    (h : possible es = true) (r : need es ≤ b) : Safe b es (plan b es) := by
  induction es generalizing b with
  | nil => exact True.intro
  | cons e es ih =>
    simp only [possible,Bool.and_eq_true,decide_eq_true_eq] at h
    have room := (carryGate e _ _).mpr ⟨h.1,r⟩
    rw [need] at room
    rw [plan,Safe]
    refine ⟨?_,?_,ih h.2 ?_⟩ <;> simp only [next,pay,target] <;> omega

theorem criterion (b : Nat) (es : List Checkpoint) :
    (∃ ps, Safe b es ps) ↔ possible es = true ∧ need es ≤ b := by
  exact ⟨fun ⟨_,h⟩ => necessity h,fun h => ⟨_,sufficiency h.1 h.2⟩⟩

theorem failure (b : Nat) (es : List Checkpoint) :
    run b es = none ↔ ¬ ∃ ps, Safe b es ps := by
  rw [criterion]
  simp [run]

theorem length {es : List Checkpoint} {b : Nat} {ps : List Nat}
    (h : Safe b es ps) : ps.length = es.length := by
  induction es generalizing b ps with
  | nil => cases ps <;> simp_all [Safe]
  | cons e es ih =>
    cases ps with
    | nil => contradiction
    | cons p ps => simp [ih h.2.2]

-- At each prefix the cheaper plan may also have less remaining credit.
-- The difference in credits never exceeds the saving in payments.
theorem compare {es : List Checkpoint} {b c : Nat} {ps : List Nat}
    (bc : b ≤ c) (h : Safe c es ps) (k : Nat) :
    ((plan b es).take k).sum + b ≤ (ps.take k).sum + c := by
  induction es generalizing b c ps k with
  | nil => simp [plan]; omega
  | cons e es ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      obtain ⟨_,floor,tail⟩ := h
      have r := (necessity tail).2
      obtain ⟨ab,diff⟩ := carryBounds e bc
      have advance : next e b (pay e es b) ≤ next e c p := by
        simp only [next,pay,target] at *
        omega
      cases k with
      | zero => simpa using bc
      | succ k =>
        have t := ih advance tail k
        simp only [plan,List.take_succ_cons,List.sum_cons]
        unfold next at *
        omega

theorem minimum {b : Nat} {es : List Checkpoint} {ps : List Nat}
    (ok : run b es = some ps) :
    Safe b es ps ∧ ∀ ys, Safe b es ys → ∀ k : Nat,
      (ps.take k).sum ≤ (ys.take k).sum := by
  unfold run at ok
  split at ok
  · rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    cases ok
    exact ⟨sufficiency h.1 h.2,fun ys u k =>
      Nat.le_of_add_le_add_right (compare (Nat.le_refl b) u k)⟩
  · contradiction

end VestingCalendar
