import Std

namespace PartialRegretBounds

inductive Action where
  | a0 : Action
  | a1 : Action
  deriving DecidableEq

structure Rec where
  chosen : Action
  payoff : Nat
  deriving DecidableEq

def observedTotal : List Rec → Int
  | [] => 0
  | r :: rs => (r.payoff : Int) + observedTotal rs

def totalFixed (a : Action) : List Rec → List Nat → Int
  | [], _ => 0
  | _ :: _, [] => 0
  | r :: rs, u :: us =>
      (if a = r.chosen then (r.payoff : Int) else (u : Int)) + totalFixed a rs us

def advantage (a : Action) (rs : List Rec) (us : List Nat) : Int :=
  totalFixed a rs us - observedTotal rs

def regret (rs : List Rec) (us : List Nat) : Int :=
  max 0 (max (advantage Action.a0 rs us) (advantage Action.a1 rs us))

def upperFor (M : Nat) (a : Action) : List Rec → Int
  | [] => 0
  | r :: rs =>
      (if a = r.chosen then (0 : Int) else (M : Int) - (r.payoff : Int))
        + upperFor M a rs

def lowerBound (_rs : List Rec) : Int := 0

def upperBound (M : Nat) (rs : List Rec) : Int :=
  max 0 (max (upperFor M Action.a0 rs) (upperFor M Action.a1 rs))

def Completes (M : Nat) : List Rec → List Nat → Prop
  | [], [] => True
  | r :: rs, u :: us => r.payoff ≤ M ∧ u ≤ M ∧ Completes M rs us
  | _, _ => False

def ObsBounded (M : Nat) : List Rec → Prop
  | [] => True
  | r :: rs => r.payoff ≤ M ∧ ObsBounded M rs

def zerosFor : List Rec → List Nat
  | [] => []
  | _ :: rs => 0 :: zerosFor rs

def maxesFor (M : Nat) : List Rec → List Nat
  | [] => []
  | _ :: rs => M :: maxesFor M rs

theorem advantage_le_upperFor (M : Nat) (a : Action) :
    ∀ (rs : List Rec) (us : List Nat), Completes M rs us →
      advantage a rs us ≤ upperFor M a rs
  | [], [], _ => by
      simp [advantage, totalFixed, observedTotal, upperFor]
  | [], _ :: _, hc => by
      simp [Completes] at hc
  | _ :: _, [], hc => by
      simp [Completes] at hc
  | r :: rs, u :: us, hc => by
      have hUnfold : r.payoff ≤ M ∧ u ≤ M ∧ Completes M rs us := hc
      have hUn : u ≤ M := hUnfold.2.1
      have hRest : Completes M rs us := hUnfold.2.2
      have hUnInt : (u : Int) ≤ (M : Int) := by omega
      have ih : totalFixed a rs us - observedTotal rs ≤ upperFor M a rs := by
        simpa only [advantage] using advantage_le_upperFor M a rs us hRest
      simp only [advantage, totalFixed, observedTotal, upperFor]
      by_cases h : a = r.chosen
      · simp only [if_pos h]
        omega
      · simp only [if_neg h]
        omega

theorem advantage_zeros_nonpos (a : Action) :
    ∀ (rs : List Rec), advantage a rs (zerosFor rs) ≤ 0
  | [] => by
      simp [advantage, totalFixed, observedTotal]
  | r :: rs => by
      have ih : totalFixed a rs (zerosFor rs) - observedTotal rs ≤ 0 := by
        simpa only [advantage] using advantage_zeros_nonpos a rs
      simp only [advantage, zerosFor, totalFixed, observedTotal]
      by_cases h : a = r.chosen
      · simp only [if_pos h]
        omega
      · simp only [if_neg h]
        omega

theorem advantage_maxes_eq_upperFor (M : Nat) (a : Action) :
    ∀ (rs : List Rec), advantage a rs (maxesFor M rs) = upperFor M a rs
  | [] => by
      simp [advantage, totalFixed, observedTotal, upperFor]
  | r :: rs => by
      have ih :
          totalFixed a rs (maxesFor M rs) - observedTotal rs = upperFor M a rs := by
        simpa only [advantage] using advantage_maxes_eq_upperFor M a rs
      simp only [advantage, maxesFor, totalFixed, observedTotal, upperFor]
      by_cases h : a = r.chosen
      · simp only [if_pos h]
        omega
      · simp only [if_neg h]
        omega

theorem completes_zeros (M : Nat) :
    ∀ (rs : List Rec), ObsBounded M rs → Completes M rs (zerosFor rs)
  | [], _ => trivial
  | r :: rs, hb => by
      have hbu : r.payoff ≤ M ∧ ObsBounded M rs := hb
      exact And.intro hbu.1
        (And.intro (Nat.zero_le M) (completes_zeros M rs hbu.2))

theorem completes_maxes (M : Nat) :
    ∀ (rs : List Rec), ObsBounded M rs → Completes M rs (maxesFor M rs)
  | [], _ => trivial
  | r :: rs, hb => by
      have hbu : r.payoff ≤ M ∧ ObsBounded M rs := hb
      exact And.intro hbu.1
        (And.intro (Nat.le_refl M) (completes_maxes M rs hbu.2))

theorem regret_between_bounds (M : Nat) (rs : List Rec) (us : List Nat)
    (hc : Completes M rs us) :
    lowerBound rs ≤ regret rs us ∧ regret rs us ≤ upperBound M rs := by
  have h0 : advantage Action.a0 rs us ≤ upperFor M Action.a0 rs :=
    advantage_le_upperFor M Action.a0 rs us hc
  have h1 : advantage Action.a1 rs us ≤ upperFor M Action.a1 rs :=
    advantage_le_upperFor M Action.a1 rs us hc
  constructor
  · simp only [lowerBound, regret]
    exact Int.le_max_left 0 _
  · simp only [regret, upperBound]
    have hz :
        (0 : Int) ≤ max 0 (max (upperFor M Action.a0 rs) (upperFor M Action.a1 rs)) :=
      Int.le_max_left 0 _
    have hu0 :
        upperFor M Action.a0 rs ≤
          max 0 (max (upperFor M Action.a0 rs) (upperFor M Action.a1 rs)) := by
      exact Int.le_trans (Int.le_max_left (upperFor M Action.a0 rs) (upperFor M Action.a1 rs))
        (Int.le_max_right 0 (max (upperFor M Action.a0 rs) (upperFor M Action.a1 rs)))
    have hu1 :
        upperFor M Action.a1 rs ≤
          max 0 (max (upperFor M Action.a0 rs) (upperFor M Action.a1 rs)) := by
      exact Int.le_trans (Int.le_max_right (upperFor M Action.a0 rs) (upperFor M Action.a1 rs))
        (Int.le_max_right 0 (max (upperFor M Action.a0 rs) (upperFor M Action.a1 rs)))
    exact Int.max_le.mpr ⟨hz, Int.max_le.mpr ⟨Int.le_trans h0 hu0, Int.le_trans h1 hu1⟩⟩

theorem lower_bound_attained (M : Nat) (rs : List Rec) (hb : ObsBounded M rs) :
    Completes M rs (zerosFor rs) ∧ regret rs (zerosFor rs) = lowerBound rs := by
  constructor
  · exact completes_zeros M rs hb
  · have h0 : advantage Action.a0 rs (zerosFor rs) ≤ 0 :=
      advantage_zeros_nonpos Action.a0 rs
    have h1 : advantage Action.a1 rs (zerosFor rs) ≤ 0 :=
      advantage_zeros_nonpos Action.a1 rs
    simp only [regret, lowerBound]
    apply Int.le_antisymm
    · exact Int.max_le.mpr ⟨Int.le_refl (0 : Int), Int.max_le.mpr ⟨h0, h1⟩⟩
    · exact Int.le_max_left 0 _

theorem upper_bound_attained (M : Nat) (rs : List Rec) (hb : ObsBounded M rs) :
    Completes M rs (maxesFor M rs) ∧
      regret rs (maxesFor M rs) = upperBound M rs := by
  constructor
  · exact completes_maxes M rs hb
  · have h0 : advantage Action.a0 rs (maxesFor M rs) = upperFor M Action.a0 rs :=
      advantage_maxes_eq_upperFor M Action.a0 rs
    have h1 : advantage Action.a1 rs (maxesFor M rs) = upperFor M Action.a1 rs :=
      advantage_maxes_eq_upperFor M Action.a1 rs
    simp only [regret, upperBound, h0, h1]

def sampleObs : List Rec :=
  [ { chosen := Action.a0, payoff := 0 },
    { chosen := Action.a1, payoff := 0 } ]

def sampleWin0 : List Nat := [0, 10]

def sampleWin1 : List Nat := [10, 0]

theorem sampleObs_two_strict_winners :
    Completes 10 sampleObs sampleWin0 ∧
    Completes 10 sampleObs sampleWin1 ∧
    (0 < advantage Action.a0 sampleObs sampleWin0 ∧
      advantage Action.a1 sampleObs sampleWin0 <
        advantage Action.a0 sampleObs sampleWin0) ∧
    (0 < advantage Action.a1 sampleObs sampleWin1 ∧
      advantage Action.a0 sampleObs sampleWin1 <
        advantage Action.a1 sampleObs sampleWin1) := by
  have hc0 : Completes 10 sampleObs sampleWin0 := by
    unfold sampleObs sampleWin0
    exact And.intro (Nat.zero_le 10)
      (And.intro (Nat.zero_le 10)
        (And.intro (Nat.zero_le 10)
          (And.intro (Nat.le_refl 10) trivial)))
  have hc1 : Completes 10 sampleObs sampleWin1 := by
    unfold sampleObs sampleWin1
    exact And.intro (Nat.zero_le 10)
      (And.intro (Nat.le_refl 10)
        (And.intro (Nat.zero_le 10)
          (And.intro (Nat.zero_le 10) trivial)))
  refine And.intro hc0 (And.intro hc1 (And.intro ?_ ?_))
  · decide
  · decide

end PartialRegretBounds
