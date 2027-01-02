import Std
namespace ActualScheduleFinish
structure Visit where
  startTime : Nat
  endTime : Nat
deriving DecidableEq

def duration (v : Visit) := v.endTime - v.startTime
def sumDur : List Visit → Nat
  | [] => 0
  | v::vs => duration v + sumDur vs

def finishFrom : Nat → List Visit → Nat
  | t,[] => t
  | t,v::vs => finishFrom (max t v.endTime) vs
def wall (origin : Nat) (vs : List Visit) := finishFrom origin vs - origin

theorem finish_ge_origin (t : Nat) (vs : List Visit) :
    t ≤ finishFrom t vs := by
  induction vs generalizing t with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

theorem finish_iff_upper (t bound : Nat) (vs : List Visit) :
    finishFrom t vs ≤ bound ↔ t ≤ bound ∧ ∀ v ∈ vs, v.endTime ≤ bound := by
  induction vs generalizing t with
  | nil => simp [finishFrom]
  | cons v vs ih =>
    rw [finishFrom,ih,Nat.max_le]
    simp [List.mem_cons,and_assoc]

def chainFrom : Nat → List Visit → Prop
  | _,[] => True
  | t,v::vs => v.startTime = t ∧ v.startTime ≤ v.endTime ∧ chainFrom v.endTime vs

theorem sequential_finish (t : Nat) (vs : List Visit) (h : chainFrom t vs) :
    finishFrom t vs = t + sumDur vs := by
  induction vs generalizing t with
  | nil => simp [finishFrom,sumDur]
  | cons v vs ih =>
    obtain ⟨hs,he,ht⟩ := h
    have le : t ≤ v.endTime := by omega
    unfold finishFrom
    rw [Nat.max_eq_right le,ih _ ht]
    simp [sumDur,duration,hs]
    omega

theorem sequential_wall (t : Nat) (vs : List Visit) (h : chainFrom t vs) :
    wall t vs = sumDur vs := by unfold wall; rw [sequential_finish t vs h]; omega

theorem parallel_wall_pair (t : Nat) (a b : Visit)
    (ha : a.startTime = t) (hb : b.startTime = t)
    (la : t ≤ a.endTime) (_lb : t ≤ b.endTime) :
    wall t [a,b] = max (duration a) (duration b) := by
  simp [wall,finishFrom,duration,ha,hb,Nat.max_eq_right la]
  omega

theorem schedule_counterexample :
    wall 0 [⟨0,9⟩,⟨9,16⟩] = 16 ∧
    wall 0 [⟨0,9⟩,⟨0,7⟩] = 9 ∧
    wall 0 [⟨0,9⟩,⟨4,11⟩] = 11 ∧
    sumDur [⟨0,9⟩,⟨0,7⟩] = 16 := by decide

theorem idle_gap_counterexample :
    wall 0 [⟨0,4⟩,⟨8,10⟩] = 10 ∧ sumDur [⟨0,4⟩,⟨8,10⟩] = 6 := by decide

end ActualScheduleFinish
