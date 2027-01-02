import Std
namespace VoteAndLoss227

inductive State where
  | yes | no | unknown
deriving DecidableEq

def half (n k : Nat) : Bool := decide (n ≤ 2*k)

theorem half_ceil_exact (n k : Nat) :
    half n k = true ↔ (n+1)/2 ≤ k := by simp [half]; omega

theorem even_tie_is_half (k : Nat) : half (2*k) k = true := by simp [half]

theorem odd_floor_insufficient (k : Nat) : half (2*k+1) k = false := by simp [half]

-- Given known director-specific checks, any positive disqualifier is
-- sufficient. Unknown is retained when no positive is known.
def disqualified (xs : List State) : State :=
  if xs.contains .yes then .yes else if xs.contains .unknown then .unknown else .no

structure Director where
  materialBenefit : State
  liabilityRisk : State
  nonIndependent : State

def directorStatus (d : Director) : State :=
  disqualified [d.materialBenefit,d.liabilityRisk,d.nonIndependent]

def certain (ds : List State) := (ds.filter (· == .yes)).length
def possible (ds : List State) := (ds.filter (· != .no)).length

def boardStatus (ds : List State) : State :=
  if ds.isEmpty then .unknown else
  if half ds.length (certain ds) then .yes else
  if !(half ds.length (possible ds)) then .no else .unknown

def compatible : List State → List Bool → Prop
  | [],[] => True
  | x::xs,b::bs =>
    (x = .yes → b = true) ∧ (x = .no → b = false) ∧ compatible xs bs
  | _,_ => False

def trueCount (xs : List Bool) := (xs.filter id).length

theorem count_bounds (ds : List State) (bs : List Bool) (h : compatible ds bs) :
    ds.length = bs.length ∧ certain ds ≤ trueCount bs ∧ trueCount bs ≤ possible ds := by
  induction ds generalizing bs with
  | nil => cases bs <;> simp [compatible,certain,possible,trueCount] at h ⊢
  | cons d ds ih =>
    cases bs with
    | nil => simp [compatible] at h
    | cons b bs =>
      obtain ⟨hy,hn,ht⟩ := h
      obtain ⟨len,low,high⟩ := ih bs ht
      cases d <;> cases b <;>
        simp [certain,possible,trueCount] at hy hn low high ⊢ <;> omega

theorem board_yes_sound (ds : List State) (bs : List Bool)
    (h : compatible ds bs) (ok : boardStatus ds = .yes) :
    half bs.length (trueCount bs) = true := by
  obtain ⟨len,low,_⟩ := count_bounds ds bs h
  unfold boardStatus at ok
  split at ok
  · contradiction
  · split at ok
    · rename_i _ hHalf
      simp [half] at hHalf ⊢
      omega
    · split at ok <;> contradiction

theorem board_no_sound (ds : List State) (bs : List Bool)
    (h : compatible ds bs) (ok : boardStatus ds = .no) :
    half bs.length (trueCount bs) = false := by
  obtain ⟨len,_,high⟩ := count_bounds ds bs h
  unfold boardStatus at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · split at ok
      · rename_i _ _ hHalf
        simp [half] at hHalf ⊢
        omega
      · contradiction

theorem unknown_board_witness :
    boardStatus [.yes,.unknown,.no] = .unknown ∧
    half 3 (trueCount [true,true,false]) = true ∧
    half 3 (trueCount [true,false,false]) = false := by decide

structure LossEvidence where
  isESI : State
  postDuty : State
  unreasonableCausedLoss : State
  irreplaceable : State
  prejudice : State
  intentToDeprive : State

def allBase (x : LossEvidence) : Bool :=
  [x.isESI,x.postDuty,x.unreasonableCausedLoss,x.irreplaceable].all (· == .yes)

def cure (x : LossEvidence) : Bool := allBase x && (x.prejudice == .yes)
def severe (x : LossEvidence) : Bool := allBase x && (x.intentToDeprive == .yes)

theorem severe_exact (x : LossEvidence) :
    severe x = true ↔ x.isESI = .yes ∧ x.postDuty = .yes ∧
    x.unreasonableCausedLoss = .yes ∧ x.irreplaceable = .yes ∧ x.intentToDeprive = .yes := by
  simp [severe,allBase,Bool.and_eq_true,List.all_cons,and_assoc]

theorem cure_exact (x : LossEvidence) :
    cure x = true ↔ x.isESI = .yes ∧ x.postDuty = .yes ∧
    x.unreasonableCausedLoss = .yes ∧ x.irreplaceable = .yes ∧ x.prejudice = .yes := by
  simp [cure,allBase,Bool.and_eq_true,List.all_cons,and_assoc]

theorem restorable_no_relief (x : LossEvidence) (hr : x.irreplaceable = .no) :
    cure x = false ∧ severe x = false := by simp [cure,severe,allBase,hr]

theorem unknown_intent_no_severe (x : LossEvidence) (hi : x.intentToDeprive = .unknown) :
    severe x = false := by simp [severe,hi]

theorem same_loss_distinct_intent :
    let a : LossEvidence := ⟨.yes,.yes,.yes,.yes,.yes,.no⟩
    let b : LossEvidence := ⟨.yes,.yes,.yes,.yes,.yes,.yes⟩
    cure a = true ∧ cure b = true ∧ severe a = false ∧ severe b = true := by decide

theorem intent_does_not_require_separate_prejudice :
    severe ⟨.yes,.yes,.yes,.yes,.unknown,.yes⟩ = true := by decide

end VoteAndLoss227
