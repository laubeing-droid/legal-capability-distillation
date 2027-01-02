import Std
import BandHistory

namespace Route4Probation573
open BandHistory

inductive Term where
  | fixed (months : Nat)
  | indefinite
  | taskBased
  deriving DecidableEq, Repr

structure Parties where
  employer : Nat
  worker : Nat
  deriving DecidableEq, Repr

structure History where
  parties : Parties
  agreementId : Nat
  probationAgreed : Bool
  deriving DecidableEq, Repr

def priorUsed (pair : Parties) (prior : List History) : Bool :=
  prior.any (fun h => decide (h.parties = pair) && h.probationAgreed)

structure Rules where
  fixedBands : BandTable
  indefiniteCap : Nat

def termCap (r : Rules) (pair : Parties) (prior : List History) (t : Term) : Nat :=
  match t with
  | .fixed months => capAt r.fixedBands (priorUsed pair prior) false months
  | .indefinite => if priorUsed pair prior then 0 else r.indefiniteCap
  | .taskBased => 0

structure Input where
  parties : Parties
  term : Term
  prior : List History
  actual : Nat
  proposedTotal : Nat
  partialRepairAuthorized : Bool

def lawfulCap (r : Rules) (i : Input) : Nat := termCap r i.parties i.prior i.term

def qualified (r : Rules) (i : Input) : Bool := decide (0 < lawfulCap r i)

def actualExcess (r : Rules) (i : Input) : Nat := i.actual - lawfulCap r i
def allowedRemaining (r : Rules) (i : Input) : Nat := lawfulCap r i - i.actual
def requestedRemaining (i : Input) : Nat := i.proposedTotal - i.actual
def proposedExcess (r : Rules) (i : Input) : Nat := i.proposedTotal - lawfulCap r i
def permittedFuture (r : Rules) (i : Input) : Nat :=
  min (requestedRemaining i) (allowedRemaining r i)

def projection (r : Rules) (i : Input) : Option Nat :=
  if i.partialRepairAuthorized then some (min i.proposedTotal (lawfulCap r i)) else none

theorem same_employer_worker_prior_iff (pair : Parties) (prior : List History) :
    priorUsed pair prior = true ↔ ∃ h ∈ prior, h.parties = pair ∧ h.probationAgreed = true := by
  simp [priorUsed,List.any_eq_true]

theorem prior_agreement_zero (r : Rules) (pair : Parties) (prior : List History) (t : Term)
    (h : priorUsed pair prior = true) : termCap r pair prior t = 0 := by
  cases t <;> simp [termCap,h,capAt]

theorem task_excluded (r : Rules) (i : Input) (h : i.term = .taskBased) :
    lawfulCap r i = 0 ∧ qualified r i = false := by simp [lawfulCap,qualified,termCap,h]

theorem fixed_cap_from_actual_contract (r : Rules) (i : Input) (m lo c : Nat)
    (h : i.term = .fixed m) (band : IntervalSpec r.fixedBands m lo c) :
    lawfulCap r i = if priorUsed i.parties i.prior then 0 else c := by
  unfold lawfulCap
  rw [h,termCap,capAt_eq_of_interval r.fixedBands (priorUsed i.parties i.prior) false m lo c band]
  simp

theorem valid_fixed_band (r : Rules) (i : Input) (m : Nat)
    (v : Valid r.fixedBands) (h : i.term = .fixed m) :
    ∃ lo c, IntervalSpec r.fixedBands m lo c ∧
    lawfulCap r i = (if priorUsed i.parties i.prior then 0 else c) := by
  obtain ⟨lo,c,band⟩ := exists_interval_of_valid r.fixedBands v m
  exact ⟨lo,c,band,fixed_cap_from_actual_contract r i m lo c h band⟩

theorem indefinite_not_derived_from_service (r : Rules) (i : Input)
    (h : i.term = .indefinite) :
    lawfulCap r i = if priorUsed i.parties i.prior then 0 else r.indefiniteCap := by
  simp [lawfulCap,termCap,h]

theorem cap_request_service_independence (r : Rules) (i : Input) (a p : Nat) :
    lawfulCap r {i with actual := a,proposedTotal := p} = lawfulCap r i ∧
    qualified r {i with actual := a,proposedTotal := p} = qualified r i := by simp [lawfulCap,qualified]

theorem service_excess_independent_of_proposal (r : Rules) (i : Input) (p : Nat) :
    actualExcess r {i with proposedTotal := p} = actualExcess r i := rfl

theorem actual_elapsed_conservation (r : Rules) (i : Input) :
    i.actual = min i.actual (lawfulCap r i) + actualExcess r i := by
  unfold actualExcess; omega

theorem available_cap_conservation (r : Rules) (i : Input) :
    lawfulCap r i = min i.actual (lawfulCap r i) + allowedRemaining r i := by
  unfold allowedRemaining; omega

theorem future_not_exceed_cap (r : Rules) (i : Input) :
    min i.actual (lawfulCap r i) + permittedFuture r i ≤ lawfulCap r i := by
  unfold permittedFuture allowedRemaining; omega

theorem request_projection_conservation (r : Rules) (i : Input) (x : Nat)
    (h : projection r i = some x) :
    x ≤ lawfulCap r i ∧ i.proposedTotal = x + proposedExcess r i := by
  unfold projection at h; split at h
  · cases h; unfold proposedExcess; omega
  · contradiction

theorem projection_closest_below (r : Rules) (i : Input) (x y : Nat)
    (h : projection r i = some x) (legal : y ≤ lawfulCap r i) (below : y ≤ i.proposedTotal) :
    y ≤ x ∧ i.proposedTotal-x ≤ i.proposedTotal-y := by
  unfold projection at h; split at h
  · cases h; omega
  · contradiction

theorem whole_invalid_no_repair_but_history_retained (r : Rules) (i : Input)
    (h : i.partialRepairAuthorized = false) :
    projection r i = none ∧ actualExcess r i = i.actual - lawfulCap r i := by
  simp [projection,h,actualExcess]

theorem future_request_conservation (r : Rules) (i : Input) :
    requestedRemaining i =
      permittedFuture r i + (requestedRemaining i - allowedRemaining r i) := by
  unfold permittedFuture; omega

def candidateRules : Rules := ⟨⟨[(0,0),(3,1),(12,2),(36,6)]⟩,6⟩
def case24 : Input := ⟨⟨1,1⟩,.fixed 24,[],4,4,true⟩

theorem example_separate_term_service :
    lawfulCap candidateRules case24 = 2 ∧
    projection candidateRules case24 = some 2 ∧
    actualExcess candidateRules case24 = 2 ∧
    proposedExcess candidateRules case24 = 2 ∧
    lawfulCap candidateRules {case24 with term := .fixed 6} = 1 ∧
    actualExcess candidateRules {case24 with term := .fixed 6} = 3 := by simp [lawfulCap,termCap,capAt,rawCap,rawCapFrom,priorUsed,candidateRules,case24,projection,actualExcess,proposedExcess]

theorem example_remaining_and_prior :
    allowedRemaining candidateRules {case24 with actual := 1} = 1 ∧
    permittedFuture candidateRules {case24 with actual := 1} = 1 ∧
    lawfulCap candidateRules {case24 with prior := [⟨⟨1,1⟩,5,true⟩]} = 0 ∧
    lawfulCap candidateRules {case24 with prior := [⟨⟨2,1⟩,5,true⟩]} = 2 ∧
    lawfulCap candidateRules {case24 with term := .indefinite} = 6 := by simp [lawfulCap,termCap,capAt,rawCap,rawCapFrom,priorUsed,candidateRules,case24,allowedRemaining,permittedFuture,requestedRemaining]

end Route4Probation573
