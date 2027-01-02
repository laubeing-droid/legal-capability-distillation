import Balance12
import Std
namespace MixedRecovery222

inductive Order where | debtorFirst | directGuarantor | thirdChoice | unresolved
deriving DecidableEq

structure Security where
  debtorCollateral : Bool
  validAgreedOrder : Option Order
  actualFirstRealized : Nat
  actualLostPriority : Option Nat
  totalOutstanding : Nat
  guaranteeCeiling : Nat
  legalRuleConfirmed : Bool
  releaseException : Bool
deriving DecidableEq

def order (s : Security) : Order :=
  if !s.legalRuleConfirmed then .unresolved
  else match s.validAgreedOrder with
    | some x => x
    | none => if s.debtorCollateral then .debtorFirst else .thirdChoice

def externalBeforeRelease (s : Security) : Option Nat :=
  match order s with
  | .unresolved => none
  | .debtorFirst => some (min s.guaranteeCeiling (s.totalOutstanding-s.actualFirstRealized))
  | _ => some (min s.guaranteeCeiling s.totalOutstanding)

def guarantorExposure (s : Security) : Option Nat :=
  match externalBeforeRelease s,s.actualLostPriority with
  | some v,some lost => some (if s.releaseException then v else v-lost)
  | _,_ => none

theorem debtor_first_without_agreement (s : Security) (hl : s.legalRuleConfirmed = true)
    (hc : s.debtorCollateral = true) (ha : s.validAgreedOrder = none) :
    order s = .debtorFirst ∧ externalBeforeRelease s =
      some (min s.guaranteeCeiling (s.totalOutstanding-s.actualFirstRealized)) := by
  simp [order,externalBeforeRelease,hl,hc,ha]

theorem release_only_verified_loss (s : Security) (v loss : Nat)
    (hv : externalBeforeRelease s = some v) (hl : s.actualLostPriority = some loss)
    (he : s.releaseException = false) :
    guarantorExposure s = some (v-loss) ∧ (v-loss)+min v loss = v := by
  simp [guarantorExposure,hv,hl,he]

theorem unknown_loss_no_exact_amount (s : Security) (h : s.actualLostPriority = none) :
    guarantorExposure s = none := by
  simp [guarantorExposure,h]

-- Contract rights between guarantors are independent of external payment.
def internalRecourse (consentOrOtherVerifiedRight : Bool) (paid cap : Nat) : Nat :=
  if consentOrOtherVerifiedRight then min paid cap else 0

theorem external_payment_no_automatic_internal_recourse (p c : Nat) :
    internalRecourse false p c = 0 := rfl

inductive Route where | restore | sueSettlement
deriving DecidableEq

inductive Phase where
  | choicePending | restoreSelected | settlementAccepted
deriving DecidableEq

structure Payment where
  debt : Nat
  receipt : Nat
  amount : Nat
  verified : Bool
deriving DecidableEq

def stepPayment (debt : Nat) (s : List Nat × Nat) (p : Payment) : List Nat × Nat :=
  if p.verified && decide (p.debt = debt ∧ p.receipt ∉ s.1)
  then (p.receipt::s.1,s.2+p.amount) else s

def paid (debt : Nat) (ps : List Payment) : Nat :=
  (ps.foldl (stepPayment debt) ([],0)).2

def lockRoute (s : Phase) (r : Route) (clientAuthorized accepted : Bool) : Phase :=
  if !clientAuthorized then s
  else match s,r with
  | .choicePending,.restore => .restoreSelected
  | .choicePending,.sueSettlement => if accepted then .settlementAccepted else s
  | _,_ => s

def routeAmount (phase : Phase) (original settlement payments : Nat) : Option Nat :=
  match phase with
  | .choicePending => none
  | .restoreSelected => some (original-payments)
  | .settlementAccepted => some (settlement-payments)

theorem paid_receipt_idempotent (debt : Nat) (s : List Nat × Nat) (p : Payment) :
    stepPayment debt (stepPayment debt s p) p = stepPayment debt s p := by
  unfold stepPayment
  split <;> simp [*]

theorem payment_receipt_preserved (debt r : Nat) (s : List Nat × Nat) (p : Payment)
    (h : r ∈ s.1) : r ∈ (stepPayment debt s p).1 := by
  unfold stepPayment
  split <;> simp [h]

theorem payment_receipt_fold_preserved (debt r : Nat) (s : List Nat × Nat) (ps : List Payment)
    (h : r ∈ s.1) : r ∈ (ps.foldl (stepPayment debt) s).1 := by
  induction ps generalizing s with
  | nil => exact h
  | cons p ps ih => exact ih (stepPayment debt s p) (payment_receipt_preserved debt r s p h)

theorem recorded_payment_never_added_again (debt : Nat) (s : List Nat × Nat) (ps : List Payment)
    (p : Payment) (h : p.receipt ∈ s.1) :
    stepPayment debt (ps.foldl (stepPayment debt) s) p = ps.foldl (stepPayment debt) s := by
  have keep := payment_receipt_fold_preserved debt p.receipt s ps h
  simp [stepPayment,keep]

theorem settlement_locks_restore (a b : Bool) :
    lockRoute .settlementAccepted .restore a b = .settlementAccepted := by cases a <;> rfl

theorem restore_locks_other_branch (a b : Bool) :
    lockRoute .restoreSelected .sueSettlement a b = .restoreSelected := by cases a <;> rfl

theorem no_client_choice (p : Phase) (r : Route) (a : Bool) :
    lockRoute p r false a = p := rfl

theorem actual_payment_once (original settlement debt : Nat) (ps : List Payment) :
    routeAmount .restoreSelected original settlement (paid debt ps) = some (original - paid debt ps) ∧
    routeAmount .settlementAccepted original settlement (paid debt ps) = some (settlement - paid debt ps) ∧
    routeAmount .choicePending original settlement (paid debt ps) = none := by simp [routeAmount]

theorem route_no_over_recovery (j s p : Nat) :
    (j-p)+min j p = j ∧ (s-p)+min s p = s := by omega

theorem paid_preserves_excess (j p : Nat) :
    let a : Balance12.Account := ⟨j,0,0,0,0⟩
    Balance12.debt (Balance12.pay .principalFirst p a) = j-p ∧
    (Balance12.pay .principalFirst p a).excess = p-j := by
  have h := Balance12.waterfall .principalFirst p ⟨j,0,0,0,0⟩
  constructor
  · simpa [Balance12.debt] using h.1
  · simpa [Balance12.debt] using h.2.1

structure CourtGuarantee where
  formallyFiled : Bool
  directExecutionPromise : Bool
  authorityVerified : Bool
  elapsedAndWithinLimit : Bool
deriving DecidableEq

def directExecution (x : CourtGuarantee) : Bool :=
  x.formallyFiled && x.directExecutionPromise && x.authorityVerified && x.elapsedAndWithinLimit

theorem private_guarantee_not_direct_execution (x : CourtGuarantee) (h : x.formallyFiled = false) :
    directExecution x = false := by simp [directExecution,h]

theorem duplicate_payment_and_route_example :
    let ps : List Payment := [⟨1,2,30,true⟩,⟨1,2,30,true⟩,⟨2,3,40,true⟩,⟨1,4,20,false⟩]
    paid 1 ps = 30 ∧ routeAmount .restoreSelected 100 65 (paid 1 ps) = some 70 ∧
    routeAmount .settlementAccepted 100 65 (paid 1 ps) = some 35 := by decide
end MixedRecovery222
