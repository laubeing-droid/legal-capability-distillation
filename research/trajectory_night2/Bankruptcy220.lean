import Std
namespace Bankruptcy220

-- All monetary inputs are integer minor units from the same dated valuation.
structure Benefit where
  assetPool : Nat
  valuationTime : Nat
  payment : Nat
  benefitValue : Option Nat
  securityValue : Option Nat
  debtorSecurityValid : Bool
  otherAuthorizedExemption : Bool
deriving DecidableEq

def net (b : Benefit) : Option Int :=
  b.benefitValue.map (fun v => (v : Int) - (b.payment : Int))

def sameWorld (b : Benefit) (pool time : Nat) : Bool :=
  decide (b.assetPool = pool ∧ b.valuationTime = time)

def benefitPositive (b : Benefit) : Bool :=
  match net b with
  | some n => decide (0 < n)
  | none => false

def securityCovered (b : Benefit) : Bool :=
  b.debtorSecurityValid && match b.securityValue with
    | some s => decide (b.payment ≤ s)
    | none => false

def exemption (b : Benefit) (pool time : Nat) (ruleConfirmed : Bool) : Bool :=
  ruleConfirmed && sameWorld b pool time &&
    (benefitPositive b || securityCovered b || b.otherAuthorizedExemption)

theorem benefit_exact (b : Benefit) (v : Nat) (h : b.benefitValue = some v) :
    benefitPositive b = true ↔ b.payment < v := by
  simp [benefitPositive,net,h]

theorem security_exact (b : Benefit) (s : Nat) (h : b.securityValue = some s) :
    securityCovered b = true ↔ b.debtorSecurityValid = true ∧ b.payment ≤ s := by
  simp [securityCovered,h]

theorem unknown_values_no_automatic_exemption (b : Benefit) (p t : Nat) (r : Bool)
    (hb : b.benefitValue = none) (hs : b.securityValue = none)
    (ho : b.otherAuthorizedExemption = false) : exemption b p t r = false := by
  simp [exemption,benefitPositive,net,securityCovered,hb,hs,ho]

theorem exemption_same_world (b : Benefit) (p t : Nat) (r : Bool)
    (h : exemption b p t r = true) :
    b.assetPool = p ∧ b.valuationTime = t ∧ r = true := by
  simp [exemption,sameWorld,Bool.and_eq_true,and_assoc] at h
  exact ⟨h.2.1,h.2.2.1,h.1⟩

-- Three-valued factual input: unknown never passes an authorization guard.
inductive Fact where | yes | no | unknown
deriving DecidableEq

structure Offset where
  mutualDebt : Fact
  noticeReceived : Fact
  lawConfirmed : Bool
  acquiredAfterFilingAccepted : Fact
  maliciousOwedDebt : Fact
  maliciousAcquiredClaim : Fact
  owingLawOrOldCauseException : Fact
  acquiredLawOrOldCauseException : Fact
  shareholderCapitalDebt : Fact
deriving DecidableEq

def allowOffset (o : Offset) : Bool :=
  o.lawConfirmed &&
  decide (o.mutualDebt = .yes ∧ o.noticeReceived = .yes ∧
    o.acquiredAfterFilingAccepted = .no ∧ o.shareholderCapitalDebt = .no ∧
    (o.maliciousOwedDebt = .no ∨ o.owingLawOrOldCauseException = .yes) ∧
    (o.maliciousAcquiredClaim = .no ∨ o.acquiredLawOrOldCauseException = .yes))

theorem offset_conditions (o : Offset) : allowOffset o = true ↔
    o.lawConfirmed = true ∧ o.mutualDebt = .yes ∧ o.noticeReceived = .yes ∧
    o.acquiredAfterFilingAccepted = .no ∧ o.shareholderCapitalDebt = .no ∧
    (o.maliciousOwedDebt = .no ∨ o.owingLawOrOldCauseException = .yes) ∧
    (o.maliciousAcquiredClaim = .no ∨ o.acquiredLawOrOldCauseException = .yes) := by
  simp [allowOffset]

theorem capital_cannot_offset (o : Offset) (h : o.shareholderCapitalDebt = .yes) :
    allowOffset o = false := by simp [allowOffset,h]

theorem unknown_after_acceptance_blocks (o : Offset) (h : o.acquiredAfterFilingAccepted = .unknown) :
    allowOffset o = false := by simp [allowOffset,h]

def goodOffset : Offset := ⟨.yes,.yes,true,.no,.no,.no,.no,.no,.no⟩

theorem separate_rights_neither_implies_other :
    exemption ⟨1,2,10,some 12,some 0,false,false⟩ 1 2 true = true ∧
    allowOffset {goodOffset with shareholderCapitalDebt := .yes} = false ∧
    exemption ⟨1,2,10,some 7,none,false,false⟩ 1 2 true = false ∧
    allowOffset goodOffset = true := by decide

theorem own_security_not_other_party_nominal :
    securityCovered ⟨1,2,8,none,some 100,false,false⟩ = false ∧
    securityCovered ⟨1,2,8,none,some 8,true,false⟩ = true := by decide
end Bankruptcy220
