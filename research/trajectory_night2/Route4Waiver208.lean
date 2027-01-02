import Std
namespace Route4Waiver208

structure Debt where
  matter : Nat
  creditor : Nat
  debtor : Nat
  claim : Nat
  deriving DecidableEq, Repr

structure Terms where
  id : Nat
  revision : Nat
  debt : Debt
  group : Option Nat
  waiver : Nat
  conditional : Bool
  deriving DecidableEq, Repr

structure Proposal where
  terms : Terms
  time : Nat
  verified : Bool
  deriving DecidableEq, Repr

structure Consent where
  terms : Terms
  time : Nat
  explicit : Bool
  verified : Bool
  deriving DecidableEq, Repr

structure Condition where
  terms : Terms
  time : Nat
  verified : Bool
  deriving DecidableEq, Repr

structure Withdrawal where
  terms : Terms
  time : Nat
  legallyEffective : Bool
  deriving DecidableEq, Repr

structure Payment where
  voucher : Nat
  debt : Debt
  amount : Nat
  verified : Bool
  deriving DecidableEq, Repr

structure Book where
  debt : Debt
  principal : Nat
  proposals : List Proposal
  consents : List Consent
  conditions : List Condition
  withdrawals : List Withdrawal
  payments : List Payment
  deriving DecidableEq, Repr

def ConsentOK (p : Proposal) (c : Consent) : Prop :=
  c.terms = p.terms ∧ p.time < c.time ∧ c.explicit = true ∧ c.verified = true
instance (p : Proposal) (c : Consent) : Decidable (ConsentOK p c) := by unfold ConsentOK; infer_instance

def conditionOK (p : Proposal) (c : Condition) : Bool :=
  decide (c.terms = p.terms ∧ p.time ≤ c.time ∧ c.verified = true)

def withdrawn (p : Proposal) (w : Withdrawal) : Bool :=
  decide (w.terms = p.terms ∧ p.time ≤ w.time ∧ w.legallyEffective = true)

def eligible (b : Book) (p : Proposal) : Bool :=
  decide (p.verified = true ∧ p.terms.debt = b.debt) &&
    b.consents.any (fun c => decide (ConsentOK p c)) &&
    (!p.terms.conditional || b.conditions.any (conditionOK p)) &&
    !b.withdrawals.any (withdrawn p)

def confirmed (b : Book) : List Proposal := b.proposals.filter (eligible b)

theorem eligible_iff (b : Book) (p : Proposal) :
    eligible b p = true ↔ p.verified = true ∧ p.terms.debt = b.debt ∧
      (∃ c ∈ b.consents, ConsentOK p c) ∧
      (p.terms.conditional = false ∨ ∃ c ∈ b.conditions,
        c.terms = p.terms ∧ p.time ≤ c.time ∧ c.verified = true) ∧
      ∀ w ∈ b.withdrawals, ¬ (w.terms = p.terms ∧ p.time ≤ w.time ∧ w.legallyEffective = true) := by
  simp [eligible,List.any_eq_true,List.any_eq_false,conditionOK,withdrawn,Bool.and_eq_true,Bool.or_eq_true,and_assoc]

theorem confirmed_exact (b : Book) (p : Proposal) :
    p ∈ confirmed b ↔ p ∈ b.proposals ∧ eligible b p = true := by simp [confirmed]

theorem confirmed_has_later_exact_consent (b : Book) (p : Proposal) (hp : p ∈ confirmed b) :
    ∃ c ∈ b.consents, c.terms = p.terms ∧ p.time < c.time ∧ c.explicit = true ∧ c.verified = true := by
  exact (eligible_iff b p).mp (confirmed_exact b p |>.mp hp |>.2) |>.2.2.1

theorem earlier_consent_not_eligible (b : Book) (p : Proposal)
    (h : ∀ c ∈ b.consents, c.time ≤ p.time) : eligible b p = false := by
  cases he : eligible b p with
  | false => rfl
  | true =>
    obtain ⟨c,hc,q⟩ := (eligible_iff b p).mp he |>.2.2.1
    have ht := h c hc
    have hd := q.2.1
    omega

theorem wrong_revision_not_eligible (b : Book) (p : Proposal)
    (h : ∀ c ∈ b.consents, c.terms.revision ≠ p.terms.revision) : eligible b p = false := by
  cases he : eligible b p with
  | false => rfl
  | true =>
    obtain ⟨c,hc,q⟩ := (eligible_iff b p).mp he |>.2.2.1
    exact False.elim (h c hc (congrArg Terms.revision q.1))

theorem withdrawal_not_eligible (b : Book) (p : Proposal) (w : Withdrawal)
    (h : w ∈ b.withdrawals) (e : withdrawn p w = true) : eligible b p = false := by
  cases he : eligible b p with
  | false => rfl
  | true =>
    have q := (eligible_iff b p).mp he |>.2.2.2.2 w h
    exact False.elim (q (by simpa [withdrawn] using e))

theorem missing_condition_not_eligible (b : Book) (p : Proposal)
    (h : p.terms.conditional = true) (hc : b.conditions = []) : eligible b p = false := by
  simp [eligible,h,hc]

-- Decidable equality for group proof via options; only some/group is a lock.
def conflict (a b : Proposal) : Bool :=
  decide (a.terms.id = b.terms.id) ||
  (match a.terms.group,b.terms.group with
   | some g,some h => decide (g = h)
   | _,_ => false)

theorem same_group_conflicts (a b : Proposal) (g : Nat)
    (h : a.terms.group = some g) (k : b.terms.group = some g) : conflict a b = true := by
  simp [conflict,h,k]

theorem same_proposal_conflicts (a b : Proposal) (h : a.terms.id = b.terms.id) :
    conflict a b = true := by simp [conflict,h]

def firstConflict : List Proposal → Option (Proposal × Proposal)
  | [] => none
  | p::ps =>
    match ps.find? (conflict p) with
    | some q => some (p,q)
    | none => firstConflict ps

theorem conflict_none_iff (ps : List Proposal) :
    firstConflict ps = none ↔ ps.Pairwise (fun a b => conflict a b = false) := by
  induction ps with
  | nil => simp [firstConflict]
  | cons p ps ih =>
    cases h : ps.find? (conflict p) with
    | none =>
      have all : ∀ q ∈ ps, conflict p q = false := by simpa [List.find?_eq_none] using h
      simp [firstConflict,h,ih,List.pairwise_cons]
      exact fun _ => all
    | some q =>
      have m := List.mem_of_find?_eq_some h
      have t := List.find?_some h
      simp [firstConflict,h,List.pairwise_cons]
      intro all
      have f := all q m
      simp [t] at f

theorem conflict_witness (ps : List Proposal) (a b : Proposal) (h : firstConflict ps = some (a,b)) :
    a ∈ ps ∧ b ∈ ps ∧ conflict a b = true := by
  induction ps with
  | nil => simp [firstConflict] at h
  | cons p ps ih =>
    cases he : ps.find? (conflict p) with
    | none =>
      simp [firstConflict,he] at h
      obtain ⟨ha,hb,c⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ ha,List.mem_cons_of_mem _ hb,c⟩
    | some q =>
      simp [firstConflict,he] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ (List.mem_of_find?_eq_some he),List.find?_some he⟩

def paymentValid (b : Book) : Bool :=
  b.payments.all (fun p => decide (p.debt = b.debt ∧ p.verified = true)) &&
    decide ((b.payments.map Payment.voucher).Nodup)

def paid (b : Book) : Nat := (b.payments.map Payment.amount).sum

def waiver (ps : List Proposal) : Nat := (ps.map (fun p => p.terms.waiver)).sum

def optionsOK (b : Book) (chosen : List Proposal) : Bool :=
  chosen.all (fun p => decide (p ∈ b.proposals ∧ p.verified = true ∧ p.terms.debt = b.debt) && !eligible b p && !b.withdrawals.any (withdrawn p))

def selected (b : Book) (chosen : List Proposal) : List Proposal := confirmed b ++ chosen

inductive Result where
  | conflict (a b : Proposal)
  | invalid
  | excess (amount : Nat)
  | balance (amount : Nat)
  deriving DecidableEq, Repr

def assess (b : Book) (chosen : List Proposal) : Result :=
  match firstConflict (confirmed b) with
  | some (a,c) => .conflict a c
  | none =>
    if !(paymentValid b && optionsOK b chosen) then .invalid
    else
      match firstConflict (selected b chosen) with
      | some (a,c) => .conflict a c
      | none =>
        let total := paid b + waiver (selected b chosen)
        if b.principal < total then .excess (total-b.principal)
        else .balance (b.principal-total)

theorem selected_no_collision (b : Book) (alts : List Proposal) (x : Nat)
    (h : assess b alts = .balance x) :
    (selected b alts).Pairwise (fun a b => conflict a b = false) := by
  unfold assess at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · contradiction
      · rename_i q
        exact (conflict_none_iff _).mp q

theorem balance_conserves (b : Book) (alts : List Proposal) (x : Nat)
    (h : assess b alts = .balance x) :
    paid b + waiver (selected b alts) + x = b.principal := by
  simp only [assess] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · contradiction
      · split at h
        · contradiction
        · rename_i bound
          injection h with eq
          omega

theorem excess_conserves (b : Book) (alts : List Proposal) (x : Nat)
    (h : assess b alts = .excess x) :
    b.principal + x = paid b + waiver (selected b alts) ∧ 0 < x := by
  simp only [assess] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · contradiction
      · split at h
        · rename_i excess
          injection h with eq
          omega
        · contradiction

theorem conflicting_confirmed_visible (b : Book) (alts : List Proposal) (a c : Proposal)
    (h : firstConflict (confirmed b) = some (a,c)) :
    assess b alts = .conflict a c ∧ a ∈ confirmed b ∧ c ∈ confirmed b ∧ conflict a c = true := by
  exact ⟨by simp [assess,h],conflict_witness _ _ _ h⟩

theorem balance_payments_bound (b : Book) (alts : List Proposal) (x : Nat)
    (h : assess b alts = .balance x) :
    (b.payments.map Payment.voucher).Nodup ∧
    ∀ p ∈ b.payments, p.debt = b.debt ∧ p.verified = true := by
  simp only [assess] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · rename_i v
      have q : paymentValid b = true := by
        have hv : paymentValid b && optionsOK b alts = true := by simpa using v
        simp at hv
        exact hv.1
      have z : (∀ p ∈ b.payments,p.debt = b.debt ∧ p.verified = true) ∧
          (b.payments.map Payment.voucher).Nodup := by simpa [paymentValid,List.all_eq_true] using q
      exact ⟨z.2,z.1⟩

-- Keep the actual no-alternative account and explicitly conditional
-- interpretation as differently tagged outputs.
structure View where
  conditional : Bool
  result : Result
  deriving DecidableEq, Repr

def view (b : Book) (alts : List Proposal) : View :=
  ⟨!alts.isEmpty, assess b alts⟩

theorem alternatives_not_formal (b : Book) (alts : List Proposal) (h : alts ≠ []) :
    (view b alts).conditional = true := by simpa [view] using h

theorem formal_view (b : Book) : view b [] = ⟨false,assess b []⟩ := rfl

theorem balance_at_most_one_group (b : Book) (alts : List Proposal) (x : Nat)
    (h : assess b alts = .balance x) :
    (selected b alts).Pairwise (fun a c => a.terms.id ≠ c.terms.id ∧
      ∀ g, a.terms.group = some g → c.terms.group ≠ some g) := by
  apply (selected_no_collision b alts x h).imp
  intro a c h
  constructor
  · intro e
    have q := same_proposal_conflicts a c e
    simp [h] at q
  · intro g aG cG
    have q := same_group_conflicts a c g aG cG
    simp [h] at q

def debt0 : Debt := ⟨1,2,3,4⟩
def terms1 : Terms := ⟨1,1,debt0,some 8,10,false⟩
def terms2 : Terms := ⟨2,1,debt0,some 8,15,false⟩
def proposal1 : Proposal := ⟨terms1,5,true⟩
def proposal2 : Proposal := ⟨terms2,6,true⟩
def consent1 : Consent := ⟨terms1,7,true,true⟩
def consent2 : Consent := ⟨terms2,8,true,true⟩
def book0 : Book := ⟨debt0,100,[proposal1,proposal2],[consent1],[],[],[]⟩

theorem waiver_examples :
    assess book0 [] = .balance 90 ∧
    assess book0 [proposal2] = .conflict proposal1 proposal2 ∧
    assess {book0 with consents := [consent1,consent2]} [] = .conflict proposal1 proposal2 ∧
    assess {book0 with consents := [{consent1 with time := 4}]} [] = .balance 100 ∧
    assess {book0 with consents := [{consent1 with terms := {terms1 with revision := 2}}]} [] = .balance 100 ∧
    assess {book0 with payments := [⟨1,debt0,95,true⟩]} [] = .excess 5 ∧
    assess {book0 with withdrawals := [⟨terms1,9,true⟩]} [] = .balance 100 := by decide

end Route4Waiver208
