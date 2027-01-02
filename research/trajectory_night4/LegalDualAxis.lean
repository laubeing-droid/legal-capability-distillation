import Std

namespace LegalDualAxis
inductive CaseKind where
 | criminal | criminalCivil | civil | administrative
 deriving DecidableEq, Repr
inductive SourceClass where
 | law | lawInterpretation | judicialInterpretation | adminRegulation
 | localRegulation | autonomyRegulation | separateRegulation | authorizedRegulationInterpretation
 | adminRule | otherNorm | databaseCase | nonNorm
 deriving DecidableEq, Repr
open CaseKind SourceClass

-- Court citation classes: arts. 3–5 of 法释〔2009〕14号, not a practice rank.
def directClass : CaseKind → SourceClass → Bool
 | _, .law | _, .lawInterpretation | _, .judicialInterpretation => true
 | .criminal, _ => false
 | .criminalCivil, .adminRegulation | .criminalCivil, .localRegulation
 | .criminalCivil, .autonomyRegulation | .criminalCivil, .separateRegulation => true
 | .civil, .adminRegulation | .civil, .localRegulation | .civil, .autonomyRegulation | .civil, .separateRegulation => true
 | .administrative, .adminRegulation | .administrative, .localRegulation | .administrative, .autonomyRegulation
 | .administrative, .separateRegulation | .administrative, .authorizedRegulationInterpretation | .administrative, .adminRule => true
 | _, _ => false

structure Item where
 id : Nat
 version : Nat
 packet : Nat
 kind : SourceClass
 applies : Bool
 validAfterReview : Bool
 signed : Bool
 active : Bool
 caseSimilar : Bool
 deriving DecidableEq, Repr

-- Version and finality context are independently provided by the existing clock/authority layer.
structure Context where
 kind : CaseKind
 finalPacket : Option Nat
 deriving Repr

def packetOpen (c : Context) (x : Item) : Bool :=
 x.signed && x.active && (match c.finalPacket with | none=>true | some n=>x.packet==n)

def formalOK (c : Context) (x : Item) : Bool :=
 packetOpen c x && x.applies && x.validAfterReview && directClass c.kind x.kind

def normative : SourceClass → Bool
 | .databaseCase | .nonNorm => false
 | _ => true

-- Other valid norms outside Arts 3–5 are reasons only (Art 6);
-- similar database cases are reference/reason only (法〔2024〕92号 Art 21).
def reasonOK (c : Context) (x : Item) : Bool :=
 packetOpen c x && x.validAfterReview &&
 ((x.applies && normative x.kind && !(directClass c.kind x.kind)) || (x.kind == .databaseCase && x.caseSimilar))

def formalList (c : Context) (xs : List Item) : List Item := xs.filter (formalOK c)
def reasonList (c : Context) (xs : List Item) : List Item := xs.filter (reasonOK c)

-- Practice relation is input, not a legal source of permission.
def strict (preferred : Item→Item→Bool) (a b : Item) : Bool := preferred a b && !preferred b a

def practiceList (preferred : Item→Item→Bool) (cs : List Item) : List Item :=
 cs.filter (fun x=>!(cs.any (fun y=>strict preferred y x)))

-- Conflict and lawful ability to choose are independently supplied; never infer authority from rank.
def unresolved (conflict canChoose : Item→Item→Bool) (a b : Item) : Bool :=
 conflict a b && !(canChoose a b || canChoose b a)

def conflictList (conflict canChoose : Item→Item→Bool) (cs : List Item) : List (Item×Item) :=
 cs.flatMap fun a=> (cs.filter fun b=>unresolved conflict canChoose a b).map fun b=>(a,b)

structure Output where
 formal : List Item
 reasons : List Item
 practice : List Item
 refer : List (Item×Item)
 practicalWarnings : List (Item×Item)
 deriving Repr

def evaluate (c : Context) (xs : List Item) (preferred conflict canChoose : Item→Item→Bool) : Output :=
 let f := formalList c xs
 let r := reasonList c xs
 let both := f++r
 ⟨f,r,practiceList preferred both,conflictList conflict canChoose f,conflictList conflict canChoose both⟩

theorem formal_membership (c : Context) (xs : List Item) (p conflict choose : Item→Item→Bool) (x : Item) :
 x∈(evaluate c xs p conflict choose).formal ↔ x∈xs ∧ formalOK c x=true := by simp [evaluate,formalList]

theorem practice_cannot_expand (c : Context) (xs : List Item) (p q f k : Item→Item→Bool) :
 (evaluate c xs p f k).formal=(evaluate c xs q f k).formal := rfl

theorem case_never_basis (c : Context) (x : Item) (h : x.kind=.databaseCase) : formalOK c x=false := by
 cases ck : c.kind <;> simp [formalOK,h,directClass,ck]

theorem legal_classes_separated : directClass .criminal .adminRule=false ∧ directClass .civil .adminRule=false ∧
 directClass .administrative .adminRule=true ∧ directClass .criminalCivil .adminRegulation=true := by decide

theorem direct_and_reason_disjoint (c : Context) (x : Item) (h : formalOK c x=true) : reasonOK c x=false := by
 have hc : directClass c.kind x.kind=true := by simp [formalOK] at h;exact h.2
 have nd : x.kind≠.databaseCase:=by intro e;cases ck:c.kind <;> simp [e,directClass,ck] at hc
 simp [reasonOK,hc,nd]

theorem unsigned_isolated (c : Context) (x : Item) (h : x.signed=false) :
 formalOK c x=false ∧ reasonOK c x=false := by simp [formalOK,reasonOK,packetOpen,h]

theorem inactive_isolated (c : Context) (x : Item) (h : x.active=false) :
 formalOK c x=false ∧ reasonOK c x=false := by simp [formalOK,reasonOK,packetOpen,h]

theorem final_packet_isolated (c : Context) (x : Item) (n : Nat) (h : c.finalPacket=some n) (different : x.packet≠n) :
 formalOK c x=false ∧ reasonOK c x=false := by simp [formalOK,reasonOK,packetOpen,h,different]

theorem practice_membership (p : Item→Item→Bool) (xs : List Item) (x : Item) :
 x∈practiceList p xs ↔ x∈xs ∧ ∀ y∈xs,strict p y x=false := by
 simp [practiceList]

theorem incomparable_retained (p : Item→Item→Bool) (xs : List Item) (x : Item)
 (hx : x∈xs) (h : ∀ y∈xs,strict p y x=false) : x∈practiceList p xs := (practice_membership p xs x).mpr ⟨hx,h⟩

theorem conflict_membership (f k : Item→Item→Bool) (xs : List Item) (a b : Item) :
 (a,b)∈conflictList f k xs ↔ a∈xs ∧ b∈xs ∧ unresolved f k a b=true := by
 simp [conflictList,List.mem_flatMap,List.mem_map]

theorem unresolved_formal_referred (c : Context) (xs : List Item) (p f k : Item→Item→Bool)
 (a b : Item) (ha : a∈xs) (hb : b∈xs) (qa : formalOK c a=true) (qb : formalOK c b=true)
 (cf : f a b=true) (ab : k a b=false) (ba : k b a=false) :
 (a,b)∈(evaluate c xs p f k).refer := by
 apply (conflict_membership f k _ a b).mpr
 simp [formalList,ha,hb,qa,qb,unresolved,cf,ab,ba]

theorem warning_keeps_originals (c : Context) (xs : List Item) (p f k : Item→Item→Bool) (a b : Item)
 (h : (a,b)∈(evaluate c xs p f k).practicalWarnings) : a∈xs ∧ b∈xs := by
 have e:=(conflict_membership f k _ a b).mp h
 have all : ∀ x∈formalList c xs ++ reasonList c xs, x∈xs := by
   intro x hx
   simp only [formalList,reasonList,List.mem_append,List.mem_filter] at hx
   exact hx.elim And.left And.left
 exact ⟨all a e.1,all b e.2.1⟩

theorem official_case_reason (c : Context) (x : Item) (h : x.kind=.databaseCase)
 (sim : x.caseSimilar=true) (valid : x.validAfterReview=true) (pkt : packetOpen c x=true) :
 reasonOK c x=true ∧ formalOK c x=false := by
 constructor
 · simp [reasonOK,h,sim,valid,pkt]
 · exact case_never_basis c x h

theorem referral_independent_of_practice (c : Context) (xs : List Item) (p q f k : Item→Item→Bool) :
 (evaluate c xs p f k).refer=(evaluate c xs q f k).refer := rfl

theorem formal_conflict_also_preserved (c : Context) (xs : List Item) (p f k : Item→Item→Bool) (a b : Item)
 (h : (a,b)∈(evaluate c xs p f k).refer) : (a,b)∈(evaluate c xs p f k).practicalWarnings := by
 have e := (conflict_membership f k _ a b).mp h
 apply (conflict_membership f k _ a b).mpr
 exact ⟨List.mem_append_left _ e.1,List.mem_append_left _ e.2.1,e.2.2⟩

end LegalDualAxis
