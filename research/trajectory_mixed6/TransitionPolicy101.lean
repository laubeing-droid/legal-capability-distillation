import TemporalCatalog101
namespace TransitionPolicy101

inductive Mode where
 | strictNonRetro | blanketGapFillRetro | continuingFactSplit | motherLawInterpPenetrate
 deriving DecidableEq, Repr
structure Version where
 lawId : Nat
 clauseId : Nat
 version : Nat
 effective : Int
 repealed : Int
 formalForce : Nat
 operationalPriority : Nat
 sourceVerified : Bool
 signed : Bool
 deriving DecidableEq, Repr

def eligible (v : Version) (law clause : Nat) (t : Int) : Bool :=
 v.sourceVerified && v.signed && decide (v.lawId=law ∧ v.clauseId=clause ∧ v.effective≤t ∧ t<v.repealed)

def unique (rows : List Version) (law clause : Nat) (t : Int) : Option Version :=
 match rows.filter fun v=>eligible v law clause t with | [v]=>some v | _=>none

-- Every norm mode is an approved clause-specific interpretation; unknown guard is not permission.
structure Facts where
 law : Nat
 clause : Nat
 anchor : Int
 finish : Int
 transition : Int
 checkedAt : Int
 finalBefore : Bool
 retrial : Bool
 locked : Bool
 oldAbsent : Option Bool
 newPresent : Option Bool
 noRightsLoss : Option Bool
 noNewDuty : Option Bool
 expectationPreserved : Option Bool
 contractSplitClause : Option Bool
 continuingGeneralClause : Option Bool
 motherEffective : Option Bool
 authorityAllowsInterpretationAsBasis : Option Bool
 onlyGeneralOldRule : Option Bool
 specificNewRule : Option Bool
 deriving Repr

def yes (b : Option Bool) : Bool := b==some true

def gapOK (f : Facts) : Bool :=
 yes f.oldAbsent && yes f.newPresent && yes f.noRightsLoss && yes f.noNewDuty && yes f.expectationPreserved

def cross (f : Facts) : Bool := decide (f.anchor < f.transition ∧ f.transition≤f.finish)

inductive Outcome where
 | locked | priorLawOnly | pending | oldBasis (v : Version) | newBasis (v : Version)
 | oldBasisNewReason (old new : Version)
 | split (old new : Version) (cut : Int)
 | interpret (mother interp : Version)
 deriving DecidableEq, Repr

def oldChoice : Option Version→Outcome | none=>.pending | some v=>.oldBasis v

def newChoice : Option Version→Outcome | none=>.pending | some v=>.newBasis v

def select (mode : Mode) (f : Facts) (rows : List Version) : Outcome :=
 if f.locked then .locked
 else if f.finalBefore && f.retrial then .priorLawOnly
 else
   let old:=unique rows f.law f.clause f.anchor
   let new:=unique rows f.law f.clause f.checkedAt
   if f.checkedAt<f.transition then oldChoice old
   else if f.transition≤f.anchor then newChoice (unique rows f.law f.clause f.anchor)
   else match mode with
    | .strictNonRetro=>oldChoice old
    | .blanketGapFillRetro=>if gapOK f then newChoice new else .pending
    | .continuingFactSplit=>
       if cross f then
         if yes f.contractSplitClause then
           match old,new with | some a,some b=>.split a b f.transition | _,_=>.pending
         else if yes f.continuingGeneralClause then newChoice new else .pending
       else oldChoice old
    | .motherLawInterpPenetrate=>
       match old,new with
       | some a,some b=>
         if yes f.motherEffective && yes f.authorityAllowsInterpretationAsBasis then .interpret a b
         else if yes f.onlyGeneralOldRule && yes f.specificNewRule then .oldBasisNewReason a b else .pending
       | _,_=>.pending

theorem selected_eligible (xs : List Version) (law clause : Nat) (t : Int) (v : Version) (h : unique xs law clause t=some v) :
 v∈xs ∧ eligible v law clause t=true := by
 unfold unique at h
 cases e:xs.filter (fun v=>eligible v law clause t) with
 | nil=>simp [e] at h
 | cons a as=>cases as with
   | nil=>
     simp [e] at h;subst a
     have m : v∈xs.filter (fun v=>eligible v law clause t):=by simp [e]
     exact List.mem_filter.mp m
   | cons b bs=>simp [e] at h

theorem unknown_or_overlap (xs : List Version) (law clause : Nat) (t : Int)
 (h : (xs.filter fun v=>eligible v law clause t).length≠1) : unique xs law clause t=none := by
 unfold unique;cases e:xs.filter (fun v=>eligible v law clause t) with
 | nil=>rfl
 | cons a as=>cases as with
   | nil=>simp [e] at h
   | cons b bs=>rfl

theorem unsigned_ineligible (v : Version) (law clause : Nat) (t : Int) (h : v.signed=false) : eligible v law clause t=false := by simp [eligible,h]

theorem future_ineligible (v : Version) (law clause : Nat) (t : Int) (h : t<v.effective) : eligible v law clause t=false := by simp [eligible,show ¬v.effective≤t by omega]

theorem repealed_ineligible (v : Version) (law clause : Nat) (t : Int) (h : v.repealed≤t) : eligible v law clause t=false := by simp [eligible,show ¬t<v.repealed by omega]

theorem practical_rank_independent (v : Version) (law clause p : Nat) (t : Int) : eligible {v with operationalPriority:=p} law clause t=eligible v law clause t := rfl

theorem snapshot_locked (m : Mode) (f : Facts) (rows : List Version) (h : f.locked=true) : select m f rows=.locked := by simp [select,h]

theorem art5_no_new (m : Mode) (f : Facts) (rows : List Version) (h : f.locked=false) (pre : f.finalBefore=true) (re : f.retrial=true) : select m f rows=.priorLawOnly := by simp [select,h,pre,re]

theorem strict_old (f : Facts) (xs : List Version) (unlock : f.locked=false) (nonfinal : (f.finalBefore && f.retrial)=false) (old : f.anchor<f.transition) :
 select .strictNonRetro f xs=oldChoice (unique xs f.law f.clause f.anchor) := by
 simp [select,unlock,nonfinal,show ¬f.transition≤f.anchor by omega]

theorem gap_requires_all (f : Facts) : gapOK f=true ↔ f.oldAbsent=some true ∧ f.newPresent=some true ∧ f.noRightsLoss=some true ∧ f.noNewDuty=some true ∧ f.expectationPreserved=some true := by
 simp [gapOK,yes,Bool.and_eq_true,and_assoc]

theorem gap_refused_if_guard_missing (f : Facts) (xs : List Version) (unlock : f.locked=false) (nonfinal : (f.finalBefore&&f.retrial)=false)
 (old : f.anchor<f.transition) (now : f.transition≤f.checkedAt) (guard : gapOK f=false) : select .blanketGapFillRetro f xs=.pending := by
 simp [select,unlock,nonfinal,show ¬f.transition≤f.anchor by omega,show ¬f.checkedAt<f.transition by omega,guard]

theorem split_requires_authorized (f : Facts) (xs : List Version) (a b : Version) (t : Int)
 (h : select .continuingFactSplit f xs=.split a b t) :
 cross f=true ∧ f.contractSplitClause=some true ∧ t=f.transition := by
 by_cases lock:f.locked=true
 · simp [select,lock] at h
 by_cases fin:(f.finalBefore&&f.retrial)=true
 · simp [select,lock,fin] at h
 by_cases now:f.checkedAt<f.transition
 · cases old:unique xs f.law f.clause f.anchor <;> simp [select,lock,fin,now,old,oldChoice] at h
 by_cases atNew:f.transition≤f.anchor
 · cases old:unique xs f.law f.clause f.anchor <;> simp [select,lock,fin,now,atNew,old,newChoice] at h
 by_cases cr:cross f=true
 · by_cases auth:yes f.contractSplitClause=true
   · cases old:unique xs f.law f.clause f.anchor <;> cases new:unique xs f.law f.clause f.checkedAt <;> simp [select,lock,fin,now,atNew,cr,auth,old,new] at h
     exact ⟨cr,by simpa [yes] using auth,h.2.2.symm⟩
   · by_cases gen:yes f.continuingGeneralClause=true
     · cases new:unique xs f.law f.clause f.checkedAt <;> simp [select,lock,fin,now,atNew,cr,auth,gen,new,newChoice] at h
     · simp [select,lock,fin,now,atNew,cr,auth,gen] at h
 · cases old:unique xs f.law f.clause f.anchor <;> simp [select,lock,fin,now,atNew,cr,old,oldChoice] at h

theorem interpretation_basis_requires_authority (f : Facts) (xs : List Version) (a b : Version)
 (h : select .motherLawInterpPenetrate f xs=.interpret a b) : f.motherEffective=some true ∧ f.authorityAllowsInterpretationAsBasis=some true := by
 by_cases lock:f.locked=true
 · simp [select,lock] at h
 by_cases fin:(f.finalBefore&&f.retrial)=true
 · simp [select,lock,fin] at h
 by_cases now:f.checkedAt<f.transition
 · cases old:unique xs f.law f.clause f.anchor <;> simp [select,lock,fin,now,old,oldChoice] at h
 by_cases atNew:f.transition≤f.anchor
 · cases old:unique xs f.law f.clause f.anchor <;> simp [select,lock,fin,now,atNew,old,newChoice] at h
 by_cases auth:(yes f.motherEffective && yes f.authorityAllowsInterpretationAsBasis)=true
 · simpa [yes] using auth
 · by_cases reason:(yes f.onlyGeneralOldRule && yes f.specificNewRule)=true <;>
     cases old:unique xs f.law f.clause f.anchor <;> cases new:unique xs f.law f.clause f.checkedAt <;>
     simp [select,lock,fin,now,atNew,auth,reason,old,new] at h

end TransitionPolicy101
