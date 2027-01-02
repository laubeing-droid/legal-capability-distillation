import Spine19
namespace PrefixMeter481
open Spine19

inductive Stage where
 | structural | lengthCheck | parentRead | domainCheck | operator | slotWrite
 deriving DecidableEq, Repr
structure Event where
 stage : Stage
 count : Nat
 deriving DecidableEq, Repr

-- Units are actual source-level checks/reads/calls/writes; weights may be nonuniform.
def bill (price : Stage→Nat) (events : List Event) := (events.map fun e=>price e.stage*e.count).sum

def staticFee (node : MultiNode19) : Nat :=
 4 + node.parents.length + node.domainBox.length + node.jacobian.length +
 (match node.op with | .affineDot _ _ ws=>ws.length | _=>0)

-- Actual original structural guard, stopping at first failed row, still charging that row's envelope.
def guard (numInputs : Nat) : Nat→MultiDAG19→Bool×List Event
 | _,[] => (true,[])
 | v,node::rest =>
   let e : Event:=⟨.structural,staticFee node⟩
   if WellFormedNode19 numInputs v node then
     let r:=guard numInputs (v+1) rest
     (r.1,e::r.2)
   else (false,[e])

def boxes : List Cell18.Box → List Int → Bool×Nat
 | [],[] => (true,1)
 | b::bs,x::xs =>
    if b.lo≤x ∧ x≤b.hi then
      let r:=boxes bs xs
      (r.1,1+r.2)
    else (false,1)
 | _,_ => (false,1)

theorem boxes_same (bs : List Cell18.Box) (xs : List Int) : (boxes bs xs).1=checkDomainBoxes19 bs xs := by
 induction bs generalizing xs with
 | nil => cases xs <;> rfl
 | cons b bs ih =>
   cases xs with
   | nil => rfl
   | cons x xs => by_cases h:b.lo≤x ∧ x≤b.hi <;> simp [boxes,checkDomainBoxes19,h,ih]

theorem boxes_visits (bs : List Cell18.Box) (xs : List Int) : (boxes bs xs).2≤bs.length+1 := by
 induction bs generalizing xs with
 | nil => cases xs <;> simp [boxes]
 | cons b bs ih => cases xs with
   | nil => simp [boxes]
   | cons x xs => have q:=ih xs; by_cases h:b.lo≤x ∧ x≤b.hi <;> simp [boxes,h] <;> omega

-- Metered operator is called only after original parent and domain guards; even a rejected call is billed.
def step (inputs acc : Array Int) (node : MultiNode19) : Option (Array Int)×List Event :=
 let e : Event:=⟨.lengthCheck,node.jacobian.length+node.parents.length+1⟩
 if node.jacobian.length=node.parents.length then
   let g:=gatherParentsArrayChecked19 acc node.parents
   let rd : Event:=⟨.parentRead,node.parents.length⟩
   match g with
   | none => (none,[e,rd])
   | some pVals =>
     let c:=boxes node.domainBox pVals
     let bx : Event:=⟨.domainCheck,c.2⟩
     if c.1 then
       let val:=evalMultiOpArrayChecked19 inputs node.op pVals
       match val with
       | none=>(none,[e,rd,bx,⟨.operator,1⟩])
       | some v=>(some (acc.push v),[e,rd,bx,⟨.operator,1⟩,⟨.slotWrite,1⟩])
     else (none,[e,rd,bx])
 else (none,[e])

def loop (inputs : Array Int) : MultiDAG19→Array Int→Option (Array Int)×List Event
 | [],acc=>(some acc,[])
 | n::ns,acc=>
   let r:=step inputs acc n
   match r.1 with
   | none=>(none,r.2)
   | some next=>
     let t:=loop inputs ns next
     (t.1,r.2++t.2)

def run (inputs : Array Int) (g : MultiDAG19) : Option (Array Int)×List Event :=
 let a:=guard inputs.size 0 g
 if a.1 then
   let r:=loop inputs g #[]
   (r.1,a.2++r.2)
 else (none,a.2)

theorem guard_same (n v : Nat) (g : MultiDAG19) : (guard n v g).1=wellFormedDAGFrom19 n v g := by
 induction g generalizing v with
 | nil=>rfl
 | cons a rest ih=> by_cases h:WellFormedNode19 n v a=true <;> simp [guard,wellFormedDAGFrom19,h,ih]

theorem step_same (inputs acc : Array Int) (node : MultiNode19) : (step inputs acc node).1=evalMultiStepArrayChecked19 inputs acc node := by
 unfold step evalMultiStepArrayChecked19
 by_cases h:node.jacobian.length=node.parents.length
 · simp only [h,if_true]
   cases g:gatherParentsArrayChecked19 acc node.parents with
   | none=>rfl
   | some ps=>
     simp only [boxes_same]
     by_cases b:checkDomainBoxes19 node.domainBox ps=true
     · simp only [b,if_true]; cases evalMultiOpArrayChecked19 inputs node.op ps <;> rfl
     · simp [b]
 · simp [h]

theorem loop_same (inputs : Array Int) (g : MultiDAG19) (acc : Array Int) : (loop inputs g acc).1=evalMultiLoopArrayChecked19 inputs g acc := by
 induction g generalizing acc with
 | nil=>rfl
 | cons a rest ih=>
   simp only [loop,evalMultiLoopArrayChecked19,step_same]
   cases e:evalMultiStepArrayChecked19 inputs acc a <;> simp [e,ih]

theorem run_same (inputs : Array Int) (g : MultiDAG19) : (run inputs g).1=evalMultiArrayChecked19 g inputs := by
 unfold run evalMultiArrayChecked19 WellFormedDAG19
 simp only [guard_same]; split <;> simp [loop_same]

theorem bill_append (p : Stage→Nat) (a b : List Event) : bill p (a++b)=bill p a+bill p b := by simp [bill]

def staticBound (p : Stage→Nat) (g : MultiDAG19) := (g.map fun n=>p .structural*staticFee n).sum

def nodeBound (p : Stage→Nat) (n : MultiNode19) :=
 p .lengthCheck*(n.jacobian.length+n.parents.length+1)+p .parentRead*n.parents.length+
 p .domainCheck*(n.domainBox.length+1)+p .operator+p .slotWrite

def evalBound (p : Stage→Nat) (g : MultiDAG19) := (g.map (nodeBound p)).sum

theorem guard_bounded (p : Stage→Nat) (n v : Nat) (g : MultiDAG19) : bill p (guard n v g).2≤staticBound p g := by
 induction g generalizing v with
 | nil=>exact Nat.le_refl _
 | cons a rest ih=>
   have q:=ih (v+1)
   by_cases h:WellFormedNode19 n v a=true
   · simp [guard,h,bill,staticBound] at q ⊢; omega
   · simp [guard,h,bill,staticBound]

theorem step_bound (p : Stage→Nat) (inputs acc : Array Int) (n : MultiNode19) : bill p (step inputs acc n).2≤nodeBound p n := by
 unfold step nodeBound
 by_cases h:n.jacobian.length=n.parents.length
 · simp only [h,if_true]
   cases e:gatherParentsArrayChecked19 acc n.parents with
   | none=>simp [bill];omega
   | some ps=>
     have q:=Nat.mul_le_mul_left (p .domainCheck) (boxes_visits n.domainBox ps)
     by_cases b:(boxes n.domainBox ps).1=true
     · simp [b];split <;> simp [bill] <;> omega
     · simp [b,bill];omega
 · simp [h,bill];omega

theorem loop_bound (p : Stage→Nat) (inputs : Array Int) (g : MultiDAG19) (acc : Array Int) : bill p (loop inputs g acc).2≤evalBound p g := by
 induction g generalizing acc with
 | nil=>exact Nat.le_refl _
 | cons n ns ih=>
   have bd:=step_bound p inputs acc n
   cases e:step inputs acc n with
   | mk v tr=>
     rw [e] at bd
     change bill p tr≤nodeBound p n at bd
     cases v with
     | none=>simp [loop,e,evalBound];omega
     | some next=>
       simp [loop,e,bill_append,evalBound]
       have h:=ih next
       simp [evalBound] at h;omega

theorem run_bound (p : Stage→Nat) (inputs : Array Int) (g : MultiDAG19) :
 bill p (run inputs g).2≤staticBound p g+evalBound p g := by
 unfold run
 by_cases h:(guard inputs.size 0 g).1=true
 · simp [h,bill_append];exact Nat.add_le_add (guard_bounded p inputs.size 0 g) (loop_bound p inputs g #[])
 · simp [h];exact Nat.le_trans (guard_bounded p inputs.size 0 g) (Nat.le_add_right _ _)

-- No discarded prefix on failure: if the first checked stage fails, exactly its trace remains, no later writes.
theorem failure_does_not_erase (inputs acc : Array Int) (n : MultiNode19) (ns : MultiDAG19)
 (h : (step inputs acc n).1=none) : loop inputs (n::ns) acc=(none,(step inputs acc n).2) := by simp [loop,h]

theorem first_failure_paid (p : Stage→Nat) (inputs acc : Array Int) (n : MultiNode19)
 (h : 0<p .lengthCheck) : 0<bill p (step inputs acc n).2 := by
 have q : 0<p .lengthCheck*(n.jacobian.length+n.parents.length+1):=Nat.mul_pos h (by omega)
 unfold step
 by_cases eq:n.jacobian.length=n.parents.length
 · rw [eq] at q
   simp only [eq,if_true]
   cases e:gatherParentsArrayChecked19 acc n.parents with
   | none=>simp [bill];omega
   | some ps=>
     by_cases c:(boxes n.domainBox ps).1=true
     · simp [c]; split <;> simp [bill] <;> omega
     · simp [c,bill];omega
 · simp [eq,bill];omega

-- Retries and separately authorized fallback/certificate bills cannot erase an earlier failed attempt.
structure Attempt where
 inputs : Array Int
 graph : MultiDAG19
 validation : Nat
 fallback : Nat
 retry : Nat

def attemptBill (p : Stage→Nat) (a : Attempt) :=
 bill p (run a.inputs a.graph).2+a.validation+a.fallback+a.retry

def total (p : Stage→Nat) (as : List Attempt) := (as.map (attemptBill p)).sum

def budget (p : Stage→Nat) (a : Attempt) := staticBound p a.graph+evalBound p a.graph+a.validation+a.fallback+a.retry

theorem retry_paid (p : Stage→Nat) (a : Attempt) (as : List Attempt) : total p (a::as)=attemptBill p a+total p as := rfl

theorem total_bound (p : Stage→Nat) (as : List Attempt) : total p as≤(as.map (budget p)).sum := by
 induction as with
 | nil=>exact Nat.le_refl _
 | cons a as ih=>
   have q:=run_bound p a.inputs a.graph
   simp [total,attemptBill,budget] at *;omega

end PrefixMeter481
