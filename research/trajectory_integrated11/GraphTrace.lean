import OperatorTrace

namespace GraphTrace
open Spine19 GroupE19 PrimitiveWidth OperatorTrace PrefixMeter481
structure Result where
  result : Option (Array Int)
  access : List PrefixMeter481.Event
  arithmetic : List Primitive

def projection (r : Result) := (r.result,r.access)

-- Keeps the already verified prefix structure and replaces only the reached
-- arithmetic call by its actual width-selected binary scan.
def step (inputs acc : Array Int) (node : MultiNode19) : Result :=
  let e : PrefixMeter481.Event := ⟨.lengthCheck,node.jacobian.length+node.parents.length+1⟩
  if node.jacobian.length=node.parents.length then
    let g:=gatherParentsArrayChecked19 acc node.parents
    let rd : PrefixMeter481.Event := ⟨.parentRead,node.parents.length⟩
    match g with
    | none => ⟨none,[e,rd],[]⟩
    | some ps =>
      let c := boxes node.domainBox ps
      let bx : PrefixMeter481.Event := ⟨.domainCheck,c.2⟩
      if c.1 then
        match operator inputs node.op ps with
        | none => ⟨none,[e,rd,bx,⟨.operator,1⟩],[]⟩
        | some t => ⟨some (acc.push t.out),[e,rd,bx,⟨.operator,1⟩,⟨.slotWrite,1⟩],t.events⟩
      else ⟨none,[e,rd,bx],[]⟩
  else ⟨none,[e],[]⟩

theorem step_projection (inputs acc : Array Int) (node : MultiNode19) :
    projection (step inputs acc node) = PrefixMeter481.step inputs acc node := by
  unfold step PrefixMeter481.step
  by_cases h : node.jacobian.length=node.parents.length
  · simp only [h,if_true]
    cases hg : gatherParentsArrayChecked19 acc node.parents with
    | none => rfl
    | some ps =>
        by_cases hc : (boxes node.domainBox ps).1=true
        · simp only [hc,if_true]
          have he := (op_value inputs node.op ps).symm
          cases ht : operator inputs node.op ps <;> simp [ht] at he <;> simp [projection,he]
        · simp [hc,projection]
  · simp [h,projection]

theorem step_arithmetic_sound (inputs acc : Array Int) (n : MultiNode19) :
    ∀ e ∈ (step inputs acc n).arithmetic, Sound e := by
  unfold step
  by_cases h : n.jacobian.length=n.parents.length
  · simp only [h,if_true]
    cases hg : gatherParentsArrayChecked19 acc n.parents with
    | none => simp
    | some ps =>
        by_cases hc : (boxes n.domainBox ps).1=true
        · simp only [hc,if_true]
          cases ht : operator inputs n.op ps with
          | none => simp
          | some t => exact op_sound _ _ _ t ht
        · simp [hc]
  · simp [h]

theorem arithmetic_only_after_guard (inputs acc : Array Int) (n : MultiNode19) :
    (step inputs acc n).arithmetic ≠ [] →
       ∃ ps t, gatherParentsArrayChecked19 acc n.parents = some ps ∧
         checkDomainBoxes19 n.domainBox ps = true ∧
         operator inputs n.op ps = some t ∧ (step inputs acc n).arithmetic = t.events := by
  intro h
  unfold step at h
  by_cases e : n.jacobian.length=n.parents.length
  · simp only [e,if_true] at h
    cases hg : gatherParentsArrayChecked19 acc n.parents with
    | none => simp [hg] at h
    | some ps =>
        by_cases hc : (boxes n.domainBox ps).1=true
        · simp only [hg,hc,if_true] at h
          cases ht : operator inputs n.op ps with
          | none => simp [ht] at h
          | some t =>
              exact ⟨ps,t,rfl,(boxes_same _ _).symm ▸ hc,ht,by simp [step,e,hg,hc,ht]⟩
        · simp [hg,hc] at h
  · simp [e] at h

def loop (inputs : Array Int) : MultiDAG19 → Array Int → Result
  | [],acc => ⟨some acc,[],[]⟩
  | n::ns,acc =>
      let a := step inputs acc n
      match a.result with
      | none => a
      | some next =>
          let rest := loop inputs ns next
          ⟨rest.result,a.access++rest.access,a.arithmetic++rest.arithmetic⟩

def run (inputs : Array Int) (g : MultiDAG19) : Result :=
  let gcheck := guard inputs.size 0 g
  if gcheck.1 then
    let a := loop inputs g #[]
    ⟨a.result,gcheck.2++a.access,a.arithmetic⟩
  else ⟨none,gcheck.2,[]⟩

theorem loop_projection (inputs : Array Int) (g : MultiDAG19) (acc : Array Int) :
    projection (loop inputs g acc) = PrefixMeter481.loop inputs g acc := by
  induction g generalizing acc with
  | nil => rfl
  | cons n ns ih =>
      have h := step_projection inputs acc n
      unfold projection at h
      unfold loop PrefixMeter481.loop
      rw [← h]
      cases hr : (step inputs acc n).result <;> simp [projection,hr,← ih]

theorem run_projection (inputs : Array Int) (g : MultiDAG19) :
    projection (run inputs g) = PrefixMeter481.run inputs g := by
  unfold run PrefixMeter481.run
  have h := loop_projection inputs g #[]
  unfold projection at h
  rw [← h]
  by_cases hg : (guard inputs.size 0 g).1=true <;> simp [hg,projection]

theorem graph_result_exact (inputs : Array Int) (g : MultiDAG19) :
    (run inputs g).result = evalMultiArrayChecked19 g inputs := by
  exact (congrArg Prod.fst (run_projection inputs g)).trans (PrefixMeter481.run_same inputs g)

theorem loop_sound (inputs : Array Int) (g : MultiDAG19) (acc : Array Int) :
    ∀ e ∈ (loop inputs g acc).arithmetic, Sound e := by
  induction g generalizing acc with
  | nil => simp [loop]
  | cons n ns ih =>
      unfold loop
      cases hr : (step inputs acc n).result with
      | none => simpa [hr] using step_arithmetic_sound inputs acc n
      | some acc' =>
          simp only [hr]
          intro e he
          rcases List.mem_append.mp he with he|he
          · exact step_arithmetic_sound _ _ _ _ he
          · exact ih _ _ he

theorem run_sound (inputs : Array Int) (g : MultiDAG19) :
    ∀ e ∈ (run inputs g).arithmetic, Sound e := by
  by_cases hg : (guard inputs.size 0 g).1=true
  · simpa [run,hg] using loop_sound inputs g #[]
  · simp [run,hg]

def bitBill (xs : List Primitive) : Nat := (xs.map fee).sum
def scanCalls (xs : List Primitive) : Nat := (xs.map scans).sum
def accessBill (price : PrefixMeter481.Stage → Nat) (r : Result) := PrefixMeter481.bill price r.access

theorem bill_append (a b : List Primitive) :
    bitBill (a++b) = bitBill a+bitBill b := by simp [bitBill,List.map_append,List.sum_append]

theorem scan_append (a b : List Primitive) :
    scanCalls (a++b) = scanCalls a+scanCalls b := by simp [scanCalls,List.map_append,List.sum_append]

-- If fixed old budget claims are tested, the new actual operand-dependent
-- bit bill is explicitly checked; this is a post-run comparison, not a
-- pre-run guarantee or physical wall-clock measurement.
def withinDeclared (wb bw fan coeff : Nat) (g : MultiDAG19) (inputs : Array Int) : Bool :=
  decide (bitBill (run inputs g).arithmetic ≤ (dagNodesCost19 wb bw fan coeff g).bitOps)

theorem declared_test_exact (wb bw fan coeff : Nat) (g : MultiDAG19) (inputs : Array Int) :
    withinDeclared wb bw fan coeff g inputs = true ↔
    bitBill (run inputs g).arithmetic ≤ (dagNodesCost19 wb bw fan coeff g).bitOps := by
  simp [withinDeclared]

theorem no_full_graph_charge_on_early_reject (inputs : Array Int) (g : MultiDAG19)
    (h : (guard inputs.size 0 g).1=false) : bitBill (run inputs g).arithmetic = 0 := by
  simp [run,h,bitBill]

theorem old_prefix_access_exact (price : PrefixMeter481.Stage → Nat) (inputs : Array Int) (g : MultiDAG19) :
    accessBill price (run inputs g) = PrefixMeter481.bill price (PrefixMeter481.run inputs g).2 := by
  exact congrArg (PrefixMeter481.bill price) (congrArg Prod.snd (run_projection inputs g))

end GraphTrace
