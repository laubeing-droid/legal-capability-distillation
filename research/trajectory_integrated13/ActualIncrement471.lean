import ActualCost471
import PhaseMeter471

namespace ActualIncrement471
open Spine19 PrimitiveWidth OperatorTrace GraphTrace PrefixMeter481

-- The marking input is constructed from the actual old graph. Weight
-- placeholders are irrelevant to markEdge; no evaluation uses these rows.
def markRow (i : Nat) (n : MultiNode19) : PhaseMeter471.CompiledRow :=
  ⟨i,0,(n.parents.map fun p=>PhaseMeter471.Edge.mk p 0).toArray,#[],1,true⟩
def markRows (seed cut : Nat→Bool) : Nat→MultiDAG19→List (PhaseMeter471.CompiledRow×Bool×Bool)
  | _,[]=>[]
  | i,n::ns => (markRow i n,seed i,cut i)::markRows seed cut (i+1) ns

theorem mark_ports_exact (i : Nat) (n : MultiNode19) :
    (markRow i n).parents.toList.map PhaseMeter471.Edge.parent = n.parents := by
  simp [markRow,List.map_map,Function.comp_def]

theorem mark_cost_exact (g : MultiDAG19) (seed cut : Nat→Bool) (i : Nat) :
    ((PhaseMeter471.mark (markRows seed cut i g)).2).total =
      6*(g.map fun n=>n.parents.length).sum+6*g.length := by
  rw [PhaseMeter471.mark_exact]
  induction g generalizing i with
  | nil => rfl
  | cons n ns ih =>
    simp only [markRows,List.map_cons,List.sum_cons,List.length_cons,PhaseMeter471.markPrice,
      markRow,List.size_toArray,List.length_map,ih,Nat.mul_add,Nat.mul_one]
    omega

-- A real selected-row execution, guarded by the old checked semantics, but
-- updating the existing address rather than appending a value at a new ID.
-- The new check for the destination slot is charged once; no failed call
-- may mutate the old state. This uses the actual operator, including PWL.
def computeNode (inputs acc : Array Int) (node : MultiNode19) : Option Int×List PrefixMeter481.Event×List Primitive :=
  let e : PrefixMeter481.Event := ⟨.lengthCheck,node.jacobian.length+node.parents.length+1⟩
  if node.jacobian.length=node.parents.length then
    let rd : PrefixMeter481.Event := ⟨.parentRead,node.parents.length⟩
    match gatherParentsArrayChecked19 acc node.parents with
    | none => (none,[e,rd],[])
    | some ps =>
      let c := boxes node.domainBox ps
      let bx : PrefixMeter481.Event := ⟨.domainCheck,c.2⟩
      if c.1 then
        match operator inputs node.op ps with
        | none => (none,[e,rd,bx,⟨.operator,1⟩],[])
        | some tr => (some tr.out,[e,rd,bx,⟨.operator,1⟩,⟨.slotWrite,1⟩],tr.events)
      else (none,[e,rd,bx],[])
  else (none,[e],[])

theorem compute_matches (inputs acc : Array Int) (n : MultiNode19) :
    ((computeNode inputs acc n).1.map acc.push,
     (computeNode inputs acc n).2.1,(computeNode inputs acc n).2.2)=
    ((GraphTrace.step inputs acc n).result,(GraphTrace.step inputs acc n).access,
     (GraphTrace.step inputs acc n).arithmetic) := by
  unfold computeNode GraphTrace.step
  by_cases hj : n.jacobian.length=n.parents.length
  · simp only [hj,if_true]
    cases hg:gatherParentsArrayChecked19 acc n.parents with
    | none => rfl
    | some ps =>
      by_cases hd:(boxes n.domainBox ps).1=true
      · simp only [hd,if_true]
        cases ho:operator inputs n.op ps <;> rfl
      · simp [hd]
  · simp [hj]

theorem compute_sound (inputs acc : Array Int) (n : MultiNode19) :
    ∀ e∈(computeNode inputs acc n).2.2, Sound e := by
  have h := congrArg (fun x : Option (Array Int)×List PrefixMeter481.Event×List Primitive=>x.2.2)
      (compute_matches inputs acc n)
  change (computeNode inputs acc n).2.2 = (GraphTrace.step inputs acc n).arithmetic at h
  rw [h]; exact GraphTrace.step_arithmetic_sound _ _ _

structure EditResult where
  result : Option (Array Int)
  access : List PrefixMeter481.Event
  arithmetic : List Primitive
  attempted : List Nat

def editAt (inputs acc : Array Int) (g : Array MultiNode19) (i : Nat) : EditResult :=
  let ix : PrefixMeter481.Event := ⟨.lengthCheck,2⟩
  if hi:i<acc.size then
    match g[i]? with
    | none => ⟨none,[ix],[],[i]⟩
    | some n =>
      let c:=computeNode inputs acc n
      ⟨c.1.map (fun v=>acc.set i v hi),ix::c.2.1,c.2.2,[i]⟩
  else ⟨none,[ix],[],[i]⟩

theorem selected_step_sound (inputs acc : Array Int) (g : Array MultiNode19) (i : Nat) :
    ∀ e∈(editAt inputs acc g i).arithmetic, Sound e := by
  unfold editAt; split
  · cases hn:g[i]? with
    | none => simp
    | some n => exact compute_sound _ _ _
  · simp

theorem selected_step_actual (inputs acc : Array Int) (g : Array MultiNode19) (i : Nat)
    (hi:i<acc.size) (hn:g[i]?=some n) :
    (editAt inputs acc g i).result =
      ((evalMultiStepArrayChecked19 inputs acc n).bind (fun ar=>ar.back?)).map (fun v=>acc.set i v hi) ∧
    (editAt inputs acc g i).arithmetic = (GraphTrace.step inputs acc n).arithmetic := by
  unfold editAt; simp only [dif_pos hi,hn]
  have hc := compute_matches inputs acc n
  have heq := congrArg (fun x : Option (Array Int)×List PrefixMeter481.Event×List Primitive=>x.1) hc
  have ha := congrArg (fun x : Option (Array Int)×List PrefixMeter481.Event×List Primitive=>x.2.2) hc
  have hp := congrArg Prod.fst (GraphTrace.step_projection inputs acc n)
  change (GraphTrace.step inputs acc n).result = (PrefixMeter481.step inputs acc n).1 at hp
  rw [PrefixMeter481.step_same] at hp
  simp only at heq ha
  rw [← hp,← heq]
  cases h:(computeNode inputs acc n).1 <;> simp [ha]

theorem edit_preserves_others (inputs acc : Array Int) (g : Array MultiNode19) (i j : Nat)
    (hij:i≠j) (out : Array Int) (h:(editAt inputs acc g i).result=some out) :
    out[j]?=acc[j]? ∧ out.size=acc.size := by
  unfold editAt at h; split at h
  · rename_i hi
    cases hn:g[i]? with
    | none => simp [hn] at h
    | some n =>
      simp only [hn] at h
      cases hc:(computeNode inputs acc n).1 with
      | none => simp [hc] at h
      | some v =>
        simp [hc] at h; subst out
        simp [Array.getElem?_set_ne hi hij]
  · simp at h

def replay (inputs : Array Int) (g : Array MultiNode19) :
    List PhaseMeter471.CompiledRow → Array Int → EditResult
  | [],acc=>⟨some acc,[],[],[]⟩
  | r::rs,acc=>
      let a:=editAt inputs acc g r.idx
      match a.result with
      | none=>a
      | some next=>
          let b:=replay inputs g rs next
          ⟨b.result,a.access++b.access,a.arithmetic++b.arithmetic,a.attempted++b.attempted⟩

theorem attempt_one (inputs acc : Array Int) (g : Array MultiNode19) (i : Nat) :
    (editAt inputs acc g i).attempted=[i] := by
  unfold editAt; split <;> try rfl
  cases g[i]? <;> rfl

theorem replay_prefix (inputs : Array Int) (g : Array MultiNode19)
    (rs : List PhaseMeter471.CompiledRow) (acc : Array Int) :
    ∃ tail,(replay inputs g rs acc).attempted++tail=rs.map PhaseMeter471.CompiledRow.idx := by
  induction rs generalizing acc with
  | nil => exact ⟨[],rfl⟩
  | cons r rs ih =>
    unfold replay
    cases h:(editAt inputs acc g r.idx).result with
    | none =>
      simp only [h,attempt_one,List.map_cons]; exact ⟨rs.map PhaseMeter471.CompiledRow.idx,rfl⟩
    | some next =>
      obtain ⟨t,ht⟩:=ih next
      simp only [h,attempt_one,List.map_cons,List.cons_append,List.nil_append]
      exact ⟨t,by rw [ht]⟩

theorem replay_sound (inputs : Array Int) (g : Array MultiNode19)
    (rs : List PhaseMeter471.CompiledRow) (acc : Array Int) :
    ∀ e∈(replay inputs g rs acc).arithmetic, Sound e := by
  induction rs generalizing acc with
  | nil => simp [replay]
  | cons r rs ih =>
    unfold replay
    cases h:(editAt inputs acc g r.idx).result with
    | none => simpa [h] using selected_step_sound inputs acc g r.idx
    | some next =>
      simp only [h]
      intro e he
      rcases List.mem_append.mp he with he|he
      · exact selected_step_sound _ _ _ _ _ he
      · exact ih _ _ he

theorem unselected_unchanged (inputs : Array Int) (g : Array MultiNode19)
    (rs : List PhaseMeter471.CompiledRow) (acc out : Array Int) (j : Nat)
    (hj:¬j∈rs.map PhaseMeter471.CompiledRow.idx) (hok:(replay inputs g rs acc).result=some out) :
    out[j]?=acc[j]? := by
  induction rs generalizing acc with
  | nil => simp [replay] at hok; simp [←hok]
  | cons r rs ih =>
    unfold replay at hok
    simp only [List.map_cons,List.mem_cons,not_or] at hj
    cases h:(editAt inputs acc g r.idx).result with
    | none => simp [h] at hok
    | some next =>
      simp only [h] at hok
      have he:=edit_preserves_others inputs acc g r.idx j (Ne.symm hj.1) next h
      exact (ih next hj.2 hok).trans he.1

def selected (g : MultiDAG19) (seed cut : Nat→Bool) :=
  (PhaseMeter471.mark (markRows seed cut 0 g)).1.2.reverse

def run (g : MultiDAG19) (inputs old : Array Int) (seed cut : Nat→Bool) :
    EditResult×PhaseMeter471.Meter :=
  let m:=PhaseMeter471.mark (markRows seed cut 0 g)
  (replay inputs g.toArray m.1.2.reverse old,m.2)

theorem run_visits_selected (g : MultiDAG19) (inputs old : Array Int) (seed cut : Nat→Bool) :
    ∃ tail,(run g inputs old seed cut).1.attempted++tail=(selected g seed cut).map PhaseMeter471.CompiledRow.idx := by
  exact replay_prefix _ _ _ _

theorem run_unselected_unchanged (g : MultiDAG19) (inputs old out : Array Int) (seed cut : Nat→Bool) (j : Nat)
    (hj:¬j∈(selected g seed cut).map PhaseMeter471.CompiledRow.idx)
    (hok:(run g inputs old seed cut).1.result=some out) :
    out[j]?=old[j]? := by
  exact unselected_unchanged _ _ _ _ _ _ hj hok

theorem run_mark_cost (g : MultiDAG19) (inputs old : Array Int) (seed cut : Nat→Bool) :
    (run g inputs old seed cut).2.total=6*(g.map fun n=>n.parents.length).sum+6*g.length :=
  mark_cost_exact _ _ _ _

theorem run_arithmetic_sound (g : MultiDAG19) (inputs old : Array Int) (seed cut : Nat→Bool) :
    ∀ e∈(run g inputs old seed cut).1.arithmetic, Sound e :=
  replay_sound _ _ _ _

end ActualIncrement471
