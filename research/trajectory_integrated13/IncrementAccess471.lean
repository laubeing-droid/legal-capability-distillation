import ActualUnified471

namespace IncrementAccess471
open Spine19 PrimitiveWidth PrefixMeter481 ActualIncrement471 ActualUnified471

theorem markStep_members (s : Array Bool×List PhaseMeter471.CompiledRow)
    (x : PhaseMeter471.CompiledRow×Bool×Bool) (r : PhaseMeter471.CompiledRow)
    (hr:r∈(PhaseMeter471.markStep s x).1.2) :
    r∈s.2 ∨ r=x.1 := by
  unfold PhaseMeter471.markStep at hr
  dsimp only at hr
  split at hr
  · exact (List.mem_cons.mp hr).elim (fun h=>Or.inr h) (fun h=>Or.inl h)
  · exact Or.inl hr

theorem mark_walk_members (xs : List (PhaseMeter471.CompiledRow×Bool×Bool))
    (s : Array Bool×List PhaseMeter471.CompiledRow) (r : PhaseMeter471.CompiledRow)
    (hr:r∈(PhaseMeter471.walk PhaseMeter471.markStep s xs).1.2) :
    r∈s.2 ∨ ∃ x∈xs,r=x.1 := by
  induction xs generalizing s with
  | nil => exact Or.inl hr
  | cons x xs ih =>
    have hh:=ih (PhaseMeter471.markStep s x).1 hr
    rcases hh with hm|⟨y,hy,he⟩
    · rcases markStep_members s x r hm with h|h
      · exact Or.inl h
      · exact Or.inr ⟨x,by simp,h⟩
    · exact Or.inr ⟨y,by simp [hy],he⟩

theorem markRows_origin (g : MultiDAG19) (seed cut : Nat→Bool) (i : Nat)
    (x : PhaseMeter471.CompiledRow×Bool×Bool) (hx:x∈markRows seed cut i g) :
    ∃ k n, g[k]?=some n ∧ x.1=markRow (i+k) n := by
  induction g generalizing i with
  | nil => simp [markRows] at hx
  | cons n ns ih =>
    simp only [markRows,List.mem_cons] at hx
    rcases hx with rfl|h
    · exact ⟨0,n,by simp,by simp [markRow]⟩
    · obtain ⟨k,m,hg,hr⟩:=ih (i+1) h
      exact ⟨k+1,m,by simpa using hg,by simpa [Nat.add_assoc,Nat.add_comm 1 k] using hr⟩

theorem selected_origin (g : MultiDAG19) (seed cut : Nat→Bool) (r : PhaseMeter471.CompiledRow)
    (hr:r∈selected g seed cut) :
    ∃ k n,g[k]?=some n ∧ r=markRow k n := by
  simp [selected,PhaseMeter471.mark] at hr
  rcases mark_walk_members _ _ _ hr with hm|⟨x,hx,hxr⟩
  · simp at hm
  · obtain ⟨k,n,hg,hm⟩:=markRows_origin g seed cut 0 x hx
    exact ⟨k,n,hg,hxr.trans (by simpa using hm)⟩

def rowBudget (p : Stage→Nat) (g : Array MultiNode19) (i : Nat) :=
  p .lengthCheck*2 + ((g[i]?).map (nodeBound p)).getD 0

theorem compute_access_bound (p : Stage→Nat) (inputs acc : Array Int) (n : MultiNode19) :
    PrefixMeter481.bill p (computeNode inputs acc n).2.1≤nodeBound p n := by
  have hm:=congrArg (fun x : Option (Array Int)×List PrefixMeter481.Event×List Primitive=>x.2.1)
    (compute_matches inputs acc n)
  change (computeNode inputs acc n).2.1=(GraphTrace.step inputs acc n).access at hm
  rw [hm]
  have h:=congrArg Prod.snd (GraphTrace.step_projection inputs acc n)
  change (GraphTrace.step inputs acc n).access=(PrefixMeter481.step inputs acc n).2 at h
  rw [h]; exact PrefixMeter481.step_bound _ _ _ _

theorem edit_access_bound (p : Stage→Nat) (inputs acc : Array Int) (g : Array MultiNode19) (i : Nat) :
    PrefixMeter481.bill p (editAt inputs acc g i).access≤rowBudget p g i := by
  unfold editAt rowBudget
  split
  · cases h:g[i]? with
    | none => simp [PrefixMeter481.bill]
    | some n =>
      have hb:=compute_access_bound p inputs acc n
      simp [PrefixMeter481.bill] at hb ⊢
      omega
  · simp [PrefixMeter481.bill]

theorem replay_access_bound (p : Stage→Nat) (inputs : Array Int) (g : Array MultiNode19)
    (rs : List PhaseMeter471.CompiledRow) (acc : Array Int) :
    PrefixMeter481.bill p (replay inputs g rs acc).access≤
      (rs.map (fun r=>rowBudget p g r.idx)).sum := by
  induction rs generalizing acc with
  | nil => rfl
  | cons r rs ih =>
    have he:=edit_access_bound p inputs acc g r.idx
    unfold replay
    cases h:(editAt inputs acc g r.idx).result with
    | none =>
      simp only [h,List.map_cons,List.sum_cons]
      omega
    | some next =>
      simp only [h,PrefixMeter481.bill_append,List.map_cons,List.sum_cons]
      have hh:=ih next
      omega

theorem actual_increment_access_bound (p : Stage→Nat) (g : MultiDAG19)
    (inputs old : Array Int) (seed cut : Nat→Bool) :
    PrefixMeter481.bill p (ActualIncrement471.run g inputs old seed cut).1.access≤
      ((selected g seed cut).map fun r=>rowBudget p g.toArray r.idx).sum :=
  replay_access_bound _ _ _ _ _

def markWidth (b a : Nat) := max 1 (max b a)

theorem actual_mark_bits_bound (g : MultiDAG19) (inputs old : Array Int) (seed cut : Nat→Bool) (b a : Nat) :
    (ActualIncrement471.run g inputs old seed cut).2.bits b b a≤
      (6*(g.map fun n=>n.parents.length).sum+6*g.length)*(markWidth b a*markWidth b a) := by
  let m:=(ActualIncrement471.run g inputs old seed cut).2
  have hb : b≤markWidth b a:=by unfold markWidth; omega
  have ha : a≤markWidth b a:=by unfold markWidth; omega
  have hp : 0<markWidth b a:=by unfold markWidth; omega
  have h:=PhaseMeter471.primitive_bits_bound m (markWidth b a) (markWidth b a) (markWidth b a) (by rfl) (by rfl) hp
  have hm : m.bits b b a≤m.bits (markWidth b a) (markWidth b a) (markWidth b a) := by
    unfold PhaseMeter471.Meter.bits
    gcongr
  have ht:=run_mark_cost g inputs old seed cut
  change m.total=_ at ht
  exact hm.trans (ht ▸ h)

theorem actual_increment_total_bound (g : MultiDAG19) (inputs old : Array Int)
    (seed cut : Nat→Bool) (b a : Nat) :
    let r:=ActualIncrement471.run g inputs old seed cut
    let w:=achievedWidth r.1.arithmetic
    incrementalBill g inputs old seed cut b a≤
       (6*(g.map fun n=>n.parents.length).sum+6*g.length)*(markWidth b a*markWidth b a)+
       ((selected g seed cut).map fun v=>rowBudget (accessTariff b a) g.toArray v.idx).sum+
       r.1.arithmetic.length*(Binary.fee w+2*w*w) := by
  have h1:=actual_mark_bits_bound g inputs old seed cut b a
  have h2:=actual_increment_access_bound (accessTariff b a) g inputs old seed cut
  have h3:=actual_bill_bounded (ActualIncrement471.run g inputs old seed cut).1.arithmetic (run_arithmetic_sound g inputs old seed cut)
  dsimp only [incrementalBill]
  omega

end IncrementAccess471
