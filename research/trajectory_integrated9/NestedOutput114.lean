import NestedSweep114
namespace NestedOutput114
open TripleFront NestedIndex114 NestedSweep114

structure Point (k : Nat) where
  id : Nat
  key : Key (k+1)
deriving DecidableEq

def sortedPoints (k : Nat) (ps : List (Point k)) :=
  (sortMeter (fun a b => cmp (k+1) a.key b.key) ps).1

theorem sortedPoints_spec (k : Nat) (ps : List (Point k)) :
    (sortedPoints k ps).Pairwise (fun a b => cmp (k+1) a.key b.key = true) := by
  rw [sortedPoints,sortMeter_eq]
  exact List.pairwise_mergeSort
    (by intro a b c; exact cmp_trans _ a.key b.key c.key)
    (by intro a b; exact cmp_total _ a.key b.key) _

def emitGroups (k : Nat) : List (Key (k+1)) → List (Point k) → List (Point k)
  | [],_ => []
  | _,[] => []
  | x::xs,p::ps =>
    if p.key=x then p::emitGroups k (x::xs) ps
    else if cmp (k+1) p.key x then emitGroups k (x::xs) ps
    else emitGroups k xs (p::ps)
termination_by ws ps => ws.length+ps.length

private theorem cmp_strict {a b : Key k} (h : cmp k a b = true) (ne : a≠b) : LexGT k a b := by
  simp [cmp] at h
  exact h.resolve_right ne
private theorem cmp_false {a b : Key k} (h : ¬cmp k a b = true) : LexGT k b a := by
  have ht := cmp_total k a b
  simp only [Bool.or_eq_true] at ht
  have hb := ht.resolve_left h
  have hn : b≠a := by intro e; subst b; exact h (by simp [cmp])
  exact cmp_strict hb hn

theorem emit_exact (k : Nat) (ws : List (Key (k+1))) (ps : List (Point k)) (q : Point k)
    (hw : ws.Pairwise (LexGT (k+1))) (hp : ps.Pairwise (fun a b=>cmp (k+1) a.key b.key = true)) :
    q∈emitGroups k ws ps ↔ q∈ps ∧ q.key∈ws := by
  cases ws with
  | nil => simp [emitGroups]
  | cons x xs =>
    cases ps with
    | nil => simp [emitGroups]
    | cons p ps =>
      obtain ⟨hws,hwt⟩ := List.pairwise_cons.mp hw
      obtain ⟨hps,hpt⟩ := List.pairwise_cons.mp hp
      by_cases e : p.key=x
      · rw [emitGroups,if_pos e,List.mem_cons,emit_exact k (x::xs) ps q hw hpt]
        simp only [List.mem_cons]
        constructor
        · rintro (rfl | ⟨hq,hk⟩)
          · exact ⟨Or.inl rfl,Or.inl e⟩
          · exact ⟨Or.inr hq,hk⟩
        · rintro ⟨(rfl | hq),hk⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hq,hk⟩
      · by_cases z : cmp (k+1) p.key x = true
        · have hstrict := cmp_strict z e
          have hn : p.key∉x::xs := by
            intro hm
            rcases List.mem_cons.mp hm with h | h
            · exact e h
            · exact lex_asymm _ _ _ hstrict (hws p.key h)
          rw [emitGroups,if_neg e,if_pos z,emit_exact k (x::xs) ps q hw hpt]
          constructor
          · rintro ⟨hq,hk⟩; exact ⟨List.mem_cons_of_mem _ hq,hk⟩
          · rintro ⟨hq,hk⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact False.elim (hn hk)
            · exact ⟨hq,hk⟩
        · have hn : ∀ a∈p::ps, a.key≠x := by
            intro a ha e'
            rcases List.mem_cons.mp ha with rfl | ha
            · exact e e'
            · have h := hps a ha
              rw [e'] at h
              exact z h
          rw [emitGroups,if_neg e,if_neg z,emit_exact k xs (p::ps) q hwt hp]
          constructor
          · rintro ⟨hq,hk⟩; exact ⟨hq,List.mem_cons_of_mem _ hk⟩
          · rintro ⟨hq,hk⟩
            rcases List.mem_cons.mp hk with h | h
            · exact False.elim (hn q hq h)
            · exact ⟨hq,h⟩
termination_by ws.length + ps.length

theorem emit_sublist (k : Nat) (ws : List (Key (k+1))) (ps : List (Point k)) :
    (emitGroups k ws ps).Sublist ps := by
  cases ws with
  | nil => simp [emitGroups]
  | cons x xs =>
    cases ps with
    | nil => simp [emitGroups]
    | cons p ps =>
      by_cases e : p.key=x
      · simpa [emitGroups,e] using (emit_sublist k (x::xs) ps).cons_cons p
      · by_cases z : cmp (k+1) p.key x = true
        · simpa [emitGroups,e,z] using (emit_sublist k (x::xs) ps).cons p
        · simpa [emitGroups,e,z] using emit_sublist k xs (p::ps)
termination_by ws.length + ps.length

def frontier (k : Nat) (ps : List (Point k)) :=
  emitGroups k (frontierKeys k (ps.map Point.key)) (sortedPoints k ps)

theorem frontier_iff (k : Nat) (ps : List (Point k)) (p : Point k) :
    p∈frontier k ps ↔ p∈ps ∧ ¬∃ q∈ps, dominates (k+1) q.key p.key := by
  have hw : (frontierKeys k (ps.map Point.key)).Pairwise (LexGT (k+1)) :=
    (sorted_keys_strict _ _).sublist (sweep_sublist _ _ _)
  rw [frontier,emit_exact _ _ _ _ hw (sortedPoints_spec k ps),frontier_keys_exact]
  simp only [sortedPoints,sortMeter_eq,List.mem_mergeSort,List.mem_map]
  constructor
  · rintro ⟨hp,_,hn⟩
    refine ⟨hp,?_⟩
    rintro ⟨q,hq,hd⟩
    exact hn ⟨q.key,List.mem_map_of_mem hq,hd⟩
  · rintro ⟨hp,hn⟩
    refine ⟨hp,⟨p,hp,rfl⟩,?_⟩
    rintro ⟨q,hq,hd⟩
    obtain ⟨a,ha,e⟩ := List.mem_map.mp hq
    exact hn ⟨a,ha,e ▸ hd⟩

theorem frontier_unique_ids (k : Nat) (ps : List (Point k)) (h : (ps.map Point.id).Nodup) :
    ((frontier k ps).map Point.id).Nodup := by
  have hs : (frontier k ps).Sublist (sortedPoints k ps) := emit_sublist _ _ _
  have hp := (List.mergeSort_perm ps (fun a b => cmp (k+1) a.key b.key)).map Point.id
  have hn : ((sortedPoints k ps).map Point.id).Nodup :=
    by simpa [sortedPoints,sortMeter_eq] using hp.nodup_iff.mpr h
  exact (hs.map Point.id).nodup hn

theorem frontier_ties (k : Nat) (ps : List (Point k)) (a b : Point k)
    (ha : a∈ps) (hb : b∈ps) (h : a.key=b.key) :
    a∈frontier k ps ↔ b∈frontier k ps := by
  rw [frontier_iff,frontier_iff]; simp [ha,hb,h]

def emitMeter (k : Nat) : List (Key (k+1)) → List (Point k) → Nat
  | [],_ => 0
  | _,[] => 0
  | x::xs,p::ps =>
    if p.key=x then 1+emitMeter k (x::xs) ps
    else if cmp (k+1) p.key x then 2+emitMeter k (x::xs) ps
    else 2+emitMeter k xs (p::ps)
termination_by ws ps => ws.length+ps.length

theorem emit_cost_bound (k : Nat) (ws : List (Key (k+1))) (ps : List (Point k)) :
    emitMeter k ws ps ≤ 2*(ws.length+ps.length) := by
  cases ws with
  | nil => simp [emitMeter]
  | cons x xs =>
    cases ps with
    | nil => simp [emitMeter]
    | cons p ps =>
      by_cases e : p.key=x
      · have h := emit_cost_bound k (x::xs) ps
        simp [emitMeter,e] at *; omega
      · by_cases z : cmp (k+1) p.key x = true
        · have h := emit_cost_bound k (x::xs) ps
          simp [emitMeter,e,z] at *; omega
        · have h := emit_cost_bound k xs (p::ps)
          simp [emitMeter,e,z] at *; omega
termination_by ws.length+ps.length

theorem five_dimensional_ties_example :
    let ps : List (Point 3) :=
      [⟨1,(2,1,1,1,1)⟩,⟨2,(2,1,1,1,1)⟩,⟨3,(1,1,1,1,1)⟩,⟨4,(1,2,2,2,2)⟩]
    (frontier 3 ps).map Point.id = [1,2,4] := by decide +kernel
end NestedOutput114
