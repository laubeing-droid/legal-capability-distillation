import Std
import Route4DfsFuel116

namespace Route4DfsCoverage116
open Route4LinearSccCert116 Route4Kosaraju116 Route4DfsFuel116

def isSeen (s : State n m) (v : Fin n) : Prop := s.labels[v].seen=true

def scheduled (s : State n m) (v : Fin n) : Prop :=
  ∃ r e d, Task.enter v r e d ∈ s.pending

def active (s : State n m) (v : Fin n) : Prop :=
  ∃ es, Task.scan v es ∈ s.pending

def covered (s : State n m) (v : Fin n) : Prop := isSeen s v ∨ scheduled s v

def located (s : State n m) (v : Fin n) : Prop := v ∈ s.finish ∨ active s v

private theorem seen_set (labs : Vector (Label n m) n) (u v : Fin n) (lab : Label n m)
    (h : lab.seen=true) (old : labs[v].seen=true) :
    (labs.set u.val lab)[v].seen=true := by
  change (labs.set u.val lab)[v.val].seen=true
  rw [Vector.getElem_set]
  split
  · exact h
  · exact old

private theorem updated_seen (labs : Vector (Label n m) n) (u : Fin n) (lab : Label n m)
    (h : lab.seen=true) : (labs.set u.val lab)[u].seen=true := by
  change (labs.set u.val lab)[u.val].seen=true
  simpa using h

theorem step_seen_mono (g : Graph n m) (adj : Adj n m) (rev : Bool)
    (restriction : Option (Vector (Fin n) n)) (s : State n m) (v : Fin n)
    (h : isSeen s v) : isSeen (step g adj rev restriction s) v := by
  unfold step
  split
  · exact h
  · split
    · exact h
    · exact seen_set _ _ _ _ rfl h
  · exact h
  · exact h

theorem run_seen_mono (g : Graph n m) (adj : Adj n m) (rev : Bool)
    (restriction : Option (Vector (Fin n) n)) (f : Nat) (s : State n m) (v : Fin n)
    (h : isSeen s v) : isSeen (run g adj rev restriction f s) v := by
  induction f generalizing s with
  | zero => exact h
  | succ f ih =>
    unfold run
    split
    · exact h
    · exact ih _ (step_seen_mono g adj rev restriction s v h)

theorem step_covered (g : Graph n m) (adj : Adj n m) (rev : Bool)
    (restriction : Option (Vector (Fin n) n)) (s : State n m) (v : Fin n)
    (h : covered s v) : covered (step g adj rev restriction s) v := by
  rcases h with hs | hs
  · exact Or.inl (step_seen_mono g adj rev restriction s v hs)
  · obtain ⟨r,e,d,hm⟩ := hs
    unfold step
    split
    · rename_i hp; simp [hp] at hm
    · rename_i u ru eu du rest hp
      rw [hp,List.mem_cons] at hm
      rcases hm with he | hm
      · cases he
        split
        · rename_i hv
          exact Or.inl hv
        · exact Or.inl (updated_seen _ _ _ rfl)
      · split
        · exact Or.inr ⟨r,e,d,hm⟩
        · exact Or.inr ⟨r,e,d,List.mem_cons_of_mem _ hm⟩
    · rename_i u rest hp
      rw [hp,List.mem_cons] at hm
      rcases hm with hbad | hm
      · cases hbad
      · exact Or.inr ⟨r,e,d,hm⟩
    · rename_i u ei es rest hp
      rw [hp,List.mem_cons] at hm
      rcases hm with he | hm
      · cases he
      · right
        refine ⟨r,e,d,?_⟩
        change Task.enter v r e d ∈ (if allowed restriction u (if rev then g.edges[ei].1 else g.edges[ei].2) then _ else _)
        cases rev <;> simp only [Bool.false_eq_true,if_true,if_false] <;> split <;>
          first | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm) | exact List.mem_cons_of_mem _ hm

theorem run_covered (g : Graph n m) (adj : Adj n m) (rev : Bool)
    (restriction : Option (Vector (Fin n) n)) (f : Nat) (s : State n m) (v : Fin n)
    (h : covered s v) : covered (run g adj rev restriction f s) v := by
  induction f generalizing s with
  | zero => exact h
  | succ f ih =>
    unfold run
    split
    · exact h
    · exact ih _ (step_covered g adj rev restriction s v h)

theorem initial_covered (roots : List (Fin n)) (v : Fin n) (h : v ∈ roots) :
    covered (initial (m:=m) roots) v :=
  Or.inr ⟨none,none,0,List.mem_map.mpr ⟨v,h,rfl⟩⟩

theorem pass_roots_seen (g : Graph n m) (adj : Adj n m) (rev : Bool)
    (restriction : Option (Vector (Fin n) n)) (roots : List (Fin n)) (v : Fin n)
    (hlen : roots.length≤n) (hd : degree adj=m) (h : v ∈ roots) :
    isSeen (pass g adj rev restriction roots) v := by
  have hc := run_covered g adj rev restriction (2*n+2*m) (initial roots) v (initial_covered roots v h)
  have hp := pass_sufficient g adj rev restriction roots hlen hd
  change covered (pass g adj rev restriction roots) v at hc
  rcases hc with hs | ⟨r,e,d,hm⟩
  · exact hs
  · rw [hp] at hm; simp at hm

theorem step_finish_mono (g : Graph n m) (adj : Adj n m) (rev : Bool)
    (restriction : Option (Vector (Fin n) n)) (s : State n m) (v : Fin n)
    (h : v ∈ s.finish) :
    v ∈ (step g adj rev restriction s).finish := by
  unfold step
  split
  · exact h
  · split <;> exact h
  · exact List.mem_cons_of_mem _ h
  · exact h

theorem step_location (g : Graph n m) (adj : Adj n m) (rev : Bool)
    (restriction : Option (Vector (Fin n) n)) (s : State n m)
    (h : ∀ v, isSeen s v → located s v) :
    ∀ v, isSeen (step g adj rev restriction s) v → located (step g adj rev restriction s) v := by
  intro v hs
  unfold step at hs ⊢
  split at *
  · exact h v hs
  · rename_i u ru eu du rest hp
    split at hs
    · rename_i hseen
      rw [if_pos hseen]
      have hl := h v hs
      rcases hl with hf | ⟨es,hm⟩
      · exact Or.inl hf
      · right; refine ⟨es,?_⟩
        rw [hp,List.mem_cons] at hm
        rcases hm with he | hm
        · cases he
        · exact hm
    · rename_i hseen
      rw [if_neg hseen]
      by_cases heq : u=v
      · subst v
        exact Or.inr ⟨adj[u],List.mem_cons_self⟩
      · have hval : u.val ≠ v.val := fun e => heq (Fin.ext e)
        change (s.labels.set u.val _)[v.val].seen=true at hs
        rw [Vector.getElem_set_ne _ _ hval] at hs
        have hl := h v hs
        rcases hl with hf | ⟨es,hm⟩
        · exact Or.inl hf
        · right; refine ⟨es,List.mem_cons_of_mem _ ?_⟩
          rw [hp,List.mem_cons] at hm
          rcases hm with he | hm
          · cases he
          · exact hm
  · rename_i u rest hp
    have hl := h v hs
    rcases hl with hf | ⟨es,hm⟩
    · exact Or.inl (List.mem_cons_of_mem _ hf)
    · rw [hp,List.mem_cons] at hm
      rcases hm with he | hm
      · cases he; exact Or.inl List.mem_cons_self
      · exact Or.inr ⟨es,hm⟩
  · rename_i u ei es rest hp
    rcases h v hs with hf | ⟨xs,hm⟩
    · exact Or.inl hf
    · right
      rw [hp,List.mem_cons] at hm
      rcases hm with he | hm
      · cases he
        refine ⟨es,?_⟩
        change Task.scan v es ∈ (if allowed restriction v (if rev then g.edges[ei].1 else g.edges[ei].2) then _ else _)
        cases rev <;> simp only [Bool.false_eq_true,if_true,if_false] <;> split <;>
          first | exact List.mem_cons_of_mem _ List.mem_cons_self | exact List.mem_cons_self
      · refine ⟨xs,?_⟩
        change Task.scan v xs ∈ (if allowed restriction u (if rev then g.edges[ei].1 else g.edges[ei].2) then _ else _)
        cases rev <;> simp only [Bool.false_eq_true,if_true,if_false] <;> split <;>
          first | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm) | exact List.mem_cons_of_mem _ hm

theorem initial_location (roots : List (Fin n)) :
    ∀ v, isSeen (initial (m:=m) roots) v → located (initial (m:=m) roots) v := by
  intro v hs
  simp [isSeen,initial] at hs

theorem run_location (g : Graph n m) (adj : Adj n m) (rev : Bool)
    (restriction : Option (Vector (Fin n) n)) (f : Nat) (s : State n m)
    (h : ∀ v, isSeen s v → located s v) :
    ∀ v, isSeen (run g adj rev restriction f s) v → located (run g adj rev restriction f s) v := by
  induction f generalizing s with
  | zero => exact h
  | succ f ih =>
    unfold run
    split
    · exact h
    · exact ih _ (step_location g adj rev restriction s h)

theorem pass_seen_finish (g : Graph n m) (adj : Adj n m) (rev : Bool)
    (restriction : Option (Vector (Fin n) n)) (roots : List (Fin n)) (v : Fin n)
    (hlen : roots.length≤n) (hd : degree adj=m)
    (h : isSeen (pass g adj rev restriction roots) v) :
    v ∈ (pass g adj rev restriction roots).finish := by
  have hl := run_location g adj rev restriction (2*n+2*m) (initial roots) (initial_location roots) v h
  have hp := pass_sufficient g adj rev restriction roots hlen hd
  change located (pass g adj rev restriction roots) v at hl
  rcases hl with hf | ⟨es,hm⟩
  · exact hf
  · rw [hp] at hm; simp at hm

theorem first_all_finish (g : Graph n m) (v : Fin n) :
    v ∈ (pass g (scatter g).1 false none (List.finRange n)).finish := by
  have hd := (scatter_degree g).1
  apply pass_seen_finish g (scatter g).1 false none (List.finRange n) v (by simp) hd
  apply pass_roots_seen g (scatter g).1 false none (List.finRange n) v (by simp) hd
  exact List.mem_finRange v

theorem reverse_all_finish (g : Graph n m) (v : Fin n) :
    v ∈ (pass g (scatter g).2 true none
      (pass g (scatter g).1 false none (List.finRange n)).finish).finish := by
  have hd := (scatter_degree g).2
  apply pass_seen_finish g _ true none _ v (pass_finish_vertices ..) hd
  apply pass_roots_seen g _ true none _ v (pass_finish_vertices ..) hd
  exact first_all_finish g v

end Route4DfsCoverage116
