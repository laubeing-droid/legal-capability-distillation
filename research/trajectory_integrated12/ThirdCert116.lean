import ThirdClosure116
namespace ThirdCert116
open Route4LinearSccCert116 Route4Kosaraju116 Route4DfsFuel116
open Route4DfsCoverage116 Route4DfsAncestors116 ThirdForest116 ThirdClosure116

def secondPass (g : Graph n m) : State n m :=
  pass g (scatter g).2 true none (pass g (scatter g).1 false none (List.finRange n)).finish

def classes (g : Graph n m) : Vector (Fin n) n := Vector.ofFn (fun v=>(secondPass g).labels[v].root)

def thirdPass (g : Graph n m) : State n m :=
  pass g (scatter g).1 false (some (classes g)) (componentRoots (classes g))

theorem classes_get (g : Graph n m) (v : Fin n) :
    (classes g)[v]=(secondPass g).labels[v].root := by simp [classes]

theorem second_all_seen (g : Graph n m) (v : Fin n) : isSeen (secondPass g) v := by
  apply pass_roots_seen g (scatter g).2 true none _ v (pass_finish_vertices ..) (scatter_degree g).2
  exact first_all_finish g v

theorem second_forest (g : Graph n m) :
    Forest g (scatter g).2 true none (secondPass g) :=
  pass_forest g (scatter g).2 true none (scatter_exact g).2 _ (by intros;trivial)

theorem third_forest (g : Graph n m) :
    Forest g (scatter g).1 false (some (classes g)) (thirdPass g) :=
  pass_forest g (scatter g).1 false (some (classes g)) (scatter_exact g).1 _
    (fun v hv=>(root_list_mem _ _).1 hv)

def FixedRoots (g : Graph n m) : Prop :=
  ∀ v : Fin n, (classes g)[(classes g)[v]]=(classes g)[v]

def AccurateClasses (g : Graph n m) : Prop :=
  ∀ u v : Fin n, (classes g)[u]=(classes g)[v]↔Reach g u v ∧ Reach g v u

def RankedClasses (g : Graph n m) : Prop :=
  ∀ e : Fin m, (classes g)[g.edges[e].1]=(classes g)[g.edges[e].2] ∨
    (secondPass g).labels[(classes g)[g.edges[e].1]].rank <
      (secondPass g).labels[(classes g)[g.edges[e].2]].rank

theorem third_seen (g : Graph n m) (hf : FixedRoots g) (ha : AccurateClasses g)
    (v : Fin n) : isSeen (thirdPass g) v :=
  all_third_seen g (classes g) hf ha v

theorem reverse_parent (g : Graph n m) (v : Fin n) (hn : (classes g)[v]≠v) :
    ∃ e : Fin m, (secondPass g).labels[v].parent=some e ∧
      g.edges[e].1=v ∧ (classes g)[g.edges[e].2]=(classes g)[v] ∧
      (secondPass g).labels[g.edges[e].2].depth < (secondPass g).labels[v].depth := by
  have h := (second_forest g).labels v (second_all_seen g v)
  rcases h.2 with hroot | ⟨e,he,hp⟩
  · exact False.elim (hn ((classes_get _ _).trans hroot.1))
  · unfold EdgeParent at hp
    simp only [source,target,if_true] at hp
    refine ⟨e,he,hp.1,?_,?_⟩
    · simpa only [classes_get] using hp.2.2.1
    · have hd:=hp.2.2.2.2
      omega

theorem forward_parent (g : Graph n m) (hf : FixedRoots g) (ha : AccurateClasses g)
    (v : Fin n) (hn : (classes g)[v]≠v) :
    ∃ e : Fin m, (thirdPass g).labels[v].parent=some e ∧
      g.edges[e].2=v ∧ (classes g)[g.edges[e].1]=(classes g)[v] ∧
      (thirdPass g).labels[g.edges[e].1].depth < (thirdPass g).labels[v].depth := by
  have h := (third_forest g).labels v (third_seen g hf ha v)
  have hfit : (classes g)[v]=(thirdPass g).labels[v].root := h.1
  rcases h.2 with hroot | ⟨e,he,hp⟩
  · exact False.elim (hn (hfit.trans hroot.1))
  · unfold EdgeParent at hp
    simp only [source,target,if_false,Bool.false_eq_true] at hp
    have hs := (third_forest g).labels g.edges[e].1 hp.2.1
    have hsfit : (classes g)[g.edges[e].1]=(thirdPass g).labels[g.edges[e].1].root := hs.1
    refine ⟨e,he,hp.1,hsfit.trans (hp.2.2.1.trans hfit.symm),?_⟩
    have hd:=hp.2.2.2.2
    omega

theorem produced_row (g : Graph n m) (v : Fin n) :
    (produce g).cert[v]=⟨(classes g)[v],(secondPass g).labels[v].rank,
      parentRef (thirdPass g).labels[v].parent,parentRef (secondPass g).labels[v].parent,
      (thirdPass g).labels[v].depth,(secondPass g).labels[v].depth⟩ := by
  simp [produce,classes,secondPass,thirdPass,componentRoots]

theorem produced_root (g : Graph n m) (v : Fin n) :
    root (produce g).cert v=(classes g)[v] := by
  unfold root
  rw [produced_row]

theorem produced_rank (g : Graph n m) (v : Fin n) :
    rank (produce g).cert v=(secondPass g).labels[(classes g)[v]].rank := by
  unfold rank
  calc
    _ = (produce g).cert[(classes g)[v]].rank :=
      congrArg (fun r : Fin n=>(produce g).cert[r].rank) (produced_root g v)
    _ = _ := congrArg Row.rank (produced_row g (classes g)[v])

theorem produced_out_ok (g : Graph n m) (hf : FixedRoots g) (ha : AccurateClasses g)
    (v : Fin n) : outOK g (produce g).cert v=true := by
  unfold outOK
  rw [produced_root]
  split
  · rfl
  next hn=>
    obtain ⟨e,hp,ht,hr,hd⟩:=forward_parent g hf ha v hn
    have hpar : (produce g).cert[v].outParent=Sum.inl e := by
      have h:=congrArg Row.outParent (produced_row g v)
      apply h.trans
      change parentRef (thirdPass g).labels[v].parent=Sum.inl e
      rw [hp];rfl
    rw [hpar]
    change decide (g.edges[e].2=v ∧ root (produce g).cert g.edges[e].1=(classes g)[v] ∧
      (produce g).cert[g.edges[e].1].outDepth<(produce g).cert[v].outDepth)=true
    rw [decide_eq_true_eq]
    refine ⟨ht,?_,?_⟩
    · simpa only [produced_root] using hr
    · rw [produced_row g g.edges[e].1,produced_row g v]
      exact hd

theorem produced_in_ok (g : Graph n m) (v : Fin n) :
    inOK g (produce g).cert v=true := by
  unfold inOK
  rw [produced_root]
  split
  · rfl
  next hn=>
    obtain ⟨e,hp,ht,hr,hd⟩:=reverse_parent g v hn
    have hpar : (produce g).cert[v].inParent=Sum.inl e := by
      have h:=congrArg Row.inParent (produced_row g v)
      apply h.trans
      change parentRef (secondPass g).labels[v].parent=Sum.inl e
      rw [hp];rfl
    rw [hpar]
    change decide (g.edges[e].1=v ∧ root (produce g).cert g.edges[e].2=(classes g)[v] ∧
      (produce g).cert[g.edges[e].2].inDepth<(produce g).cert[v].inDepth)=true
    rw [decide_eq_true_eq]
    refine ⟨ht,?_,?_⟩
    · simpa only [produced_root] using hr
    · rw [produced_row g g.edges[e].2,produced_row g v]
      exact hd

theorem check_produce (g : Graph n m) (hf : FixedRoots g) (ha : AccurateClasses g)
    (hr : RankedClasses g) : (check g (produce g).cert).1=true := by
  apply (check_exact g _).2
  constructor
  · intro v
    have ho:=produced_out_ok g hf ha v
    have hi:=produced_in_ok g v
    simp [rowOK,produced_root,ho,hi]
    exact hf v
  · intro e
    simpa [edgeOK,produced_root,produced_rank] using hr e

theorem solve_total (g : Graph n m) (hf : FixedRoots g) (ha : AccurateClasses g)
    (hr : RankedClasses g) : (solve g).1=some (produce g).cert := by
  have h:=check_produce g hf ha hr
  have hc:=all_passes_complete g
  simp [solve,h,hc]

end ThirdCert116
