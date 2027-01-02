import ThirdForest116
namespace ThirdClosure116
open Route4LinearSccCert116 Route4Kosaraju116 Route4DfsFuel116
open Route4DfsCoverage116 Route4DfsAncestors116 ThirdForest116

def edgeRestricted (g : Graph n m) (adj : Adj n m) (rev : Bool)
    (res : Option (Vector (Fin n) n)) (s : State n m) : Prop :=
  (∀ u es, Task.scan u es∈s.pending → ∀ e∈adj[u], e∉es →
    allowed res u (target g rev e)=true→seenOrTop s (target g rev e)) ∧
  (∀ u∈s.finish, ∀ e∈adj[u], allowed res u (target g rev e)=true→
    isSeen s (target g rev e))

theorem initial_restricted (g : Graph n m) (adj : Adj n m) (rev : Bool)
    (res : Option (Vector (Fin n) n)) (roots : List (Fin n)) :
    edgeRestricted g adj rev res (initial roots) := by
  constructor
  · intro u es hm
    obtain ⟨v,_,eq⟩:=List.mem_map.mp hm
    cases eq
  · simp [initial]

theorem top_seen_restricted (g : Graph n m) (adj : Adj n m) (rev : Bool)
    (res : Option (Vector (Fin n) n)) (s : State n m) (v : Fin n)
    (h : seenOrTop s v) : isSeen (step g adj rev res s) v := by
  rcases h with h|⟨r,e,d,rest,hp⟩
  · exact step_seen_mono g adj rev res s v h
  · simp only [step,hp]
    split
    · assumption
    · change (s.labels.set v.val _)[v.val].seen=true
      simp

theorem step_restricted (g : Graph n m) (adj : Adj n m) (rev : Bool)
    (res : Option (Vector (Fin n) n)) (s : State n m)
    (h : edgeRestricted g adj rev res s) :
    edgeRestricted g adj rev res (step g adj rev res s) := by
  have carried : ∀ u es, Task.scan u es∈s.pending→∀ e∈adj[u],e∉es→
      allowed res u (target g rev e)=true→isSeen (step g adj rev res s) (target g rev e) :=
    fun u es hu e he hn ha=>top_seen_restricted g adj rev res s _ (h.1 u es hu e he hn ha)
  have oldFinish : ∀ u∈s.finish,∀ e∈adj[u],allowed res u (target g rev e)=true→
      isSeen (step g adj rev res s) (target g rev e) :=
    fun u hu e he ha=>step_seen_mono g adj rev res s _ (h.2 u hu e he ha)
  constructor
  · intro u es hm e he hnot ha
    unfold step at hm
    split at hm
    · exact Or.inl (carried u es hm e he hnot ha)
    · rename_i v existing edge d rest hp
      split at hm
      · exact Or.inl (carried u es (by rw [hp];exact List.mem_cons_of_mem _ hm) e he hnot ha)
      · rw [List.mem_cons] at hm
        rcases hm with eq|hm
        · cases eq;exact False.elim (hnot he)
        · exact Or.inl (carried u es (by rw [hp];exact List.mem_cons_of_mem _ hm) e he hnot ha)
    · rename_i v rest hp
      exact Or.inl (carried u es (by rw [hp];exact List.mem_cons_of_mem _ hm) e he hnot ha)
    · rename_i v f fs rest hp
      change Task.scan u es∈(if allowed res v (target g rev f) then
        Task.enter (target g rev f) (some (s.labels[v].root,s.labels[v].rank)) (some f) (s.labels[v].depth+1)::Task.scan v fs::rest
        else Task.scan v fs::rest) at hm
      split at hm
      next hf=>
        rw [List.mem_cons,List.mem_cons] at hm
        rcases hm with bad|eq|hm
        · cases bad
        · cases eq
          by_cases ef : e=f
          · subst e
            right
            refine ⟨some (s.labels[u].root,s.labels[u].rank),some f,s.labels[u].depth+1,Task.scan u es::rest,?_⟩
            simp [step,hp,target] at hf ⊢
            exact hf
          · have hn : e∉f::es := by simp [ef,hnot]
            exact Or.inl (carried u (f::es) (by rw [hp];exact List.mem_cons_self) e he hn ha)
        · exact Or.inl (carried u es (by rw [hp];exact List.mem_cons_of_mem _ hm) e he hnot ha)
      next hf=>
        rcases List.mem_cons.mp hm with eq|hm
        · cases eq
          by_cases ef : e=f
          · subst e;exact False.elim (hf ha)
          · have hn : e∉f::es := by simp [ef,hnot]
            exact Or.inl (carried u (f::es) (by rw [hp];exact List.mem_cons_self) e he hn ha)
        · exact Or.inl (carried u es (by rw [hp];exact List.mem_cons_of_mem _ hm) e he hnot ha)
  · intro u hm e he ha
    unfold step at hm
    split at hm
    · exact oldFinish u hm e he ha
    · split at hm <;> exact oldFinish u hm e he ha
    · rename_i v rest hp
      rcases List.mem_cons.mp hm with eq|hm
      · subst v
        exact carried u [] (by rw [hp];exact List.mem_cons_self) e he (by simp) ha
      · exact oldFinish u hm e he ha
    · exact oldFinish u hm e he ha

theorem run_restricted (g : Graph n m) (adj : Adj n m) (rev : Bool)
    (res : Option (Vector (Fin n) n)) (fuel : Nat) (s : State n m)
    (h : edgeRestricted g adj rev res s) :
    edgeRestricted g adj rev res (run g adj rev res fuel s) := by
  induction fuel generalizing s with
  | zero=>exact h
  | succ f ih=>
    unfold run
    split
    · exact h
    · exact ih _ (step_restricted _ _ _ _ _ h)

theorem restricted_seen_edge (g : Graph n m) (adj : Adj n m) (rev : Bool)
    (res : Option (Vector (Fin n) n)) (roots : List (Fin n))
    (hlen : roots.length≤n) (hd : degree adj=m)
    (u : Fin n) (e : Fin m) (he : e∈adj[u])
    (hu : isSeen (pass g adj rev res roots) u)
    (ha : allowed res u (target g rev e)=true) :
    isSeen (pass g adj rev res roots) (target g rev e) := by
  have h := run_restricted g adj rev res (2*n+2*m) (initial roots) (initial_restricted _ _ _ _ _)
  change edgeRestricted g adj rev res (pass g adj rev res roots) at h
  exact h.2 u (pass_seen_finish _ _ _ _ _ _ hlen hd hu) e he ha

/-- Given a genuine component partition, forward paths with endpoints in the
same component stay inside it. The proof uses both directions of reachability,
not any assumption about the third traversal's output. -/
theorem forward_path_inside (g : Graph n m) (cs : Vector (Fin n) n)
    (hex : ∀ u v : Fin n, cs[u]=cs[v]↔Reach g u v∧Reach g v u)
    (roots : List (Fin n)) (hlen : roots.length≤n)
    (u v : Fin n) (hu : isSeen (pass g (scatter g).1 false (some cs) roots) u)
    (hp : Reach g u v) (hback : Reach g v u) :
    isSeen (pass g (scatter g).1 false (some cs) roots) v := by
  induction hp with
  | same=>exact hu
  | @extend x y hpath ha ih=>
    have hyp : Reach g y u := hback
    have hx_y : Reach g x y := Reach.extend Reach.same ha
    have hy_x : Reach g y x := reach_trans hyp hpath
    have hx_u : Reach g x u := reach_trans hx_y hyp
    have hxy : cs[x]=cs[y] := (hex x y).2 ⟨hx_y,hy_x⟩
    obtain ⟨e,he⟩:=ha
    have hm : e∈(scatter g).1[x] := (scatter_exact g).1 x e |>.2 (by simp [source,he])
    have ht : target g false e=y := by simp [target,he]
    have hal : allowed (some cs) x (target g false e)=true := by
      simp [allowed,ht,hxy]
    have hv := restricted_seen_edge g (scatter g).1 false (some cs) roots hlen
      (scatter_degree g).1 x e hm (ih hx_u) hal
    simpa [ht] using hv

def componentRoots (cs : Vector (Fin n) n) : List (Fin n) :=
  (List.finRange n).filter (fun v=>decide (cs[v]=v))

theorem root_list_mem (cs : Vector (Fin n) n) (v : Fin n) :
    v∈componentRoots cs↔cs[v]=v := by
  simp [componentRoots]

theorem root_list_len (cs : Vector (Fin n) n) : (componentRoots cs).length≤n := by
  simpa [componentRoots] using List.length_filter_le (fun v : Fin n=>decide (cs[v]=v)) (List.finRange n)

theorem all_third_seen (g : Graph n m) (cs : Vector (Fin n) n)
    (hfix : ∀ v : Fin n,cs[cs[v]]=cs[v])
    (hex : ∀ u v : Fin n,cs[u]=cs[v]↔Reach g u v∧Reach g v u)
    (v : Fin n) :
    isSeen (pass g (scatter g).1 false (some cs) (componentRoots cs)) v := by
  have hr : cs[v]∈componentRoots cs := (root_list_mem _ _).2 (hfix v)
  have hu := pass_roots_seen g (scatter g).1 false (some cs) (componentRoots cs) cs[v]
    (root_list_len cs) (scatter_degree g).1 hr
  obtain ⟨hp,hback⟩ := (hex cs[v] v).1 (hfix v)
  exact forward_path_inside g cs hex _ (root_list_len cs) _ _ hu hp hback

end ThirdClosure116
