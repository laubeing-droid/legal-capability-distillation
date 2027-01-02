import Route4DfsAncestors116
namespace ThirdForest116
open Route4LinearSccCert116 Route4Kosaraju116 Route4DfsFuel116
open Route4DfsCoverage116 Route4DfsAncestors116

def RootFits (res : Option (Vector (Fin n) n)) (v r : Fin n) : Prop :=
  match res with
  | none=>True
  | some cs=>cs[v]=r

def Keeps (a b : Vector (Label n m) n) : Prop :=
  ∀ v : Fin n, a[v].seen=true→b[v]=a[v]

def EdgeParent (g : Graph n m) (rev : Bool) (labs : Vector (Label n m) n)
    (v r : Fin n) (k d : Nat) (e : Fin m) : Prop :=
  let u:=source g rev e
  target g rev e=v ∧ labs[u].seen=true ∧ labs[u].root=r ∧ labs[u].rank=k ∧ d=labs[u].depth+1

def GoodEntry (g : Graph n m) (rev : Bool) (res : Option (Vector (Fin n) n))
    (labs : Vector (Label n m) n) (v : Fin n) (rk : Option (Fin n×Nat))
    (edge : Option (Fin m)) (dep : Nat) : Prop :=
  match rk with
  | none=>edge=none ∧ dep=0 ∧ RootFits res v v
  | some (r,k)=>RootFits res v r ∧ ∃ e, edge=some e ∧ EdgeParent g rev labs v r k dep e

def GoodLabel (g : Graph n m) (rev : Bool) (res : Option (Vector (Fin n) n))
    (labs : Vector (Label n m) n) (v : Fin n) : Prop :=
  let l:=labs[v]
  RootFits res v l.root ∧
    ((l.root=v ∧ l.parent=none ∧ l.depth=0) ∨
      ∃ e, l.parent=some e ∧ EdgeParent g rev labs v l.root l.rank l.depth e)

theorem edge_parent_keep (g : Graph n m) (rev : Bool) (a b : Vector (Label n m) n)
    (h : Keeps a b) (v r : Fin n) (k d : Nat) (e : Fin m)
    (he : EdgeParent g rev a v r k d e) : EdgeParent g rev b v r k d e := by
  unfold EdgeParent at *
  dsimp only at *
  rw [h _ he.2.1]
  exact he

theorem entry_keep (g : Graph n m) (rev : Bool) (res : Option (Vector (Fin n) n))
    (a b : Vector (Label n m) n) (h : Keeps a b) (v : Fin n)
    (rk : Option (Fin n×Nat)) (edge : Option (Fin m)) (d : Nat)
    (he : GoodEntry g rev res a v rk edge d) : GoodEntry g rev res b v rk edge d := by
  cases rk with
  | none=>exact he
  | some p=>
    rcases p with ⟨r,k⟩
    obtain ⟨hf,e,hh, hp⟩:=he
    exact ⟨hf,e,hh,edge_parent_keep _ _ _ _ h _ _ _ _ _ hp⟩

theorem label_keep (g : Graph n m) (rev : Bool) (res : Option (Vector (Fin n) n))
    (a b : Vector (Label n m) n) (h : Keeps a b) (v : Fin n)
    (hv : a[v].seen=true) (hl : GoodLabel g rev res a v) : GoodLabel g rev res b v := by
  unfold GoodLabel at *
  dsimp only at *
  rw [h v hv]
  refine ⟨hl.1,?_⟩
  rcases hl.2 with e|⟨e,he,hp⟩
  · exact Or.inl e
  · exact Or.inr ⟨e,he,edge_parent_keep _ _ _ _ h _ _ _ _ _ hp⟩

theorem update_keep (a : Vector (Label n m) n) (v : Fin n) (l : Label n m)
    (h : a[v].seen=false) : Keeps a (a.set v.val l) := by
  intro u hu
  have hn : v.val≠u.val := by
    intro he
    have eq:=Fin.ext he
    subst u
    rw [h] at hu
    contradiction
  change (a.set v.val l)[u.val]=a[u.val]
  exact Vector.getElem_set_ne _ _ hn

theorem seen_update_split (a : Vector (Label n m) n) (v u : Fin n) (l : Label n m)
    (h : (a.set v.val l)[u].seen=true) : u=v ∨ a[u].seen=true := by
  by_cases he : v=u
  · exact Or.inl he.symm
  · right
    have hn : v.val≠u.val := fun q=>he (Fin.ext q)
    change (a.set v.val l)[u.val].seen=true at h
    rw [Vector.getElem_set_ne _ _ hn] at h
    exact h

theorem born_label (g : Graph n m) (rev : Bool) (res : Option (Vector (Fin n) n))
    (a : Vector (Label n m) n) (v : Fin n) (rk : Option (Fin n×Nat))
    (e : Option (Fin m)) (d tick : Nat)
    (hu : a[v].seen=false) (h : GoodEntry g rev res a v rk e d) :
    let p:=rk.getD (v,tick)
    let l : Label n m := ⟨true,p.1,p.2,e,d⟩
    GoodLabel g rev res (a.set v.val l) v := by
  cases rk with
  | none=>
    obtain ⟨he,hd,hf⟩:=h
    subst e;subst d
    simp [GoodLabel,hf]
  | some p=>
    rcases p with ⟨r,k⟩
    obtain ⟨hf,f,he,hp⟩:=h
    subst e
    have hk := update_keep a v ⟨true,r,k,some f,d⟩ hu
    have hp2:=edge_parent_keep _ _ _ _ hk _ _ _ _ _ hp
    simp [GoodLabel,hf,hp2]

theorem root_fit_step (res : Option (Vector (Fin n) n)) (u v r : Fin n)
    (hu : RootFits res u r) (ha : allowed res u v=true) : RootFits res v r := by
  cases res with
  | none=>trivial
  | some c=>
    change c[u]=r at hu
    have h : c[u]=c[v] := by simpa [allowed] using ha
    exact h.symm.trans hu

structure Forest (g : Graph n m) (adj : Adj n m) (rev : Bool)
    (res : Option (Vector (Fin n) n)) (s : State n m) : Prop where
  labels : ∀ v : Fin n, s.labels[v].seen=true→GoodLabel g rev res s.labels v
  enters : ∀ v rk e d, Task.enter v rk e d∈s.pending→GoodEntry g rev res s.labels v rk e d
  scansSeen : ∀ v es, Task.scan v es∈s.pending→s.labels[v].seen=true
  frames : soundFrames adj s

theorem initial_forest (g : Graph n m) (adj : Adj n m) (rev : Bool)
    (res : Option (Vector (Fin n) n)) (roots : List (Fin n))
    (h : ∀ v∈roots,RootFits res v v) : Forest g adj rev res (initial roots) := by
  constructor
  · intro v hv
    simp [initial] at hv
  · intro v rk e d hp
    obtain ⟨u,hu,he⟩:=List.mem_map.mp hp
    cases he
    exact ⟨rfl,rfl,h v hu⟩
  · intro v es hp
    obtain ⟨u,hu,he⟩:=List.mem_map.mp hp
    cases he
  · exact initial_frames adj roots

theorem step_forest (g : Graph n m) (adj : Adj n m) (rev : Bool)
    (res : Option (Vector (Fin n) n)) (hex : ArcExact g adj rev)
    (s : State n m) (h : Forest g adj rev res s) :
    Forest g adj rev res (step g adj rev res s) := by
  cases hp : s.pending with
  | nil=>simpa [step,hp] using h
  | cons t rest=>
    cases t with
    | enter v rk e d=>
      cases hv : s.labels[v].seen with
      | true=>
        simp only [step,hp,hv,if_true]
        constructor
        · exact h.labels
        · intro u r f dep hm; exact h.enters u r f dep (by rw [hp];exact List.mem_cons_of_mem _ hm)
        · intro u es hm;exact h.scansSeen u es (by rw [hp];exact List.mem_cons_of_mem _ hm)
        · intro u es hm f hf;exact h.frames u es (by rw [hp];exact List.mem_cons_of_mem _ hm) f hf
      | false=>
        let p := rk.getD (v,s.steps)
        let l : Label n m := ⟨true,p.1,p.2,e,d⟩
        let b := s.labels.set v.val l
        have hk : Keeps s.labels b := update_keep _ _ _ hv
        have hb : GoodLabel g rev res b v := born_label _ _ _ _ _ _ _ _ _ hv
          (h.enters v rk e d (by rw [hp];exact List.mem_cons_self))
        simp only [step,hp,hv,Bool.false_eq_true,if_false]
        change Forest g adj rev res {s with labels:=b,pending:=Task.scan v adj[v]::rest,steps:=s.steps+1}
        constructor
        · intro u hu
          rcases seen_update_split s.labels v u l hu with eq|old
          · subst u;exact hb
          · exact label_keep _ _ _ _ _ hk _ old (h.labels _ old)
        · intro u r f dep hm
          rcases List.mem_cons.mp hm with he|hm
          · cases he
          · exact entry_keep _ _ _ _ _ hk _ _ _ _ (h.enters u r f dep (by rw [hp];exact List.mem_cons_of_mem _ hm))
        · intro u es hm
          rcases List.mem_cons.mp hm with he|hm
          · cases he
            change (s.labels.set v.val l)[v.val].seen=true
            simp [l]
          · have ho := h.scansSeen u es (by rw [hp];exact List.mem_cons_of_mem _ hm)
            change b[u].seen=true
            rw [hk u ho]
            exact ho
        · intro u es hm f hf
          rcases List.mem_cons.mp hm with he|hm
          · cases he;exact hf
          · exact h.frames u es (by rw [hp];exact List.mem_cons_of_mem _ hm) f hf
    | scan v es=>
      cases es with
      | nil=>
        simp only [step,hp]
        constructor
        · exact h.labels
        · intro u r f dep hm;exact h.enters u r f dep (by rw [hp];exact List.mem_cons_of_mem _ hm)
        · intro u es hm;exact h.scansSeen u es (by rw [hp];exact List.mem_cons_of_mem _ hm)
        · intro u es hm f hf;exact h.frames u es (by rw [hp];exact List.mem_cons_of_mem _ hm) f hf
      | cons e es=>
        let w := target g rev e
        have hs : s.labels[v].seen=true := h.scansSeen v (e::es) (by rw [hp];exact List.mem_cons_self)
        have hf := h.frames v (e::es) (by rw [hp];exact List.mem_cons_self) e List.mem_cons_self
        have hsrc : source g rev e=v := (hex v e).mp hf
        have he : ∀ u r f dep, Task.enter u r f dep∈Task.scan v es::rest→GoodEntry g rev res s.labels u r f dep := by
          intro u r f dep hm
          rcases List.mem_cons.mp hm with eq|hm
          · cases eq
          · exact h.enters u r f dep (by rw [hp];exact List.mem_cons_of_mem _ hm)
        have hscan : ∀ u xs, Task.scan u xs∈Task.scan v es::rest→s.labels[u].seen=true := by
          intro u xs hm
          rcases List.mem_cons.mp hm with eq|hm
          · cases eq;exact hs
          · exact h.scansSeen u xs (by rw [hp];exact List.mem_cons_of_mem _ hm)
        have hframe : ∀ u xs, Task.scan u xs∈Task.scan v es::rest→∀ f∈xs,f∈adj[u] := by
          intro u xs hm f hmem
          rcases List.mem_cons.mp hm with eq|hm
          · cases eq;exact h.frames v (e::es) (by rw [hp];exact List.mem_cons_self) f (List.mem_cons_of_mem _ hmem)
          · exact h.frames u xs (by rw [hp];exact List.mem_cons_of_mem _ hm) f hmem
        have hnew : allowed res v w=true→GoodEntry g rev res s.labels w
            (some (s.labels[v].root,s.labels[v].rank)) (some e) (s.labels[v].depth+1) := by
          intro ha
          refine ⟨root_fit_step res v w _ (h.labels v hs).1 ha,e,rfl,?_⟩
          unfold EdgeParent
          dsimp only
          simp [hsrc,w]
          exact hs
        simp only [step,hp]
        change Forest g adj rev res {s with pending:=(if allowed res v w then Task.enter w (some (s.labels[v].root,s.labels[v].rank)) (some e) (s.labels[v].depth+1)::Task.scan v es::rest else Task.scan v es::rest),steps:=s.steps+1}
        split
        next ha=>
          constructor
          · exact h.labels
          · intro u r f dep hm
            rcases List.mem_cons.mp hm with eq|hm
            · cases eq;exact hnew ha
            · exact he u r f dep hm
          · intro u xs hm
            rcases List.mem_cons.mp hm with eq|hm
            · cases eq
            · exact hscan u xs hm
          · intro u xs hm f hmem
            rcases List.mem_cons.mp hm with eq|hm
            · cases eq
            · exact hframe u xs hm f hmem
        next=>
          exact ⟨h.labels,he,hscan,hframe⟩

theorem run_forest (g : Graph n m) (adj : Adj n m) (rev : Bool)
    (res : Option (Vector (Fin n) n)) (hex : ArcExact g adj rev)
    (fuel : Nat) (s : State n m) (h : Forest g adj rev res s) :
    Forest g adj rev res (run g adj rev res fuel s) := by
  induction fuel generalizing s with
  | zero=>exact h
  | succ fuel ih=>
    unfold run
    split
    · exact h
    · exact ih _ (step_forest _ _ _ _ hex _ h)

theorem pass_forest (g : Graph n m) (adj : Adj n m) (rev : Bool)
    (res : Option (Vector (Fin n) n)) (hex : ArcExact g adj rev)
    (roots : List (Fin n)) (h : ∀ v∈roots,RootFits res v v) :
    Forest g adj rev res (pass g adj rev res roots) :=
  run_forest _ _ _ _ hex _ _ (initial_forest _ _ _ _ _ h)

end ThirdForest116
