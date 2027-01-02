import Std
import Route4DfsCoverage116

namespace Route4DfsAncestors116
open Route4LinearSccCert116 Route4Kosaraju116 Route4DfsFuel116 Route4DfsCoverage116

def source (g : Graph n m) (rev : Bool) (e : Fin m) : Fin n :=
  if rev then g.edges[e].2 else g.edges[e].1

def target (g : Graph n m) (rev : Bool) (e : Fin m) : Fin n :=
  if rev then g.edges[e].1 else g.edges[e].2

def ArcExact (g : Graph n m) (adj : Adj n m) (rev : Bool) : Prop :=
  ∀ u e, e ∈ adj[u] ↔ source g rev e = u

private theorem scatterOne (adj : Adj n m) (u v : Fin n) (e f : Fin m) :
    f ∈ (adj.set u.val (e::adj[u]))[v] ↔
      f ∈ adj[v] ∨ (f=e ∧ u=v) := by
  by_cases he : u=v
  · subst v
    change f ∈ (adj.set u.val (e::adj[u]))[u.val] ↔ _
    rw [Vector.getElem_set_self]
    simp [or_comm]
  · have hne : u.val ≠ v.val := fun h => he (Fin.ext h)
    change f ∈ (adj.set u.val (e::adj[u]))[v.val] ↔ _
    rw [Vector.getElem_set_ne _ _ hne]
    simp [he]

theorem fold_membership (g : Graph n m) (ids : List (Fin m)) (p : Adj n m × Adj n m)
    (u : Fin n) (e : Fin m) :
    (e ∈ (ids.foldl (edgeStep g) p).1[u] ↔ e ∈ p.1[u] ∨ (e∈ids ∧ source g false e=u)) ∧
    (e ∈ (ids.foldl (edgeStep g) p).2[u] ↔ e ∈ p.2[u] ∨ (e∈ids ∧ source g true e=u)) := by
  induction ids generalizing p with
  | nil => simp
  | cons f fs ih =>
    have h := ih (edgeStep g p f)
    simp only [List.foldl_cons,List.mem_cons]
    constructor
    · rw [h.1]
      change ((e ∈ (p.1.set (g.edges[f].1.val) (f::p.1[g.edges[f].1]))[u]) ∨ (e∈fs ∧ source g false e=u)) ↔ _
      rw [scatterOne]
      simp only [source,if_false,Bool.false_eq_true]
      grind
    · rw [h.2]
      change ((e ∈ (p.2.set (g.edges[f].2.val) (f::p.2[g.edges[f].2]))[u]) ∨ (e∈fs ∧ source g true e=u)) ↔ _
      rw [scatterOne]
      simp only [source,if_true]
      grind

theorem scatter_exact (g : Graph n m) :
    ArcExact g (scatter g).1 false ∧ ArcExact g (scatter g).2 true := by
  constructor <;> intro u e
  · have h := (fold_membership g (List.finRange m) (Vector.replicate n [],Vector.replicate n []) u e).1
    simpa [scatter,edgeStep,List.mem_finRange] using h
  · have h := (fold_membership g (List.finRange m) (Vector.replicate n [],Vector.replicate n []) u e).2
    simpa [scatter,edgeStep,List.mem_finRange] using h

def OReach (g : Graph n m) (rev : Bool) (u v : Fin n) : Prop :=
  if rev then Reach g v u else Reach g u v

theorem oriented_self (g : Graph n m) (rev : Bool) (u : Fin n) : OReach g rev u u := by
  cases rev <;> exact Reach.same

theorem oriented_trans {g : Graph n m} {rev : Bool} {u v z : Fin n}
    (h : OReach g rev u v) (h2 : OReach g rev v z) : OReach g rev u z := by
  cases rev
  · exact reach_trans h h2
  · exact reach_trans h2 h

theorem oriented_edge {g : Graph n m} {adj : Adj n m} {rev : Bool}
    (h : ArcExact g adj rev) (u : Fin n) (e : Fin m) (he : e∈adj[u]) :
    OReach g rev u (target g rev e) := by
  have eq := (h u e).mp he
  subst u
  cases rev
  · exact Reach.extend Reach.same ⟨e,Prod.eta _⟩
  · exact Reach.extend Reach.same ⟨e,Prod.eta _⟩

def scans : List (Task n m) → List (Fin n)
  | [] => []
  | Task.enter .. :: rest => scans rest
  | Task.scan u _ :: rest => u::scans rest

def wellStack (g : Graph n m) (rev : Bool) : List (Task n m) → Prop
  | [] => True
  | Task.enter u _ _ _ :: rest =>
    (∀ v ∈ scans rest, OReach g rev v u) ∧ wellStack g rev rest
  | Task.scan u _ :: rest =>
    (∀ v ∈ scans rest, OReach g rev v u) ∧ wellStack g rev rest

def soundFrames (adj : Adj n m) (s : State n m) : Prop :=
  ∀ u es, Task.scan u es ∈ s.pending → ∀ e ∈ es, e∈adj[u]

theorem initial_well (g : Graph n m) (rev : Bool) (roots : List (Fin n)) :
    wellStack g rev (initial (m:=m) roots).pending := by
  have hnil : scans (roots.map (fun v => Task.enter (m:=m) v none none 0))=[] := by
    induction roots with
    | nil => rfl
    | cons v rest ih => exact ih
  induction roots with
  | nil => trivial
  | cons u rest ih =>
    change (∀ v ∈ scans ((initial (m:=m) rest).pending), OReach g rev v u) ∧ _ 
    change scans ((initial (m:=m) rest).pending)=[] at hnil
    exact ⟨by simp [hnil],ih hnil⟩

theorem initial_frames (adj : Adj n m) (roots : List (Fin n)) :
    soundFrames adj (initial roots) := by
  intro u es hm e he
  obtain ⟨v,_,eq⟩ := List.mem_map.mp hm
  cases eq

theorem step_frames (g : Graph n m) (adj : Adj n m) (rev : Bool)
    (s : State n m) (h : soundFrames adj s) :
    soundFrames adj (step g adj rev none s) := by
  intro u es hm e he
  unfold step at hm
  split at hm
  · exact h u es hm e he
  · rename_i v existing edge dep rest hp
    split at hm
    · exact h u es (by rw [hp]; exact List.mem_cons_of_mem _ hm) e he
    · rw [List.mem_cons] at hm
      rcases hm with eq | hm
      · cases eq; exact he
      · exact h u es (by rw [hp]; exact List.mem_cons_of_mem _ hm) e he
  · rename_i v rest hp
    exact h u es (by rw [hp]; exact List.mem_cons_of_mem _ hm) e he
  · rename_i v f fs rest hp
    change Task.scan u es ∈ Task.enter (target g rev f) _ _ _ :: Task.scan v fs :: rest at hm
    rw [List.mem_cons,List.mem_cons] at hm
    rcases hm with hbad | eq | hm
    · cases hbad
    · cases eq; exact h u (f::es) (by rw [hp]; exact List.mem_cons_self) e (List.mem_cons_of_mem _ he)
    · exact h u es (by rw [hp]; exact List.mem_cons_of_mem _ hm) e he

theorem step_well (g : Graph n m) (adj : Adj n m) (rev : Bool)
    (ex : ArcExact g adj rev) (s : State n m)
    (h : wellStack g rev s.pending) (hf : soundFrames adj s) :
    wellStack g rev (step g adj rev none s).pending := by
  unfold step
  split
  · exact h
  · rename_i u existing edge dep rest hp
    rw [hp] at h
    split
    · exact h.2
    · exact h
  · rename_i u rest hp
    rw [hp] at h
    exact h.2
  · rename_i u e es rest hp
    rw [hp] at h
    have he : e∈adj[u] := hf u (e::es) (by rw [hp];exact List.mem_cons_self) e List.mem_cons_self
    have ha := oriented_edge ex u e he
    change (∀ v ∈ u::scans rest, OReach g rev v (target g rev e)) ∧
      ((∀ v ∈ scans rest, OReach g rev v u) ∧ wellStack g rev rest)
    refine ⟨?_,h⟩
    intro v hv
    rcases List.mem_cons.mp hv with eq | hv
    · subst v; exact ha
    · exact oriented_trans (h.1 v hv) ha

def topEnter (s : State n m) (v : Fin n) : Prop :=
  ∃ r e d rest, s.pending = Task.enter v r e d :: rest

def seenOrTop (s : State n m) (v : Fin n) : Prop :=
  isSeen s v ∨ topEnter s v

theorem step_top_seen (g : Graph n m) (adj : Adj n m) (rev : Bool)
    (s : State n m) (v : Fin n) (h : seenOrTop s v) :
    isSeen (step g adj rev none s) v := by
  rcases h with h | ⟨r,e,d,rest,hp⟩
  · exact step_seen_mono g adj rev none s v h
  · simp only [step,hp]
    split
    · assumption
    · change (s.labels.set v.val _)[v.val].seen=true
      simp

def edgeInv (g : Graph n m) (adj : Adj n m) (rev : Bool) (s : State n m) : Prop :=
  (∀ u es, Task.scan u es ∈ s.pending →
    ∀ e∈adj[u], e ∉ es → seenOrTop s (target g rev e)) ∧
  (∀ u∈s.finish, ∀ e∈adj[u], isSeen s (target g rev e))

theorem initial_edgeInv (g : Graph n m) (adj : Adj n m) (rev : Bool) (roots : List (Fin n)) :
    edgeInv g adj rev (initial roots) := by
  constructor
  · intro u es hm e he hnot
    obtain ⟨v,_,eq⟩ := List.mem_map.mp hm
    cases eq
  · simp [initial]

theorem step_edgeInv (g : Graph n m) (adj : Adj n m) (rev : Bool)
    (s : State n m) (h : edgeInv g adj rev s) :
    edgeInv g adj rev (step g adj rev none s) := by
  have carried : ∀ u es, Task.scan u es ∈ s.pending →
      ∀ e∈adj[u], e∉es → isSeen (step g adj rev none s) (target g rev e) :=
    fun u es hu e he hn => step_top_seen g adj rev s _ (h.1 u es hu e he hn)
  have oldFinish : ∀ u∈s.finish, ∀ e∈adj[u], isSeen (step g adj rev none s) (target g rev e) :=
    fun u hu e he => step_seen_mono g adj rev none s _ (h.2 u hu e he)
  constructor
  · intro u es hm e he hnot
    unfold step at hm
    split at hm
    · exact Or.inl (carried u es hm e he hnot)
    · rename_i v existing edge dep rest hp
      split at hm
      · exact Or.inl (carried u es (by rw [hp];exact List.mem_cons_of_mem _ hm) e he hnot)
      · rw [List.mem_cons] at hm
        rcases hm with eq | hm
        · cases eq; exact False.elim (hnot he)
        · exact Or.inl (carried u es (by rw [hp];exact List.mem_cons_of_mem _ hm) e he hnot)
    · rename_i v rest hp
      exact Or.inl (carried u es (by rw [hp];exact List.mem_cons_of_mem _ hm) e he hnot)
    · rename_i v f fs rest hp
      change Task.scan u es ∈ Task.enter (target g rev f) _ _ _ :: Task.scan v fs :: rest at hm
      rw [List.mem_cons,List.mem_cons] at hm
      rcases hm with hbad | eq | hm
      · cases hbad
      · cases eq
        by_cases ef : e=f
        · subst e
          right
          refine ⟨some (s.labels[u].root,s.labels[u].rank),some f,s.labels[u].depth+1,Task.scan u es::rest,?_⟩
          simp [step,hp,allowed,target]
        · have hn : e∉f::es := by simp [ef,hnot]
          exact Or.inl (carried u (f::es) (by rw [hp];exact List.mem_cons_self) e he hn)
      · exact Or.inl (carried u es (by rw [hp];exact List.mem_cons_of_mem _ hm) e he hnot)
  · intro u hm e he
    unfold step at hm
    split at hm
    · exact oldFinish u hm e he
    · split at hm <;> exact oldFinish u hm e he
    · rename_i v rest hp
      rcases List.mem_cons.mp hm with eq | hm
      · subst v; exact carried u [] (by rw [hp];exact List.mem_cons_self) e he (by simp)
      · exact oldFinish u hm e he
    · exact oldFinish u hm e he

end Route4DfsAncestors116
