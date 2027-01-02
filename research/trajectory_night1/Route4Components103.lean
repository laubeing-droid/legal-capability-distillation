import Std

namespace Route4Components103
abbrev Vertex (n : Nat) := Fin n

structure Graph (n : Nat) where
  adj : Vector (List (Vertex n)) n
  roots : List (Vertex n)
  rootsUnique : roots.Nodup
  rootsCover : ∀ v : Vertex n, v ∈ roots
  rootsLength : roots.length = n
  arcCount : Nat
  arcCountExact : arcCount = (roots.map fun v => adj[v.val].length).sum
  undirected : ∀ u v : Vertex n, v ∈ adj[u.val] → u ∈ adj[v.val]

def seen (m : Vector Bool n) (v : Vertex n) : Bool := m[v.val]
def mark (m : Vector Bool n) (v : Vertex n) : Vector Bool n := m.set v.val true v.isLt

theorem seen_mark (m : Vector Bool n) (v x : Vertex n) :
    seen (mark m v) x = true ↔ x = v ∨ seen m x = true := by
  by_cases h : x = v
  · subst x; simp [seen,mark]
  · have hn : v.val ≠ x.val := by intro e; exact h (Fin.eq_of_val_eq e.symm)
    simp [seen,mark,Vector.getElem_set_ne,hn,h]

def nbr (g : Graph n) (v : Vertex n) : List (Vertex n) := g.adj[v.val]
def deg (g : Graph n) (v : Vertex n) : Nat := (nbr g v).length

def budget (g : Graph n) (m : Vector Bool n) : List (Vertex n) → Nat
  | [] => 0
  | v::vs => (if seen m v then 0 else deg g v) + budget g m vs

-- The adjacency size is computed once, never by each component search.
def makeGraph (adj : Vector (List (Vertex n)) n) (rs : List (Vertex n))
    (unique : rs.Nodup) (cover : ∀ v : Vertex n, v ∈ rs) (size : rs.length = n)
    (symm : ∀ u v : Vertex n, v ∈ adj[u.val] → u ∈ adj[v.val]) : Graph n :=
  ⟨adj,rs,unique,cover,size,(rs.map fun v => adj[v.val].length).sum,rfl,symm⟩

def edges (g : Graph n) : Nat := g.arcCount

theorem edges_exact (g : Graph n) : edges g = (g.roots.map (deg g)).sum := g.arcCountExact

theorem budget_upper (g : Graph n) (m : Vector Bool n) (vs : List (Vertex n)) :
    budget g m vs ≤ (vs.map (deg g)).sum := by
  induction vs with
  | nil => simp [budget]
  | cons v vs ih => simp [budget]; split <;> omega

theorem budget_absent (g : Graph n) (m : Vector Bool n) (v : Vertex n)
    (vs : List (Vertex n)) (h : v ∉ vs) :
    budget g (mark m v) vs = budget g m vs := by
  induction vs with
  | nil => rfl
  | cons x xs ih =>
    have ne : x ≠ v := by intro e; exact h (List.mem_cons.mpr (Or.inl e.symm))
    have ht : v ∉ xs := fun hv => h (List.mem_cons_of_mem _ hv)
    have he : seen (mark m v) x = seen m x := by
      have hn : v.val ≠ x.val := by intro e; exact ne (Fin.eq_of_val_eq e.symm)
      simp [seen,mark,Vector.getElem_set_ne,hn]
    simp [budget,he,ih ht]

theorem budget_mark (g : Graph n) (m : Vector Bool n) (v : Vertex n)
    (vs : List (Vertex n)) (hu : vs.Nodup) (hv : v ∈ vs) (hm : seen m v = false) :
    budget g m vs = budget g (mark m v) vs + deg g v := by
  induction vs with
  | nil => simp at hv
  | cons x xs ih =>
    have ⟨ha,ht⟩ := List.nodup_cons.mp hu
    rcases List.mem_cons.mp hv with he | hmemb
    · subst x
      have he' : seen (mark m v) v = true := (seen_mark _ _ _).mpr (Or.inl rfl)
      simp [budget,hm,he',budget_absent g m v xs ha]
      omega
    · have ne : x ≠ v := fun he => ha (he ▸ hmemb)
      have hn : v.val ≠ x.val := by intro e; exact ne (Fin.eq_of_val_eq e.symm)
      have he' : seen (mark m v) x = seen m x := by
        simp [seen,mark,Vector.getElem_set_ne,hn]
      simp [budget,he',ih ht hmemb]
      omega

inductive Reach (g : Graph n) (a : Vertex n) : Vertex n → Prop
  | refl : Reach g a a
  | step {u v} : Reach g a u → v ∈ nbr g u → Reach g a v

theorem reach_trans {g : Graph n} {a b c : Vertex n} (h : Reach g a b)
    (k : Reach g b c) : Reach g a c := by
  induction k with
  | refl => exact h
  | step _ e ih => exact Reach.step ih e

theorem reach_symm {g : Graph n} {a b : Vertex n} (h : Reach g a b) : Reach g b a := by
  induction h with
  | refl => exact Reach.refl
  | @step u v h e ih =>
    exact reach_trans (Reach.step Reach.refl (g.undirected u v e)) ih

def Closed (g : Graph n) (m : Vector Bool n) : Prop :=
  ∀ v, seen m v = true → ∀ w ∈ nbr g v, seen m w = true

theorem closed_reach {g : Graph n} {m : Vector Bool n} (hc : Closed g m)
    {a b : Vertex n} (ha : seen m a = true) (h : Reach g a b) : seen m b = true := by
  induction h with
  | refl => exact ha
  | step _ e ih => exact hc _ ih _ e

structure DFS (n : Nat) where
  marks : Vector Bool n
  stack : List (Vertex n)
  members : List (Vertex n)
  pops : Nat
  rows : Nat
  arcs : Nat

def step (g : Graph n) (s : DFS n) : DFS n :=
  match s.stack with
  | [] => s
  | v::rest =>
    if seen s.marks v then {s with stack := rest, pops := s.pops+1}
    else {s with marks := mark s.marks v, stack := nbr g v ++ rest, members := v::s.members, pops := s.pops+1, rows := s.rows+1, arcs := s.arcs+deg g v}

def potential (g : Graph n) (s : DFS n) : Nat :=
  s.stack.length + budget g s.marks g.roots

theorem step_accounts (g : Graph n) (s : DFS n) (h : s.stack ≠ []) :
    potential g s = potential g (step g s) + 1 ∧
    s.arcs + budget g s.marks g.roots = (step g s).arcs + budget g (step g s).marks g.roots ∧
    (step g s).pops = s.pops+1 ∧
    (step g s).rows + s.members.length = s.rows + (step g s).members.length := by
  cases he : s.stack with
  | nil => contradiction
  | cons v rest =>
    cases hv : seen s.marks v with
    | false =>
      have b := budget_mark g s.marks v g.roots g.rootsUnique (g.rootsCover v) hv
      simp [step,he,hv,potential,nbr,deg] at b ⊢
      omega
    | true => simp [step,he,hv,potential]; omega

structure Inv (g : Graph n) (old : Vector Bool n) (root : Vertex n) (s : DFS n) : Prop where
  exactSeen : ∀ v, seen s.marks v = true ↔ seen old v = true ∨ v ∈ s.members
  connected : ∀ v ∈ s.members, Reach g root v
  pending : ∀ v ∈ s.stack, Reach g root v
  frontier : ∀ v, seen s.marks v = true → ∀ w ∈ nbr g v,
      seen s.marks w = true ∨ w ∈ s.stack
  unique : s.members.Nodup
  disjoint : ∀ v ∈ s.members, seen old v = false
  rootPreserved : seen s.marks root = true ∨ root ∈ s.stack

def seed (m : Vector Bool n) (r : Vertex n) : DFS n := ⟨m,[r],[],0,0,0⟩

theorem seed_inv (g : Graph n) (m : Vector Bool n) (r : Vertex n) (hc : Closed g m) :
    Inv g m r (seed m r) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simp [seed]
  · simp [seed]
  · intro v hv; have e : v = r := by simpa [seed] using hv
    subst v; exact Reach.refl
  · intro v hv w hw; exact Or.inl (hc v hv w hw)
  · simp [seed]
  · simp [seed]
  · simp [seed]

theorem step_inv {g : Graph n} {old : Vector Bool n} {r : Vertex n} {s : DFS n}
    (h : Inv g old r s) : Inv g old r (step g s) := by
  cases he : s.stack with
  | nil => simpa [step,he] using h
  | cons v rest =>
    cases hv : seen s.marks v with
    | true =>
      have hs : step g s = {s with stack := rest, pops := s.pops+1} := by simp [step,he,hv]
      rw [hs]
      refine ⟨h.exactSeen,h.connected,?_,?_,h.unique,h.disjoint,?_⟩
      · intro w hw; apply h.pending; simp [he,hw]
      · intro u hu w hw
        rcases h.frontier u hu w hw with ht | hp
        · exact Or.inl ht
        · rw [he] at hp
          rcases List.mem_cons.mp hp with e | restmem
          · subst w; exact Or.inl hv
          · exact Or.inr restmem
      · rcases h.rootPreserved with hr | hr
        · exact Or.inl hr
        · rw [he] at hr
          rcases List.mem_cons.mp hr with e | hr
          · subst r; exact Or.inl hv
          · exact Or.inr hr
    | false =>
      have hs : step g s = {s with marks := mark s.marks v, stack := nbr g v ++ rest,members := v::s.members,pops := s.pops+1,rows := s.rows+1,arcs := s.arcs+deg g v} := by simp [step,he,hv]
      rw [hs]
      have hvReach : Reach g r v := h.pending v (by simp [he])
      have fresh : v ∉ s.members := by
        intro hm
        have hh := (h.exactSeen v).mpr (Or.inr hm)
        simp [hv] at hh
      have oldfalse : seen old v = false := by
        cases ho : seen old v
        · rfl
        · have hh := (h.exactSeen v).mpr (Or.inl ho)
          simp [hv] at hh
      refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
      · intro w; simp only [seen_mark,h.exactSeen,List.mem_cons]
        simp [or_comm,or_assoc]
      · intro w hw
        rcases List.mem_cons.mp hw with e | hm
        · subst w; exact hvReach
        · exact h.connected w hm
      · intro w hw
        rcases List.mem_append.mp hw with hn | hp
        · exact Reach.step hvReach hn
        · exact h.pending w (by simp [he,hp])
      · intro u hu w hw
        rcases (seen_mark _ _ _).mp hu with eq | oldseen
        · subst u; exact Or.inr (List.mem_append_left _ hw)
        · rcases h.frontier u oldseen w hw with ht | hp
          · exact Or.inl ((seen_mark _ _ _).mpr (Or.inr ht))
          · rw [he] at hp
            rcases List.mem_cons.mp hp with e | hr
            · exact Or.inl ((seen_mark _ _ _).mpr (Or.inl e))
            · exact Or.inr (List.mem_append_right _ hr)
      · exact List.nodup_cons.mpr ⟨fresh,h.unique⟩
      · intro w hw; rcases List.mem_cons.mp hw with e | hm
        · subst w; exact oldfalse
        · exact h.disjoint w hm
      · rcases h.rootPreserved with hr | hr
        · exact Or.inl ((seen_mark _ _ _).mpr (Or.inr hr))
        · rw [he] at hr
          rcases List.mem_cons.mp hr with eq | ht
          · exact Or.inl ((seen_mark _ _ _).mpr (Or.inl eq))
          · exact Or.inr (List.mem_append_right _ ht)

def walk (g : Graph n) : Nat → DFS n → DFS n
  | 0,s => s
  | f+1,s => if s.stack.isEmpty then s else walk g f (step g s)

theorem walk_inv {g : Graph n} {old : Vector Bool n} {r : Vertex n} {s : DFS n}
    (h : Inv g old r s) (f : Nat) : Inv g old r (walk g f s) := by
  induction f generalizing s with
  | zero => exact h
  | succ f ih =>
    unfold walk
    split
    · exact h
    · exact ih (step_inv h)

theorem walk_accounts (g : Graph n) (s : DFS n) (f : Nat) :
    potential g s + s.pops = potential g (walk g f s) + (walk g f s).pops ∧
    s.arcs + budget g s.marks g.roots =
      (walk g f s).arcs + budget g (walk g f s).marks g.roots ∧
    (walk g f s).rows + s.members.length = s.rows + (walk g f s).members.length := by
  induction f generalizing s with
  | zero => simp [walk]
  | succ f ih =>
    by_cases h : s.stack = []
    · simp [walk,h]
    · have hne : s.stack.isEmpty = false := by simpa using h
      have a := step_accounts g s h
      have b := ih (step g s)
      simp [walk,hne]
      omega

theorem walk_done (g : Graph n) (s : DFS n) (f : Nat) (h : potential g s ≤ f) :
    (walk g f s).stack = [] := by
  induction f generalizing s with
  | zero =>
    change s.stack = []
    have z : s.stack.length = 0 := by unfold potential at h; omega
    exact List.length_eq_zero_iff.mp z
  | succ f ih =>
    by_cases he : s.stack = []
    · simp [walk,he]
    · have hn : s.stack.isEmpty = false := by simpa using he
      have a := (step_accounts g s he).1
      simp [walk,hn]
      apply ih
      omega

def explore (g : Graph n) (m : Vector Bool n) (r : Vertex n) : DFS n :=
  walk g (1+edges g) (seed m r)

theorem explore_done (g : Graph n) (m : Vector Bool n) (r : Vertex n) :
    (explore g m r).stack = [] := by
  apply walk_done
  simp [potential,seed]
  rw [edges_exact]
  have h := budget_upper g m g.roots
  omega

theorem explore_inv (g : Graph n) (m : Vector Bool n) (r : Vertex n) (hc : Closed g m) :
    Inv g m r (explore g m r) := walk_inv (seed_inv g m r hc) _

theorem explore_closed (g : Graph n) (m : Vector Bool n) (r : Vertex n) (hc : Closed g m) :
    Closed g (explore g m r).marks := by
  intro v hv w hw
  have h := (explore_inv g m r hc).frontier v hv w hw
  simpa [explore_done g m r] using h

theorem explore_exact (g : Graph n) (m : Vector Bool n) (r : Vertex n)
    (hc : Closed g m) (fresh : seen m r = false) (v : Vertex n) :
    v ∈ (explore g m r).members ↔ Reach g r v := by
  have h := explore_inv g m r hc
  constructor
  · exact h.connected v
  · intro hr
    have rr := h.rootPreserved
    rw [explore_done g m r] at rr
    have rootseen : seen (explore g m r).marks r = true := by simpa using rr
    have hseen := closed_reach (explore_closed g m r hc) rootseen hr
    rcases (h.exactSeen v).mp hseen with oldseen | member
    · have bad := closed_reach hc oldseen (reach_symm hr)
      simp [fresh] at bad
    · exact member

theorem explore_accounts (g : Graph n) (m : Vector Bool n) (r : Vertex n) :
    (explore g m r).pops = 1+(explore g m r).arcs ∧
    (explore g m r).arcs + budget g (explore g m r).marks g.roots = budget g m g.roots ∧
    (explore g m r).rows = (explore g m r).members.length := by
  have h := walk_accounts g (seed m r) (1+edges g)
  change potential g (seed m r) + (seed m r).pops =
    potential g (explore g m r) + (explore g m r).pops ∧ _ ∧ _ at h
  change _ ∧ (seed m r).arcs + budget g (seed m r).marks g.roots =
    (explore g m r).arcs + budget g (explore g m r).marks g.roots ∧
    (explore g m r).rows + (seed m r).members.length = (seed m r).rows + (explore g m r).members.length at h
  simp [potential,seed,explore_done g m r] at h
  omega

structure Result (n : Nat) where
  marks : Vector Bool n
  components : List (List (Vertex n))
  rootsStarted : Nat
  pops : Nat
  rows : Nat
  arcs : Nat

def initial (n : Nat) : Result n := ⟨Vector.replicate n false,[],0,0,0,0⟩

def runRoot (g : Graph n) (s : Result n) (r : Vertex n) : Result n :=
  if seen s.marks r then s
  else
    let d := explore g s.marks r
    ⟨d.marks,d.members::s.components,s.rootsStarted+1,s.pops+d.pops,s.rows+d.rows,s.arcs+d.arcs⟩

def scan (g : Graph n) (rs : List (Vertex n)) (s : Result n) : Result n :=
  rs.foldl (runRoot g) s

def solve (g : Graph n) : Result n := scan g g.roots (initial n)

def Disjoint (a b : List (Vertex n)) : Prop := ∀ v ∈ a, v ∉ b

structure Good (g : Graph n) (s : Result n) : Prop where
  closed : Closed g s.marks
  complete : ∀ v, seen s.marks v = true ↔ ∃ c ∈ s.components, v ∈ c
  actual : ∀ c ∈ s.components, c.Nodup ∧ ∃ r ∈ c, ∀ v, v ∈ c ↔ Reach g r v
  separated : s.components.Pairwise Disjoint

theorem initial_good (g : Graph n) : Good g (initial n) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro v hv; simp [initial,seen] at hv
  · simp [initial,seen]
  · simp [initial]
  · simp [initial]

theorem runRoot_good {g : Graph n} {s : Result n} (h : Good g s) (r : Vertex n) :
    Good g (runRoot g s r) := by
  cases hv : seen s.marks r with
  | true => simpa [runRoot,hv] using h
  | false =>
    let d := explore g s.marks r
    have hd : Inv g s.marks r d := explore_inv g s.marks r h.closed
    have he (v : Vertex n) : v ∈ d.members ↔ Reach g r v := explore_exact g s.marks r h.closed hv v
    have hr : r ∈ d.members := (he r).mpr Reach.refl
    simp only [runRoot,hv,Bool.false_eq_true,if_false]
    refine ⟨explore_closed g s.marks r h.closed,?_,?_,?_⟩
    · intro v
      change seen d.marks v = true ↔ ∃ c ∈ d.members::s.components, v ∈ c
      rw [hd.exactSeen,h.complete]
      simp only [List.mem_cons]
      constructor
      · intro hh
        rcases hh with ⟨c,hc,m⟩ | m
        · exact ⟨c,Or.inr hc,m⟩
        · exact ⟨d.members,Or.inl rfl,m⟩
      · rintro ⟨c,hc,m⟩
        rcases hc with e | hc
        · exact Or.inr (e ▸ m)
        · exact Or.inl ⟨c,hc,m⟩
    · intro c hc
      change c ∈ d.members::s.components at hc
      rcases List.mem_cons.mp hc with e | hm
      · subst c; exact ⟨hd.unique,r,hr,he⟩
      · exact h.actual c hm
    · change (d.members::s.components).Pairwise Disjoint
      apply List.pairwise_cons.mpr
      refine ⟨?_,h.separated⟩
      intro c hc v hm hmem
      have old := (h.complete v).mpr ⟨c,hc,hmem⟩
      have new := hd.disjoint v hm
      simp [new] at old

theorem runRoot_preserves (g : Graph n) (s : Result n) (r v : Vertex n)
    (h : Good g s) (hv : seen s.marks v = true) :
    seen (runRoot g s r).marks v = true := by
  cases hr : seen s.marks r with
  | true => simpa [runRoot,hr] using hv
  | false =>
    simp only [runRoot,hr,Bool.false_eq_true,if_false]
    exact (explore_inv g s.marks r h.closed).exactSeen v |>.mpr (Or.inl hv)

theorem runRoot_marks (g : Graph n) (s : Result n) (r : Vertex n) (h : Good g s) :
    seen (runRoot g s r).marks r = true := by
  cases hr : seen s.marks r with
  | true => simp [runRoot,hr]
  | false =>
    simp only [runRoot,hr,Bool.false_eq_true,if_false]
    have hd := (explore_inv g s.marks r h.closed).rootPreserved
    simpa [explore_done g s.marks r] using hd

theorem scan_good (g : Graph n) (rs : List (Vertex n)) (s : Result n) (h : Good g s) :
    Good g (scan g rs s) := by
  induction rs generalizing s with
  | nil => exact h
  | cons v vs ih => exact ih (runRoot g s v) (runRoot_good h v)

theorem scan_covers (g : Graph n) (rs : List (Vertex n)) (s : Result n) (h : Good g s)
    (v : Vertex n) (hv : seen s.marks v = true ∨ v ∈ rs) :
    seen (scan g rs s).marks v = true := by
  induction rs generalizing s with
  | nil => simp [scan] at hv ⊢; exact hv
  | cons r rs ih =>
    apply ih (runRoot g s r) (runRoot_good h r)
    rcases hv with old | mem
    · exact Or.inl (runRoot_preserves g s r v h old)
    · rcases List.mem_cons.mp mem with eq | rest
      · subst v; exact Or.inl (runRoot_marks g s r h)
      · exact Or.inr rest

theorem solve_components (g : Graph n) :
    (∀ v, ∃ c ∈ (solve g).components, v ∈ c) ∧
    (∀ c ∈ (solve g).components, c.Nodup ∧ ∃ r ∈ c, ∀ v, v ∈ c ↔ Reach g r v) ∧
    (solve g).components.Pairwise Disjoint := by
  have h := scan_good g g.roots (initial n) (initial_good g)
  refine ⟨?_,h.actual,h.separated⟩
  intro v
  exact (h.complete v).mp (scan_covers g g.roots (initial n) (initial_good g) v (Or.inr (g.rootsCover v)))

theorem runRoot_accounts (g : Graph n) (s : Result n) (r : Vertex n) :
    (runRoot g s r).arcs + budget g (runRoot g s r).marks g.roots =
      s.arcs + budget g s.marks g.roots ∧
    (runRoot g s r).pops + s.rootsStarted + s.arcs =
      s.pops + (runRoot g s r).rootsStarted + (runRoot g s r).arcs ∧
    (runRoot g s r).rootsStarted ≤ s.rootsStarted+1 := by
  cases h : seen s.marks r with
  | true => simp [runRoot,h]
  | false =>
    have he := explore_accounts g s.marks r
    simp [runRoot,h]
    omega

theorem scan_accounts (g : Graph n) (rs : List (Vertex n)) (s : Result n) :
    (scan g rs s).arcs + budget g (scan g rs s).marks g.roots =
      s.arcs + budget g s.marks g.roots ∧
    (scan g rs s).pops + s.rootsStarted + s.arcs =
      s.pops + (scan g rs s).rootsStarted + (scan g rs s).arcs ∧
    (scan g rs s).rootsStarted ≤ s.rootsStarted+rs.length := by
  induction rs generalizing s with
  | nil => simp [scan]
  | cons r rs ih =>
    have h := ih (runRoot g s r)
    have hh := runRoot_accounts g s r
    simp only [scan,List.foldl_cons,List.length_cons] at h ⊢
    omega

theorem solve_cost (g : Graph n) :
    (solve g).arcs ≤ edges g ∧
    (solve g).pops ≤ n+edges g ∧
    n + (solve g).pops + 2*(solve g).arcs ≤ 2*n + 3*edges g := by
  have h : (solve g).arcs + budget g (solve g).marks g.roots =
      budget g (initial n).marks g.roots ∧
      (solve g).pops = (solve g).rootsStarted + (solve g).arcs ∧
      (solve g).rootsStarted ≤ n := by
    have h := scan_accounts g g.roots (initial n)
    simpa [solve,initial,g.rootsLength] using h
  have b : budget g (initial n).marks g.roots ≤ edges g := by
    rw [edges_exact]
    exact budget_upper g _ _
  omega

-- Charging setup once adds one vertex read per row and one read per
-- adjacency slot; the actual traversal has two slot passes per expanded row
-- (length/counter and stack append), root checks and stack pops.
theorem setup_and_traversal_cost (g : Graph n) :
    (n+edges g) + (n+(solve g).pops+2*(solve g).arcs) ≤ 3*n+4*edges g := by
  have h := (solve_cost g).2.2
  omega

theorem step_row_charge (g : Graph n) (s : DFS n) :
    (step g s).rows + s.pops ≤ s.rows + (step g s).pops := by
  cases h : s.stack with
  | nil => simp [step,h]
  | cons v rest =>
    cases hv : seen s.marks v <;> simp [step,h,hv] <;> omega

theorem walk_row_charge (g : Graph n) (s : DFS n) (f : Nat) :
    (walk g f s).rows + s.pops ≤ s.rows + (walk g f s).pops := by
  induction f generalizing s with
  | zero => simp [walk]
  | succ f ih =>
    by_cases h : s.stack = []
    · simp [walk,h]
    · have hn : s.stack.isEmpty = false := by simpa using h
      have a := step_row_charge g s
      have b := ih (step g s)
      simp [walk,hn]
      omega

theorem explore_row_charge (g : Graph n) (m : Vector Bool n) (r : Vertex n) :
    (explore g m r).rows ≤ (explore g m r).pops := by
  simpa [explore,seed] using walk_row_charge g (seed m r) (1+edges g)

theorem runRoot_row_charge (g : Graph n) (s : Result n) (r : Vertex n) :
    (runRoot g s r).rows + s.pops ≤ s.rows + (runRoot g s r).pops := by
  cases h : seen s.marks r with
  | true => simp [runRoot,h]
  | false =>
    have a := explore_row_charge g s.marks r
    simp [runRoot,h]
    omega

theorem scan_row_charge (g : Graph n) (rs : List (Vertex n)) (s : Result n) :
    (scan g rs s).rows + s.pops ≤ s.rows + (scan g rs s).pops := by
  induction rs generalizing s with
  | nil => simp [scan]
  | cons r rs ih =>
    have a := runRoot_row_charge g s r
    have b := ih (runRoot g s r)
    simp only [scan,List.foldl_cons] at b ⊢
    omega

theorem solve_row_charge (g : Graph n) : (solve g).rows ≤ (solve g).pops := by
  simpa [solve,initial] using scan_row_charge g g.roots (initial n)

-- A conservative count includes root-order checks, each stack/marker
-- operation (pop + marker read), each successful mark/write and two row
-- lookups, two adjacency-slot traversals and the one-time setup passes.
theorem full_linear_charge (g : Graph n) :
    (2*n+edges g) + n + 2*(solve g).pops +
        3*(solve g).rows + 2*(solve g).arcs ≤ 8*n+8*edges g := by
  have a := solve_cost g
  have b := solve_row_charge g
  omega

-- Duplicate adjacency slots, a self-loop, isolated and non-isolated vertices.
def demoAdj : Vector (List (Vertex 4)) 4 := #v[[1,1],[0],[2],[]]
def demo : Graph 4 :=
  makeGraph demoAdj [0,1,2,3] (by decide) (by decide) (by decide) (by decide)

theorem demo_components :
    (solve demo).components = [[3],[2],[1,0]] ∧
    (solve demo).rows = 4 ∧ (solve demo).arcs = 4 ∧
    (solve demo).pops = 7 ∧ (solve demo).rootsStarted = 3 := by decide

end Route4Components103
