import ReplayRows127

namespace LocalReplay127
open RuleEdges29 SignedQueue26 ChangeWalk127 ReplayRows127
variable {n : Nat}

abbrev Counter (n : Nat) := Vector Nat n

def view (k : Fin n → Bool) (r : Counter n) : State n := fun i => if k i then 1 else r[i.val]

def seedCounters (t : Net n) : List (Fin n) → Counter n → Counter n
  | [],r => r
  | i::is,r => seedCounters t is (r.set i.val (t.need i+1) i.isLt)

private theorem set_at (r : Counter n) (i j : Fin n) (v : Nat) :
    (r.set i.val v i.isLt)[j.val] = if i=j then v else r[j.val] := by
  rw [Vector.getElem_set]
  by_cases e : i=j
  · subst j; simp
  · have ne : i.val ≠ j.val := fun h => e (Fin.ext h)
    simp [ne,e]

theorem initialize_get (t : Net n) (xs : List (Fin n)) (r : Counter n) (j : Fin n) :
    (seedCounters t xs r)[j.val] = if j∈xs then t.need j+1 else r[j.val] := by
  induction xs generalizing r with
  | nil => simp [seedCounters]
  | cons i xs ih =>
    rw [seedCounters,ih,set_at]
    by_cases m : j∈xs
    · simp [m]
    · by_cases e : i=j
      · subst j; simp [m]
      · simp [m,e,Ne.symm e]

def lowerVec (r : Counter n) (i : Fin n) := r.set i.val (r[i.val]-1) i.isLt

theorem lower_view (k : Fin n → Bool) (r : Counter n) (i : Fin n) (h : k i=false) :
    view k (lowerVec r i)=lower (view k r) i := by
  funext j
  unfold view lower lowerVec
  rw [set_at]
  by_cases e : i=j
  · subst j; simp [h]
  · simp [e,Ne.symm e]

-- The exact existing signed-message queue transition, with direct-address counters.
-- Number of actual pops is returned; stack append traverses emitted fan cells only.
def runVec (g : Net n) : Nat → Counter n → List (Fin n) → Counter n × Nat
  | 0,r,_ => (r,0)
  | _+1,r,[] => (r,0)
  | fuel+1,r,i::q =>
    let out := if r[i.val]=1 then g.fan i else []
    let t := runVec g fuel (lowerVec r i) (out++q)
    (t.1,t.2+1)

theorem run_equiv (g : Net n) (k : Fin n → Bool) (fuel : Nat)
    (r : Counter n) (q : List (Fin n))
    (fanClosed : ∀ i, k i=false → ∀ j∈g.fan i, k j=false)
    (qClosed : ∀ i∈q, k i=false) :
    let z := runVec g fuel r q
    (view k z.1,z.2)=run g fuel (view k r) q := by
  induction fuel generalizing r q with
  | zero => rfl
  | succ f ih =>
    cases q with
    | nil => rfl
    | cons i q =>
      have ki : k i=false := qClosed i (by simp)
      have closed : ∀ j∈(if r[i.val]=1 then g.fan i else [])++q, k j=false := by
        intro j m
        rw [List.mem_append] at m
        rcases m with m|m
        · split at m
          · exact fanClosed i ki j m
          · simp at m
        · exact qClosed j (by simp [m])
      have step := ih (lowerVec r i) ((if r[i.val]=1 then g.fan i else [])++q) closed
      simp only [runVec,run]
      rw [← lower_view k r i ki]
      have same : burst g (view k r) i = (if r[i.val]=1 then g.fan i else []) := by
        simp [burst,view,ki]
      rw [same]
      exact congrArg (fun pair : State n × Nat => (pair.1,pair.2+1)) step

theorem initial_good (b : Rows n) (k : Fin n→Bool) (old : State n)
    (xs : List (Fin n)) (r : Counter n) (nd : xs.Nodup)
    (work : ∀ i, i∈xs ↔ k i=false) :
    Good (localNet b k old) (view k (seedCounters (localNet b k old) xs r)) xs := by
  let t := localNet b k old
  let z := view k (seedCounters t xs r)
  have value (i : Fin n) : z i=t.need i+xs.count i := by
    rw [nd.count]
    dsimp [z,view]
    rw [initialize_get]
    cases ki : k i
    · simp [ki,(work i).mpr ki]
    · have m : i∉xs := by
        intro h; have e := (work i).mp h; simp [ki] at e
      simp [ki,m,t,localNet]
  have pos (i : Fin n) : z i≠0 := by
    rw [value,nd.count]
    cases ki : k i
    · simp [(work i).mpr ki]
    · simp [t,localNet,ki]
  constructor
  · intro j
    have v : votes t z j=0 := by
      unfold votes paid sum
      induction List.finRange n with
      | nil => rfl
      | cons i is ih => rw [List.map_cons,List.sum_cons,ih]; simp [pos]
    change z j=t.need j+xs.count j-votes t z j
    rw [value,v,Nat.sub_zero]
  · intro x _ j hj
    exact False.elim (pos j hj)

private theorem sumPerm (f : Fin n→Nat) {xs ys : List (Fin n)} (p : xs.Perm ys) :
    sum f xs=sum f ys := by
  induction p with
  | nil => rfl
  | cons i _ ih => simp [sum] at ih ⊢; omega
  | swap i j l => simp [sum]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

private theorem finND (n : Nat) : (List.finRange n).Nodup := by
  simp [List.Nodup,List.pairwise_iff_getElem]
  grind

private theorem workPerm (xs : List (Fin n)) (k : Fin n→Bool) (nd : xs.Nodup)
    (work : ∀ i, i∈xs ↔ k i=false) :
    xs.Perm ((List.finRange n).filter (fun i => !k i)) := by
  have nd2 : ((List.finRange n).filter (fun i => !k i)).Nodup :=
    List.Pairwise.filter _ (finND n)
  apply List.perm_iff_count.mpr
  intro i
  rw [nd.count,nd2.count]
  simp [work i]

private theorem splitSum (f : Fin n→Nat) (k : Fin n→Bool) (xs : List (Fin n)) :
    sum (fun i => if k i then 0 else f i) xs = sum f (xs.filter (fun i => !k i)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => cases t : k i <;> simp [sum,t] at ih ⊢ <;> omega

theorem local_edges (b : Rows n) (k : Fin n→Bool) (old : State n)
    (xs : List (Fin n)) (nd : xs.Nodup) (work : ∀ i, i∈xs ↔ k i=false) :
    edges (localNet b k old) = sum (fun i => ((net b).fan i).length) xs := by
  unfold edges
  have e : (fun j => ((localNet b k old).fan j).length) =
      (fun j => if k j then 0 else ((net b).fan j).length) := by
    funext j; cases h : k j <;> simp [localNet,h]
  rw [e,splitSum,← sumPerm _ (workPerm xs k nd work)]

def replay (b : Rows n) (epoch : Nat) (s : Scan n) (old : State n) (r : Counter n) :
    Counter n × Nat :=
  let t := localNet b (saved epoch s) old
  runVec t (s.done.length+s.arcs) (seedCounters t s.done r) s.done

theorem replay_correct (a b : Rows n) (drop : Fin n → Bool) (epoch : Nat)
    (s : Scan n) (old : State n) (r : Counter n)
    (nd : s.done.Nodup) (mem : ∀ i, marked epoch s i=true ↔ i∈s.done)
    (same : saved epoch s=keep a b drop) (ar : s.arcs=volumeDone (net b) s)
    (cache : ∀ i, keep a b drop i=true → (old i=0 ↔ solve (net a) i=0)) :
    (∀ i, merge (saved epoch s) old (view (saved epoch s) (replay b epoch s old r).1) i=0
      ↔ solve (net b) i=0) ∧
    (replay b epoch s old r).2≤s.done.length+s.arcs := by
  let k := saved epoch s
  let t := localNet b k old
  let init := seedCounters t s.done r
  let fuel := s.done.length+s.arcs
  have work (i : Fin n) : i∈s.done ↔ k i=false := by
    simp [k,saved,mem i]
  have f : Fence (net a) (net b) k := by rw [show k=keep a b drop from same]; exact fence a b drop
  have fanClosed : ∀ i, k i=false → ∀ j∈t.fan i, k j=false := by
    intro i ki j m
    exact no_work_edge_to_saved a b k f i j ki (by simpa [t,localNet,ki] using m)
  have qClosed : ∀ i∈s.done,k i=false := fun i h => (work i).mp h
  have eq := run_equiv t k fuel init s.done fanClosed qClosed
  have start := initial_good b k old s.done r nd work
  have edgesEq := local_edges b k old s.done nd work
  have eBudget : s.done.length+edges t ≤ fuel + paid t (view k init) List.length := by
    change edges t = _ at edgesEq
    unfold volumeDone at ar
    rw [edgesEq,← ar]
    exact Nat.le_add_right _ _
  obtain ⟨fin,_,cost⟩ := finish t fuel (view k init) s.done start eBudget
  let x := (run t fuel (view k init) s.done).1
  have cl : Closed t x := by
    intro j hj
    have v := fin.1 j
    change x j=t.need j+[].count j-votes t x j at v
    rw [List.count_nil] at v
    omega
  have equivalents (i : Fin n) : x i=0 ↔ solve t i=0 :=
    ⟨fin.2 _ (fun j h => (fixed t j).mpr h) i,least t x cl i⟩
  have oldOK : ∀ i, k i=true → (old i=0 ↔ solve (net a) i=0) := by
    rw [show k=keep a b drop from same]; exact cache
  have big := merge_correct a b k old f oldOK
  have ex : view k (replay b epoch s old r).1=x := congrArg Prod.fst eq
  have ec : (replay b epoch s old r).2=(run t fuel (view k init) s.done).2 :=
    congrArg Prod.snd eq
  refine ⟨?_,?_⟩
  · intro i
    rw [ex]
    have z : merge k old x i=0 ↔ merge k old (solve t) i=0 := by
      cases ki : k i <;> simp [merge,ki,equivalents]
    exact z.trans (big i)
  · rw [ec]; exact cost

end LocalReplay127
