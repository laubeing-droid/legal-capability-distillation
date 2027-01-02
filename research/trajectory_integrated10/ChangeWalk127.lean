import RuleEdges29

namespace ChangeWalk127
open RuleEdges29 SignedQueue26
variable {n : Nat}

structure Changes (n : Nat) where
  edited : List (Fin n)
  deleted : List (Fin n × Fin n)
  invalidated : List (Fin n)

def seeds (c : Changes n) := c.edited ++ c.deleted.map Prod.snd ++ c.invalidated

def Unchanged (a b : Rows n) (drop : Fin n → Bool) (i : Fin n) :=
  drop i = false ∧ a.need i = b.need i ∧ a.ins i = b.ins i

def Complete (a b : Rows n) (drop : Fin n → Bool) (c : Changes n) :=
  ∀ i, i ∈ seeds c ↔ ¬Unchanged a b drop i

theorem deleted_target (c : Changes n) (i j : Fin n) (h : (i,j) ∈ c.deleted) :
    j ∈ seeds c := by
  simp [seeds, List.mem_map.mpr ⟨(i,j),h,rfl⟩]

theorem seed_not_saved (a b : Rows n) (drop : Fin n → Bool) (c : Changes n)
    (h : Complete a b drop c) (i : Fin n) (m : i ∈ seeds c) : keep a b drop i = false := by
  cases k : keep a b drop i
  · rfl
  · exact False.elim ((h i).mp m ((safe a b drop i k).1))

theorem successor_not_saved (a b : Rows n) (drop : Fin n → Bool)
    (i j : Fin n) (h : keep a b drop i = false) (m : j ∈ (net b).fan i) :
    keep a b drop j = false := by
  have e : i ∈ b.ins j := List.count_pos_iff.mp (by
    rw [← incidence]; exact List.count_pos_iff.mpr m)
  cases k : keep a b drop j
  · rfl
  · have bad := (safe a b drop j k).2 i e
    simp [h] at bad

-- Existing direct-address mark cells; a fresh epoch eliminates a whole-n clearing scan.
structure Scan (n : Nat) where
  tags : Vector Nat n
  done : List (Fin n)
  todo : List (Fin n)
  pops : Nat
  arcs : Nat

def marked (epoch : Nat) (s : Scan n) (i : Fin n) := s.tags[i.val] == epoch

def initial (tags : Vector Nat n) (c : Changes n) : Scan n := ⟨tags, [], seeds c, 0, 0⟩

def add (epoch : Nat) (g : Net n) (s : Scan n) (i : Fin n) (qs : List (Fin n)) : Scan n :=
  if marked epoch s i then {s with todo := qs, pops := s.pops+1}
  else ⟨s.tags.set i.val epoch i.isLt, i::s.done, g.fan i++qs,
    s.pops+1, s.arcs+(g.fan i).length⟩

def walk (epoch : Nat) (g : Net n) : Nat → Scan n → Scan n
  | 0,s => s
  | k+1,s => match s.todo with
    | [] => s
    | i::qs => walk epoch g k (add epoch g s i qs)

def volumeDone (g : Net n) (s : Scan n) := sum (fun i => (g.fan i).length) s.done

def Inv (a b : Rows n) (drop : Fin n → Bool) (c : Changes n) (epoch : Nat) (s : Scan n) :=
  s.done.Nodup ∧ (∀ i, marked epoch s i = true ↔ i ∈ s.done) ∧
  (∀ i ∈ s.done, keep a b drop i = false) ∧
  (∀ i ∈ s.todo, keep a b drop i = false) ∧
  (∀ i ∈ seeds c, i ∈ s.done ∨ i ∈ s.todo) ∧
  (∀ i ∈ s.done, ∀ j ∈ (net b).fan i, j ∈ s.done ∨ j ∈ s.todo) ∧
  s.arcs = volumeDone (net b) s ∧ s.pops + s.todo.length = (seeds c).length+s.arcs

theorem initial_inv (a b : Rows n) (drop : Fin n → Bool) (c : Changes n)
    (epoch : Nat) (tags : Vector Nat n) (h : Complete a b drop c) (fresh : ∀ i : Fin n, tags[i.val] ≠ epoch) :
    Inv a b drop c epoch (initial tags c) := by
  refine ⟨by simp [initial], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp [marked,initial,fresh i]
  · simp [initial]
  · intro i m
    exact seed_not_saved a b drop c h i m
  · intro i m
    exact Or.inr m
  · simp [initial]
  · simp [volumeDone,initial,sum]
  · simp [initial]

private theorem mark_set (epoch : Nat) (s : Scan n) (i j : Fin n)
    (qs : List (Fin n)) (g : Net n) (h : marked epoch s i = false) :
    marked epoch (add epoch g s i qs) j = true ↔ j=i ∨ marked epoch s j=true := by
  have h0 : s.tags[i.val] ≠ epoch := by simpa [marked] using h
  simp only [add,marked,beq_iff_eq,h0,if_false,Vector.getElem_set]
  by_cases e : i=j
  · subst j
    simp
  · have v : i.val ≠ j.val := fun t => e (Fin.ext t)
    simp [v,e,Ne.symm e]

theorem add_inv (a b : Rows n) (drop : Fin n → Bool) (c : Changes n)
    (epoch : Nat) (s : Scan n) (i : Fin n) (qs : List (Fin n))
    (h : Complete a b drop c) (ok : Inv a b drop c epoch s) (q : s.todo=i::qs) :
    Inv a b drop c epoch (add epoch (net b) s i qs) := by
  rcases ok with ⟨nd,mem,sound,pending,seed,front,arcs,cost⟩
  cases old : marked epoch s i
  · have absent : i ∉ s.done := fun m => by
      have k := (mem i).mpr m
      simp [old] at k
    have iBad : keep a b drop i = false := pending i (by rw [q]; simp)
    have retain (j : Fin n) (m : j ∈ s.done ∨ j ∈ s.todo) :
        j ∈ i::s.done ∨ j ∈ (net b).fan i++qs := by
      rcases m with m|m
      · exact Or.inl (by simp [m])
      · rw [q,List.mem_cons] at m
        rcases m with rfl|m
        · exact Or.inl (by simp)
        · exact Or.inr (by simp [m])
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simp [add,old,nd,absent]
    · intro j
      rw [mark_set epoch s i j qs (net b) old,mem]
      simp [add,old]
    · intro j m
      simp [add,old] at m
      rcases m with rfl|m
      · exact iBad
      · exact sound j m
    · intro j m
      simp [add,old] at m
      rcases m with m|m
      · exact successor_not_saved a b drop i j iBad m
      · exact pending j (by rw [q]; simp [m])
    · intro j m
      simpa [add,old] using retain j (seed j m)
    · intro j m t hm
      simp [add,old] at m ⊢
      rcases m with rfl|m
      · exact Or.inr (by simp [hm])
      · simpa only [List.mem_cons,List.mem_append] using retain t (front j m t hm)
    · simp [add,old,volumeDone,sum] at arcs ⊢
      omega
    · simp [add,old]
      rw [q,List.length_cons] at cost
      omega
  · have came := (mem i).mp old
    have retain (j : Fin n) (m : j ∈ s.done ∨ j ∈ s.todo) :
        j ∈ s.done ∨ j ∈ qs := by
      rcases m with m|m
      · exact Or.inl m
      · rw [q,List.mem_cons] at m
        rcases m with rfl|m
        · exact Or.inl came
        · exact Or.inr m
    simp only [add,old,if_true,Inv]
    exact ⟨nd,mem,sound,fun j m => pending j (by rw [q]; simp [m]),fun j m => retain j (seed j m),
      fun j z t m => retain t (front j z t m),arcs,by
        rw [q,List.length_cons] at cost; omega⟩

theorem walk_inv (a b : Rows n) (drop : Fin n → Bool) (c : Changes n)
    (epoch k : Nat) (s : Scan n) (h : Complete a b drop c)
    (ok : Inv a b drop c epoch s) : Inv a b drop c epoch (walk epoch (net b) k s) := by
  induction k generalizing s with
  | zero => exact ok
  | succ k ih =>
    cases q : s.todo with
    | nil => simpa [walk,q] using ok
    | cons i qs =>
      simp only [walk,q]
      exact ih _ (add_inv a b drop c epoch s i qs h ok q)

private theorem finND (n : Nat) : (List.finRange n).Nodup := by
  simp [List.Nodup,List.pairwise_iff_getElem]
  grind

private theorem sumPerm (f : Fin n → Nat) {xs ys : List (Fin n)} (h : xs.Perm ys) :
    sum f xs = sum f ys := by
  induction h with
  | nil => rfl
  | cons i _ ih => simp [sum] at ih ⊢; omega
  | swap i j l => simp [sum]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem filterLe (f : Fin n → Nat) (k : Fin n → Bool) (xs : List (Fin n)) :
    sum f (xs.filter k) ≤ sum f xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    cases e : k i <;> simp [sum,e] at ih ⊢ <;> omega

theorem done_exact (epoch : Nat) (s : Scan n)
    (nd : s.done.Nodup) (mem : ∀ i, marked epoch s i=true ↔ i∈s.done) :
    s.done.Perm ((List.finRange n).filter (marked epoch s)) := by
  apply List.perm_iff_count.mpr
  intro i
  have nd2 : ((List.finRange n).filter (marked epoch s)).Nodup :=
    List.Pairwise.filter (marked epoch s) (finND n)
  rw [nd.count,nd2.count]
  simp [mem i]

theorem volume_bound (epoch : Nat) (s : Scan n) (g : Net n)
    (nd : s.done.Nodup) (mem : ∀ i, marked epoch s i=true ↔ i∈s.done) :
    volumeDone g s ≤ edges g := by
  unfold volumeDone edges
  rw [sumPerm _ (done_exact epoch s nd mem)]
  exact filterLe _ _ _

theorem walk_finish (a b : Rows n) (drop : Fin n → Bool) (c : Changes n)
    (epoch k : Nat) (s : Scan n) (h : Complete a b drop c) (ok : Inv a b drop c epoch s)
    (budget : s.todo.length+edges (net b) ≤ k+s.arcs) :
    (walk epoch (net b) k s).todo=[] := by
  induction k generalizing s with
  | zero =>
    have cap := volume_bound epoch s (net b) ok.1 ok.2.1
    obtain ⟨_,_,_,_,_,_,ar,_⟩ := ok
    change s.todo=[]
    exact List.eq_nil_of_length_eq_zero (by rw [ar] at budget; omega)
  | succ k ih =>
    cases q : s.todo with
    | nil => simp [walk,q]
    | cons i qs =>
      simp only [walk,q]
      apply ih _ (add_inv a b drop c epoch s i qs h ok q)
      cases t : marked epoch s i <;> simp [add,t]
      all_goals rw [q,List.length_cons] at budget; omega

def saved (epoch : Nat) (s : Scan n) (i : Fin n) := !marked epoch s i

theorem saved_safe (a b : Rows n) (drop : Fin n → Bool) (c : Changes n)
    (epoch : Nat) (s : Scan n) (h : Complete a b drop c) (ok : Inv a b drop c epoch s)
    (fin : s.todo=[]) : Safe a b drop (saved epoch s) := by
  intro i hi
  have notSeen : i ∉ s.done := by
    intro m
    have t := ok.2.1 i |>.mpr m
    simp [saved,t] at hi
  have notSeed : i ∉ seeds c := by
    intro m
    have q := ok.2.2.2.2.1 i m
    simp [fin,notSeen] at q
  refine ⟨Classical.not_not.mp (fun neg => notSeed ((h i).mpr neg)), ?_⟩
  intro j m
  cases mark : marked epoch s j
  · simp [saved,mark]
  · have seen := (ok.2.1 j).mp mark
    have fan : i∈(net b).fan j := List.count_pos_iff.mp (by
      rw [incidence]; exact List.count_pos_iff.mpr m)
    have z := ok.2.2.2.2.2.1 j seen i fan
    simp [fin,notSeen] at z

theorem saved_exact (a b : Rows n) (drop : Fin n → Bool) (c : Changes n)
    (epoch : Nat) (s : Scan n) (h : Complete a b drop c) (ok : Inv a b drop c epoch s)
    (fin : s.todo=[]) : saved epoch s = keep a b drop := by
  funext i
  cases u : marked epoch s i
  · have t := largest a b drop (saved epoch s) (saved_safe a b drop c epoch s h ok fin) i
      (by simp [saved,u])
    simp [saved,u,t]
  · have t := ok.2.2.1 i ((ok.2.1 i).mp u)
    simp [saved,u,t]

-- The cached total edge-count is metadata from the existing transpose, no global scan is run.
def discover (epoch : Nat) (g : Net n) (edgeBudget : Nat) (tags : Vector Nat n) (c : Changes n) :=
  walk epoch g ((seeds c).length+edgeBudget) (initial tags c)

theorem discovery_correct (a b : Rows n) (drop : Fin n → Bool) (c : Changes n)
    (epoch : Nat) (tags : Vector Nat n) (h : Complete a b drop c)
    (fresh : ∀ i : Fin n, tags[i.val] ≠ epoch) (edgeBudget : Nat)
    (budget : edges (net b) ≤ edgeBudget) :
    let s := discover epoch (net b) edgeBudget tags c
    s.todo=[] ∧ s.done.Nodup ∧ (∀ i, marked epoch s i=true ↔ i∈s.done) ∧
    saved epoch s=keep a b drop ∧ s.arcs=volumeDone (net b) s ∧
    s.pops=(seeds c).length+s.arcs := by
  let start := initial tags c
  have ok := initial_inv a b drop c epoch tags h fresh
  let k := (seeds c).length+edgeBudget
  have fin := walk_finish a b drop c epoch k start h ok (by
    simp [k,start,initial]; omega)
  have inv := walk_inv a b drop c epoch k start h ok
  have eq := saved_exact a b drop c epoch _ h inv fin
  rcases inv with ⟨nd,mem,_,_,_,_,ar,p⟩
  rw [fin,List.length_nil,Nat.add_zero] at p
  exact ⟨fin,nd,mem,eq,ar,p⟩

end ChangeWalk127
