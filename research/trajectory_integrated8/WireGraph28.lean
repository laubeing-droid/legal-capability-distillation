import PortMeet26

namespace WireGraph28
open PortMeet26

-- Wire addresses are distinct from economic origins and from node names.
structure Node (n : Nat) where
  key : Nat
  ports : List (Fin n × Port)
  give : List (Fin n)
  deriving DecidableEq

variable {n : Nat}
abbrev Stock (n : Nat) := List (Fin n)
abbrev Graph (n : Nat) := List (Node n)
abbrev Book (n : Nat) := Fin n → Token
def takeIds (v : Node n) : Stock n := v.ports.map Prod.fst
def call (b : Book n) (v : Node n) (rest : Stock n) : Move :=
  ⟨v.key,v.ports.map (fun p => ⟨b p.1,p.2⟩),v.give.map b,rest.map b⟩
-- The old upper grade bound plus attainment gives the actual minimum.
def checked (c : Scope) (b : Book n) (v : Node n) : Bool :=
  legal c (call b v []) && v.give.all fun i =>
    v.ports.any fun p => decide ((b i).tag.grade = (b p.1).tag.grade)
def guardGraph (c : Scope) (b : Book n) (s : Stock n) (g : Graph n) : Bool :=
  decide ((g.map Node.key).Nodup ∧ (s ++ g.flatMap Node.give).Nodup ∧
    (g.flatMap takeIds).Nodup) && g.all (checked c b)

-- Topology mentions published wires, not the destructive execution store.
def Top (h : Stock n) : Graph n → Prop
  | [] => True
  | v::w => (∀ i ∈ takeIds v, i ∈ h) ∧ Top (v.give ++ h) w

def orders : Nat → Stock n → Graph n → List (Graph n)
  | 0,_,g => if g.isEmpty then [[]] else []
  | k+1,h,g =>
    (g.filter fun v => (takeIds v).all fun i => decide (i ∈ h)).flatMap fun v =>
      (orders k (v.give ++ h) (g.erase v)).map (List.cons v)

theorem ordersExact (k : Nat) (h : Stock n) (g w : Graph n) :
    w ∈ orders k h g ↔ w.length = k ∧ w.Perm g ∧ Top h w := by
  induction k generalizing h g w with
  | zero => cases g <;> cases w <;> simp [orders,Top]
  | succ k ih =>
    rw [orders]
    constructor
    · intro hw
      obtain ⟨v,hv,hmap⟩ := List.mem_flatMap.mp hw
      obtain ⟨u,hu,he⟩ := List.mem_map.mp hmap
      subst w
      simp only [List.mem_filter,List.all_eq_true,decide_eq_true_eq] at hv
      obtain ⟨hl,hp,ht⟩ := (ih _ _ _).mp hu
      rw [List.length_cons,hl,Top]
      exact ⟨rfl,List.cons_perm_iff_perm_erase.mpr ⟨hv.1,hp⟩,hv.2,ht⟩
    · rintro ⟨hl,hp,ht⟩
      cases w with
      | nil => contradiction
      | cons v w =>
        rw [Top] at ht
        obtain ⟨hv,hu⟩ := List.cons_perm_iff_perm_erase.mp hp
        refine List.mem_flatMap.mpr ⟨v,List.mem_filter.mpr ⟨hv,?_⟩,
          List.mem_map.mpr ⟨w,(ih _ _ _).mpr ⟨Nat.succ.inj hl,hu,ht.2⟩,rfl⟩⟩
        exact List.all_eq_true.mpr fun i hi => decide_eq_true (ht.1 i hi)

def schedules (c : Scope) (b : Book n) (s : Stock n) (g : Graph n) : List (Graph n) :=
  if guardGraph c b s g then orders g.length s g else []

theorem exactSchedules (c : Scope) (b : Book n) (s : Stock n) (g w : Graph n) :
    w ∈ schedules c b s g ↔ guardGraph c b s g = true ∧ w.Perm g ∧ Top s w := by
  unfold schedules
  by_cases a : guardGraph c b s g = true
  · rw [if_pos a,ordersExact]
    exact ⟨fun h => ⟨a,h.2⟩,fun h => ⟨h.2.1.length_eq,h.2⟩⟩
  · simp [a]

-- A ranking is sufficient, never needed by the enumerator.
def Ranked (r : Nat → Nat) (s : Stock n) (g : Graph n) : Prop :=
  ∀ v ∈ g, ∀ i ∈ takeIds v, i ∈ s ∨
    ∃ u ∈ g, i ∈ u.give ∧ r u.key < r v.key

theorem rankedTop (r : Nat → Nat) (s : Stock n) (g : Graph n)
    (ok : Ranked r s g) (ord : g.Pairwise fun x y => r x.key ≤ r y.key) :
    Top s g := by
  induction g generalizing s with
  | nil => exact True.intro
  | cons v g ih =>
    rw [List.pairwise_cons] at ord
    rw [Top]
    constructor
    · intro i hi
      rcases ok v List.mem_cons_self i hi with h | ⟨u,hu,_,hlt⟩
      · exact h
      · rcases List.mem_cons.mp hu with h | h
        · subst u
          exact False.elim (Nat.lt_irrefl _ hlt)
        · exact False.elim (Nat.not_le_of_lt hlt (ord.1 u h))
    · refine ih _ ?_ ord.2
      intro x hx i hi
      rcases ok x (List.mem_cons_of_mem _ hx) i hi with h | ⟨u,hu,ho,lt⟩
      · exact .inl (List.mem_append.mpr (.inr h))
      · rcases List.mem_cons.mp hu with h | h
        · subst u
          exact .inl (List.mem_append.mpr (.inl ho))
        · exact .inr ⟨u,h,ho,lt⟩

def cmp (r : Nat → Nat) (u v : Node n) := decide (r u.key ≤ r v.key)

theorem byRank (c : Scope) (b : Book n) (s : Stock n) (g : Graph n) (r : Nat → Nat)
    (ok : Ranked r s g) (pass : guardGraph c b s g = true) :
    g.mergeSort (cmp r) ∈ schedules c b s g := by
  have p := List.mergeSort_perm g (cmp r)
  refine (exactSchedules _ _ _ _ _).mpr ⟨pass,p,rankedTop r _ _ ?_ ?_⟩
  · intro v hv i hi
    rcases ok v (p.mem_iff.mp hv) i hi with h | ⟨u,hu,h⟩
    · exact .inl h
    · exact .inr ⟨u,p.mem_iff.mpr hu,h⟩
  · have tr : ∀ x y z : Node n, cmp r x y → cmp r y z → cmp r x z := by
      intro x y z a d
      exact decide_eq_true (Nat.le_trans (of_decide_eq_true a) (of_decide_eq_true d))
    have tot : ∀ x y : Node n, (cmp r x y || cmp r y x) = true := by
      intro x y
      simp [cmp,Nat.le_total]
    simpa only [cmp,decide_eq_true_eq] using List.pairwise_mergeSort tr tot g

-- Gather by address. Unrelated balances are never inputs to the grade check.
def spareIds (s : Stock n) : Stock n → Stock n
  | [] => s
  | i::is' => spareIds (s.erase i) is'
theorem untouched (s a : Stock n) (i : Fin n) (hi : i ∈ s) (ha : i ∉ a) :
    i ∈ spareIds s a := by
  induction a generalizing s with
  | nil => exact hi
  | cons j a ih =>
    simp only [List.mem_cons,not_or] at ha
    exact ih _ ((List.mem_erase_of_ne ha.1).mpr hi) ha.2

theorem gather (s a : Stock n) (nd : a.Nodup) (sub : ∀ i ∈ a, i ∈ s) :
    s.Perm (a ++ spareIds s a) := by
  induction a generalizing s with
  | nil => exact .refl _
  | cons i a ih =>
    rw [List.nodup_cons] at nd
    have head := List.perm_cons_erase (sub i List.mem_cons_self)
    refine head.trans (List.Perm.cons i (ih _ nd.2 ?_))
    intro j hj
    have ne : j ≠ i := fun h => nd.1 (h ▸ hj)
    exact (List.mem_erase_of_ne ne).mpr (sub j (List.mem_cons_of_mem _ hj))

def next (s : Stock n) (v : Node n) := v.give ++ spareIds s (takeIds v)
def remain (s : Stock n) : Graph n → Stock n
  | [] => s
  | v::w => remain (next s v) w
def trace (b : Book n) (s : Stock n) : Graph n → Plan
  | [] => []
  | v::w => call b v (spareIds s (takeIds v)) :: trace b (next s v) w

-- Runs is exact on each call. Only a permutation is allowed between calls.
def Routed (c : Scope) (s : State) : Plan → State → Prop
  | [], t => s = t
  | e::p, t => s.Perm (src e) ∧ Runs c [e] (src e) [e] (dst e) ∧ Routed c (dst e) p t

theorem callEnds (b : Book n) (v : Node n) (a : Stock n) :
    src (call b v a) = (takeIds v ++ a).map b ∧
    dst (call b v a) = (v.give ++ a).map b := by
  simp only [src,dst,used,call,takeIds,List.map_append,List.map_map]
  constructor <;> first | trivial | rfl

-- Live covers all published addresses needed later, excluding prior spends.
theorem realize (c : Scope) (b : Book n) (h s : Stock n) (w : Graph n)
    (top : Top h w) (nd : (w.flatMap takeIds).Nodup)
    (ok : ∀ v ∈ w, checked c b v = true)
    (live : ∀ i ∈ w.flatMap takeIds, i ∈ h → i ∈ s) :
    Routed c (s.map b) (trace b s w) ((remain s w).map b) ∧
    ∀ i, (remain s w).count i + (w.flatMap takeIds).count i =
      s.count i + (w.flatMap Node.give).count i := by
  induction w generalizing h s with
  | nil => simp [trace,Routed,remain]
  | cons v w ih =>
    rw [Top] at top
    rw [List.flatMap_cons,List.nodup_append] at nd
    have sub : ∀ i ∈ takeIds v, i ∈ s :=
      fun i hi => live i (List.mem_flatMap.mpr ⟨v,List.mem_cons_self,hi⟩) (top.1 i hi)
    have move := gather s _ nd.1 sub
    have tail : ∀ i ∈ w.flatMap takeIds, i ∈ v.give ++ h → i ∈ next s v := by
      intro i hi hpub
      rcases List.mem_append.mp hpub with a | a
      · exact List.mem_append.mpr (.inl a)
      · have fresh : i ∉ takeIds v := fun hv => nd.2.2 i hv i hi rfl
        have here := live i (by rw [List.flatMap_cons]; exact List.mem_append.mpr (.inr hi)) a
        exact List.mem_append.mpr (.inr (untouched s _ i here fresh))
    obtain ⟨route,cnt⟩ := ih _ _ top.2 nd.2.1
      (fun x hx => ok x (List.mem_cons_of_mem _ hx)) tail
    obtain ⟨pre,post⟩ := callEnds b v (spareIds s (takeIds v))
    have leg := (Bool.and_eq_true_iff.mp (ok v List.mem_cons_self)).1
    constructor
    · rw [trace,Routed,remain]
      refine ⟨?_,?_,?_⟩
      · rw [pre]
        exact move.map b
      · rw [Runs,Runs]
        exact ⟨List.mem_cons_self,leg,rfl,rfl⟩
      · rw [post]
        exact route
    · intro i
      have x := move.count_eq i
      rw [List.count_append] at x
      have y := cnt i
      rw [next,List.count_append] at y
      simp only [remain,next,List.flatMap_cons,List.count_append]
      omega

theorem graphTrace (c : Scope) (b : Book n) (s : Stock n) (g w : Graph n)
    (hw : w ∈ schedules c b s g) :
    Routed c (s.map b) (trace b s w) ((remain s w).map b) ∧
    ∀ i, (remain s w).count i + (g.flatMap takeIds).count i =
      s.count i + (g.flatMap Node.give).count i := by
  obtain ⟨pass,p,top⟩ := (exactSchedules _ _ _ _ _).mp hw
  simp only [guardGraph,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at pass
  have ins := p.flatMap_right takeIds
  have outs := p.flatMap_right Node.give
  obtain ⟨route,cnt⟩ := realize c b s s w top (ins.symm.nodup pass.1.2.2)
    (fun v hv => pass.2 v (p.mem_iff.mp hv)) (fun _ _ hi => hi)
  refine ⟨route,?_⟩
  intro i
  rw [← ins.count_eq i,← outs.count_eq i]
  exact cnt i

theorem sameBranches (c : Scope) (b : Book n) (s : Stock n) (g w z : Graph n)
    (hw : w ∈ schedules c b s g) (hz : z ∈ schedules c b s g) :
    (remain s w).Perm (remain s z) := by
  apply List.perm_iff_count.mpr
  intro i
  exact Nat.add_right_cancel (((graphTrace _ _ _ _ _ hw).2 i).trans
    ((graphTrace _ _ _ _ _ hz).2 i).symm)

private theorem relabel (x y : State) (p : x.Perm y) (k : Nat) :
    amount k x = amount k y := by
  induction p with
  | nil => rfl
  | cons a h ih => simp only [amount,ih]
  | swap a b l => simp only [amount]; omega
  | trans _ _ u v => exact u.trans v

theorem conservedThrough (c : Scope) (s t : State) (p : Plan)
    (h : Routed c s p t) (k : Nat) : amount k s = amount k t := by
  induction p generalizing s with
  | nil => rw [show s = t from h]
  | cons e p ih =>
    rw [Routed] at h
    exact (relabel _ _ h.1 k).trans
      ((conserved _ _ _ _ _ h.2.1 k).trans (ih _ h.2.2))

theorem callCount (b : Book n) (s : Stock n) (g w : Graph n) (p : w.Perm g) :
    (trace b s w).length = g.length := by
  rw [← p.length_eq]
  clear p
  induction w generalizing s with
  | nil => rfl
  | cons v w ih =>
    rw [trace,List.length_cons,List.length_cons,ih]

theorem spentOrKept (c : Scope) (b : Book n) (s : Stock n) (g w : Graph n)
    (hw : w ∈ schedules c b s g) (i : Fin n) :
    (remain s w).count i + (g.flatMap takeIds).count i =
      if i ∈ s ++ g.flatMap Node.give then 1 else 0 := by
  have pass := ((exactSchedules _ _ _ _ _).mp hw).1
  simp only [guardGraph,Bool.and_eq_true,decide_eq_true_eq] at pass
  rw [(graphTrace _ _ _ _ _ hw).2 i,← List.count_append]
  exact pass.1.2.1.count

theorem labels (b : Book n) (s : Stock n) (w : Graph n) :
    (trace b s w).map Move.label = w.map Node.key := by
  induction w generalizing s with
  | nil => rfl
  | cons v w ih =>
    simp only [trace,List.map_cons,call,ih]

-- Mutually exclusive alternatives retain their tags, even on identical outputs.
def programs (c : Scope) (b : Book n) (s : Stock n) (alts : List (Nat × Graph n)) :=
  alts.flatMap fun a =>
    (schedules c b s a.2).map fun w => (a.1,w,trace b s w)

theorem programsExact (c : Scope) (b : Book n) (s : Stock n)
    (alts : List (Nat × Graph n)) (k : Nat) (w : Graph n) (p : Plan) :
    (k,w,p) ∈ programs c b s alts ↔
      ∃ g, (k,g) ∈ alts ∧ guardGraph c b s g = true ∧
        w.Perm g ∧ Top s w ∧ p = trace b s w := by
  unfold programs
  constructor
  · intro h
    obtain ⟨⟨j,g⟩,hg,r⟩ := List.mem_flatMap.mp h
    obtain ⟨u,hu,he⟩ := List.mem_map.mp r
    change (j,u,trace b s u) = (k,w,p) at he
    cases he
    obtain ⟨a,d,t⟩ := (exactSchedules _ _ _ _ _).mp hu
    exact ⟨g,hg,a,d,t,rfl⟩
  · rintro ⟨g,hg,a,d,t,he⟩
    subst p
    exact List.mem_flatMap.mpr ⟨(k,g),hg,List.mem_map.mpr
      ⟨w,(exactSchedules _ _ _ _ _).mpr ⟨a,d,t⟩,rfl⟩⟩

-- Two independent calls have depth one. Checking them as a single row
-- rejects the sound higher-grade output of the second call.
def low : Port := { sig 1 with grade := 1 }
def exampleBook : Book 4 := fun i =>
  ⟨{ sig 1 with grade := i.val % 2 + 1 },i.val % 2,1⟩
def leftCall : Node 4 := ⟨9,[(0,low)],[2]⟩
def rightCall : Node 4 := ⟨3,[(1,low)],[3]⟩

theorem depthGap :
    Ranked (fun _ => 0) [0,1] [leftCall,rightCall] ∧
    guardGraph demo exampleBook [0,1] [leftCall,rightCall] = true ∧
    legal demo (call exampleBook ⟨9,[(0,low),(1,low)],[2,3]⟩ []) = false ∧
    (trace exampleBook [0,1] [leftCall,rightCall]).length = 2 := by
  refine ⟨?_,by decide,by decide,rfl⟩
  intro v hv i hi
  left
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with h | h
  · subst v
    simp [takeIds,leftCall] at hi
    exact List.mem_cons.mpr (.inl hi)
  · subst v
    simp [takeIds,rightCall] at hi
    exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl hi)))

-- A closed dependency cycle, or an unproduced input, prevents a schedule.
theorem noBlockedSet (s : Stock n) (w : Graph n) (bad : Nat → Prop) (h : Top s w)
    (stuck : ∀ v ∈ w, bad v.key → ∃ i ∈ takeIds v, i ∉ s ∧
      ∀ u ∈ w, i ∈ u.give → bad u.key) : ∀ v ∈ w, ¬ bad v.key := by
  induction w generalizing s with
  | nil => simp
  | cons v w ih =>
    rw [Top] at h
    have good : ¬ bad v.key := by
      intro a
      obtain ⟨i,hi,hno,_⟩ := stuck v List.mem_cons_self a
      exact hno (h.1 i hi)
    intro u hu
    rcases List.mem_cons.mp hu with e | e
    · subst u
      exact good
    · refine ih _ h.2 ?_ u e
      intro x hx a
      obtain ⟨i,hi,hno,hg⟩ := stuck x (List.mem_cons_of_mem _ hx) a
      refine ⟨i,hi,?_,fun y hy => hg y (List.mem_cons_of_mem _ hy)⟩
      exact fun q => (List.mem_append.mp q).elim
        (fun z => good (hg v List.mem_cons_self z)) hno

end WireGraph28
