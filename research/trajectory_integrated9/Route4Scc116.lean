import Std
import StratifiedGaps
import Route4Skeleton116

namespace Route4Scc116
open StratifiedGaps

abbrev unique := @Route4Skeleton116.unique

structure Graph where
  verts : List Nat
  arcs : List (Nat × Nat)
  deriving DecidableEq, Repr

def graphOf (ctx : Ctx) (k : Nat) : Graph :=
  let verts := Route4Skeleton116.unique ((ctx.facts ++ ctx.leaves ++
    ctx.rules.map Rule.concl ++ ctx.rules.flatMap Rule.pos).filter (fun x => decide (ctx.lvl x = k)))
  let arcs := (ctx.rules.filter (fun r => decide (ctx.lvl r.concl = k))).flatMap
    (fun r => (r.pos.filter (fun a => decide (ctx.lvl a = k))).map (fun a => (a,r.concl)))
  ⟨verts,arcs⟩

theorem vertex_iff (ctx : Ctx) (k a : Nat) :
    a ∈ (graphOf ctx k).verts ↔
    (a ∈ ctx.facts ∨ a ∈ ctx.leaves ∨ (∃ r ∈ ctx.rules, r.concl = a) ∨
      (∃ r ∈ ctx.rules, a ∈ r.pos)) ∧ ctx.lvl a = k := by
  simp [graphOf,Route4Skeleton116.unique_mem]; grind

theorem graph_arc_iff (ctx : Ctx) (k a b : Nat) :
    (a,b) ∈ (graphOf ctx k).arcs ↔
    ∃ r ∈ ctx.rules, r.concl = b ∧ a ∈ r.pos ∧ ctx.lvl a = k ∧ ctx.lvl b = k := by
  simp [graphOf,List.mem_flatMap,List.mem_map,and_assoc,and_left_comm,and_comm,eq_comm]; grind

theorem graph_arc_endpoints (ctx : Ctx) (k a b : Nat)
    (h : (a,b) ∈ (graphOf ctx k).arcs) : a ∈ (graphOf ctx k).verts ∧ b ∈ (graphOf ctx k).verts := by
  obtain ⟨r,hr,eq,pm,la,lb⟩ := (graph_arc_iff ctx k a b).mp h
  exact ⟨(vertex_iff ctx k a).mpr ⟨Or.inr (Or.inr (Or.inr ⟨r,hr,pm⟩)),la⟩,
    (vertex_iff ctx k b).mpr ⟨Or.inr (Or.inr (Or.inl ⟨r,hr,eq⟩)),lb⟩⟩

inductive Reach (g : Graph) (u : Nat) : Nat → Prop
  | same (h : u ∈ g.verts) : Reach g u u
  | extend {v z : Nat} (r : Reach g u v) (e : (v,z) ∈ g.arcs) (hz : z ∈ g.verts) : Reach g u z

theorem reach_vertices (g : Graph) (u v : Nat) (h : Reach g u v) : u ∈ g.verts ∧ v ∈ g.verts := by
  induction h with
  | same h => exact ⟨h,h⟩
  | extend r e hz ih => exact ⟨ih.1,hz⟩

theorem reach_trans {g : Graph} {u v z : Nat} (a : Reach g u v) (b : Reach g v z) : Reach g u z := by
  induction b with
  | same _ => exact a
  | extend r e hz ih => exact .extend ih e hz

def reachStep (g : Graph) (S : Nat → Bool) (v : Nat) : Bool :=
  S v || (g.verts.contains v && g.arcs.any (fun e => decide (e.2 = v) && S e.1))

def seed (u : Nat) : Nat → Bool := fun v => decide (v=u)

def reachFn (g : Graph) (u : Nat) : Nat → Bool :=
  iterateB (reachStep g) (g.verts.length+1) (seed u)

theorem reach_step_inflationary (g : Graph) (S : Nat → Bool) (a : Nat) (h : S a = true) :
    reachStep g S a = true := by simp [reachStep,h]

theorem reach_step_support (g : Graph) (S : Nat → Bool)
    (hs : ∀ a, a ∉ g.verts → S a = false) (a : Nat) (h : a ∉ g.verts) :
    reachStep g S a = false := by simp [reachStep,hs a h,h]

theorem reach_fn_fixed (g : Graph) (u : Nat) (hu : u ∈ g.verts) :
    reachStep g (reachFn g u) = reachFn g u := by
  unfold reachFn
  apply finiteClosure (reachStep g) g.verts (seed u) (reach_step_inflationary g) (reach_step_support g)
  · intro a ha; simp [seed,show a ≠ u by intro eq; exact ha (eq ▸ hu)]
  · omega

theorem reach_iteration_sound (g : Graph) (u : Nat) (i : Nat) (S : Nat → Bool)
    (old : ∀ a, S a = true → Reach g u a) (a : Nat)
    (h : iterateB (reachStep g) i S a = true) : Reach g u a := by
  induction i generalizing S with
  | zero => exact old a h
  | succ i ih =>
    apply ih (reachStep g S) ?_ h
    intro v hv
    simp only [reachStep,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,List.any_eq_true,decide_eq_true_eq] at hv
    rcases hv with hh | ⟨vm,e,em,eq,hm⟩
    · exact old v hh
    · subst v
      exact .extend (old e.1 hm) (by simpa using em) vm

theorem reach_fn_exact (g : Graph) (u v : Nat) (hu : u ∈ g.verts) :
    reachFn g u v = true ↔ Reach g u v := by
  constructor
  · intro h
    apply reach_iteration_sound g u _ (seed u) ?_ v h
    intro a ha; have e : a = u := of_decide_eq_true ha; subst a; exact .same hu
  · intro h
    have cl := reach_fn_fixed g u hu
    induction h with
    | same hm =>
      have h0 : seed u u = true := by simp [seed]
      unfold reachFn
      generalize g.verts.length+1 = fuel
      induction fuel with
      | zero => exact h0
      | succ i ih =>
        rw [iterateB_forward]
        exact reach_step_inflationary g _ _ ih
    | @extend a z r e hz ih =>
      have q := congrFun cl z
      have hs : reachStep g (reachFn g u) z = true := by
        simp [reachStep,hz]
        exact Or.inr ⟨a,z,e,rfl,ih⟩
      rw [q] at hs; exact hs

-- Materialized reach rows: one source, one finite sequence of whole-edge
-- scans; no repeated search per candidate subset.
def reachListStep (g : Graph) (xs : List Nat) : List Nat :=
  g.verts.filter (fun v => reachStep g xs.contains v)

def reachIter (g : Graph) : Nat → List Nat → List Nat
  | 0,xs => xs
  | n+1,xs => reachIter g n (reachListStep g xs)

theorem reach_list_supported (g : Graph) (xs : List Nat) :
    ∀ v ∈ reachListStep g xs, v ∈ g.verts := fun _ h => (List.mem_filter.mp h).1

theorem reach_list_step_equal (g : Graph) (xs : List Nat) (supp : ∀ v ∈ xs, v ∈ g.verts) :
    (reachListStep g xs).contains = reachStep g xs.contains := by
  funext v
  by_cases hv : v ∈ g.verts
  · simp [reachListStep,hv]
  · have nn : v ∉ xs := fun h => hv (supp v h)
    simp [reachListStep,hv,reachStep,nn]

theorem reach_iter_equal (g : Graph) (xs : List Nat) (n : Nat)
    (supp : ∀ v ∈ xs, v ∈ g.verts) :
    (reachIter g n xs).contains = iterateB (reachStep g) n xs.contains := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [reachIter,iterateB_succ,ih _ (reach_list_supported g xs),reach_list_step_equal g xs supp]

def reachRow (g : Graph) (u : Nat) : List Nat := reachIter g (g.verts.length+1) [u]
def relation (g : Graph) : List (Nat × Nat) :=
  g.verts.flatMap (fun u => (reachRow g u).map (fun v => (u,v)))

theorem reach_row_exact (g : Graph) (u v : Nat) (hu : u ∈ g.verts) :
    v ∈ reachRow g u ↔ Reach g u v := by
  have he := reach_iter_equal g [u] (g.verts.length+1) (by intro v h; have eq := List.mem_singleton.mp h; simpa [eq] using hu)
  have hs : ([u] : List Nat).contains = seed u := by funext v; by_cases h : v=u <;> simp [seed,h]
  rw [hs] at he
  have hh := congrFun he v
  change (reachRow g u).contains v = reachFn g u v at hh
  rw [← List.contains_iff_mem,hh,reach_fn_exact g u v hu]

theorem relation_exact (g : Graph) (u v : Nat) :
    (u,v) ∈ relation g ↔ Reach g u v := by
  constructor
  · intro h
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp hm
    cases eq
    exact (reach_row_exact g u v ha).mp hz
  · intro r
    have hu := (reach_vertices g u v r).1
    exact List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr ⟨v,(reach_row_exact g u v hu).mpr r,rfl⟩⟩

def same (rel : List (Nat × Nat)) (u v : Nat) : Bool :=
  rel.contains (u,v) && rel.contains (v,u)

def component (vs : List Nat) (rel : List (Nat × Nat)) (u : Nat) : List Nat :=
  vs.filter (same rel u)

def components (g : Graph) (rel : List (Nat × Nat)) : List (List Nat) :=
  Route4Skeleton116.unique (g.verts.map (component g.verts rel))

theorem same_exact (g : Graph) (u v : Nat) :
    same (relation g) u v = true ↔ Reach g u v ∧ Reach g v u := by
  simp [same,relation_exact]

theorem component_exact (g : Graph) (u v : Nat) :
    v ∈ component g.verts (relation g) u ↔ Reach g u v ∧ Reach g v u := by
  constructor
  · intro h; exact (same_exact g u v).mp (List.mem_filter.mp h).2
  · intro h; exact List.mem_filter.mpr ⟨(reach_vertices g u v h.1).2,(same_exact g u v).mpr h⟩

theorem component_self (g : Graph) (u : Nat) (hu : u ∈ g.verts) :
    u ∈ component g.verts (relation g) u := (component_exact g u u).mpr ⟨.same hu,.same hu⟩

theorem component_eq_of_mutual (g : Graph) (u v : Nat)
    (h : Reach g u v ∧ Reach g v u) :
    component g.verts (relation g) u = component g.verts (relation g) v := by
  unfold component
  apply List.filter_congr
  intro x hx
  apply Bool.eq_iff_iff.mpr
  rw [same_exact,same_exact]
  exact ⟨fun a => ⟨reach_trans h.2 a.1,reach_trans a.2 h.1⟩,
    fun a => ⟨reach_trans h.1 a.1,reach_trans a.2 h.2⟩⟩

theorem components_cover (g : Graph) (u : Nat) (hu : u ∈ g.verts) :
    ∃ c ∈ components g (relation g), u ∈ c := by
  exact ⟨component g.verts (relation g) u,
    (Route4Skeleton116.unique_mem _ _).mpr (List.mem_map.mpr ⟨u,hu,rfl⟩),
    component_self g u hu⟩

theorem components_partition (g : Graph) (a b : List Nat)
    (ha : a ∈ components g (relation g)) (hb : b ∈ components g (relation g))
    (x : Nat) (ax : x ∈ a) (bx : x ∈ b) : a = b := by
  obtain ⟨u,um,rfl⟩ := List.mem_map.mp ((Route4Skeleton116.unique_mem _ _).mp ha)
  obtain ⟨v,vm,rfl⟩ := List.mem_map.mp ((Route4Skeleton116.unique_mem _ _).mp hb)
  have p := (component_exact g u x).mp ax
  have q := (component_exact g v x).mp bx
  exact component_eq_of_mutual g u v ⟨reach_trans p.1 q.2,reach_trans q.1 p.2⟩

def rank (g : Graph) (rel : List (Nat × Nat)) (u : Nat) : Nat :=
  activeCount (fun v => rel.contains (v,u)) g.verts

theorem rank_same (g : Graph) (u v : Nat) (h : Reach g u v ∧ Reach g v u) :
    rank g (relation g) u = rank g (relation g) v := by
  unfold rank
  apply Nat.le_antisymm
  · exact activeCount_mono _ _ (fun x hx => List.contains_iff_mem.mpr
      ((relation_exact g x v).mpr (reach_trans ((relation_exact g x u).mp (List.contains_iff_mem.mp hx)) h.1))) _
  · exact activeCount_mono _ _ (fun x hx => List.contains_iff_mem.mpr
      ((relation_exact g x u).mpr (reach_trans ((relation_exact g x v).mp (List.contains_iff_mem.mp hx)) h.2))) _

theorem rank_strict (g : Graph) (u v : Nat) (h : Reach g u v) (noBack : ¬ Reach g v u) :
    rank g (relation g) u < rank g (relation g) v := by
  unfold rank
  have vm := (reach_vertices g u v h).2
  have hn : (relation g).contains (v,u) = false := by
    cases he : (relation g).contains (v,u) with
    | false => rfl
    | true => exact False.elim (noBack ((relation_exact g v u).mp (List.contains_iff_mem.mp he)))
  exact activeCount_strict _ _ (fun x hx => List.contains_iff_mem.mpr
    ((relation_exact g x v).mpr (reach_trans ((relation_exact g x u).mp (List.contains_iff_mem.mp hx)) h)))
    _ v vm hn (List.contains_iff_mem.mpr ((relation_exact g v v).mpr (.same vm)))

def compRank (g : Graph) (rel : List (Nat × Nat)) (c : List Nat) : Nat := rank g rel (c.headD 0)

def condensation (g : Graph) (rel : List (Nat × Nat)) : List (List Nat × List Nat) :=
  Route4Skeleton116.unique (g.arcs.filterMap (fun e =>
    let a := component g.verts rel e.1
    let b := component g.verts rel e.2
    if a = b then none else some (a,b)))

theorem representative_rank (g : Graph) (u : Nat) (hu : u ∈ g.verts) :
    compRank g (relation g) (component g.verts (relation g) u) = rank g (relation g) u := by
  cases h : component g.verts (relation g) u with
  | nil => have hm := component_self g u hu; simp [h] at hm
  | cons x xs =>
    have hx : x ∈ component g.verts (relation g) u := by simp [h]
    have mu := (component_exact g u x).mp hx
    simp [compRank,rank_same g u x mu]

theorem condensation_increasing (ctx : Ctx) (k : Nat) (a b : List Nat)
    (h : (a,b) ∈ condensation (graphOf ctx k) (relation (graphOf ctx k))) :
    compRank (graphOf ctx k) (relation (graphOf ctx k)) a <
      compRank (graphOf ctx k) (relation (graphOf ctx k)) b := by
  unfold condensation at h
  have h0 := (Route4Skeleton116.unique_mem _ _).mp h
  obtain ⟨e,em,he⟩ := List.mem_filterMap.mp h0
  rcases e with ⟨u,v⟩
  dsimp at he
  split at he
  · contradiction
  · rename_i ne
    cases he
    have ⟨hu,hv⟩ := graph_arc_endpoints ctx k u v em
    have path : Reach (graphOf ctx k) u v := .extend (.same hu) em hv
    have noBack : ¬ Reach (graphOf ctx k) v u :=
      fun rev => ne (component_eq_of_mutual _ _ _ ⟨path,rev⟩)
    rw [representative_rank _ _ hu,representative_rank _ _ hv]
    exact rank_strict _ _ _ path noBack

structure Plan where
  graph : Graph
  cachedReach : List (Nat × Nat)
  blocks : List (List Nat)
  condensed : List (List Nat × List Nat)
  deriving DecidableEq, Repr

def makePlan (ctx : Ctx) (k : Nat) : Plan :=
  let g := graphOf ctx k
  let rel := relation g
  ⟨g,rel,(components g rel).mergeSort (fun a b => decide (compRank g rel a ≤ compRank g rel b)),
    condensation g rel⟩

theorem schedule_perm (ctx : Ctx) (k : Nat) :
    (makePlan ctx k).blocks.Perm (components (graphOf ctx k) (relation (graphOf ctx k))) :=
  List.mergeSort_perm _ _

theorem schedule_covers (ctx : Ctx) (k a : Nat) (h : a ∈ (graphOf ctx k).verts) :
    ∃ block ∈ (makePlan ctx k).blocks, a ∈ block := by
  obtain ⟨c,cm,am⟩ := components_cover (graphOf ctx k) a h
  exact ⟨c,(schedule_perm ctx k).mem_iff.mpr cm,am⟩

theorem schedule_nondecreasing (ctx : Ctx) (k : Nat) :
    (makePlan ctx k).blocks.Pairwise (fun a b => compRank (graphOf ctx k) (relation (graphOf ctx k)) a ≤
      compRank (graphOf ctx k) (relation (graphOf ctx k)) b) := by
  apply List.Pairwise.imp (R := fun a b => decide (compRank (graphOf ctx k) (relation (graphOf ctx k)) a ≤
    compRank (graphOf ctx k) (relation (graphOf ctx k)) b) = true)
  · intro a b h; exact of_decide_eq_true h
  · apply List.pairwise_mergeSort
    · intro a b c ab bc; exact decide_eq_true (Nat.le_trans (of_decide_eq_true ab) (of_decide_eq_true bc))
    · intro a b; simp; omega


-- Component-local relaxation of the *actual* original per-atom rules.
-- In particular, one supported SCC member does not imply every member.
abbrev BState := Nat → Bool
def Below (s t : BState) : Prop := ∀ a, s a = true → t a = true
def Infl (f : BState → BState) : Prop := ∀ s, Below s (f s)
def Mono (f : BState → BState) : Prop := ∀ s t, Below s t → Below (f s) (f t)

def blockStep (f : BState → BState) (c : List Nat) (s : BState) : BState :=
  fun a => if a ∈ c then f s a else s a

def sweep (f : BState → BState) : List (List Nat) → BState → BState
  | [],s => s
  | c::cs,s => sweep f cs (blockStep f c s)

theorem block_infl (f : BState → BState) (c : List Nat) (h : Infl f) :
    Infl (blockStep f c) := by
  intro s a ha; by_cases hm : a ∈ c <;> simp [blockStep,hm,ha,h s a ha]

theorem block_mono (f : BState → BState) (c : List Nat) (h : Mono f) :
    Mono (blockStep f c) := by
  intro s t st a ha
  by_cases hm : a ∈ c
  · simp [blockStep,hm] at ha ⊢; exact h s t st a ha
  · simp [blockStep,hm] at ha ⊢; exact st a ha

theorem below_trans {a b c : BState} (ab : Below a b) (bc : Below b c) : Below a c :=
  fun x h => bc x (ab x h)

theorem sweep_infl (f : BState → BState) (cs : List (List Nat)) (h : Infl f) :
    Infl (sweep f cs) := by
  induction cs with
  | nil => intro s a ha; exact ha
  | cons c cs ih => intro s; exact below_trans (block_infl f c h s) (ih (blockStep f c s))

theorem sweep_mono (f : BState → BState) (cs : List (List Nat)) (h : Mono f) :
    Mono (sweep f cs) := by
  induction cs with
  | nil => intro s t h; exact h
  | cons c cs ih => intro s t st; exact ih _ _ (block_mono f c h s t st)

theorem sweep_support (f : BState → BState) (cs : List (List Nat)) (vs : List Nat)
    (hs : ∀ S, (∀ a, a ∉ vs → S a = false) → ∀ a, a ∉ vs → f S a = false)
    (s : BState) (supp : ∀ a, a ∉ vs → s a = false) :
    ∀ a, a ∉ vs → sweep f cs s a = false := by
  induction cs generalizing s with
  | nil => exact supp
  | cons c cs ih =>
    apply ih
    intro a ha
    simp [blockStep,supp a ha,hs s supp a ha]

theorem sweep_fixed_model (f : BState → BState) (cs : List (List Nat)) (s : BState)
    (fixed : f s = s) : sweep f cs s = s := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hb : blockStep f c s = s := by funext a; simp [blockStep,fixed]
    simp [sweep,hb,ih]

theorem sweep_dominates_at (f : BState → BState) (cs : List (List Nat))
    (infl : Infl f) (mono : Mono f) (s : BState) (a : Nat)
    (mem : ∃ c ∈ cs, a ∈ c) (fire : f s a = true) : sweep f cs s a = true := by
  induction cs generalizing s with
  | nil => simp at mem
  | cons c cs ih =>
    obtain ⟨q,qm,am⟩ := mem
    rcases List.mem_cons.mp qm with eq | tail
    · subst q
      have ha : blockStep f c s a = true := by simp [blockStep,am,fire]
      exact sweep_infl f cs infl _ a ha
    · exact ih (blockStep f c s) ⟨q,tail,am⟩
        (mono s (blockStep f c s) (block_infl f c infl s) a fire)

theorem fixed_sweep_closed (f : BState → BState) (cs : List (List Nat)) (vs : List Nat)
    (infl : Infl f) (mono : Mono f) (cover : ∀ a ∈ vs, ∃ c ∈ cs, a ∈ c)
    (outside : ∀ s a, a ∉ vs → f s a = s a) (s : BState)
    (fixed : sweep f cs s = s) : f s = s := by
  funext a
  by_cases hv : a ∈ vs
  · cases hf : f s a <;> cases hs : s a
    · rfl
    · have q := infl s a hs; simp [hf] at q
    · have q := sweep_dominates_at f cs infl mono s a (cover a hv) hf
      simp [fixed,hs] at q
    · rfl
  · exact outside s a hv

theorem sub_group_mem {G H : List Nat} (sub : SubOf G H) (a : Nat) (h : a ∈ G) : a ∈ H := by
  induction sub with
  | nil => contradiction
  | cons sub ih => rcases List.mem_cons.mp h with eq|hm
                   · exact List.mem_cons.mpr (Or.inl eq)
                   · exact List.mem_cons.mpr (Or.inr (ih hm))
  | skip sub ih => exact List.mem_cons.mpr (Or.inr (ih h))

theorem outside_layer_step (ctx : Ctx) (G : List Nat) (lower S : BState) (k a : Nat)
    (hG : SubOf G ctx.leaves) (out : a ∉ (graphOf ctx k).verts) :
    stepK ctx G lower k S a = S a := by
  have hbase : (base ctx G a && decide (ctx.lvl a = k)) = false := by
    cases h : (base ctx G a && decide (ctx.lvl a = k)) with
    | false => rfl
    | true =>
      have z : base ctx G a = true ∧ ctx.lvl a = k := by simpa using h
      have hb : a ∈ ctx.facts ∨ a ∈ G := by simpa [base] using z.1
      exact False.elim (out ((vertex_iff ctx k a).mpr
        ⟨hb.elim Or.inl (fun hm => Or.inr (Or.inl (sub_group_mem hG a hm))),z.2⟩))
  have hr : ctx.rules.any (ruleFire ctx lower S k a) = false := by
    cases h : ctx.rules.any (ruleFire ctx lower S k a) with
    | false => rfl
    | true =>
      obtain ⟨r,rm,rf⟩ := List.any_eq_true.mp h
      rw [ruleFire_eq,and4_eq_true] at rf
      have lvl : ctx.lvl r.concl = k := of_decide_eq_true rf.1
      have eq : r.concl = a := of_decide_eq_true rf.2.1
      exact False.elim (out ((vertex_iff ctx k a).mpr
        ⟨Or.inr (Or.inr (Or.inl ⟨r,rm,eq⟩)),eq ▸ lvl⟩))
  simp [stepK,hbase,hr]

def layerFn (ctx : Ctx) (G : List Nat) (lower : BState) (k : Nat) (p : Plan) : BState :=
  iterateB (sweep (stepK ctx G lower k) p.blocks) (p.graph.verts.length+1) (fun _ => false)

theorem planned_layer_equal (ctx : Ctx) (G : List Nat) (lower : BState) (k : Nat)
    (hG : SubOf G ctx.leaves) : layerFn ctx G lower k (makePlan ctx k) = doneK ctx G lower k := by
  let p := makePlan ctx k
  let f := stepK ctx G lower k
  let sw := sweep f p.blocks
  let vs := p.graph.verts
  have infl : Infl f := by intro S a ha; simp [f,stepK,ha]
  have mono : Mono f := stepK_mono ctx G lower k
  have out : ∀ S a, a ∉ vs → f S a = S a := fun S a h => outside_layer_step ctx G lower S k a hG h
  have supp : ∀ S, (∀ a, a ∉ vs → S a = false) → ∀ a, a ∉ vs → f S a = false :=
    fun S hs a ha => (out S a ha).trans (hs a ha)
  have fix : sw (layerFn ctx G lower k p) = layerFn ctx G lower k p := by
    apply finiteClosure sw vs _ (sweep_infl f p.blocks infl) (sweep_support f p.blocks vs supp)
    · intro a h; rfl
    · change vs.length < activeCount (fun _ => false) vs + (vs.length+1); omega
  have oldFix : f (doneK ctx G lower k) = doneK ctx G lower k := doneK_fixed ctx G lower k hG
  have cover : ∀ a ∈ vs, ∃ c ∈ p.blocks, a ∈ c := schedule_covers ctx k
  have newFix := fixed_sweep_closed f p.blocks vs infl mono cover out _ fix
  have oldBelow := doneK_least ctx G lower k _ newFix
  have newBelow : Below (layerFn ctx G lower k p) (doneK ctx G lower k) := by
    apply iterateB_below sw _ (sweep_mono f p.blocks mono) (sweep_fixed_model f p.blocks _ oldFix)
    intro a ha; contradiction
  funext a; cases h1 : layerFn ctx G lower k p a <;> cases h2 : doneK ctx G lower k a
  · rfl
  · have h := oldBelow a h2; simp [h1] at h
  · have h := newBelow a h1; simp [h2] at h
  · rfl

-- Materialize local relaxation at every component and whole sweep.
def blockRows (vs : List Nat) (f : BState → BState) (c xs : List Nat) : List Nat :=
  vs.filter (blockStep f c xs.contains)

def sweepRows (vs : List Nat) (f : BState → BState) : List (List Nat) → List Nat → List Nat
  | [],xs => xs
  | c::cs,xs => sweepRows vs f cs (blockRows vs f c xs)

def iterRows (vs : List Nat) (f : BState → BState) (cs : List (List Nat)) : Nat → List Nat → List Nat
  | 0,xs => xs
  | n+1,xs => iterRows vs f cs n (sweepRows vs f cs xs)

theorem block_rows_equal (vs : List Nat) (f : BState → BState) (c xs : List Nat)
    (out : ∀ s a, a ∉ vs → f s a = s a)
    (supp : ∀ a ∈ xs, a ∈ vs) :
    (blockRows vs f c xs).contains = blockStep f c xs.contains := by
  funext a
  by_cases hm : a ∈ vs
  · simp [blockRows,hm]
  · have hn : a ∉ xs := fun hx => hm (supp a hx)
    simp [blockRows,blockStep,hm,hn,out _ a hm]

theorem sweep_rows_supported (vs : List Nat) (f : BState → BState) (cs : List (List Nat)) (xs : List Nat)
    (supp : ∀ a ∈ xs, a ∈ vs) :
    ∀ a ∈ sweepRows vs f cs xs, a ∈ vs := by
  induction cs generalizing xs with
  | nil => exact supp
  | cons c cs ih => exact ih _ (fun _ hm => (List.mem_filter.mp hm).1)

theorem sweep_rows_equal (vs : List Nat) (f : BState → BState) (cs : List (List Nat)) (xs : List Nat)
    (out : ∀ s a, a ∉ vs → f s a = s a) (supp : ∀ a ∈ xs, a ∈ vs) :
    (sweepRows vs f cs xs).contains = sweep f cs xs.contains := by
  induction cs generalizing xs with
  | nil => rfl
  | cons c cs ih =>
    rw [sweepRows,ih (blockRows vs f c xs) (fun _ hm => (List.mem_filter.mp hm).1),block_rows_equal vs f c xs out supp,sweep]

theorem iter_rows_equal (vs : List Nat) (f : BState → BState) (cs : List (List Nat)) (n : Nat) (xs : List Nat)
    (out : ∀ s a, a ∉ vs → f s a = s a) (supp : ∀ a ∈ xs, a ∈ vs) :
    (iterRows vs f cs n xs).contains = iterateB (sweep f cs) n xs.contains := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [iterRows,ih _ (sweep_rows_supported vs f cs xs supp),sweep_rows_equal vs f cs xs out supp,iterateB_succ]

def layerRows (ctx : Ctx) (G : List Nat) (lower : List Nat) (k : Nat) (p : Plan) : List Nat :=
  iterRows p.graph.verts (stepK ctx G lower.contains k) p.blocks (p.graph.verts.length+1) []

theorem actual_component_layer_equal (ctx : Ctx) (G lower : List Nat) (k : Nat)
    (hG : SubOf G ctx.leaves) :
    (layerRows ctx G lower k (makePlan ctx k)).contains = doneK ctx G lower.contains k := by
  unfold layerRows
  have out : ∀ s a, a ∉ (makePlan ctx k).graph.verts → stepK ctx G lower.contains k s a = s a :=
    fun s a h => outside_layer_step ctx G lower.contains s k a hG h
  rw [iter_rows_equal _ _ _ _ [] out (by simp)]
  exact planned_layer_equal ctx G lower.contains k hG


def precompute (ctx : Ctx) (n : Nat) : List Plan :=
  (List.range n).map (makePlan ctx)

def stateRows (ctx : Ctx) (G : List Nat) (plans : List Plan) : Nat → List Nat
  | 0 => []
  | k+1 =>
    let lower := stateRows ctx G plans k
    match plans[k]? with
    | none => lower
    | some p => lower ++ layerRows ctx G lower k p

theorem precompute_index (ctx : Ctx) (n k : Nat) (h : k < n) :
    (precompute ctx n)[k]? = some (makePlan ctx k) := by
  simp [precompute,List.getElem?_map,List.getElem?_range h]

theorem state_rows_eq (ctx : Ctx) (G : List Nat) (n k : Nat)
    (hG : SubOf G ctx.leaves) (hk : k ≤ n) :
    (stateRows ctx G (precompute ctx n) k).contains = state ctx G k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have low := ih (by omega)
    have hi := precompute_index ctx n k (by omega)
    simp only [stateRows,hi]
    let l := stateRows ctx G (precompute ctx n) k
    have lay := actual_component_layer_equal ctx G l k hG
    funext a
    change (l ++ layerRows ctx G l k (makePlan ctx k)).contains a =
      (state ctx G k a || doneK ctx G (state ctx G k) k a)
    rw [List.contains_append,congrFun low a,congrFun lay a,low]

def needed (ctx : Ctx) : List Nat :=
  ctx.targets ++ ctx.pairs.flatMap (fun p => [p.1,p.2])

def levelLimit (ctx : Ctx) : Nat := ((needed ctx).map ctx.lvl).max?.getD 0 + 1

theorem level_limit (ctx : Ctx) (a : Nat) (h : a ∈ needed ctx) :
    ctx.lvl a < levelLimit ctx := by
  have hm : ctx.lvl a ∈ (needed ctx).map ctx.lvl := List.mem_map.mpr ⟨a,h,rfl⟩
  unfold levelLimit
  cases he : ((needed ctx).map ctx.lvl).max? with
  | none =>
    have empty := List.max?_eq_none_iff.mp he; simp [empty] at hm
  | some m =>
    have hle := (List.max?_eq_some_iff.mp he).2 _ hm
    simp [he] at *; omega

def satPlanned (ctx : Ctx) (plans : List Plan) (G : List Nat) : Bool :=
  let known := stateRows ctx G plans (levelLimit ctx)
  ctx.targets.all known.contains && !(ctx.pairs.any (fun p => known.contains p.1 && known.contains p.2))

theorem planned_known_final (ctx : Ctx) (G : List Nat) (a : Nat)
    (hG : SubOf G ctx.leaves) (hm : a ∈ needed ctx) :
    (stateRows ctx G (precompute ctx (levelLimit ctx)) (levelLimit ctx)).contains a = final ctx G a := by
  rw [state_rows_eq ctx G _ _ hG (by omega)]
  exact neg_after_lower ctx G a (levelLimit ctx) (level_limit ctx a hm)

theorem planned_satisfies (ctx : Ctx) (G : List Nat) (hG : SubOf G ctx.leaves) :
    satPlanned ctx (precompute ctx (levelLimit ctx)) G = satisfies ctx G := by
  let know := stateRows ctx G (precompute ctx (levelLimit ctx)) (levelLimit ctx)
  have ht : ctx.targets.all know.contains = ctx.targets.all (final ctx G) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor
    · intro h x hm
      rw [← planned_known_final ctx G x hG (List.mem_append.mpr (Or.inl hm))]
      exact h x hm
    · intro h x hm
      change (stateRows ctx G (precompute ctx (levelLimit ctx)) (levelLimit ctx)).contains x = true
      rw [planned_known_final ctx G x hG (List.mem_append.mpr (Or.inl hm))]
      exact h x hm
  have hp : ctx.pairs.any (fun p => know.contains p.1 && know.contains p.2) =
      ctx.pairs.any (fun p => final ctx G p.1 && final ctx G p.2) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨p,pm,h⟩
      have h1 : p.1 ∈ needed ctx := List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨p,pm,by simp⟩))
      have h2 : p.2 ∈ needed ctx := List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨p,pm,by simp⟩))
      exact ⟨p,pm,by
        rw [← planned_known_final ctx G p.1 hG h1,← planned_known_final ctx G p.2 hG h2]; exact h⟩
    · rintro ⟨p,pm,h⟩
      have h1 : p.1 ∈ needed ctx := List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨p,pm,by simp⟩))
      have h2 : p.2 ∈ needed ctx := List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨p,pm,by simp⟩))
      refine ⟨p,pm,?_⟩
      change ((stateRows ctx G (precompute ctx (levelLimit ctx)) (levelLimit ctx)).contains p.1 &&
        (stateRows ctx G (precompute ctx (levelLimit ctx)) (levelLimit ctx)).contains p.2) = true
      rw [planned_known_final ctx G p.1 hG h1,planned_known_final ctx G p.2 hG h2]
      exact h
  change (ctx.targets.all know.contains && !(ctx.pairs.any (fun p => know.contains p.1 && know.contains p.2))) = _
  rw [ht,hp]
  rfl

theorem sub_trans {a b c : List Nat} (ab : SubOf a b) (bc : SubOf b c) : SubOf a c := by
  induction bc generalizing a with
  | nil => cases ab; exact .nil
  | cons bc ih =>
    cases ab with
    | nil => exact .nil
    | cons ab => exact .cons (ih ab)
    | skip ab => exact .skip (ih ab)
  | skip bc ih => exact .skip (ih ab)

-- Evaluate each candidate subset just once on the same cached plans.
def groupTable (ctx : Ctx) (plans : List Plan) : List (List Nat × Bool) :=
  (subsets ctx.leaves).map (fun G => (G,satPlanned ctx plans G))

def lookupGroup (G : List Nat) : List (List Nat × Bool) → Bool
  | [] => false
  | (h,b)::rs => if h = G then b else lookupGroup G rs

theorem lookup_map_group (G : List Nat) (gs : List (List Nat)) (f : List Nat → Bool)
    (h : G ∈ gs) : lookupGroup G (gs.map (fun u => (u,f u))) = f G := by
  induction gs with
  | nil => contradiction
  | cons a as ih =>
    by_cases eq : a = G
    · simp [lookupGroup,eq]
    · have hm : G ∈ as := by rcases List.mem_cons.mp h with e|e
                             · exact False.elim (eq e.symm)
                             · exact e
      simp [lookupGroup,eq,ih hm]

theorem table_sat_exact (ctx : Ctx) (G : List Nat) (h : SubOf G ctx.leaves) :
    lookupGroup G (groupTable ctx (precompute ctx (levelLimit ctx))) = satisfies ctx G := by
  unfold groupTable
  rw [lookup_map_group G _ _ (SubOf.mem_subsets h)]
  exact planned_satisfies ctx G h

def plannedMin (table : List (List Nat × Bool)) (G : List Nat) : Bool :=
  lookupGroup G table && (subsets G).all (fun q => if q = G then true else !(lookupGroup q table))

theorem planned_min_eq (ctx : Ctx) (G : List Nat) (h : SubOf G ctx.leaves) :
    plannedMin (groupTable ctx (precompute ctx (levelLimit ctx))) G = isMinB ctx G := by
  unfold plannedMin isMinB
  rw [table_sat_exact ctx G h]
  have he : (subsets G).all (fun q => if q = G then true else !(lookupGroup q (groupTable ctx (precompute ctx (levelLimit ctx))))) =
      (subsets G).all (fun q => if q = G then true else !(satisfies ctx q)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor
    · intro hh q hm
      have hq := sub_trans (mem_subsets_SubOf G q hm) h
      rw [← table_sat_exact ctx q hq]
      exact hh q hm
    · intro hh q hm
      have hq := sub_trans (mem_subsets_SubOf G q hm) h
      rw [table_sat_exact ctx q hq]
      exact hh q hm
  rw [he]

def runScc (ctx : Ctx) : List (List Nat) :=
  if inputOK ctx then
    let plans := precompute ctx (levelLimit ctx)
    let table := groupTable ctx plans
    (subsets ctx.leaves).filter (plannedMin table)
  else []

theorem scc_run_identical (ctx : Ctx) : runScc ctx = run ctx := by
  unfold runScc run
  split
  · rename_i hok
    apply List.filter_congr
    intro G hm
    exact planned_min_eq ctx G (mem_subsets_SubOf ctx.leaves G hm)
  · rfl

-- Count actual materialized sweep invocations, separately from vertex
-- predicates, arc scans and the exponentially many output candidates.
def countedReach (g : Graph) : Nat → List Nat → List Nat × Nat
  | 0,xs => (xs,0)
  | n+1,xs => let r := countedReach g n (reachListStep g xs); (r.1,r.2+1)

theorem counted_reach_exact (g : Graph) (n : Nat) (xs : List Nat) :
    countedReach g n xs = (reachIter g n xs,n) := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => simp [countedReach,reachIter,ih]

def countedSweep (vs : List Nat) (f : BState → BState) : List (List Nat) → List Nat → List Nat × Nat
  | [],xs => (xs,0)
  | c::cs,xs => let q := countedSweep vs f cs (blockRows vs f c xs); (q.1,q.2+1)

theorem counted_sweep_exact (vs : List Nat) (f : BState → BState) (cs : List (List Nat)) (xs : List Nat) :
    countedSweep vs f cs xs = (sweepRows vs f cs xs,cs.length) := by
  induction cs generalizing xs with
  | nil => rfl
  | cons c cs ih => simp [countedSweep,sweepRows,ih]

def countedIter (vs : List Nat) (f : BState → BState) (cs : List (List Nat)) :
    Nat → List Nat → List Nat × Nat
  | 0,xs => (xs,0)
  | n+1,xs =>
    let s := countedSweep vs f cs xs
    let r := countedIter vs f cs n s.1
    (r.1,s.2+r.2)

theorem counted_iter_exact (vs : List Nat) (f : BState → BState) (cs : List (List Nat)) (n : Nat) (xs : List Nat) :
    countedIter vs f cs n xs = (iterRows vs f cs n xs,n*cs.length) := by
  induction n generalizing xs with
  | zero => simp [countedIter,iterRows]
  | succ n ih => simp [countedIter,iterRows,counted_sweep_exact,ih,Nat.succ_mul,Nat.add_comm]

theorem layer_component_bill (ctx : Ctx) (G lower : List Nat) (k : Nat) (p : Plan) :
    countedIter p.graph.verts (stepK ctx G lower.contains k) p.blocks (p.graph.verts.length+1) [] =
    (layerRows ctx G lower k p,(p.graph.verts.length+1)*p.blocks.length) :=
  counted_iter_exact _ _ _ _ _

def precomputeRounds (g : Graph) : Nat :=
  (g.verts.map (fun u => (countedReach g (g.verts.length+1) [u]).2)).sum

theorem precompute_round_bill (g : Graph) :
    precomputeRounds g = g.verts.length * (g.verts.length+1) := by
  unfold precomputeRounds
  simp only [counted_reach_exact]
  have h (xs : List Nat) (n : Nat) : (xs.map (fun _ => n)).sum = xs.length*n := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  exact h _ _

end Route4Scc116
