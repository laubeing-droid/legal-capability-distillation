import Std
import StratifiedGaps
import StratifiedWitness

namespace Route4Skeleton116
open StratifiedGaps StratifiedWitness

-- Ordered canonical set representation, preserving original rule identity.
def unique [DecidableEq α] : List α → List α
  | [] => []
  | x::xs => if x ∈ xs then unique xs else x::unique xs

theorem unique_mem [DecidableEq α] (xs : List α) (a : α) :
    a ∈ unique xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [unique]
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · simp [unique,h,ih]; intro eq; subst a; exact h
    · simp [unique,h,ih]

theorem unique_nodup [DecidableEq α] (xs : List α) : (unique xs).Nodup := by
  induction xs with
  | nil => simp [unique]
  | cons x xs ih => by_cases h : x ∈ xs <;> simp [unique,h,ih,unique_mem]

def nodePool (ctx : Ctx) (G : List Nat) : List Node :=
  unique ((carrier ctx G).flatMap (fun a =>
    ⟨a,none⟩ :: ((List.range ctx.rules.length).map (fun i => ⟨a,some i⟩))))

theorem checked_node_in_pool (ctx : Ctx) (G seen : List Nat) (n : Node)
    (h : nodeOK ctx G seen n = true) : n ∈ nodePool ctx G := by
  unfold nodePool; rw [unique_mem]
  cases e : n.ruleIndex with
  | none =>
    have hb : base ctx G n.atom = true := by simpa [nodeOK,e] using h
    have ha : n.atom ∈ carrier ctx G := by
      simp [base] at hb
      simp [carrier]
      exact hb.elim Or.inl (fun x => Or.inr (Or.inl x))
    apply List.mem_flatMap.mpr
    refine ⟨n.atom,ha,?_⟩
    cases n; simp_all
  | some i =>
    cases hr : ctx.rules[i]? with
    | none => simp [nodeOK,e,hr] at h
    | some r =>
      have a : ready ctx G seen n.atom r = true := by simpa [nodeOK,e,hr] using h
      have hc : r.concl = n.atom := by
        simp [ready] at a
        exact a.1.1.1
      have ha : n.atom ∈ carrier ctx G := by
        simp [carrier,← hc]
        exact Or.inr (Or.inr ⟨r,List.mem_of_getElem? hr,rfl⟩)
      have hi : i < ctx.rules.length := (List.getElem?_eq_some_iff.mp hr).1
      apply List.mem_flatMap.mpr
      refine ⟨n.atom,ha,?_⟩
      cases n; simp_all

-- Independent semantic restriction: one chosen justification per atom, in
-- topological replay order. No arbitrary unfolding of positive self-cycles.
def TraceOK (ctx : Ctx) (G seen : List Nat) : List Node → Prop
  | [] => True
  | n::ns => n ∈ nodePool ctx G ∧ n.atom ∉ seen ∧ nodeOK ctx G seen n = true ∧
      TraceOK ctx G (seen++[n.atom]) ns

def enumTraces (ctx : Ctx) (G : List Nat) : Nat → List Nat → List (List Node)
  | 0,_ => [[]]
  | fuel+1,seen => [] :: (nodePool ctx G).flatMap (fun n =>
    if n.atom ∉ seen ∧ nodeOK ctx G seen n = true then
      (enumTraces ctx G fuel (seen++[n.atom])).map (fun ns => n::ns)
    else [])

theorem enum_traces_exact (ctx : Ctx) (G seen : List Nat) (fuel : Nat) (xs : List Node) :
    xs ∈ enumTraces ctx G fuel seen ↔ xs.length ≤ fuel ∧ TraceOK ctx G seen xs := by
  induction fuel generalizing seen xs with
  | zero =>
    cases xs <;> simp [enumTraces,TraceOK]
  | succ fuel ih =>
    cases xs with
    | nil => simp [enumTraces,TraceOK]
    | cons x xs =>
      constructor
      · intro h
        simp only [enumTraces,List.mem_cons,List.cons_ne_nil,false_or,List.mem_flatMap] at h
        obtain ⟨n,hn,hm⟩ := h
        split at hm
        · rename_i good
          obtain ⟨ns,hm,eq⟩ := List.mem_map.mp hm
          cases eq
          obtain ⟨hl,hv⟩ := (ih _ _).mp hm
          exact ⟨by simp; omega,hn,good.1,good.2,hv⟩
        · simp at hm
      · rintro ⟨hl,hn,hfresh,hcheck,hv⟩
        simp only [enumTraces,List.mem_cons,List.cons_ne_nil,false_or,List.mem_flatMap]
        refine ⟨x,hn,?_⟩
        rw [if_pos ⟨hfresh,hcheck⟩]
        exact List.mem_map.mpr ⟨xs,(ih _ _).mpr ⟨by simp at hl; omega,hv⟩,rfl⟩

theorem trace_check (ctx : Ctx) (G seen : List Nat) (xs : List Node)
    (h : TraceOK ctx G seen xs) : check ctx G seen xs = true := by
  induction xs generalizing seen with
  | nil => rfl
  | cons n ns ih => simp only [check,Bool.and_eq_true]; exact ⟨h.2.2.1,ih _ h.2.2.2⟩

theorem trace_in_pool (ctx : Ctx) (G seen : List Nat) (xs : List Node) (h : TraceOK ctx G seen xs) :
    ∀ n ∈ xs, n ∈ nodePool ctx G ∧ n.atom ∉ seen := by
  induction xs generalizing seen with
  | nil => simp
  | cons n ns ih =>
    intro r hm
    rcases List.mem_cons.mp hm with eq | mem
    · subst r; exact ⟨h.1,h.2.1⟩
    · obtain ⟨pm,ne⟩ := ih _ h.2.2.2 r mem
      exact ⟨pm,fun a => ne (List.mem_append.mpr (Or.inl a))⟩

theorem trace_atom_unique (ctx : Ctx) (G seen : List Nat) (xs : List Node) (h : TraceOK ctx G seen xs) :
    (atoms xs).Nodup := by
  induction xs generalizing seen with
  | nil => simp [atoms]
  | cons n ns ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_,ih _ h.2.2.2⟩
    intro hm
    obtain ⟨r,rm,eq⟩ := List.mem_map.mp hm
    have bad := (trace_in_pool ctx G (seen++[n.atom]) ns h.2.2.2 r rm).2
    exact bad (by simp [eq])

theorem trace_node_unique (ctx : Ctx) (G seen : List Nat) (xs : List Node) (h : TraceOK ctx G seen xs) :
    xs.Nodup := by
  induction xs generalizing seen with
  | nil => simp
  | cons n ns ih =>
    refine List.nodup_cons.mpr ⟨?_,ih _ h.2.2.2⟩
    intro mem
    exact (trace_in_pool ctx G (seen++[n.atom]) ns h.2.2.2 n mem).2 (by simp)

theorem nodup_le [DecidableEq α] (xs ys : List α) (nd : xs.Nodup)
    (inc : ∀ a ∈ xs, a ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have hn := List.nodup_cons.mp nd
    have my := inc x List.mem_cons_self
    have hh := ih (ys.erase x) hn.2
      (fun a hm => (List.mem_erase_of_ne (a := a) (b := x) (fun eq => hn.1 (by simpa [eq] using hm))).mpr
        (inc a (List.mem_cons_of_mem _ hm)))
    rw [List.length_erase_of_mem my] at hh
    have hy : 0 < ys.length := List.length_pos_of_mem my
    simp; omega

theorem trace_bounded (ctx : Ctx) (G seen : List Nat) (xs : List Node)
    (h : TraceOK ctx G seen xs) : xs.length ≤ (nodePool ctx G).length :=
  nodup_le xs _ (trace_node_unique ctx G seen xs h)
    (fun n hm => (trace_in_pool ctx G seen xs h n hm).1)

def canonical (ctx : Ctx) (G : List Nat) (xs : List Node) : List Node :=
  (nodePool ctx G).filter (fun n => decide (n ∈ xs))

theorem canonical_mem (ctx : Ctx) (G : List Nat) (xs : List Node) (n : Node) :
    n ∈ canonical ctx G xs ↔ n ∈ nodePool ctx G ∧ n ∈ xs := by simp [canonical]

theorem canonical_nodup (ctx : Ctx) (G : List Nat) (xs : List Node) :
    (canonical ctx G xs).Nodup := (unique_nodup _).sublist List.filter_sublist

theorem canonical_same_members (ctx : Ctx) (G : List Nat) (xs ys : List Node)
    (h : ∀ n ∈ nodePool ctx G, n ∈ xs ↔ n ∈ ys) :
    canonical ctx G xs = canonical ctx G ys := by
  unfold canonical
  apply List.filter_congr
  intro n hm; simp [h n hm]

def ValidSkeleton (ctx : Ctx) (G : List Nat) (t : Nat) (s : List Node) : Prop :=
  ∃ trace, TraceOK ctx G [] trace ∧ t ∈ atoms trace ∧ s = canonical ctx G trace

def menu (ctx : Ctx) (G : List Nat) (t : Nat) : List (List Node) :=
  unique (((enumTraces ctx G (nodePool ctx G).length []).filter
    (fun tr => (atoms tr).contains t)).map (canonical ctx G))

theorem menu_exact (ctx : Ctx) (G : List Nat) (t : Nat) (s : List Node) :
    s ∈ menu ctx G t ↔ ValidSkeleton ctx G t s := by
  unfold menu ValidSkeleton
  rw [unique_mem]
  constructor
  · intro h
    obtain ⟨tr,hm,e⟩ := List.mem_map.mp h
    have hf := List.mem_filter.mp hm
    have ok := ((enum_traces_exact ctx G [] _ tr).mp hf.1).2
    exact ⟨tr,ok,List.contains_iff_mem.mp hf.2,e.symm⟩
  · rintro ⟨tr,ok,ht,e⟩
    exact List.mem_map.mpr ⟨tr,List.mem_filter.mpr
      ⟨(enum_traces_exact ctx G [] _ tr).mpr ⟨trace_bounded ctx G [] tr ok,ok⟩,
         List.contains_iff_mem.mpr ht⟩,e.symm⟩

def StrictSubset (a b : List Node) : Prop :=
  (∀ n ∈ a, n ∈ b) ∧ ∃ n ∈ b, n ∉ a
instance (a b : List Node) : Decidable (StrictSubset a b) := by unfold StrictSubset; infer_instance

def minimalMenu (ctx : Ctx) (G : List Nat) (t : Nat) : List (List Node) :=
  let m := menu ctx G t
  m.filter (fun s => !(m.any (fun r => decide (StrictSubset r s))))

theorem minimal_menu_exact (ctx : Ctx) (G : List Nat) (t : Nat) (s : List Node) :
    s ∈ minimalMenu ctx G t ↔ ValidSkeleton ctx G t s ∧
      ∀ r, ValidSkeleton ctx G t r → ¬ StrictSubset r s := by
  simp [minimalMenu,menu_exact]

theorem minimal_menu_no_duplicate (ctx : Ctx) (G : List Nat) (t : Nat) :
    (minimalMenu ctx G t).Nodup := (unique_nodup _).sublist List.filter_sublist

theorem strict_length (a b : List Node) (nd : a.Nodup) (h : StrictSubset a b) :
    a.length < b.length := by
  obtain ⟨x,hx,hn⟩ := h.2
  have le := nodup_le a (b.erase x) nd (fun p hp =>
    (List.mem_erase_of_ne (a := p) (b := x) (fun eq => hn (by simpa [eq] using hp))).mpr (h.1 p hp))
  rw [List.length_erase_of_mem hx] at le
  have hb := List.length_pos_of_mem hx
  omega

theorem smallest_is_minimal (ctx : Ctx) (G : List Nat) (t : Nat) (s : List Node)
    (valid : ValidSkeleton ctx G t s)
    (small : ∀ q, ValidSkeleton ctx G t q → s.length ≤ q.length) :
    s ∈ minimalMenu ctx G t := by
  apply (minimal_menu_exact ctx G t s).mpr
  refine ⟨valid,fun r hr sub => ?_⟩
  obtain ⟨tr,_,_,e⟩ := hr
  have nd : r.Nodup := e ▸ canonical_nodup ctx G tr
  have hl := strict_length r s nd sub
  have hs := small r ⟨tr,by assumption,by assumption,e⟩
  omega

theorem minimum_exists (ctx : Ctx) (G : List Nat) (t : Nat)
    (existsValid : ∃ s, ValidSkeleton ctx G t s) : ∃ s, s ∈ minimalMenu ctx G t := by
  let lens := (menu ctx G t).map List.length
  obtain ⟨s,hs⟩ := existsValid
  have nm : s.length ∈ lens := List.mem_map.mpr ⟨s,(menu_exact ctx G t s).mpr hs,rfl⟩
  cases h : lens.min? with
  | none =>
    have empty := List.min?_eq_none_iff.mp h
    simp [empty] at nm
  | some n =>
    obtain ⟨hm,least⟩ := List.min?_eq_some_iff.mp h
    obtain ⟨u,um,ul⟩ := List.mem_map.mp hm
    exact ⟨u,smallest_is_minimal ctx G t u ((menu_exact ctx G t u).mp um) (fun q hq => by
      have qm : q.length ∈ lens := List.mem_map.mpr ⟨q,(menu_exact ctx G t q).mpr hq,rfl⟩
      rw [ul]; exact least _ qm)⟩

-- Earlier verified traces can contain duplicate atoms; retain the first
-- derivation only, which keeps every actual proved atom and all replay checks.
theorem check_mono_seen (ctx : Ctx) (G a b : List Nat) (xs : List Node)
    (inc : ∀ p ∈ a, p ∈ b) (h : check ctx G a xs = true) : check ctx G b xs = true := by
  induction xs generalizing a b with
  | nil => rfl
  | cons n ns ih =>
    have hh : nodeOK ctx G a n = true ∧ check ctx G (a++[n.atom]) ns = true := by simpa only [check,Bool.and_eq_true] using h
    simp only [check,Bool.and_eq_true]
    refine ⟨node_mono ctx G a b n inc hh.1,ih _ _ ?_ hh.2⟩
    intro p pm
    simp only [List.mem_append] at pm ⊢
    exact pm.imp (inc p) id

def firstProofs (seen : List Nat) : List Node → List Node
  | [] => []
  | n::ns => if n.atom ∈ seen then firstProofs seen ns
    else n :: firstProofs (seen++[n.atom]) ns

theorem first_proofs_exact (ctx : Ctx) (G seen : List Nat) (xs : List Node)
    (h : check ctx G seen xs = true) :
    TraceOK ctx G seen (firstProofs seen xs) ∧
    ∀ a, a ∈ seen ++ atoms (firstProofs seen xs) ↔ a ∈ seen ++ atoms xs := by
  induction xs generalizing seen with
  | nil => simp [firstProofs,TraceOK]
  | cons n ns ih =>
    have hh : nodeOK ctx G seen n = true ∧ check ctx G (seen++[n.atom]) ns = true := by simpa only [check,Bool.and_eq_true] using h
    by_cases mem : n.atom ∈ seen
    · have inc : ∀ p ∈ seen++[n.atom], p ∈ seen := by
        intro p hp
        rcases List.mem_append.mp hp with a | b
        · exact a
        · have eq := List.mem_singleton.mp b; simpa [eq] using mem
      obtain ⟨ok,hm⟩ := ih seen (check_mono_seen ctx G _ _ ns inc hh.2)
      refine ⟨by simpa [firstProofs,mem] using ok,?_⟩
      intro a
      have q := hm a
      simp only [atoms,List.mem_append] at q
      simp only [firstProofs,if_pos mem,atoms,List.map_cons,List.mem_append,List.mem_cons]
      constructor
      · intro j; exact (q.mp j).imp id Or.inr
      · rintro (j|eq|k)
        · exact q.mpr (Or.inl j)
        · exact q.mpr (Or.inl (eq ▸ mem))
        · exact q.mpr (Or.inr k)
    · obtain ⟨ok,hm⟩ := ih (seen++[n.atom]) hh.2
      refine ⟨by simp [firstProofs,mem,TraceOK,checked_node_in_pool ctx G seen n hh.1,hh.1,ok],?_⟩
      intro a
      have q := hm a
      simp only [atoms,List.mem_append,List.mem_singleton] at q
      simp only [firstProofs,if_neg mem,atoms,List.map_cons,List.mem_append,List.mem_cons]
      simpa [or_assoc] using q

theorem every_derived_has_minimal_skeleton (ctx : Ctx) (G : List Nat) (t : Nat)
    (hok : inputOK ctx = true) (h : final ctx G t = true) :
    ∃ s, s ∈ minimalMenu ctx G t := by
  have v := traceFor_complete ctx G t hok h
  unfold verified at v
  rw [Bool.and_eq_true,Bool.and_eq_true] at v
  have hc := v.1.2
  have ht := List.contains_iff_mem.mp v.2
  obtain ⟨ok,mem⟩ := first_proofs_exact ctx G [] (traceFor ctx G t) hc
  have hm : t ∈ atoms (firstProofs [] (traceFor ctx G t)) := by
    simpa using (mem t).mpr (by simpa using ht)
  exact minimum_exists ctx G t ⟨canonical ctx G _,_,ok,hm,rfl⟩

structure Package where
  group : List Nat
  target : Nat
  skeleton : List Node
  deriving DecidableEq, Repr

def output (ctx : Ctx) : List Package :=
  unique ((run ctx).flatMap (fun g => ctx.targets.flatMap (fun t =>
    (minimalMenu ctx g t).map (fun s => ⟨g,t,s⟩))))

theorem output_exact (ctx : Ctx) (p : Package) :
    p ∈ output ctx ↔ p.group ∈ run ctx ∧ p.target ∈ ctx.targets ∧
    ValidSkeleton ctx p.group p.target p.skeleton ∧
      ∀ q, ValidSkeleton ctx p.group p.target q → ¬ StrictSubset q p.skeleton := by
  cases p with
  | mk g t s =>
    simp [output,unique_mem,List.mem_flatMap,minimal_menu_exact]
    constructor
    · rintro ⟨a,ha,b,hb,c,hc,rfl,rfl,rfl⟩; exact ⟨ha,hb,hc⟩
    · rintro ⟨ha,hb,hc⟩; exact ⟨g,ha,t,hb,s,hc,rfl,rfl,rfl⟩

theorem output_no_duplicate (ctx : Ctx) : (output ctx).Nodup := unique_nodup _

theorem output_replays_and_group_constraints (ctx : Ctx) (p : Package)
    (h : p ∈ output ctx) :
    isMin ctx p.group ∧ SubOf p.group ctx.leaves ∧
    final ctx p.group p.target = true ∧
    ∃ tr, TraceOK ctx p.group [] tr ∧ check ctx p.group [] tr = true ∧
      p.skeleton = canonical ctx p.group tr := by
  have e := (output_exact ctx p).mp h
  have min := run_sound ctx p.group e.1
  obtain ⟨tr,ok,ht,eq⟩ := e.2.2.1
  have checked := trace_check ctx p.group [] tr ok
  have final' := check_sound ctx p.group [] min.2 tr checked (by simp) p.target (by simpa using ht)
  exact ⟨min.1,min.2,final',tr,ok,checked,eq⟩

theorem every_minimal_group_target (ctx : Ctx) (G : List Nat) (t : Nat)
    (hg : G ∈ run ctx) (ht : t ∈ ctx.targets) : ∃ p ∈ output ctx, p.group = G ∧ p.target = t := by
  have hok : inputOK ctx = true := by
    cases h : inputOK ctx with
    | true => rfl
    | false => rw [run_reject ctx h] at hg; contradiction
  have sat := (run_sound ctx G hg).1.1
  unfold satisfies at sat
  rw [Bool.and_eq_true] at sat
  have fin := all_memB _ _ sat.1 t ht
  obtain ⟨s,hm⟩ := every_derived_has_minimal_skeleton ctx G t hok fin
  have a := (minimal_menu_exact ctx G t s).mp hm
  exact ⟨⟨G,t,s⟩,(output_exact ctx ⟨G,t,s⟩).mpr ⟨hg,ht,a⟩,rfl,rfl⟩


def cost (weight : Nat → Nat) (p : Package) : Nat := (p.group.map weight).sum

def rankedOutput (ctx : Ctx) (weight : Nat → Nat) : List Package :=
  (output ctx).mergeSort (fun a b => decide (cost weight a ≤ cost weight b))

theorem ranked_same (ctx : Ctx) (weight : Nat → Nat) :
    (rankedOutput ctx weight).Perm (output ctx) := List.mergeSort_perm _ _

theorem ranked_nondecreasing (ctx : Ctx) (weight : Nat → Nat) :
    (rankedOutput ctx weight).Pairwise (fun a b => cost weight a ≤ cost weight b) := by
  apply List.Pairwise.imp (R := fun a b : Package => decide (cost weight a ≤ cost weight b) = true)
  · intro a b h; exact of_decide_eq_true h
  · apply List.pairwise_mergeSort
    · intro a b c ab bc; exact decide_eq_true (Nat.le_trans (of_decide_eq_true ab) (of_decide_eq_true bc))
    · intro a b; simp; omega

def cycleCtx : Ctx := ⟨fun _ => 0,[0],[],[⟨0,[0],[]⟩],[],[0]⟩
def cycleNode : Node := ⟨0,some 0⟩

theorem arbitrary_unrolling_checked (n : Nat) (seen : List Nat) (h : 0 ∈ seen) :
    check cycleCtx [] seen (List.replicate n cycleNode) = true := by
  induction n generalizing seen with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    have hn : nodeOK cycleCtx [] seen cycleNode = true := by
      simp [nodeOK,cycleCtx,cycleNode,ready,ruleOK,h]
    simp only [check,Bool.and_eq_true,hn,true_and]
    exact ih (seen++[cycleNode.atom]) (List.mem_append.mpr (Or.inl h))

theorem unbounded_cycle_syntax (n : Nat) :
    check cycleCtx [] [] (⟨0,none⟩ :: List.replicate n cycleNode) = true ∧
    (⟨0,none⟩ :: List.replicate n cycleNode : List Node).length = n+1 := by
  simp only [check,Bool.and_eq_true,List.length_cons,List.length_replicate]
  exact ⟨⟨by decide,arbitrary_unrolling_checked n [0] (by simp)⟩,trivial⟩

end Route4Skeleton116
