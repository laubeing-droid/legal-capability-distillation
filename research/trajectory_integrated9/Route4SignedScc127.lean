import Std
import Route4Scc116
import SignedQueue26
import RuleQueueJoin

namespace Route4SignedScc127
open SignedQueue26 Route4Scc116
variable {n p r : Nat}

def netGraph (g : Net n) : Graph :=
  ⟨List.range n,(List.finRange n).flatMap (fun a => (g.fan a).map (fun b => (a.val,b.val)))⟩

theorem net_arc_vertices (g : Net n) (u v : Nat) (h : (u,v) ∈ (netGraph g).arcs) :
    u ∈ (netGraph g).verts ∧ v ∈ (netGraph g).verts := by
  obtain ⟨a,am,hh⟩ := List.mem_flatMap.mp h
  obtain ⟨b,bm,e⟩ := List.mem_map.mp hh
  cases e
  exact ⟨List.mem_range.mpr a.isLt,List.mem_range.mpr b.isLt⟩

def makeNetPlan (g : Net n) : Plan :=
  let gr := netGraph g
  let rel := relation gr
  ⟨gr,rel,(components gr rel).mergeSort (fun a b => decide (compRank gr rel a ≤ compRank gr rel b)),
    condensation gr rel⟩

theorem net_plan_partition (g : Net n) (a b : List Nat)
    (ha : a ∈ (makeNetPlan g).blocks) (hb : b ∈ (makeNetPlan g).blocks)
    (x : Nat) (ax : x ∈ a) (bx : x ∈ b) : a = b := by
  have hp : (makeNetPlan g).blocks.Perm (components (netGraph g) (relation (netGraph g))) :=
    List.mergeSort_perm _ _
  exact components_partition _ a b (hp.mem_iff.mp ha) (hp.mem_iff.mp hb) x ax bx

theorem net_plan_covers (g : Net n) (a : Nat) (h : a < n) :
    ∃ c ∈ (makeNetPlan g).blocks, a ∈ c := by
  have hp : (makeNetPlan g).blocks.Perm (components (netGraph g) (relation (netGraph g))) :=
    List.mergeSort_perm _ _
  obtain ⟨c,cm,am⟩ := components_cover (netGraph g) a (List.mem_range.mpr h)
  exact ⟨c,hp.mem_iff.mpr cm,am⟩

theorem net_condensation_strict (g : Net n) (a b : List Nat)
    (h : (a,b) ∈ (makeNetPlan g).condensed) :
    compRank (netGraph g) (relation (netGraph g)) a <
      compRank (netGraph g) (relation (netGraph g)) b := by
  change (a,b) ∈ condensation (netGraph g) (relation (netGraph g)) at h
  unfold condensation at h
  obtain ⟨e,em,he⟩ := List.mem_filterMap.mp ((Route4Skeleton116.unique_mem _ _).mp h)
  rcases e with ⟨u,v⟩
  dsimp at he
  split at he
  · contradiction
  · rename_i ne
    cases he
    obtain ⟨hu,hv⟩ := net_arc_vertices g u v em
    have path : Reach (netGraph g) u v := .extend (.same hu) em hv
    have noBack : ¬ Reach (netGraph g) v u :=
      fun rev => ne (component_eq_of_mutual _ _ _ ⟨path,rev⟩)
    rw [representative_rank _ _ hu,representative_rank _ _ hv]
    exact rank_strict _ _ _ path noBack

-- Exact finite signed-confirmation semantics already implemented by SignedQueue26.
-- False here means no confirmed signed proof, not the truth of its opposite.
def asCounter (n : Nat) (s : BState) : SignedQueue26.State n :=
  fun i => if s i.val then 0 else 1

theorem counter_zero (n : Nat) (s : BState) (i : Fin n) :
    asCounter n s i = 0 ↔ s i.val = true := by
  by_cases h : s i.val = true <;> simp [asCounter,h]

theorem votes_tags_only (g : Net n) (a b : SignedQueue26.State n)
    (h : ∀ i, a i = 0 ↔ b i = 0) (j : Fin n) : votes g a j = votes g b j := by
  unfold votes paid sum
  have eq (i : Fin n) : (if a i = 0 then (g.fan i).count j else 0) =
      (if b i = 0 then (g.fan i).count j else 0) := by
    by_cases ha : a i = 0
    · simp [ha,(h i).mp ha]
    · have hb : b i ≠ 0 := fun z => ha ((h i).mpr z)
      simp [ha,hb]
  rw [show (fun i : Fin n => if a i = 0 then (g.fan i).count j else 0) =
    (fun i : Fin n => if b i = 0 then (g.fan i).count j else 0) from funext eq]

def gateStep (g : Net n) (s : BState) (a : Nat) : Bool :=
  if h : a < n then s a || decide (g.need ⟨a,h⟩ ≤ votes g (asCounter n s) ⟨a,h⟩) else s a

theorem gate_infl (g : Net n) : Infl (gateStep g) := by
  intro s a ha; unfold gateStep; split <;> simp [ha]

theorem gate_mono (g : Net n) : Mono (gateStep g) := by
  intro s t ht a h
  by_cases ha : a < n
  · simp only [gateStep,dif_pos ha,Bool.or_eq_true,decide_eq_true_eq] at h ⊢
    rcases h with hs | fire
    · exact Or.inl (ht a hs)
    · have below : SignedQueue26.Below (asCounter n s) (asCounter n t) :=
        fun i h => (counter_zero n t i).mpr (ht i.val ((counter_zero n s i).mp h))
      exact Or.inr (Nat.le_trans fire (monotone g _ _ below ⟨a,ha⟩))
  · simp [gateStep,ha] at h ⊢
    exact ht a h

def oldConfirmed (g : Net n) (a : Nat) : Bool :=
  if h : a < n then decide (solve g ⟨a,h⟩ = 0) else false

theorem old_counter (g : Net n) (i : Fin n) :
    asCounter n (oldConfirmed g) i = 0 ↔ solve g i = 0 := by
  rw [counter_zero]; simp [oldConfirmed,i.isLt]

theorem old_gate_fixed (g : Net n) : gateStep g (oldConfirmed g) = oldConfirmed g := by
  funext a
  by_cases h : a < n
  · simp only [gateStep,dif_pos h]
    rw [votes_tags_only g (asCounter n (oldConfirmed g)) (solve g) (old_counter g)]
    simp only [oldConfirmed,dif_pos h]
    have eq := fixed g ⟨a,h⟩
    by_cases hf : solve g ⟨a,h⟩ = 0
    · simp [hf]
    · have hn : ¬ g.need ⟨a,h⟩ ≤ votes g (solve g) ⟨a,h⟩ := fun z => hf (eq.mpr z)
      simp [hf,hn]
  · simp [gateStep,h]

theorem closed_implies_old_below (g : Net n) (s : BState) (h : gateStep g s = s) (i : Fin n)
    (old : solve g i = 0) : s i.val = true := by
  have cl : Closed g (asCounter n s) := by
    intro j hj
    have hh := congrFun h j.val
    simp [gateStep,j.isLt,hj] at hh
    exact (counter_zero n s j).mpr hh
  exact (counter_zero n s i).mp (least g _ cl i old)

def confirmedRows (g : Net n) : List Nat :=
  let pl := makeNetPlan g
  iterRows pl.graph.verts (gateStep g) pl.blocks (n+1) []

theorem signed_scc_same (g : Net n) (i : Fin n) :
    i.val ∈ confirmedRows g ↔ solve g i = 0 := by
  let pl := makeNetPlan g
  let vs := pl.graph.verts
  let f := gateStep g
  let sw := sweep f pl.blocks
  let st := StratifiedGaps.iterateB sw (n+1) (fun _ => false)
  have out : ∀ s a, a ∉ vs → f s a = s a := by
    intro s a h
    have h' : ¬a < n := fun q => h (List.mem_range.mpr q)
    simp [f,gateStep,h']
  have supp : ∀ s, (∀ a, a ∉ vs → s a = false) → ∀ a, a ∉ vs → f s a = false :=
    fun s h a ha => (out s a ha).trans (h a ha)
  have hf : sw st = st := by
    apply StratifiedGaps.finiteClosure sw vs _ (sweep_infl f pl.blocks (gate_infl g))
      (sweep_support f pl.blocks vs supp)
    · intro a h; rfl
    · change (List.range n).length < StratifiedGaps.activeCount (fun _ => false) (List.range n) + (n+1)
      simp; omega
  have cover : ∀ a ∈ vs, ∃ c ∈ pl.blocks, a ∈ c :=
    fun a h => net_plan_covers g a (List.mem_range.mp h)
  have fixed := fixed_sweep_closed f pl.blocks vs (gate_infl g) (gate_mono g) cover out st hf
  have belowOld : Route4Scc116.Below st (oldConfirmed g) := by
    apply StratifiedGaps.iterateB_below sw _ (sweep_mono f pl.blocks (gate_mono g)) (sweep_fixed_model f pl.blocks _ (old_gate_fixed g))
    intro a ha; contradiction
  have actual : (confirmedRows g).contains = st := by
    unfold confirmedRows
    exact iter_rows_equal _ _ _ _ [] out (by simp)
  rw [← List.contains_iff_mem,actual]
  constructor
  · intro h
    have h' := belowOld i.val h
    simpa [oldConfirmed,i.isLt] using h'
  · exact closed_implies_old_below g st fixed i

-- The original least closed signed label is unique, even if other fixed
-- Boolean interpretations exist. No other fixed point is selected.
def LeastLabels (g : Net n) (s : SignedQueue26.State n) : Prop :=
  Closed g s ∧ ∀ x, Closed g x → SignedQueue26.Below s x

theorem least_labels_unique (g : Net n) (a b : SignedQueue26.State n)
    (ha : LeastLabels g a) (hb : LeastLabels g b) (i : Fin n) :
    a i = 0 ↔ b i = 0 := ⟨ha.2 b hb.1 i,hb.2 a ha.1 i⟩

theorem book_scc_exact (b : RuleGate28.Book p r) (z : RuleGate28.Pin p r) :
    (RuleGate28.addr z).val ∈ confirmedRows (RuleQueueJoin.compiledNet b) ↔ RuleGate28.Proof b z :=
  (signed_scc_same _ _).trans (RuleQueueJoin.book_tag_equivalence b z)

inductive Label where | proved | refuted | undecided deriving DecidableEq, Repr

def label (b : RuleGate28.Book p r) (z : RuleGate28.Pin p r) : Label :=
  let rs := confirmedRows (RuleQueueJoin.compiledNet b)
  if (RuleGate28.addr z).val ∈ rs then .proved
  else if (RuleGate28.addr (RuleGate28.flip z)).val ∈ rs then .refuted else .undecided

theorem labels_exact (b : RuleGate28.Book p r) (z : RuleGate28.Pin p r) :
    (label b z = .proved ↔ RuleGate28.Proof b z) ∧
    (label b z = .refuted ↔ RuleGate28.Proof b (RuleGate28.flip z)) ∧
    (label b z = .undecided ↔ ¬ RuleGate28.Proof b z ∧ ¬ RuleGate28.Proof b (RuleGate28.flip z)) := by
  classical
  have h1 := book_scc_exact b z
  have h2 := book_scc_exact b (RuleGate28.flip z)
  by_cases hp : RuleGate28.Proof b z
  · have hn := RuleGate28.exclusive b z hp
    simp [label,h1.mpr hp, hp,hn]
  · have hn : (RuleGate28.addr z).val ∉ confirmedRows (RuleQueueJoin.compiledNet b) := fun h => hp (h1.mp h)
    by_cases ho : RuleGate28.Proof b (RuleGate28.flip z)
    · simp [label,hn,h2.mpr ho,hp,ho]
    · have he : (RuleGate28.addr (RuleGate28.flip z)).val ∉ confirmedRows (RuleQueueJoin.compiledNet b) := fun h => ho (h2.mp h)
      simp [label,hn,he,hp,ho]

theorem unsupported_loop_stays_undecided :
    label RuleGate28.loopBook (.soft 0,true) = .undecided := by
  apply (labels_exact RuleGate28.loopBook (.soft 0,true)).2.2.mpr
  exact ⟨fun h => RuleGate28.unknown true ((RuleGate28.equivalent _ _).mpr h),
    fun h => RuleGate28.unknown false ((RuleGate28.equivalent _ _).mpr h)⟩

def supportedCycle : Net 2 where
  need i := if i = 0 then 0 else 1
  fan i := if i = 0 then [1] else [0]

theorem supported_cycle_resolved :
    0 ∈ confirmedRows supportedCycle ∧ 1 ∈ confirmedRows supportedCycle := by
  exact ⟨(signed_scc_same supportedCycle (0 : Fin 2)).mpr (by decide),
    (signed_scc_same supportedCycle (1 : Fin 2)).mpr (by decide)⟩

-- Independently refuse to call arbitrary Boolean fixed point completion
-- unique; this is not an alternate stable-model adoption or a negation rule.
def assignments : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (assignments n).map (false::·) ++ (assignments n).map (true::·)

theorem assignments_exact (n : Nat) (xs : List Bool) : xs ∈ assignments n ↔ xs.length = n := by
  induction n generalizing xs with
  | zero => cases xs <;> simp [assignments]
  | succ n ih =>
    cases xs with
    | nil => simp [assignments]
    | cons b bs => cases b <;> simp [assignments,ih]

def valueAt (xs : List Bool) (i : Fin n) : Bool := xs[i.val]?.getD false
def candidateCounter (xs : List Bool) : SignedQueue26.State n := fun i => if valueAt xs i then 0 else 1

def exactModel (g : Net n) (xs : List Bool) : Prop :=
  xs.length = n ∧ ∀ i, candidateCounter xs i = 0 ↔ g.need i ≤ votes g (candidateCounter xs) i

def fixedCheck (g : Net n) (xs : List Bool) : Bool :=
  decide (xs.length = n) && (List.finRange n).all (fun i =>
    decide (candidateCounter xs i = 0 ↔ g.need i ≤ votes g (candidateCounter xs) i))

theorem fixedCheck_exact (g : Net n) (xs : List Bool) : fixedCheck g xs = true ↔ exactModel g xs := by
  simp [fixedCheck,exactModel,List.all_eq_true]

def fixedModels (g : Net n) : List (List Bool) := (assignments n).filter (fixedCheck g)

theorem fixed_models_exact (g : Net n) (xs : List Bool) :
    xs ∈ fixedModels g ↔ exactModel g xs := by
  rw [fixedModels,List.mem_filter,assignments_exact,fixedCheck_exact]
  exact ⟨And.right,fun h => ⟨h.1,h⟩⟩

def forced (g : Net n) (i : Fin n) : Option Bool :=
  match fixedModels g with
  | [] => none
  | xs::rest =>
    if (xs::rest).all (fun y => decide (valueAt y i = valueAt xs i)) then some (valueAt xs i) else none

theorem forced_exact (g : Net n) (i : Fin n) (b : Bool) :
    forced g i = some b ↔ (∃ xs, exactModel g xs) ∧ ∀ xs, exactModel g xs → valueAt xs i = b := by
  unfold forced
  cases h : fixedModels g with
  | nil =>
    constructor
    · simp
    · rintro ⟨⟨xs,hm⟩,_⟩
      have he := (fixed_models_exact g xs).mpr hm
      simp [h] at he
  | cons x xs =>
    change (if (x::xs).all (fun y => decide (valueAt y i = valueAt x i)) then some (valueAt x i) else none) = some b ↔ _
    constructor
    · intro ok
      by_cases all : (x::xs).all (fun y => decide (valueAt y i = valueAt x i)) = true
      · rw [if_pos all] at ok
        have eq := Option.some.inj ok
        subst b
        refine ⟨⟨x,(fixed_models_exact g x).mp (by simp [h])⟩,?_⟩
        intro y hy
        have hm : y ∈ x::xs := by rw [← h]; exact (fixed_models_exact g y).mpr hy
        exact of_decide_eq_true (List.all_eq_true.mp all y hm)
      · simp [all] at ok
    · rintro ⟨_,agree⟩
      have xModel := (fixed_models_exact g x).mp (by simp [h])
      have hx := agree x xModel
      have all : (x::xs).all (fun y => decide (valueAt y i = valueAt x i)) = true := by
        apply List.all_eq_true.mpr
        intro y hm
        have hy := (fixed_models_exact g y).mp (by rw [h]; exact hm)
        exact decide_eq_true ((agree y hy).trans hx.symm)
      rw [if_pos all,hx]

theorem disagreement_refuses_unique (g : Net n) (i : Fin n) (a b : List Bool)
    (ha : exactModel g a) (hb : exactModel g b) (ne : valueAt a i ≠ valueAt b i) :
    forced g i = none := by
  cases h : forced g i with
  | none => rfl
  | some v =>
    have h1 := (forced_exact g i v).mp h
    exact False.elim (ne ((h1.2 a ha).trans (h1.2 b hb).symm))

theorem candidate_counter_zero (xs : List Bool) (i : Fin n) :
    candidateCounter xs i = 0 ↔ valueAt xs i = true := by
  by_cases h : valueAt xs i = true <;> simp [candidateCounter,h]

def encodeState (x : SignedQueue26.State n) : List Bool := List.ofFn (fun i => decide (x i = 0))

theorem encode_value (x : SignedQueue26.State n) (i : Fin n) :
    valueAt (encodeState x) i = decide (x i = 0) := by
  simp [valueAt,encodeState,i.isLt]

theorem encode_exact_model (g : Net n) (x : SignedQueue26.State n)
    (h : ∀ i, x i = 0 ↔ g.need i ≤ votes g x i) :
    exactModel g (encodeState x) := by
  refine ⟨by simp [encodeState],?_⟩
  intro i
  have he : ∀ j, candidateCounter (encodeState x) j = 0 ↔ x j = 0 := by
    intro j; simp [candidate_counter_zero,encode_value]
  rw [he,votes_tags_only g _ x he]
  exact h i

theorem old_two_fixed_models_refuse_unique :
    forced SignedQueue26.pair (0 : Fin 4) = none := by
  have h := SignedQueue26.held
  have hTrue := h.2.2.2.2.2.2.1
  have af := h.2.2.2.2.2.2.2
  have ht : ∀ i, SignedQueue26.choice true i = 0 ↔ SignedQueue26.pair.need i ≤ votes SignedQueue26.pair (SignedQueue26.choice true) i := by simpa [totalCheck,List.all_eq_true] using hTrue
  have hf : ∀ i, SignedQueue26.choice false i = 0 ↔ SignedQueue26.pair.need i ≤ votes SignedQueue26.pair (SignedQueue26.choice false) i := by simpa [totalCheck,List.all_eq_true] using af
  apply disagreement_refuses_unique SignedQueue26.pair 0 _ _ (encode_exact_model _ _ ht) (encode_exact_model _ _ hf)
  simp [encode_value,choice]


theorem old_model_exists (g : Net n) : exactModel g (encodeState (solve g)) :=
  encode_exact_model g (solve g) (fixed g)

theorem no_unique_fixed_tag_iff (g : Net n) (i : Fin n) :
    forced g i = none ↔
      ∃ a b, exactModel g a ∧ exactModel g b ∧ valueAt a i ≠ valueAt b i := by
  constructor
  · intro h
    classical
    apply Classical.byContradiction
    intro no
    let a := encodeState (solve g)
    have ha : exactModel g a := old_model_exists g
    have eqs : ∀ b, exactModel g b → valueAt b i = valueAt a i := by
      intro b hb
      apply Classical.byContradiction
      intro neq
      exact no ⟨b,a,hb,ha,neq⟩
    have forced' := (forced_exact g i (valueAt a i)).mpr ⟨⟨a,ha⟩,eqs⟩
    rw [h] at forced'; contradiction
  · rintro ⟨a,b,ha,hb,ne⟩
    exact disagreement_refuses_unique g i a b ha hb ne

end Route4SignedScc127
