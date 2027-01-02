import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
namespace Route4Laminar513

-- Binary uncapped connectors represent arbitrary finite fanout. A pool
-- contributes exactly one outgoing capacity edge, over all its descendants.
inductive Tree where
  | empty
  | loss (id : Nat) (cap : ℝ)
  | fork (left right : Tree)
  | pool (id : Nat) (cap : ℝ) (child : Tree)

def forest : List Tree → Tree
  | [] => .empty
  | t::ts => .fork t (forest ts)

abbrev Alloc : Tree → Type
  | .empty => Unit
  | .loss _ _ => ℝ
  | .fork l r => Alloc l × Alloc r
  | .pool _ _ c => Alloc c

def mass : (t : Tree) → Alloc t → ℝ
  | .empty,_ => 0
  | .loss _ _,a => a
  | .fork l r,a => mass l a.1 + mass r a.2
  | .pool _ _ c,a => mass c a

def Feasible : (t : Tree) → Alloc t → Prop
  | .empty,_ => True
  | .loss _ cap,a => 0 ≤ a ∧ a ≤ cap
  | .fork l r,a => Feasible l a.1 ∧ Feasible r a.2
  | .pool _ cap c,a => Feasible c a ∧ mass c a ≤ cap

theorem feasible_nonnegative (t : Tree) (a : Alloc t) (h : Feasible t a) : 0 ≤ mass t a := by
  induction t with
  | empty => simp [mass]
  | loss id cap => exact h.1
  | fork l r ihl ihr => exact add_nonneg (ihl a.1 h.1) (ihr a.2 h.2)
  | pool id cap c ih => exact ih a h.1

-- Each port flow has precisely the fixed tree topology. The atom ports
-- are input, loss-capacity split and output. Each merge and pool has one
-- outgoing edge and the child ports; no hidden cross-edges are possible.
abbrev Flow : Tree → Type
  | .empty => ℝ
  | .loss _ _ => ℝ × ℝ × ℝ
  | .fork l r => ℝ × Flow l × Flow r
  | .pool _ _ c => ℝ × Flow c

def out : (t : Tree) → Flow t → ℝ
  | .empty,f => f
  | .loss _ _,f => f.2.2
  | .fork _ _,f => f.1
  | .pool _ _ _,f => f.1

def Valid : (t : Tree) → Flow t → Prop
  | .empty,f => f = 0
  | .loss _ cap,f => 0 ≤ f.2.1 ∧ f.2.1 ≤ cap ∧ f.1 = f.2.1 ∧ f.2.1 = f.2.2
  | .fork l r,f => Valid l f.2.1 ∧ Valid r f.2.2 ∧ f.1 = out l f.2.1 + out r f.2.2
  | .pool _ cap c,f => Valid c f.2 ∧ f.1 = out c f.2 ∧ f.1 ≤ cap

def build : (t : Tree) → Alloc t → Flow t
  | .empty,_ => 0
  | .loss _ _,a => (a,a,a)
  | .fork l r,a => (mass l a.1 + mass r a.2,build l a.1,build r a.2)
  | .pool _ _ c,a => (mass c a,build c a)

def extract : (t : Tree) → Flow t → Alloc t
  | .empty,_ => ()
  | .loss _ _,f => f.2.1
  | .fork l r,f => (extract l f.2.1,extract r f.2.2)
  | .pool _ _ c,f => extract c f.2

theorem build_out (t : Tree) (a : Alloc t) : out t (build t a) = mass t a := by
  cases t <;> rfl

theorem extract_build (t : Tree) (a : Alloc t) : extract t (build t a) = a := by
  induction t with
  | empty => cases a; rfl
  | loss id cap => rfl
  | fork l r ihl ihr => simp [build,extract,ihl,ihr]
  | pool id cap c ih => exact ih a

theorem feasible_build (t : Tree) (a : Alloc t) (h : Feasible t a) : Valid t (build t a) := by
  induction t with
  | empty => rfl
  | loss id cap => exact ⟨h.1,h.2,rfl,rfl⟩
  | fork l r ihl ihr => exact ⟨ihl a.1 h.1,ihr a.2 h.2,by change mass l a.1 + mass r a.2 = out l (build l a.1) + out r (build r a.2); rw [build_out,build_out]⟩
  | pool id cap c ih => exact ⟨ih a h.1,(build_out c a).symm,h.2⟩

theorem valid_extract_mass (t : Tree) (f : Flow t) (h : Valid t f) :
    Feasible t (extract t f) ∧ mass t (extract t f) = out t f := by
  induction t with
  | empty => exact ⟨trivial,h.symm⟩
  | loss id cap => exact ⟨⟨h.1,h.2.1⟩,h.2.2.2⟩
  | fork l r ihl ihr =>
    obtain ⟨vl,ml⟩ := ihl f.2.1 h.1
    obtain ⟨vr,mr⟩ := ihr f.2.2 h.2.1
    refine ⟨⟨vl,vr⟩,?_⟩
    change mass l (extract l f.2.1) + mass r (extract r f.2.2) = f.1
    rw [ml,mr]
    exact h.2.2.symm
  | pool id cap c ih =>
    obtain ⟨v,m⟩ := ih f.2 h.1
    have eq : mass c (extract c f.2) = f.1 := m.trans h.2.1.symm
    exact ⟨⟨v,eq ▸ h.2.2⟩,eq⟩

theorem build_extract (t : Tree) (f : Flow t) (h : Valid t f) : build t (extract t f) = f := by
  induction t with
  | empty => exact h.symm
  | loss id cap =>
    rcases f with ⟨i,m,o⟩
    obtain ⟨_,_,a,b⟩ := h
    change i = m at a
    change m = o at b
    subst i; subst o; rfl
  | fork l r ihl ihr =>
    have ml := (valid_extract_mass l f.2.1 h.1).2
    have mr := (valid_extract_mass r f.2.2 h.2.1).2
    change (mass l (extract l f.2.1)+mass r (extract r f.2.2),
      build l (extract l f.2.1),build r (extract r f.2.2)) = f
    rw [ml,mr,ihl _ h.1,ihr _ h.2.1,← h.2.2]
  | pool id cap c ih =>
    have m := (valid_extract_mass c f.2 h.1).2
    change (mass c (extract c f.2),build c (extract c f.2)) = f
    rw [m,ih _ h.1,← h.2.1]

theorem allocation_flow_iff (t : Tree) (a : Alloc t) :
    Feasible t a ↔ ∃ f : Flow t, Valid t f ∧ extract t f = a ∧ out t f = mass t a := by
  constructor
  · intro h; exact ⟨build t a,feasible_build t a h,extract_build t a,build_out t a⟩
  · rintro ⟨f,h,e,_⟩
    rw [← e]
    exact (valid_extract_mass t f h).1

theorem loss_split (id : Nat) (cap : ℝ) (f : Flow (.loss id cap)) (h : Valid (.loss id cap) f) :
    f.1 = f.2.1 ∧ f.2.1 = f.2.2 ∧ 0 ≤ f.2.1 ∧ f.2.1 ≤ cap :=
  ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩

theorem fork_conserves (l r : Tree) (f : Flow (.fork l r)) (h : Valid (.fork l r) f) :
    f.1 = out l f.2.1 + out r f.2.2 := h.2.2

theorem pool_caps (id : Nat) (cap : ℝ) (c : Tree) (f : Flow (.pool id cap c))
    (h : Valid (.pool id cap c) f) : f.1 = out c f.2 ∧ f.1 ≤ cap := h.2

theorem valid_out_nonnegative (t : Tree) (f : Flow t) (h : Valid t f) : 0 ≤ out t f := by
  obtain ⟨a,eq⟩ := valid_extract_mass t f h
  rw [← eq]
  exact feasible_nonnegative t _ a

inductive Node where
  | source | sink
  | lossIn (path : List Bool)
  | lossOut (path : List Bool)
  | collector (path : List Bool)
  deriving DecidableEq, Repr

structure Arc where
  source : Node
  target : Node
  label : Option Nat
  amount : ℝ
  cap : Option ℝ

def Arc.OK (e : Arc) : Prop := 0 ≤ e.amount ∧ ∀ c, e.cap = some c → e.amount ≤ c

-- Flatten the typed flow into actual directed edges. Path labels are
-- structural addresses; distinct children prepend opposite bits.
def arcs : (t : Tree) → Flow t → List Bool → Node → List Arc
  | .empty,f,p,parent => [⟨.collector p,parent,none,f,none⟩]
  | .loss id cap,f,p,parent =>
    [⟨.source,.lossIn p,none,f.1,none⟩,
     ⟨.lossIn p,.lossOut p,some id,f.2.1,some cap⟩,
     ⟨.lossOut p,parent,none,f.2.2,none⟩]
  | .fork l r,f,p,parent =>
    arcs l f.2.1 (false::p) (.collector p) ++
      arcs r f.2.2 (true::p) (.collector p) ++ [⟨.collector p,parent,none,f.1,none⟩]
  | .pool id cap c,f,p,parent =>
    arcs c f.2 (false::p) (.collector p) ++ [⟨.collector p,parent,some id,f.1,some cap⟩]

def network (t : Tree) (f : Flow t) : List Arc := arcs t f [] .sink

theorem arcs_legal (t : Tree) (f : Flow t) (h : Valid t f) (p : List Bool) (target : Node) :
    ∀ e ∈ arcs t f p target, e.OK := by
  induction t generalizing p target with
  | empty =>
    intro e he; simp [arcs] at he; subst e
    have hf : (f : ℝ) = 0 := h
    simp [Arc.OK,hf]
  | loss id cap =>
    intro e he
    simp only [arcs,List.mem_cons,List.not_mem_nil,or_false] at he
    obtain ⟨nonneg,bound,ei,eo⟩ := h
    rcases he with e1|e2|e3
    · subst e; simp [Arc.OK,ei,nonneg]
    · subst e; simp [Arc.OK,nonneg,bound]
    · subst e; simp [Arc.OK,← eo,nonneg]
  | fork l r ihl ihr =>
    intro e he
    simp only [arcs,List.mem_append,List.mem_singleton] at he
    rcases he with (hl | hr) | eq
    · exact ihl f.2.1 h.1 _ _ e hl
    · exact ihr f.2.2 h.2.1 _ _ e hr
    · subst e
      have nn := valid_out_nonnegative (.fork l r) f h
      simpa [Arc.OK,out] using nn
  | pool id cap c ih =>
    intro e he
    simp only [arcs,List.mem_append,List.mem_singleton] at he
    rcases he with hm | eq
    · exact ih f.2 h.1 _ _ e hm
    · subst e
      have nn := valid_out_nonnegative (.pool id cap c) f h
      exact ⟨nn,fun x hx => Option.some.inj hx ▸ h.2.2⟩

theorem network_legal (t : Tree) (f : Flow t) (h : Valid t f) :
    ∀ e ∈ network t f, e.OK := arcs_legal t f h [] .sink

def lossIds : Tree → List Nat
  | .empty => []
  | .loss i _ => [i]
  | .fork l r => lossIds l ++ lossIds r
  | .pool _ _ c => lossIds c

def poolIds : Tree → List Nat
  | .empty => []
  | .loss _ _ => []
  | .fork l r => poolIds l ++ poolIds r
  | .pool i _ c => poolIds c ++ [i]

def lossId (a : Arc) : Option Nat :=
  match a.source,a.target with
  | .lossIn _,.lossOut _ => a.label
  | _,_ => none

def poolId (a : Arc) : Option Nat :=
  match a.source with
  | .collector _ => a.label
  | _ => none

theorem loss_edges_exact (t : Tree) (f : Flow t) (p : List Bool) (dest : Node) :
    (arcs t f p dest).filterMap lossId = lossIds t := by
  induction t generalizing p dest with
  | empty => simp [arcs,lossIds,lossId]
  | loss i cap => simp [arcs,lossIds,lossId]
  | fork l r ihl ihr => simp [arcs,lossIds,List.filterMap_append,ihl,ihr,lossId]
  | pool i cap c ih => simp [arcs,lossIds,List.filterMap_append,ih,lossId]

theorem pool_edges_exact (t : Tree) (f : Flow t) (p : List Bool) (dest : Node) :
    (arcs t f p dest).filterMap poolId = poolIds t := by
  induction t generalizing p dest with
  | empty => simp [arcs,poolIds,poolId]
  | loss i cap => simp [arcs,poolIds,poolId]
  | fork l r ihl ihr => simp [arcs,poolIds,List.filterMap_append,ihl,ihr,poolId]
  | pool i cap c ih => simp [arcs,poolIds,List.filterMap_append,ih,poolId]

theorem full_tree_equivalence (t : Tree) (a : Alloc t) :
    Feasible t a ∧ (lossIds t).Nodup ∧ (poolIds t).Nodup ↔
      ∃ f : Flow t, Valid t f ∧ extract t f = a ∧ out t f = mass t a ∧
        (∀ e ∈ network t f, e.OK) ∧
        ((network t f).filterMap lossId).Nodup ∧ ((network t f).filterMap poolId).Nodup := by
  constructor
  · rintro ⟨h,hl,hp⟩
    obtain ⟨f,hv,ha,hm⟩ := (allocation_flow_iff t a).mp h
    exact ⟨f,hv,ha,hm,network_legal t f hv,
      by simpa [network,loss_edges_exact] using hl,
      by simpa [network,pool_edges_exact] using hp⟩
  · rintro ⟨f,hv,ha,hm,_,hl,hp⟩
    exact ⟨(allocation_flow_iff t a).mpr ⟨f,hv,ha,hm⟩,
      by simpa [network,loss_edges_exact] using hl,
      by simpa [network,pool_edges_exact] using hp⟩

theorem duplicate_loss_invalid :
    ¬ (lossIds (.fork (.loss 7 100) (.loss 7 100))).Nodup := by simp [lossIds]

-- Exact local conservation across the split means no bypass of a leaf cap.
-- A common pool's outgoing capacity covers the sum of its child shares.
def shared : Tree := .pool 9 100 (.fork (.loss 1 100) (.loss 2 100))
theorem shared_rejects_twice : ¬ Feasible shared (100,100) := by
  intro h
  have excess : (100:ℝ)+100 ≤ 100 := h.2
  norm_num at excess

theorem shared_accepts_split : Feasible shared (40,60) := by
  refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩ <;> norm_num
  change (40:ℝ)+60 ≤ 100
  norm_num

-- Overlapping, non-nested constraints are not a laminar tree. Nevertheless
-- their continuous feasible region can be a plain linear system.
def leftPool : List Nat := [0,1]
def rightPool : List Nat := [1,2]
theorem crossed_not_laminar :
    (1 ∈ leftPool ∧ 1 ∈ rightPool) ∧
    (0 ∈ leftPool ∧ 0 ∉ rightPool) ∧
    (2 ∈ rightPool ∧ 2 ∉ leftPool) := by decide

theorem crossing_fractional_feasible :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
      a+b ≤ 1 ∧ b+c ≤ 1 ∧ a+b+c = 3/2 := by
  refine ⟨1/2,1/2,1/2,?_⟩
  norm_num

theorem indivisible_not_relaxation :
    (∃ x : ℝ, 0 < x ∧ x ≤ 1) ∧
    ¬ (∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ (x=0 ∨ x=2)) := by
  refine ⟨⟨1,by norm_num⟩,?_⟩
  rintro ⟨x,hp,hc,e|e⟩ <;> subst x <;> norm_num at *

end Route4Laminar513
