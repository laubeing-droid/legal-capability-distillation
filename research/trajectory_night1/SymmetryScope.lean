import FiniteObservedBisim

namespace SymmetryScope
open FiniteObservedBisim

def renamed (φ : Nat → Nat) (e : Edge) : Edge :=
  ⟨φ e.src,e.action,φ e.dst⟩

/- These are explicit graph automorphism conditions, not a presumed
   behavioral equivalent result. Coverage guards require all actual edges. -/
structure Renaming (g : System) (φ : Nat → Nat) : Prop where
  closed : ∀ s ∈ g.states, ∀ e ∈ legal g s, e.dst ∈ g.states
  maps : ∀ s ∈ g.states, φ s ∈ g.states
  obs : ∀ s ∈ g.states, g.observe s = g.observe (φ s)
  perms : ∀ s ∈ g.states, ∀ a, a ∈ g.permits s ↔ a ∈ g.permits (φ s)
  edges : ∀ s ∈ g.states, ∀ f, f ∈ legal g (φ s) ↔ f ∈ (legal g s).map (renamed φ)

def graphRel (g : System) (φ : Nat → Nat) : Relation :=
  g.states.map fun s => (s,φ s)

theorem relation_mem (g : System) (φ : Nat → Nat) (p : Pair) :
    p ∈ graphRel g φ ↔ p.1 ∈ g.states ∧ p.2 = φ p.1 := by
  rcases p with ⟨a,b⟩
  simp [graphRel,List.mem_map]
  constructor
  · rintro ⟨s,hs,rfl,rfl⟩
    exact ⟨hs,rfl⟩
  · rintro ⟨ha,rfl⟩
    exact ⟨a,ha,rfl,rfl⟩

theorem renaming_actual_bisim (g : System) (φ : Nat → Nat) (h : Renaming g φ) :
    Bisim g g (graphRel g φ) := by
  intro p hp
  obtain ⟨hs,hq⟩ := (relation_mem _ _ _).mp hp
  rcases p with ⟨s,t⟩
  dsimp at hs hq
  subst t
  refine ⟨?_,?_,?_⟩
  · have hp : samePermits (g.permits s) (g.permits (φ s)) = true := by
      simp only [samePermits,Bool.and_eq_true,List.all_eq_true]
      exact ⟨fun a ha => (List.contains_iff_mem).mpr ((h.perms s hs a).mp ha),
        fun a ha => (List.contains_iff_mem).mpr ((h.perms s hs a).mpr ha)⟩
    simp [observedEq,h.obs s hs,hp]
  · intro e he
    refine ⟨renamed φ e,(h.edges s hs _).mpr (List.mem_map.mpr ⟨e,he,rfl⟩),rfl,?_⟩
    exact (relation_mem _ _ _).mpr ⟨h.closed s hs e he,rfl⟩
  · intro f hf
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ((h.edges s hs f).mp hf)
    exact ⟨e,he,rfl,(relation_mem _ _ _).mpr ⟨h.closed s hs e he,rfl⟩⟩

theorem legal_subject_renaming_preserves_behavior (g : System) (φ : Nat → Nat)
    (h : Renaming g φ) (s : Nat) (hs : s ∈ g.states) :
    (s,φ s) ∈ maximum g g ∧ ∀ w, Walk g s w ↔ Walk g (φ s) w := by
  have hm : (s,φ s) ∈ graphRel g φ := (relation_mem _ _ _).mpr ⟨hs,rfl⟩
  have hsub : Sub (graphRel g φ) (initial g.states g.states) := by
    intro p hp
    obtain ⟨ha,hb⟩ := (relation_mem _ _ _).mp hp
    exact (mem_initial _ _ _).mpr ⟨ha,hb ▸ h.maps p.1 ha⟩
  have hb := renaming_actual_bisim g φ h
  exact ⟨(maximum_bisimulation g g).2.2 _ hb hsub _ hm, related_walks _ _ _ hb _ _ hm⟩

-- A permutation can have fixed points: distinct legal effect and role
-- labels can also make two otherwise similar states non-equivalent.
def distinguish : System :=
  ⟨[0,1],fun s => ⟨s,[],0,none⟩,fun _ => [],fun x => (x,0),[]⟩

theorem fixed_states_not_halved :
    (0,0) ∈ maximum distinguish distinguish ∧
    (1,1) ∈ maximum distinguish distinguish ∧
    (0,1) ∉ maximum distinguish distinguish ∧
    (1,0) ∉ maximum distinguish distinguish := by decide

-- Given exact rational coefficients, branch cells are determined by
-- signs of every guard actually consulted. Length mismatch is not assumed
-- semantically valid; it is a separate input obligation.
structure Affine where
  coefficients : List Rat
  constant : Rat
  deriving DecidableEq, Repr

def affineValue (g : Affine) (x : List Rat) : Rat :=
  g.constant + ((g.coefficients.zip x).map fun (a,b) => a*b).foldl (·+·) 0

inductive Sign where
  | neg | zero | pos
  deriving DecidableEq, Repr

def sign (v : Rat) : Sign :=
  if v < 0 then .neg else if v = 0 then .zero else .pos

inductive Tree where
  | leaf (branch : Nat)
  | fork (g : Affine) (neg zero pos : Tree)

def guards : Tree → List Affine
  | .leaf _ => []
  | .fork g a b c => g :: (guards a ++ guards b ++ guards c)

def route (x : List Rat) : Tree → Nat
  | .leaf b => b
  | .fork g a b c =>
      match sign (affineValue g x) with
      | .neg => route x a
      | .zero => route x b
      | .pos => route x c

theorem guard_cells_keep_actual_branch (t : Tree) (x y : List Rat)
    (hs : ∀ g ∈ guards t, sign (affineValue g x) = sign (affineValue g y)) :
    route x t = route y t := by
  induction t with
  | leaf b => rfl
  | fork g a b c iha ihb ihc =>
      have he := hs g (by simp [guards])
      have ha := iha (fun w hw => hs w (by simp [guards,hw]))
      have hb := ihb (fun w hw => hs w (by simp [guards,hw]))
      have hc := ihc (fun w hw => hs w (by simp [guards,hw]))
      simp only [route,he]
      cases sign (affineValue g y) <;> assumption

def coordinate : Affine := ⟨[1],0⟩
def shiftedCoordinate : Affine := ⟨[1],-2⟩
def tree : Tree := .fork shiftedCoordinate (.leaf 0) (.leaf 1) (.leaf 2)

theorem omitted_threshold_changes_branch :
    sign (affineValue coordinate [1]) = sign (affineValue coordinate [3]) ∧
    route [1] tree ≠ route [3] tree := by
  simp [coordinate,shiftedCoordinate,affineValue,sign,route,tree] <;> grind

end SymmetryScope
