import SymmetryScope

namespace ActualQuotient
open FiniteObservedBisim SymmetryScope

-- Representative map for a finite checked orbit/class partition.
-- The edge condition is an explicit equality of image memberships for
-- two states of a class, not an assertion that the quotient works.
structure ClassContract (g : System) (rep : Nat → Nat) : Prop where
  closed : ∀ s ∈ g.states, ∀ e ∈ legal g s, e.dst ∈ g.states
  maps : ∀ s ∈ g.states, rep s ∈ g.states
  identity : ∀ s ∈ g.states, rep (rep s) = rep s
  obs : ∀ s ∈ g.states, g.observe s = g.observe (rep s)
  perms : ∀ s ∈ g.states, ∀ a, a ∈ g.permits s ↔ a ∈ g.permits (rep s)
  image : ∀ s ∈ g.states, ∀ t ∈ g.states, rep s = rep t →
    ∀ f, f ∈ (legal g s).map (renamed rep) ↔ f ∈ (legal g t).map (renamed rep)

def quotient (g : System) (rep : Nat → Nat) : System :=
  ⟨(g.states.map rep).eraseDups,g.observe,g.permits,g.rawOrigin,
    g.states.flatMap (fun s => (legal g s).map (renamed rep))⟩

theorem quotient_nodes (g : System) (rep : Nat → Nat) (q : Nat) :
    q ∈ (quotient g rep).states ↔ ∃ s ∈ g.states, rep s = q := by
  simp [quotient,List.mem_map]

theorem quotient_actual_edges (g : System) (rep : Nat → Nat)
    (h : ClassContract g rep) (s : Nat) (hs : s ∈ g.states) (f : Edge) :
    f ∈ legal (quotient g rep) (rep s) ↔ f ∈ (legal g s).map (renamed rep) := by
  constructor
  · intro hf
    obtain ⟨he,hsrc,_⟩ := (legal_iff _ _ _).mp hf
    obtain ⟨t,ht,e,he',rfl⟩ : ∃ t ∈ g.states, ∃ e ∈ legal g t, renamed rep e = f := by
      simpa [quotient,List.mem_flatMap,List.mem_map] using he
    have et := (legal_iff _ _ _).mp he'
    have hrep : rep t = rep s := by simpa [renamed,et.2.1] using hsrc
    exact (h.image _ ht _ hs hrep _).mp (List.mem_map.mpr ⟨e,he',rfl⟩)
  · intro hf
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hf
    obtain ⟨_,hsrc,hperm⟩ := (legal_iff _ _ _).mp he
    apply (legal_iff _ _ _).mpr
    refine ⟨?_,by simp [renamed,hsrc],(h.perms _ hs _).mp hperm⟩
    exact List.mem_flatMap.mpr ⟨s,hs,List.mem_map.mpr ⟨e,he,rfl⟩⟩

theorem quotient_bisimulation (g : System) (rep : Nat → Nat)
    (h : ClassContract g rep) : Bisim g (quotient g rep) (graphRel g rep) := by
  intro p hp
  obtain ⟨hs,hq⟩ := (relation_mem _ _ _).mp hp
  rcases p with ⟨s,t⟩
  dsimp at hs hq
  subst t
  have hp' : samePermits (g.permits s) (g.permits (rep s)) = true := by
    simp only [samePermits,Bool.and_eq_true,List.all_eq_true]
    exact ⟨fun a ha => (List.contains_iff_mem).mpr ((h.perms s hs a).mp ha),
      fun a ha => (List.contains_iff_mem).mpr ((h.perms s hs a).mpr ha)⟩
  refine ⟨by simp [observedEq,quotient,h.obs s hs,hp'],?_,?_⟩
  · intro e he
    exact ⟨renamed rep e,(quotient_actual_edges _ _ h _ hs _).mpr (List.mem_map.mpr ⟨e,he,rfl⟩),
      rfl,(relation_mem _ _ _).mpr ⟨h.closed _ hs _ he,rfl⟩⟩
  · intro f hf
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ((quotient_actual_edges _ _ h _ hs _).mp hf)
    exact ⟨e,he,rfl,(relation_mem _ _ _).mpr ⟨h.closed _ hs _ he,rfl⟩⟩

theorem quotient_preserves_actual_observations_and_walks (g : System) (rep : Nat → Nat)
    (h : ClassContract g rep) (s : Nat) (hs : s ∈ g.states) :
    g.observe s = (quotient g rep).observe (rep s) ∧
    ∀ w, Walk g s w ↔ Walk (quotient g rep) (rep s) w := by
  have hb := quotient_bisimulation _ _ h
  exact ⟨h.obs _ hs, related_walks _ _ _ hb _ _ ((relation_mem _ _ _).mpr ⟨hs,rfl⟩)⟩

theorem actual_quotient_size_can_be_original_size :
    (quotient distinguish id).states.length = distinguish.states.length := by decide

end ActualQuotient
