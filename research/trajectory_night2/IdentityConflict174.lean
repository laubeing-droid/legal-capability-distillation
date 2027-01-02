import Route4Components103
namespace IdentityConflict174
open Route4Components103
abbrev Edge (n : Nat) := Vertex n × Vertex n

-- Use the actual verified traversal's components (not supplied labels,
-- and no second graph algorithm).
def inOne (g : Graph n) (e : Edge n) : Bool :=
  (solve g).components.any (fun c => decide (e.1 ∈ c ∧ e.2 ∈ c))

def conflicts (g : Graph n) (different : List (Edge n)) : List (Edge n) :=
  different.filter (inOne g)

theorem inOne_iff_reach (g : Graph n) (e : Edge n) :
    inOne g e = true ↔ Reach g e.1 e.2 := by
  obtain ⟨cover,exactComp,_⟩ := solve_components g
  simp only [inOne,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨c,hc,h1,h2⟩
    obtain ⟨_,r,_,exactMem⟩ := exactComp c hc
    exact reach_trans (reach_symm ((exactMem e.1).mp h1)) ((exactMem e.2).mp h2)
  · intro h
    obtain ⟨c,hc,h1⟩ := cover e.1
    obtain ⟨_,r,_,exactMem⟩ := exactComp c hc
    exact ⟨c,hc,h1,(exactMem e.2).mpr (reach_trans ((exactMem e.1).mp h1) h)⟩

theorem conflict_iff (g : Graph n) (different : List (Edge n)) (e : Edge n) :
    e ∈ conflicts g different ↔ e ∈ different ∧ Reach g e.1 e.2 := by
  simp [conflicts,inOne_iff_reach]

theorem all_conflicts_found (g : Graph n) (different : List (Edge n)) :
    conflicts g different = [] ↔ ∀ e ∈ different, ¬ Reach g e.1 e.2 := by
  constructor
  · intro h e he hs
    have hm := (conflict_iff g different e).mpr ⟨he,hs⟩
    simp [h] at hm
  · intro h
    cases hcs : conflicts g different with
    | nil => rfl
    | cons e es =>
      have hm : e ∈ conflicts g different := by simp [hcs]
      have m := (conflict_iff g different e).mp hm
      exact False.elim (h e m.1 m.2)

theorem given_edge_same_component (g : Graph n) (e : Edge n)
    (he : e.2 ∈ nbr g e.1) : inOne g e = true := by
  apply (inOne_iff_reach g e).mpr
  exact Reach.step Reach.refl he

def chainAdj : Vector (List (Vertex 4)) 4 := #v[[1],[0,2],[1],[]]
def chainGraph : Graph 4 :=
  makeGraph chainAdj [0,1,2,3] (by decide) (by decide) (by decide) (by decide)

theorem transitive_disagreement :
    (2 : Vertex 4) ∉ nbr chainGraph 0 ∧ conflicts chainGraph [(0,2),(0,3)] = [(0,2)] := by decide

theorem unknown_identity_is_not_merged :
    conflicts demo [(0,2),(2,3)] = [] ∧ conflicts demo [(0,1)] = [(0,1)] := by decide

end IdentityConflict174
