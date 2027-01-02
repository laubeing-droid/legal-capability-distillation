import GraphPaths
namespace GraphEnumerationCost
open GraphPaths
variable {V : Type} [DecidableEq V]

theorem candidate_count (U : List V) :
    (candidates U).length=((List.range (U.length+1)).map (fun k=>U.length^k)).sum := by
  simp [candidates,word_count]

/-- Full-scan cost of the actual duplicate checker: count all tail
comparisons even if a Boolean short-circuit returns early. -/
def uniqueCost : List V→Nat
  | [] => 0
  | _::xs => xs.length+uniqueCost xs

theorem unique_cost_bound (p : List V) : uniqueCost p≤p.length*p.length := by
  induction p with
  | nil => simp [uniqueCost]
  | cons x xs ih =>
    simp only [uniqueCost,List.length_cons,Nat.add_mul,Nat.mul_add]
    omega

/-- Every consecutive pair needs at most one scan through E edge rows.
The path through p vertices tests at most p.length-1 consecutive pairs;
closed check through x::p vertices tests at most p.length. -/
def rowCost (E : Nat) (p : List V) : Nat := (p.length-1)*E

theorem row_cost_bound (E : Nat) (p : List V) : rowCost E p≤p.length*E :=
  Nat.mul_le_mul_right E (by omega)

def checkedCandidateCost (E : Nat) (p : List V) : Nat :=
  p.length+1+p.length*E+uniqueCost p

theorem per_candidate_bound (U p : List V) (E : Nat) (h : p∈candidates U) :
    checkedCandidateCost E p≤U.length+1+U.length*E+U.length*U.length := by
  have hl := (candidates_exact U p).mp h |>.1
  have h1 := Nat.mul_le_mul_right E hl
  have h2 := Nat.mul_le_mul hl hl
  have h3 := unique_cost_bound p
  unfold checkedCandidateCost
  omega

theorem sum_map_bound {α : Type} (xs : List α) (f : α→Nat) (n : Nat)
    (h : ∀ x∈xs,f x≤n) : (xs.map f).sum≤xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 := ih (fun y hy=>h y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def searchCost (U : List V) (E : Nat) : Nat :=
  ((candidates U).map (checkedCandidateCost E)).sum

theorem search_cost_bound (U : List V) (E : Nat) :
    searchCost U E≤((List.range (U.length+1)).map (fun k=>U.length^k)).sum *
      (U.length+1+U.length*E+U.length*U.length) := by
  unfold searchCost
  rw [←candidate_count U]
  exact sum_map_bound _ _ _ (fun p hp=>per_candidate_bound U p E hp)

theorem all_vertices_cost_bound (U : List V) (E : Nat) :
    U.length*searchCost U E≤U.length*
      (((List.range (U.length+1)).map (fun k=>U.length^k)).sum *
      (U.length+1+U.length*E+U.length*U.length)) :=
  Nat.mul_le_mul_left U.length (search_cost_bound U E)

end GraphEnumerationCost
