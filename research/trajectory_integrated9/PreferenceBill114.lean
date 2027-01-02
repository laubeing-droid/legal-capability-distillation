import PreferenceCompose114
namespace PreferenceBill114
open PreferenceCompose114 NestedOutput114

-- Actual short-circuit reads for each Warshall cell and the one output write.
def cell (m : Matrix n) (p i j : Fin n) : Bool×Nat :=
  if edge m i j then (true,1)
  else if edge m i p then (edge m p j,3) else (false,2)

theorem cell_actual (m : Matrix n) (p i j : Fin n) :
    (cell m p i j).1 = edge (step m p) i j := by
  simp only [step,edge_matrixOf,cell]
  cases a : edge m i j <;> cases b : edge m i p <;> simp [a,b]

theorem cell_bound (m : Matrix n) (p i j : Fin n) : (cell m p i j).2≤3 := by
  unfold cell
  split
  · decide
  · split <;> simp only [Prod.snd] <;> omega

def stepMeter (m : Matrix n) (p : Fin n) :=
  ((List.finRange n).map fun i=>((List.finRange n).map fun j=>(cell m p i j).2+1).sum).sum

theorem sum_map_bound {α : Type} (xs : List α) (f : α→Nat) (B : Nat)
    (h : ∀ x∈xs, f x≤B) : (xs.map f).sum≤xs.length*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun y hy=>h y (by simp [hy]))
    simp [Nat.add_mul]; omega

theorem step_meter_bound (m : Matrix n) (p : Fin n) :
    stepMeter m p≤4*n*n := by
  have h (i : Fin n) : ((List.finRange n).map fun j=>(cell m p i j).2+1).sum≤n*4 := by
    simpa using sum_map_bound (List.finRange n) (fun j=>(cell m p i j).2+1) 4
      (fun j _=>by change (cell m p i j).2+1≤4; have e := cell_bound m p i j; omega)
  unfold stepMeter
  have a := sum_map_bound (List.finRange n)
    (fun i=>((List.finRange n).map fun j=>(cell m p i j).2+1).sum) (n*4) (fun i _=>h i)
  rw [List.length_finRange] at a
  rw [show n*(n*4)=4*n*n by ac_rfl] at a
  exact a

def actualClosureMeter (m : Matrix n) : List (Fin n) → Nat
  | []=>0
  | p::ps=>stepMeter m p+actualClosureMeter (step m p) ps

theorem actual_closure_meter_bound (m : Matrix n) (ps : List (Fin n)) :
    actualClosureMeter m ps≤ps.length*(4*n*n) := by
  induction ps generalizing m with
  | nil => simp [actualClosureMeter]
  | cons p ps ih =>
    have a := step_meter_bound m p
    have b := ih (step m p)
    simp [actualClosureMeter,Nat.add_mul]; omega

theorem dense_closure_cubic (m : Matrix n) :
    actualClosureMeter m (List.finRange n)≤4*n*n*n := by
  have h := actual_closure_meter_bound m (List.finRange n)
  rw [List.length_finRange] at h
  rw [show n*(4*n*n)=4*n*n*n by ac_rfl] at h
  exact h

def maximalReads (m : Matrix n) (id : Nat) : List (Point k)→Nat
  | []=>0
  | p::ps=>1+if beatsId m p.id id then 0 else maximalReads m id ps

theorem maximal_reads_bound (m : Matrix n) (id : Nat) (ps : List (Point k)) :
    maximalReads m id ps≤ps.length := by
  induction ps with
  | nil => simp [maximalReads]
  | cons x xs ih => cases h : beatsId m x.id id <;> simp [maximalReads,h] <;> omega

theorem all_maximal_reads_bound (m : Matrix n) (ps : List (Point k)) :
    (ps.map fun p=>maximalReads m p.id ps).sum≤ps.length*ps.length :=
  sum_map_bound _ _ _ (fun p _=>maximal_reads_bound m p.id ps)
end PreferenceBill114
