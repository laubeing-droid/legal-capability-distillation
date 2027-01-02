import NestedTotal114
namespace PreferenceCompose114
open NestedIndex114 NestedSweep114 NestedOutput114

abbrev Matrix (n : Nat) := Vector (Vector Bool n) n

def edge (m : Matrix n) (i j : Fin n) : Bool := m[i.val][j.val]

def matrixOf (f : Fin n→Fin n→Bool) : Matrix n :=
  Vector.ofFn fun i=>Vector.ofFn (f i)

theorem edge_matrixOf (f : Fin n→Fin n→Bool) (i j : Fin n) :
    edge (matrixOf f) i j = f i j := by simp [edge,matrixOf]

def step (m : Matrix n) (p : Fin n) : Matrix n :=
  matrixOf (fun i j=>edge m i j || (edge m i p && edge m p j))

theorem edge_step (m : Matrix n) (p i j : Fin n) :
    edge (step m p) i j = true ↔
    edge m i j = true ∨ (edge m i p = true ∧ edge m p j = true) := by
  simp [step,edge_matrixOf,Bool.or_eq_true,Bool.and_eq_true]

def subRel (a b : Matrix n) : Prop :=
  ∀ i j, edge a i j = true → edge b i j = true

def closedAt (m : Matrix n) (p : Fin n) : Prop :=
  ∀ i j, edge m i p = true → edge m p j = true → edge m i j = true

def transitive (m : Matrix n) : Prop := ∀ p, closedAt m p

theorem step_subRel (m : Matrix n) (p : Fin n) : subRel m (step m p) := by
  intro i j h; exact (edge_step m p i j).mpr (Or.inl h)

theorem pivot_closed (m : Matrix n) (p : Fin n) : closedAt (step m p) p := by
  intro i j a b
  have x := (edge_step m p i p).mp a
  have y := (edge_step m p p j).mp b
  exact (edge_step m p i j).mpr (Or.inr ⟨x.elim id And.left,y.elim id And.right⟩)

theorem prior_pivot_preserved (m : Matrix n) (p q : Fin n) (h : closedAt m q) :
    closedAt (step m p) q := by
  intro i j a b
  have x := (edge_step m p i q).mp a
  have y := (edge_step m p q j).mp b
  rcases x with x | ⟨x,x'⟩ <;> rcases y with y | ⟨y,y'⟩
  · exact (edge_step m p i j).mpr (Or.inl (h i j x y))
  · exact (edge_step m p i j).mpr (Or.inr ⟨h i p x y,y'⟩)
  · exact (edge_step m p i j).mpr (Or.inr ⟨x,h p j x' y⟩)
  · exact (edge_step m p i j).mpr (Or.inr ⟨x,y'⟩)

theorem step_least (m r : Matrix n) (p : Fin n) (h : subRel m r) (t : transitive r) :
    subRel (step m p) r := by
  intro i j z
  rcases (edge_step m p i j).mp z with z | ⟨a,b⟩
  · exact h i j z
  · exact t p i j (h i p a) (h p j b)

def closeWith (m : Matrix n) : List (Fin n) → Matrix n
  | []=>m
  | p::ps=>closeWith (step m p) ps

def closure (m : Matrix n) := closeWith m (List.finRange n)

theorem closure_subRel (m : Matrix n) (ps : List (Fin n)) : subRel m (closeWith m ps) := by
  induction ps generalizing m with
  | nil => exact fun _ _ h=>h
  | cons p ps ih => intro i j h; exact ih (step m p) i j (step_subRel m p i j h)

theorem closure_preserves_closed (m : Matrix n) (ps : List (Fin n)) (q : Fin n) (h : closedAt m q) :
    closedAt (closeWith m ps) q := by
  induction ps generalizing m with
  | nil => exact h
  | cons p ps ih => exact ih (step m p) (prior_pivot_preserved m p q h)

theorem all_pivots_closed (m : Matrix n) (ps : List (Fin n)) (p : Fin n) (h : p∈ps) :
    closedAt (closeWith m ps) p := by
  induction ps generalizing m with
  | nil => simp at h
  | cons q qs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact closure_preserves_closed (step m p) qs p (pivot_closed m p)
    · exact ih (step m q) h

theorem closure_transitive (m : Matrix n) : transitive (closure m) :=
  fun p=>all_pivots_closed m _ p (List.mem_finRange p)

theorem closure_least (m r : Matrix n) (ps : List (Fin n))
    (h : subRel m r) (t : transitive r) : subRel (closeWith m ps) r := by
  induction ps generalizing m with
  | nil => exact h
  | cons p ps ih => exact ih (step m p) (step_least m r p h t)

theorem closure_exact (m : Matrix n) (i j : Fin n) :
    edge (closure m) i j = true ↔
    ∀ r : Matrix n, subRel m r → transitive r → edge r i j = true := by
  constructor
  · intro h r ext tr; exact closure_least m r _ ext tr i j h
  · intro h; exact h (closure m) (closure_subRel m _) (closure_transitive m)

def strictB (m : Matrix n) : Bool := (List.finRange n).all fun i=>!(edge m i i)

theorem strict_iff (m : Matrix n) : strictB m = true ↔ ∀ i, edge m i i = false := by
  simp [strictB,List.all_eq_true]

def idIn (ids : List Nat) (i : Fin n) : Bool := decide (i.val∈ids)

def restrict (m : Matrix n) (ids : List Nat) : Matrix n :=
  matrixOf fun i j=>idIn ids i && idIn ids j && edge m i j

theorem restrict_outside (m : Matrix n) (ids : List Nat) (p : Fin n)
    (h : p.val∉ids) (q : Fin n) :
    edge (restrict m ids) p q = false ∧ edge (restrict m ids) q p = false := by
  simp [restrict,edge_matrixOf,idIn,h]

-- Closure cannot create a path entering/leaving a hard-rejected vertex.
theorem isolated_step (m : Matrix n) (q p : Fin n) (h : ∀ j, edge m q j=false ∧ edge m j q=false) :
    ∀ j, edge (step m p) q j=false ∧ edge (step m p) j q=false := by
  intro j; simp [step,edge_matrixOf,(h j).1,(h j).2,(h p).1,(h p).2]

theorem isolated_closure (m : Matrix n) (q : Fin n) (ps : List (Fin n))
    (h : ∀ j, edge m q j=false ∧ edge m j q=false) :
    ∀ j, edge (closeWith m ps) q j=false ∧ edge (closeWith m ps) j q=false := by
  induction ps generalizing m with
  | nil => exact h
  | cons p ps ih => exact ih (step m p) (isolated_step m q p h)

def beatsId (m : Matrix n) (i j : Nat) : Bool :=
  if h : i<n then if z : j<n then edge m ⟨i,h⟩ ⟨j,z⟩ else false else false

def hardEligible (ps : List (Point k)) (gate : Point k→Bool) := ps.filter gate

def prefMax (m : Matrix n) (ps : List (Point k)) : List (Point k) :=
  ps.filter fun p=>!(ps.any fun q=>beatsId m q.id p.id)

def prefClosure (m : Matrix n) (ps : List (Point k)) :=
  closure (restrict m (ps.map Point.id))

def valid (n : Nat) (ps : List (Point k)) : Bool :=
  decide ((ps.map Point.id).Nodup) && ps.all (fun p=>decide (p.id<n))

-- Independent preference is closed over the hard-eligible domain, then
-- maximality is computed among the geometric frontier. Cycle -> pending.
def run (k : Nat) (m : Matrix n) (ps : List (Point k)) (gate : Point k→Bool) : Option (List (Point k)) :=
  if valid n ps then
    let alive := hardEligible ps gate
    let geo := frontier k alive
    let pref := prefClosure m alive
    if strictB pref then some (prefMax pref geo) else none
  else none

theorem maximal_exact (m : Matrix n) (ps : List (Point k)) (p : Point k) :
    p∈prefMax m ps ↔ p∈ps ∧ ∀ q∈ps, beatsId m q.id p.id = false := by
  simp [prefMax,List.mem_filter]

theorem combined_exact (k : Nat) (m : Matrix n) (ps : List (Point k)) (gate : Point k→Bool)
    (out : List (Point k)) (h : run k m ps gate = some out) (p : Point k) :
    p∈out ↔ p∈hardEligible ps gate ∧
      (¬∃ q∈hardEligible ps gate, dominates (k+1) q.key p.key) ∧
      ∀ q∈frontier k (hardEligible ps gate), beatsId (prefClosure m (hardEligible ps gate)) q.id p.id=false := by
  unfold run at h
  split at h
  · dsimp only at h
    split at h
    · simp only [Option.some.injEq] at h
      rw [←h,maximal_exact,frontier_iff,and_assoc]
    · contradiction
  · contradiction

theorem ties_preserved (m : Matrix n) (geo : List (Point k)) (p q : Point k)
    (hp : p∈geo) (hq : q∈geo) (h : ∀ x∈geo, beatsId m x.id p.id = beatsId m x.id q.id) :
    p∈prefMax m geo ↔ q∈prefMax m geo := by
  rw [maximal_exact,maximal_exact]
  simp only [hp,hq,true_and]
  constructor
  · intro f x hx; rw [←h x hx]; exact f x hx
  · intro f x hx; rw [h x hx]; exact f x hx

theorem cycles_not_declared_ties (k : Nat) (m : Matrix n) (ps : List (Point k)) (g : Point k→Bool)
    (h : strictB (prefClosure m (hardEligible ps g))=false) : run k m ps g=none := by
  unfold run
  split <;> simp [h]

-- Matrix of n^2 cells, actual vector rebuilding once per pivot.
def edgeReadCells (n : Nat) := n*n
def pivotReadCells (n : Nat) := 3*(n*n)
def pivotWriteCells (n : Nat) := n*n
def closureMeter (n : Nat) (ps : List (Fin n)) := ps.length*(pivotReadCells n+pivotWriteCells n)

theorem actual_closure_cells (n : Nat) :
    closureMeter n (List.finRange n) = 4*n*n*n := by
  simp only [closureMeter,List.length_finRange,pivotReadCells,pivotWriteCells]
  have h : 3*(n*n)+n*n=4*(n*n) := by omega
  rw [h]; ac_rfl

-- Dense direct table input + hard roster membership scans and
-- independent maxima comparisons. Not subsumed by geometric bound.
def preferenceMeter (n alive geo : Nat) :=
  edgeReadCells n + n*n*(2*alive+1) + closureMeter n (List.finRange n) +
    n + geo*geo + geo

theorem preference_includes_input (n alive geo : Nat) :
    n*n≤preferenceMeter n alive geo := by simp [preferenceMeter,edgeReadCells]; omega

def exPoints : List (Point 1) := [⟨0,(1,1,1)⟩,⟨1,(2,2,2)⟩,⟨2,(2,2,2)⟩]
def exPref : Matrix 3 := matrixOf fun i j => decide (i.val=0 ∧ j.val=1)
def cyclic : Matrix 3 := matrixOf fun i j => decide ((i.val=1 ∧ j.val=2) ∨ (i.val=2 ∧ j.val=1))

theorem independent_preference_after_geometry_example :
    (run 1 exPref exPoints (fun _=>true)).map (List.map Point.id) = some [1,2] ∧
    (run 1 cyclic exPoints (fun _=>true)).isNone = true := by decide +kernel

theorem hard_rejected_vertex_not_bridge :
    let m : Matrix 3 := matrixOf fun i j => decide ((i.val=0 ∧ j.val=1) ∨ (i.val=1 ∧ j.val=2))
    let r := closure (restrict m [0,2])
    edge r 0 2 = false ∧ edge (closure m) 0 2 = true := by decide +kernel
end PreferenceCompose114
