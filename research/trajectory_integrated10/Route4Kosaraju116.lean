import Std
import Route4LinearSccCert116

namespace Route4Kosaraju116
open Route4LinearSccCert116

abbrev Adj (n m : Nat) := Vector (List (Fin m)) n

def scatter (g : Graph n m) : Adj n m × Adj n m :=
  (List.finRange m).foldl (fun (fw,rv) e =>
    let u := g.edges[e].1
    let v := g.edges[e].2
    (fw.set u.val (e::fw[u]),rv.set v.val (e::rv[v])))
    (Vector.replicate n [],Vector.replicate n [])

structure Label (n m : Nat) where
  seen : Bool
  root : Fin n
  rank : Nat
  parent : Option (Fin m)
  depth : Nat
  deriving DecidableEq

inductive Task (n m : Nat) where
  | enter (v : Fin n) (existing : Option (Fin n × Nat)) (edge : Option (Fin m)) (depth : Nat)
  | scan (v : Fin n) (edges : List (Fin m))

structure State (n m : Nat) where
  labels : Vector (Label n m) n
  pending : List (Task n m)
  finish : List (Fin n)
  steps : Nat

def initial (roots : List (Fin n)) : State n m :=
  ⟨Vector.ofFn (fun v => ⟨false,v,0,none,0⟩),
   roots.map (fun v => .enter v none none 0),[],0⟩

def allowed (restriction : Option (Vector (Fin n) n)) (u v : Fin n) : Bool :=
  match restriction with
  | none => true
  | some cs => decide (cs[u] = cs[v])

-- One transition either enters one vertex or scans one indexed edge.
-- Resume the saved tail of the adjacency list after descending.
def step (g : Graph n m) (adj : Adj n m) (reverse : Bool)
    (restriction : Option (Vector (Fin n) n)) (s : State n m) : State n m :=
  match s.pending with
  | [] => s
  | Task.enter v existing edge depth :: rest =>
    if s.labels[v].seen then
      {s with pending:=rest, steps:=s.steps+1}
    else
      let (r,k) := existing.getD (v,s.steps)
      let lab : Label n m := ⟨true,r,k,edge,depth⟩
      { s with labels := s.labels.set v.val lab, pending := Task.scan v adj[v] :: rest, steps := s.steps+1 }
  | Task.scan v [] :: rest =>
    {s with pending:=rest,finish:=v::s.finish,steps:=s.steps+1}
  | Task.scan v (e::es) :: rest =>
    let w := if reverse then g.edges[e].1 else g.edges[e].2
    let next := Task.scan v es :: rest
    let pending := if allowed restriction v w then
      Task.enter w (some (s.labels[v].root,s.labels[v].rank)) (some e)
        (s.labels[v].depth+1) :: next
      else next
    {s with pending:=pending,steps:=s.steps+1}

def run (g : Graph n m) (adj : Adj n m) (reverse : Bool)
    (restriction : Option (Vector (Fin n) n)) : Nat → State n m → State n m
  | 0,s => s
  | fuel+1,s =>
    match s.pending with
    | [] => s
    | _::_ => run g adj reverse restriction fuel (step g adj reverse restriction s)

theorem step_bound (g : Graph n m) (adj : Adj n m) (reverse : Bool)
    (restriction : Option (Vector (Fin n) n)) (s : State n m) :
    (step g adj reverse restriction s).steps ≤ s.steps+1 := by
  unfold step
  split
  · omega
  · split <;> simp
  · simp
  · simp

theorem run_bound (g : Graph n m) (adj : Adj n m) (reverse : Bool)
    (restriction : Option (Vector (Fin n) n)) (fuel : Nat) (s : State n m) :
    (run g adj reverse restriction fuel s).steps ≤ s.steps+fuel := by
  induction fuel generalizing s with
  | zero => simp [run]
  | succ fuel ih =>
    unfold run
    split
    · omega
    · have h := step_bound g adj reverse restriction s
      have q := ih (step g adj reverse restriction s)
      omega

theorem step_finish_bound (g : Graph n m) (adj : Adj n m) (reverse : Bool)
    (restriction : Option (Vector (Fin n) n)) (s : State n m) :
    (step g adj reverse restriction s).finish.length ≤ s.finish.length+1 := by
  unfold step
  split
  · omega
  · split <;> simp
  · simp
  · simp

theorem run_finish_bound (g : Graph n m) (adj : Adj n m) (reverse : Bool)
    (restriction : Option (Vector (Fin n) n)) (fuel : Nat) (s : State n m) :
    (run g adj reverse restriction fuel s).finish.length ≤ s.finish.length+fuel := by
  induction fuel generalizing s with
  | zero => simp [run]
  | succ fuel ih =>
    unfold run
    split
    · omega
    · have h := step_finish_bound g adj reverse restriction s
      have q := ih (step g adj reverse restriction s)
      omega

def pass (g : Graph n m) (adj : Adj n m) (reverse : Bool)
    (restriction : Option (Vector (Fin n) n)) (roots : List (Fin n)) : State n m :=
  run g adj reverse restriction (2*n+2*m) (initial roots)

theorem pass_bound (g : Graph n m) (adj : Adj n m) (reverse : Bool)
    (restriction : Option (Vector (Fin n) n)) (roots : List (Fin n)) :
    (pass g adj reverse restriction roots).steps ≤ 2*n+2*m := by
  have h := run_bound g adj reverse restriction (2*n+2*m) (initial roots)
  simpa [pass,initial] using h

theorem pass_finish_bound (g : Graph n m) (adj : Adj n m) (reverse : Bool)
    (restriction : Option (Vector (Fin n) n)) (roots : List (Fin n)) :
    (pass g adj reverse restriction roots).finish.length ≤ 2*n+2*m := by
  have h := run_finish_bound g adj reverse restriction (2*n+2*m) (initial roots)
  simpa [pass,initial] using h

def parentRef (e : Option (Fin m)) : Fin m ⊕ Unit :=
  match e with
  | none => .inr ()
  | some i => .inl i

structure Candidate (n m : Nat) where
  cert : Certificate n m
  completed : Bool
  charge : Nat

-- Three actual DFS passes: original graph postorder, reverse graph
-- in descending finishing order, then restricted forward spanning trees.
-- Each pass uses a finite work stack and indexed vertex rows.
def produce (g : Graph n m) : Candidate n m :=
  let (fw,rv) := scatter g
  let roots := List.finRange n
  let first := pass g fw false none roots
  let second := pass g rv true none first.finish
  let cs : Vector (Fin n) n := Vector.ofFn (fun v => second.labels[v].root)
  let componentRoots := roots.filter (fun v => decide (cs[v] = v))
  let third := pass g fw false (some cs) componentRoots
  let rows : Certificate n m := Vector.ofFn (fun v =>
    ⟨cs[v],second.labels[v].rank,parentRef third.labels[v].parent,
     parentRef second.labels[v].parent,third.labels[v].depth,second.labels[v].depth⟩)
  -- Explicit count of scanned edge records, vector initializations and
  -- root-list entries, and transition counts. Iterating finRange/list filters
  -- and direct indexed operations are charged in the unit word model.
  ⟨rows,first.pending.isEmpty && second.pending.isEmpty && third.pending.isEmpty,
    m + 9*n + first.finish.length + componentRoots.length + first.steps + second.steps + third.steps⟩

theorem produce_bound (g : Graph n m) : (produce g).charge ≤ 18*n+9*m := by
  let p := scatter g
  let roots := List.finRange n
  let first := pass g p.1 false none roots
  let second := pass g p.2 true none first.finish
  let cs : Vector (Fin n) n := Vector.ofFn (fun v => second.labels[v].root)
  let r := roots.filter (fun v => decide (cs[v] = v))
  let third := pass g p.1 false (some cs) r
  have h1 : first.steps ≤ 2*n+2*m := pass_bound ..
  have h2 : second.steps ≤ 2*n+2*m := pass_bound ..
  have h3 : third.steps ≤ 2*n+2*m := pass_bound ..
  have hf : first.finish.length ≤ 2*n+2*m := pass_finish_bound ..
  have hr : r.length ≤ n := by simpa [r,roots] using List.length_filter_le (fun v => decide (cs[v]=v)) roots
  change m + 9*n + first.finish.length + r.length + first.steps + second.steps + third.steps ≤ _
  omega

-- An accepted result is exact, even if the generator is defective.
-- Failure is explicit. Totality of production is a separate proof obligation.
def solve (g : Graph n m) : Option (Certificate n m) × Nat :=
  let p := produce g
  let (ok,cost) := check g p.cert
  (if p.completed && ok then some p.cert else none,p.charge+cost)

theorem solve_bound (g : Graph n m) : (solve g).2 ≤ 19*n+10*m := by
  have h := produce_bound g
  have q := check_count g (produce g).cert
  change (produce g).charge + (check g (produce g).cert).2 ≤ _
  omega

theorem solve_verified (g : Graph n m) (c : Certificate n m)
    (h : (solve g).1 = some c) :
    (check g c).1 = true := by
  unfold solve at h
  dsimp only at h
  split at h
  · rename_i hp
    cases h
    exact (Bool.and_eq_true_iff.mp hp).2
  · contradiction

theorem solve_exact (g : Graph n m) (c : Certificate n m)
    (h : (solve g).1 = some c) (u v : Fin n) :
    root c u = root c v ↔ v.val ∈ Route4Scc116.component (oldGraph g).verts
      (Route4Scc116.relation (oldGraph g)) u.val :=
  accepted_old_scc_exact (solve_verified g c h) u v

def exampleGraph : Graph 5 7 := ⟨#v[(0,1),(1,0),(1,2),(2,3),(3,2),(0,1),(4,4)]⟩
def acyclicGraph : Graph 4 3 := ⟨#v[(0,1),(1,2),(0,2)]⟩
def emptyGraph : Graph 0 0 := ⟨#v[]⟩

theorem example_accepts : (solve exampleGraph).1.isSome = true := by decide
theorem acyclic_accepts : (solve acyclicGraph).1.isSome = true := by decide
theorem empty_accepts : (solve emptyGraph).1.isSome = true := by decide

theorem example_group_shape :
    ((solve exampleGraph).1.map (fun c => decide (root c 0 = root c 1 ∧ root c 2 = root c 3 ∧
      root c 0 ≠ root c 2 ∧ root c 4 ≠ root c 2 ∧ root c 4 ≠ root c 0))) =
      some true := by decide

end Route4Kosaraju116
