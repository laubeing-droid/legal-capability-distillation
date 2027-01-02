import Std
import Route4Kosaraju116

namespace Route4DfsFuel116
open Route4LinearSccCert116 Route4Kosaraju116

private theorem sum_change [DecidableEq α] (xs : List α) (x : α) (nd : xs.Nodup)
    (hm : x ∈ xs) (f g : α → Nat) (d : Nat)
    (he : ∀ y, y ≠ x → f y = g y) (hx : f x = g x+d) :
    (xs.map f).sum = (xs.map g).sum+d := by
  induction xs with
  | nil => simp at hm
  | cons z zs ih =>
    have hp := List.nodup_cons.mp nd
    by_cases eq : z=x
    · subst z
      have ht : zs.map f = zs.map g := by
        apply List.map_congr_left
        intro y hy
        exact he y (fun eq => hp.1 (eq ▸ hy))
      simp [hx,ht]; omega
    · have hz : x ∈ zs := by simpa [eq,Ne.symm eq] using hm
      have hs := ih hp.2 hz
      simp [he z eq,hs]; omega

private theorem finRange_unique (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ,List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨a,_,eq⟩ := List.mem_map.mp hm
      exact Fin.succ_ne_zero a eq
    · exact List.Pairwise.map Fin.succ (fun a b h eq => h (Fin.succ_inj.mp eq)) ih

def degree (adj : Adj n m) : Nat :=
  ((List.finRange n).map (fun v => adj[v].length)).sum

theorem degree_scatter_set (adj : Adj n m) (v : Fin n) (e : Fin m) :
    degree (adj.set v.val (e::adj[v])) = degree adj+1 := by
  unfold degree
  apply sum_change _ v (finRange_unique _) (List.mem_finRange _) _ _ 1
  · intro w hne
    have h : v.val ≠ w.val := by intro e; exact hne (Fin.ext e.symm)
    change (adj.set v.val (e::adj[v]))[w.val].length = adj[w.val].length
    rw [Vector.getElem_set_ne _ _ h]
  · change (adj.set v.val (e::adj[v]))[v.val].length = adj[v.val].length+1
    simp

def edgeStep (g : Graph n m) (p : Adj n m × Adj n m) (e : Fin m) :
    Adj n m × Adj n m :=
  let (u,v) := g.edges[e]
  (p.1.set u.val (e::p.1[u]),p.2.set v.val (e::p.2[v]))

theorem edgeStep_degree (g : Graph n m) (p : Adj n m × Adj n m) (e : Fin m) :
    degree (edgeStep g p e).1 = degree p.1+1 ∧
    degree (edgeStep g p e).2 = degree p.2+1 := by
  exact ⟨degree_scatter_set p.1 g.edges[e].1 e,degree_scatter_set p.2 g.edges[e].2 e⟩

theorem fold_degree (g : Graph n m) (ids : List (Fin m)) (p : Adj n m × Adj n m) :
    degree ((ids.foldl (edgeStep g) p).1) = degree p.1+ids.length ∧
    degree ((ids.foldl (edgeStep g) p).2) = degree p.2+ids.length := by
  induction ids generalizing p with
  | nil => simp
  | cons e es ih =>
    have h := ih (edgeStep g p e)
    have he := edgeStep_degree g p e
    simp only [List.foldl_cons,List.length_cons]
    constructor <;> omega

theorem degree_empty (n m : Nat) : degree (Vector.replicate n ([] : List (Fin m))) = 0 := by
  simp [degree]
  change ((List.finRange n).map (Function.const (Fin n) (0:Nat))).sum=0
  rw [List.map_const,List.sum_replicate_nat]
  omega

theorem scatter_degree (g : Graph n m) :
    degree (scatter g).1 = m ∧ degree (scatter g).2 = m := by
  have h := fold_degree g (List.finRange m) (Vector.replicate n [],Vector.replicate n [])
  simpa [scatter,edgeStep,degree_empty] using h

def activeCount (pending : List (Task n m)) : Nat :=
  (pending.map (fun t => match t with | .enter .. => 0 | .scan .. => 1)).sum

def seenCount (labs : Vector (Label n m) n) : Nat :=
  ((List.finRange n).map (fun v => if labs[v].seen then 1 else 0)).sum

theorem seenCount_set (labs : Vector (Label n m) n) (v : Fin n) (lab : Label n m)
    (h : labs[v].seen = false) (ht : lab.seen = true) :
    seenCount (labs.set v.val lab) = seenCount labs+1 := by
  unfold seenCount
  apply sum_change _ v (finRange_unique _) (List.mem_finRange _) _ _ 1
  · intro w hne
    have h : v.val ≠ w.val := by intro e; exact hne (Fin.ext e.symm)
    change (if (labs.set v.val lab)[w.val].seen then 1 else 0) =
      (if labs[w.val].seen then 1 else 0)
    rw [Vector.getElem_set_ne _ _ h]
  · change (if (labs.set v.val lab)[v.val].seen then 1 else 0) =
      (if labs[v.val].seen then 1 else 0)+1
    simp [show labs[v.val].seen=false from h,ht]

private theorem count_bounded (xs : List α) (f : α → Bool) :
    (xs.map (fun x => if f x then 1 else 0)).sum ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    cases f x <;> simp <;> omega

theorem seenCount_le (labs : Vector (Label n m) n) : seenCount labs ≤ n := by
  simpa [seenCount] using count_bounded (List.finRange n) (fun v => labs[v].seen)

def vertexInvariant (s : State n m) : Prop :=
  s.finish.length + activeCount s.pending ≤ seenCount s.labels

theorem vertexInvariant_initial (roots : List (Fin n)) :
    vertexInvariant (initial (m:=m) roots) := by
  have ha : activeCount (roots.map (fun v => Task.enter (m:=m) v none none 0))=0 := by
    induction roots with
    | nil => rfl
    | cons v roots ih => simp [activeCount] at ih ⊢; exact ih
  simp [vertexInvariant,initial,ha,seenCount]

theorem vertexInvariant_step (g : Graph n m) (adj : Adj n m) (reverse : Bool)
    (restriction : Option (Vector (Fin n) n)) (s : State n m)
    (h : vertexInvariant s) :
    vertexInvariant (step g adj reverse restriction s) := by
  unfold step
  cases hp : s.pending with
  | nil => simp [hp,h]
  | cons t rest =>
    cases t with
    | enter v existing edge depth =>
      have hh : s.finish.length + activeCount rest ≤ seenCount s.labels := by
        simpa [vertexInvariant,hp,activeCount] using h
      simp only [hp]
      split
      · simpa [vertexInvariant] using hh
      · rename_i hu
        have hb : s.labels[v].seen=false := by
          change ¬ s.labels[v].seen = true at hu
          cases he : s.labels[v].seen with
          | false => rfl
          | true => exact False.elim (hu he)
        have hs : seenCount (s.labels.set v.val
              ⟨true,(existing.getD (v,s.steps)).1,(existing.getD (v,s.steps)).2,edge,depth⟩) =
              seenCount s.labels+1 := seenCount_set _ _ _ hb rfl
        simp only [vertexInvariant,activeCount,List.map_cons,List.sum_cons,List.length_cons]
        change s.finish.length + (1+activeCount rest) ≤
          seenCount (s.labels.set _ _)
        rw [hs]; omega
    | scan v es =>
      have hh : s.finish.length + (1+activeCount rest) ≤ seenCount s.labels := by
        simpa [vertexInvariant,hp,activeCount] using h
      cases es with
      | nil =>
        simp only [hp,vertexInvariant,List.length_cons]
        omega
      | cons e es =>
        simp only [activeCount] at hh
        cases reverse <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
          split <;> simp [vertexInvariant,activeCount] <;> omega

theorem vertexInvariant_run (g : Graph n m) (adj : Adj n m) (reverse : Bool)
    (restriction : Option (Vector (Fin n) n)) (fuel : Nat) (s : State n m)
    (h : vertexInvariant s) :
    vertexInvariant (run g adj reverse restriction fuel s) := by
  induction fuel generalizing s with
  | zero => exact h
  | succ fuel ih =>
    unfold run
    split
    · exact h
    · exact ih _ (vertexInvariant_step g adj reverse restriction s h)

theorem pass_finish_vertices (g : Graph n m) (adj : Adj n m) (reverse : Bool)
    (restriction : Option (Vector (Fin n) n)) (roots : List (Fin n)) :
    (pass g adj reverse restriction roots).finish.length ≤ n := by
  have h := vertexInvariant_run g adj reverse restriction (2*n+2*m) (initial roots)
    (vertexInvariant_initial roots)
  have hs := seenCount_le (pass g adj reverse restriction roots).labels
  change vertexInvariant (pass g adj reverse restriction roots) at h
  unfold vertexInvariant at h
  omega

def taskWeight (t : Task n m) : Nat :=
  match t with
  | .enter .. => 1
  | .scan _ es => 1+2*es.length

def pendingWeight (tasks : List (Task n m)) : Nat := (tasks.map taskWeight).sum

def reserve (adj : Adj n m) (labs : Vector (Label n m) n) : Nat :=
  ((List.finRange n).map (fun v => if labs[v].seen then 0 else 1+2*adj[v].length)).sum

theorem reserve_set (adj : Adj n m) (labs : Vector (Label n m) n)
    (v : Fin n) (lab : Label n m) (h : labs[v].seen=false) (ht : lab.seen=true) :
    reserve adj labs = reserve adj (labs.set v.val lab)+ (1+2*adj[v].length) := by
  unfold reserve
  apply sum_change _ v (finRange_unique _) (List.mem_finRange _) _ _ _
  · intro w hne
    have h : v.val ≠ w.val := by intro e; exact hne (Fin.ext e.symm)
    change (if labs[w.val].seen then 0 else 1+2*adj[w].length) =
      (if (labs.set v.val lab)[w.val].seen then 0 else 1+2*adj[w].length)
    rw [Vector.getElem_set_ne _ _ h]
  · change (if labs[v.val].seen then 0 else 1+2*adj[v].length) =
      (if (labs.set v.val lab)[v.val].seen then 0 else 1+2*adj[v].length)+(1+2*adj[v].length)
    simp [show labs[v.val].seen=false from h,ht]

def potential (adj : Adj n m) (s : State n m) : Nat :=
  pendingWeight s.pending + reserve adj s.labels

private theorem sum_degree_formula (xs : List α) (f : α → Nat) :
    (xs.map (fun x => 1+2*f x)).sum = xs.length + 2*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
    omega

theorem potential_initial (adj : Adj n m) (roots : List (Fin n)) :
    potential adj (initial roots) = roots.length+n+2*degree adj := by
  have hw : pendingWeight (roots.map (fun v => Task.enter (m:=m) v none none 0))=roots.length := by
    induction roots with
    | nil => rfl
    | cons v roots ih =>
      simp [pendingWeight,taskWeight] at ih ⊢
      omega
  simp [potential,initial,hw,reserve,degree,sum_degree_formula,Nat.add_assoc]

theorem step_strict (g : Graph n m) (adj : Adj n m) (reverse : Bool)
    (restriction : Option (Vector (Fin n) n)) (s : State n m)
    (notdone : s.pending ≠ []) :
    potential adj (step g adj reverse restriction s) < potential adj s := by
  unfold step
  cases hp : s.pending with
  | nil => exact False.elim (notdone hp)
  | cons t rest =>
    cases t with
    | enter v existing edge depth =>
      simp only [hp]
      split
      · simp [potential,hp,pendingWeight,taskWeight]
      · rename_i hu
        have hb : s.labels[v].seen=false := by
          change ¬ s.labels[v].seen = true at hu
          cases he : s.labels[v].seen with
          | false => rfl
          | true => exact False.elim (hu he)
        have hs : reserve adj s.labels = reserve adj (s.labels.set v.val
              ⟨true,(existing.getD (v,s.steps)).1,(existing.getD (v,s.steps)).2,edge,depth⟩) +
              (1+2*adj[v].length) := reserve_set _ _ _ _ hb rfl
        simp only [potential,hp,pendingWeight,List.map_cons,List.sum_cons,taskWeight]
        change (1+2*adj[v].length + pendingWeight rest) + reserve adj (s.labels.set _ _) <
          (1+pendingWeight rest)+reserve adj s.labels
        rw [hs]; omega
    | scan v es =>
      cases es with
      | nil => simp [hp,potential,pendingWeight,taskWeight]
      | cons e es =>
        cases reverse <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
          split <;> simp [potential,hp,pendingWeight,taskWeight] <;> omega

theorem no_pending_if_zero (adj : Adj n m) (s : State n m)
    (h : potential adj s = 0) : s.pending = [] := by
  cases hp : s.pending with
  | nil => exact rfl
  | cons t rest =>
    cases t <;> simp [potential,hp,pendingWeight,taskWeight] at h

-- The actual stack machine terminates whenever its fuel covers the
-- pending-task and unseen-vertex potential.
theorem run_sufficient (g : Graph n m) (adj : Adj n m) (reverse : Bool)
    (restriction : Option (Vector (Fin n) n)) (fuel : Nat) (s : State n m)
    (enough : potential adj s ≤ fuel) :
    (run g adj reverse restriction fuel s).pending = [] := by
  induction fuel generalizing s with
  | zero =>
    exact no_pending_if_zero adj s (by omega)
  | succ fuel ih =>
    unfold run
    split
    · assumption
    · rename_i t ts hp
      have hne : s.pending ≠ [] := by simp [hp]
      have hs := step_strict g adj reverse restriction s hne
      exact ih _ (by omega)

theorem pass_sufficient (g : Graph n m) (adj : Adj n m) (reverse : Bool)
    (restriction : Option (Vector (Fin n) n)) (roots : List (Fin n))
    (h : roots.length ≤ n) (hd : degree adj = m) :
    (pass g adj reverse restriction roots).pending = [] := by
  apply run_sufficient
  rw [potential_initial,hd]
  omega

theorem all_passes_complete (g : Graph n m) :
    (produce g).completed = true := by
  let p := scatter g
  let roots := List.finRange n
  let first := pass g p.1 false none roots
  let second := pass g p.2 true none first.finish
  let cs : Vector (Fin n) n := Vector.ofFn (fun v => second.labels[v].root)
  let r := roots.filter (fun v => decide (cs[v] = v))
  let third := pass g p.1 false (some cs) r
  have hd := scatter_degree g
  have h1 : first.pending=[] := pass_sufficient g p.1 false none roots (by simp [roots]) hd.1
  have h2 : second.pending=[] := pass_sufficient g p.2 true none first.finish (pass_finish_vertices ..) hd.2
  have hr : r.length ≤ n := by
    simpa [r,roots] using List.length_filter_le (fun v => decide (cs[v]=v)) roots
  have h3 : third.pending=[] := pass_sufficient g p.1 false (some cs) r hr hd.1
  change (first.pending.isEmpty && second.pending.isEmpty && third.pending.isEmpty) = true
  simp [h1,h2,h3]

end Route4DfsFuel116
