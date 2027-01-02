import Std
import Route4Scc116

namespace Route4LinearSccCert116

structure Graph (n m : Nat) where
  edges : Vector (Fin n × Fin n) m

def arc (g : Graph n m) (u v : Fin n) : Prop := ∃ i : Fin m, g.edges[i] = (u,v)

inductive Reach (g : Graph n m) (u : Fin n) : Fin n → Prop
 | same : Reach g u u
 | extend {v z} : Reach g u v → arc g v z → Reach g u z

theorem reach_trans {g : Graph n m} {u v z} (hu : Reach g u v) (hv : Reach g v z) : Reach g u z := by
  induction hv with
  | same => exact hu
  | extend _ he ih => exact .extend ih he

def oldGraph (g : Graph n m) : Route4Scc116.Graph :=
  ⟨List.range n, g.edges.toList.map (fun p => (p.1.val,p.2.val))⟩

theorem arc_old (g : Graph n m) (u v : Fin n) :
  arc g u v ↔ (u.val,v.val) ∈ (oldGraph g).arcs := by
  -- The exact typed edge list, including duplicate arcs.
  simp only [arc,oldGraph,List.mem_map]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨(u,v),?_,rfl⟩
    have ilt : i.val < g.edges.toList.length := by simp
    apply List.mem_iff_getElem.mpr
    refine ⟨i.val,ilt,?_⟩
    rw [Vector.getElem_toList]
    exact hi
  · rintro ⟨⟨a,b⟩,hmem,heq⟩
    have eq : (a,b)=(u,v) := by
      apply Prod.ext
      · apply Fin.ext; exact Prod.mk.inj heq |>.1
      · apply Fin.ext; exact Prod.mk.inj heq |>.2
    rw [eq] at hmem
    obtain ⟨i,ilt,hi⟩ := List.getElem_of_mem hmem
    refine ⟨⟨i,by simpa using ilt⟩,?_⟩
    rw [Vector.getElem_toList] at hi
    exact hi

theorem reach_old_forward (g : Graph n m) (u v : Fin n) (h : Reach g u v) :
    Route4Scc116.Reach (oldGraph g) u.val v.val := by
  induction h with
  | same => exact .same (List.mem_range.mpr u.isLt)
  | @extend a z _ he ih => exact .extend ih ((arc_old g _ _).mp he) (List.mem_range.mpr z.isLt)

theorem reach_old_backward (g : Graph n m) (u : Fin n) (v : Nat)
    (h : Route4Scc116.Reach (oldGraph g) u.val v) :
    ∃ w : Fin n, w.val=v ∧ Reach g u w := by
  induction h with
  | same _ => exact ⟨u,rfl,.same⟩
  | @extend x y _ he hy ih =>
    obtain ⟨w,rfl,hw⟩ := ih
    let z : Fin n := ⟨y,List.mem_range.mp hy⟩
    exact ⟨z,rfl,.extend hw ((arc_old g w z).mpr he)⟩

theorem reach_old_exact (g : Graph n m) (u v : Fin n) :
    Reach g u v ↔ Route4Scc116.Reach (oldGraph g) u.val v.val := by
  constructor
  · exact reach_old_forward g u v
  · intro h
    obtain ⟨w,eq,hw⟩ := reach_old_backward g u v.val h
    have e : w=v := Fin.ext eq
    exact e ▸ hw

-- Indexed parent edges avoid an adjacency-list membership scan per vertex.
-- A root represents its component and ranks order those root components.
structure Row (n m : Nat) where
  root : Fin n
  rank : Nat
  outParent : Fin m ⊕ Unit
  inParent : Fin m ⊕ Unit
  outDepth : Nat
  inDepth : Nat
  deriving DecidableEq

abbrev Certificate (n m : Nat) := Vector (Row n m) n

def root (c : Certificate n m) (v : Fin n) : Fin n := c[v].root
def rank (c : Certificate n m) (v : Fin n) : Nat := c[root c v].rank

def outOK (g : Graph n m) (c : Certificate n m) (v : Fin n) : Bool :=
  if root c v = v then true
  else match c[v].outParent with
  | .inr _ => false
  | .inl e =>
    let a := g.edges[e].1
    decide (g.edges[e].2 = v ∧ root c a = root c v ∧ c[a].outDepth < c[v].outDepth)

def inOK (g : Graph n m) (c : Certificate n m) (v : Fin n) : Bool :=
  if root c v = v then true
  else match c[v].inParent with
  | .inr _ => false
  | .inl e =>
    let a := g.edges[e].2
    decide (g.edges[e].1 = v ∧ root c a = root c v ∧ c[a].inDepth < c[v].inDepth)

def rowOK (g : Graph n m) (c : Certificate n m) (v : Fin n) : Bool :=
  decide (root c (root c v) = root c v) && outOK g c v && inOK g c v

def edgeOK (g : Graph n m) (c : Certificate n m) (i : Fin m) : Bool :=
  let (u,v) := g.edges[i]
  decide (root c u = root c v ∨ rank c u < rank c v)

def checkList (ks : List α) (p : α → Bool) : Bool × Nat :=
  match ks with
  | [] => (true,0)
  | k::ks =>
    let b := p k
    let (ok,count) := checkList ks p
    (b && ok,count+1)

def check (g : Graph n m) (c : Certificate n m) : Bool × Nat :=
  let (rv,cv) := checkList (List.finRange n) (rowOK g c)
  let (re,ce) := checkList (List.finRange m) (edgeOK g c)
  (rv && re,cv+ce)

theorem checkList_exact (ks : List α) (p : α → Bool) :
  (checkList ks p).1 = true ↔ ∀ k ∈ ks, p k = true := by
  induction ks with
  | nil => simp [checkList]
  | cons k ks ih => simp [checkList,ih]

theorem checkList_count (ks : List α) (p : α → Bool) :
  (checkList ks p).2 = ks.length := by
  induction ks with
  | nil => rfl
  | cons _ _ ih => simp [checkList,ih]

theorem check_exact (g : Graph n m) (c : Certificate n m) :
    (check g c).1 = true ↔
      (∀ v : Fin n, rowOK g c v = true) ∧ (∀ i : Fin m, edgeOK g c i = true) := by
  simp [check,checkList_exact]

-- The count is charged for every row and edge check, even on rejection.
-- Each check performs a bounded number of direct indexed word accesses.
theorem check_count (g : Graph n m) (c : Certificate n m) :
    (check g c).2 = n+m := by
  simp [check,checkList_count]

theorem accepted_root_fixed {g : Graph n m} {c : Certificate n m}
    (h : (check g c).1 = true) (v : Fin n) : root c (root c v) = root c v := by
  have q := (check_exact g c).mp h |>.1 v
  simpa [rowOK] using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp q).1).1

theorem accepted_out_parent {g : Graph n m} {c : Certificate n m}
    (h : (check g c).1 = true) (v : Fin n) (notroot : root c v ≠ v) :
    ∃ a : Fin n, arc g a v ∧ root c a = root c v ∧ c[a].outDepth < c[v].outDepth := by
  have q := (check_exact g c).mp h |>.1 v
  have r := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp q).1).2
  simp only [outOK,notroot,if_false] at r
  change (match c[v].outParent with
    | .inr _ => false
    | .inl e => decide (g.edges[e].2 = v ∧ root c g.edges[e].1 = root c v ∧ c[g.edges[e].1].outDepth < c[v].outDepth)) = true at r
  cases he : c[v].outParent with
  | inr x => rw [he] at r; contradiction
  | inl i =>
    rw [he] at r
    simp only [decide_eq_true_eq] at r
    exact ⟨g.edges[i].1,⟨i,Prod.ext rfl r.1⟩,r.2.1,r.2.2⟩

theorem accepted_in_parent {g : Graph n m} {c : Certificate n m}
    (h : (check g c).1 = true) (v : Fin n) (notroot : root c v ≠ v) :
    ∃ a : Fin n, arc g v a ∧ root c a = root c v ∧ c[a].inDepth < c[v].inDepth := by
  have q := (check_exact g c).mp h |>.1 v
  have r := (Bool.and_eq_true_iff.mp q).2
  simp only [inOK,notroot,if_false] at r
  change (match c[v].inParent with
    | .inr _ => false
    | .inl e => decide (g.edges[e].1 = v ∧ root c g.edges[e].2 = root c v ∧ c[g.edges[e].2].inDepth < c[v].inDepth)) = true at r
  cases he : c[v].inParent with
  | inr x => rw [he] at r; contradiction
  | inl i =>
    rw [he] at r
    simp only [decide_eq_true_eq] at r
    exact ⟨g.edges[i].2,⟨i,Prod.ext r.1 rfl⟩,r.2.1,r.2.2⟩

theorem root_to_vertex_bound {g : Graph n m} {c : Certificate n m}
    (h : (check g c).1 = true) (d : Nat) (v : Fin n) (hd : c[v].outDepth < d) :
    Reach g (root c v) v := by
  induction d generalizing v with
  | zero => omega
  | succ d ih =>
    by_cases eq : root c v = v
    · rw [eq]; exact .same
    · obtain ⟨a,ha,hr,hl⟩ := accepted_out_parent h v eq
      have r := ih a (by omega)
      rw [hr] at r
      exact .extend r ha

theorem vertex_to_root_bound {g : Graph n m} {c : Certificate n m}
    (h : (check g c).1 = true) (d : Nat) (v : Fin n) (hd : c[v].inDepth < d) :
    Reach g v (root c v) := by
  induction d generalizing v with
  | zero => omega
  | succ d ih =>
    by_cases eq : root c v = v
    · rw [eq]; exact .same
    · obtain ⟨a,ha,hr,hl⟩ := accepted_in_parent h v eq
      have r := ih a (by omega)
      rw [hr] at r
      exact reach_trans (.extend .same ha) r

theorem root_to_vertex {g : Graph n m} {c : Certificate n m}
    (h : (check g c).1 = true) (v : Fin n) : Reach g (root c v) v :=
  root_to_vertex_bound h (c[v].outDepth+1) v (by omega)

theorem vertex_to_root {g : Graph n m} {c : Certificate n m}
    (h : (check g c).1 = true) (v : Fin n) : Reach g v (root c v) :=
  vertex_to_root_bound h (c[v].inDepth+1) v (by omega)

theorem accepted_compare_edge {g : Graph n m} {c : Certificate n m}
    (h : (check g c).1 = true) (u v : Fin n) (he : arc g u v) :
    root c u = root c v ∨ rank c u < rank c v := by
  obtain ⟨i,hi⟩ := he
  have q := (check_exact g c).mp h |>.2 i
  unfold edgeOK at q
  rw [hi] at q
  simpa using q

theorem accepted_compare_reach {g : Graph n m} {c : Certificate n m}
    (h : (check g c).1 = true) (u v : Fin n) (r : Reach g u v) :
    root c u = root c v ∨ rank c u < rank c v := by
  induction r with
  | same => exact Or.inl rfl
  | @extend a b _ he ih =>
    have h2 := accepted_compare_edge h a b he
    rcases ih with eq | hl <;> rcases h2 with eq2 | hl2
    · exact Or.inl (eq.trans eq2)
    · exact Or.inr (by simpa [rank,eq] using hl2)
    · exact Or.inr (by simpa [rank,eq2] using hl)
    · exact Or.inr (by omega)

theorem accepted_scc_exact {g : Graph n m} {c : Certificate n m}
    (h : (check g c).1 = true) (u v : Fin n) :
    root c u = root c v ↔ Reach g u v ∧ Reach g v u := by
  constructor
  · intro eq
    have a := vertex_to_root h u
    have b := root_to_vertex h v
    have c' := vertex_to_root h v
    have d := root_to_vertex h u
    rw [eq] at a d
    exact ⟨reach_trans a b,reach_trans c' d⟩
  · rintro ⟨ru,rv⟩
    rcases accepted_compare_reach h u v ru with eq | h1
    · exact eq
    · rcases accepted_compare_reach h v u rv with eq | h2
      · exact eq.symm
      · omega

theorem accepted_old_scc_exact {g : Graph n m} {c : Certificate n m}
    (h : (check g c).1 = true) (u v : Fin n) :
    root c u = root c v ↔
      v.val ∈ Route4Scc116.component (oldGraph g).verts
        (Route4Scc116.relation (oldGraph g)) u.val := by
  rw [Route4Scc116.component_exact]
  rw [← reach_old_exact g u v,← reach_old_exact g v u]
  exact accepted_scc_exact h u v

end Route4LinearSccCert116
