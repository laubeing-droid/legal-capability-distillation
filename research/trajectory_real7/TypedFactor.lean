import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin

open scoped BigOperators
namespace TypedFactor
variable {n : Nat}
abbrev Vertex (n : Nat) := Fin n
variable (D : Vertex n→Type)

/-- Each port retains its ordered position and its original parent type.
A parent may appear on several ports, but one shared value is read. -/
structure Gate (D : Vertex n→Type) (i : Vertex n) where
  ports : List (Vertex n)
  topo : ∀ k : Fin ports.length,(ports.get k).val<i.val
  op : ((k : Fin ports.length) → D (ports.get k))→D i

def parents {i : Vertex n} (g : Gate D i) : Finset (Vertex n) := g.ports.toFinset

abbrev Assignment (D : Vertex n→Type) := ∀ i,D i
abbrev Row {i : Vertex n} (g : Gate D i) := ∀ p : {p // p∈parents D g}, D p.1

/-- Tight scope: the repeated port does not create a fresh variable. -/
def portRef {i : Vertex n} (g : Gate D i) (k : Fin g.ports.length) :
    {p // p∈parents D g} := ⟨g.ports.get k,List.mem_toFinset.mpr (List.get_mem g.ports k)⟩

def orderedPorts {i : Vertex n} (g : Gate D i) (r : Row D g) :
    ∀ k : Fin g.ports.length,D (g.ports.get k) :=
  fun k=>r (portRef D g k)

def restrictRow {i : Vertex n} (g : Gate D i) (a : Assignment D) : Row D g :=
  fun p=>a p.1

def gateEval {i : Vertex n} (g : Gate D i) (a : Assignment D) : D i :=
  g.op (fun k=>a (g.ports.get k))

theorem ordered_ports_exact {i : Vertex n} (g : Gate D i) (a : Assignment D) :
    orderedPorts D g (restrictRow D g a)=fun k=>a (g.ports.get k) := rfl

theorem same_parent_ref {i : Vertex n} (g : Gate D i) (k l : Fin g.ports.length)
    (h : g.ports.get k=g.ports.get l) : portRef D g k=portRef D g l :=
  Subtype.ext h

theorem repeated_ports_shared {i : Vertex n} (g : Gate D i) (r : Row D g)
    (k l : Fin g.ports.length) (h : g.ports.get k=g.ports.get l) :
    HEq (orderedPorts D g r k) (orderedPorts D g r l) := by
  unfold orderedPorts
  have hp := same_parent_ref D g k l h
  have aux (p q : {p // p∈parents D g}) (he : p=q) : HEq (r p) (r q) := by
    subst q
    rfl
  exact aux _ _ hp

variable [∀ i,Fintype (D i)]

/-- Enumerate all typed rows, Cartesian product over distinct parent
identities. No parent equality comparison is introduced for port values. -/
def rows {i : Vertex n} (g : Gate D i) : Finset (Row D g) :=
  Fintype.piFinset (fun p : {p // p∈parents D g}=>(Finset.univ : Finset (D p.1)))

theorem row_complete {i : Vertex n} (g : Gate D i) (r : Row D g) : r∈rows D g := by
  simp [rows]

def embedRow {i : Vertex n} (g : Gate D i) : Row D g ↪ (Row D g × D i) :=
  ⟨fun r=>(r,g.op (orderedPorts D g r)),fun a b h=>congrArg Prod.fst h⟩

def localTable {i : Vertex n} (g : Gate D i) : Finset (Row D g × D i) :=
  (rows D g).map (embedRow D g)

theorem table_exact {i : Vertex n} (g : Gate D i) (r : Row D g) (v : D i) :
    (r,v)∈localTable D g ↔ v=g.op (orderedPorts D g r) := by
  constructor
  · intro h
    obtain ⟨u,_,he⟩ := Finset.mem_map.mp h
    have hr : u=r := congrArg Prod.fst he
    subst u
    exact (congrArg Prod.snd he).symm
  · intro h
    subst v
    exact Finset.mem_map.mpr ⟨r,row_complete D g r,rfl⟩

theorem local_card {i : Vertex n} (g : Gate D i) :
    (localTable D g).card=∏ p : {p // p∈parents D g},Fintype.card (D p.1) := by
  simp [localTable,rows,Fintype.card_piFinset]

theorem local_output_unique {i : Vertex n} (g : Gate D i) (r : Row D g) (x y : D i)
    (hx : (r,x)∈localTable D g) (hy : (r,y)∈localTable D g) : x=y :=
  ((table_exact D g r x).mp hx).trans ((table_exact D g r y).mp hy).symm

/-- Gate order is topological. A source row has zero ports and its
zero-argument operation contains the fixed input for this evaluation. -/
abbrev DAG (D : Vertex n→Type) := ∀ i,Gate D i

def forward (g : DAG D) (i : Vertex n) : D i :=
  (g i).op (fun k=>forward g ((g i).ports.get k))
termination_by i.val
decreasing_by exact (g i).topo k

theorem forward_unfold (g : DAG D) (i : Vertex n) :
    forward D g i=gateEval D (g i) (forward D g) := by
  rw [forward];rfl

def Satisfies (g : DAG D) (a : Assignment D) : Prop :=
  ∀ i,(restrictRow D (g i) a,a i)∈localTable D (g i)

theorem satisfies_equations (g : DAG D) (a : Assignment D) :
    Satisfies D g a ↔ ∀ i,a i=gateEval D (g i) a := by
  unfold Satisfies
  constructor
  · intro h i
    exact (table_exact D (g i) _ _).mp (h i)
  · intro h i
    exact (table_exact D (g i) _ _).mpr (h i)

theorem forward_unique (g : DAG D) (a : Assignment D)
    (h : ∀ i,a i=gateEval D (g i) a) : a=forward D g := by
  have aux : ∀ m : Nat,∀ i : Vertex n,i.val=m → a i=forward D g i := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro i hi
      rw [h i,forward_unfold]
      unfold gateEval
      congr 1
      funext k
      exact ih _ (by rw [←hi];exact (g i).topo k) _ rfl
  funext i
  exact aux i.val i rfl

theorem global_solution_iff (g : DAG D) (a : Assignment D) :
    Satisfies D g a ↔ a=forward D g := by
  rw [satisfies_equations]
  constructor
  · exact forward_unique D g a
  · intro h;subst a;exact forward_unfold D g

theorem forward_satisfies_all (g : DAG D) : Satisfies D g (forward D g) :=
  (global_solution_iff D g _).mpr rfl

theorem constrained_solution_iff (g : DAG D) (check : Assignment D→Prop) :
    (∃ a : Assignment D,Satisfies D g a ∧ check a) ↔ check (forward D g) := by
  constructor
  · rintro ⟨a,ha,hc⟩
    rw [(global_solution_iff D g a).mp ha] at hc
    exact hc
  · intro h
    exact ⟨forward D g,forward_satisfies_all D g,h⟩

end TypedFactor
