import GroupD19
namespace MultiSource500
open Spine19 GroupD19

structure RowResult where
 table : Array Int
 writes : Nat
 edgeReads : Nat
 coeffOps : Nat
 deriving Repr

-- Same actual GroupD19 edge evaluator, with one call per non-source node.
def rowLoop (src : Nat) : MultiDAG19→Array Int→RowResult
 | [],a=>⟨a,0,0,0⟩
 | n::ns,a=>
   if a.size=src then
     let r:=rowLoop src ns (a.push 1)
     ⟨r.table,r.writes+1,r.edgeReads,r.coeffOps⟩
   else
     let es:=nodeEdges19 n
     let v:=evalEdgeDPArray19 a es
     let r:=rowLoop src ns (a.push v)
     ⟨r.table,r.writes+1,es.length+r.edgeReads,2*es.length+r.coeffOps⟩

def row (g : MultiDAG19) (src : Nat) := rowLoop src g #[]
def allRows (g : MultiDAG19) (srcs : List Nat) := srcs.map (row g)

def edgeBudget (g : MultiDAG19) := (g.map fun n=>(nodeEdges19 n).length).sum

theorem row_same (src : Nat) (g : MultiDAG19) (a : Array Int) :
 (rowLoop src g a).table=dpSensLoopArray19 src g a := by
 induction g generalizing a with
 | nil=>rfl
 | cons n ns ih=>simp only [rowLoop,dpSensLoopArray19,dpSensStepArray19];split <;> simp_all [ih]

theorem single_path (g : MultiDAG19) (src dest : Nat) (top : IsTopologicalDAG19 g=true) :
 ((row g src).table[dest]?).getD 0=pathSum19 g src dest := by
 have h:=(dpSensitivityArray19_eq_table_and_pathSum g top src dest).2.2
 unfold row;rw [row_same]
 change ((dpSensitivityArray19 g src)[dest]?).getD 0=_
 unfold dpSensitivityFast19 at h
 cases e:(dpSensitivityArray19 g src)[dest]? <;> simp [e] at h ⊢ <;> exact h

theorem row_work (src : Nat) (g : MultiDAG19) (a : Array Int) :
 (rowLoop src g a).writes=g.length ∧ (rowLoop src g a).table.size=a.size+g.length ∧
 (rowLoop src g a).edgeReads≤edgeBudget g ∧ (rowLoop src g a).coeffOps=2*(rowLoop src g a).edgeReads := by
 induction g generalizing a with
 | nil=>simp [rowLoop,edgeBudget]
 | cons n ns ih=>
   unfold rowLoop
   by_cases h:a.size=src
   · simp only [h,if_true];have q:=ih (a.push 1)
     simp [edgeBudget] at q ⊢;omega
   · simp only [h,if_false];have q:=ih (a.push (evalEdgeDPArray19 a (nodeEdges19 n)))
     simp [edgeBudget] at q ⊢;omega

theorem allRows_path (g : MultiDAG19) (srcs : List Nat) (top : IsTopologicalDAG19 g=true)
 (src dest : Nat) (mem : src∈srcs) :
 ∃ r∈allRows g srcs, r=row g src ∧ (r.table[dest]?).getD 0=pathSum19 g src dest := by
 exact ⟨row g src,List.mem_map.mpr ⟨src,mem,rfl⟩,rfl,single_path g src dest top⟩

def writes (rows : List RowResult) := (rows.map RowResult.writes).sum
def reads (rows : List RowResult) := (rows.map RowResult.edgeReads).sum
def ops (rows : List RowResult) := (rows.map RowResult.coeffOps).sum
def cells (rows : List RowResult) := (rows.map fun a=>a.table.size).sum

theorem multi_writes (g : MultiDAG19) (srcs : List Nat) : writes (allRows g srcs)=srcs.length*g.length := by
 induction srcs with
 | nil=>simp [writes,allRows]
 | cons s ss ih=>
   have h:=(row_work s g #[]).1
   simp [writes,allRows,row,Nat.succ_mul] at ih ⊢;omega

theorem multi_cells (g : MultiDAG19) (srcs : List Nat) : cells (allRows g srcs)=srcs.length*g.length := by
 induction srcs with
 | nil=>simp [cells,allRows]
 | cons s ss ih=>
   have h:=(row_work s g #[]).2.1
   simp [cells,allRows,row] at ih ⊢;simp [h,ih,Nat.succ_mul,Nat.add_comm]

theorem multi_reads (g : MultiDAG19) (srcs : List Nat) : reads (allRows g srcs)≤srcs.length*edgeBudget g := by
 induction srcs with
 | nil=>simp [reads,allRows]
 | cons s ss ih=>
   have h:=(row_work s g #[]).2.2.1
   simp [reads,allRows,row,Nat.succ_mul] at ih ⊢;omega

theorem multi_ops (g : MultiDAG19) (srcs : List Nat) : ops (allRows g srcs)=2*reads (allRows g srcs) := by
 induction srcs with
 | nil=>simp [ops,reads,allRows]
 | cons s ss ih=>
   have h:=(row_work s g #[]).2.2.2
   simp [ops,reads,allRows,row] at ih ⊢;omega

-- Whole finite perturbation vector: sensitivities are exact path-products, not assumed independent errors.
def effect (g : MultiDAG19) (sources : List (Nat×Int)) (dest : Nat) : Int :=
 listSumInt (sources.map fun p=>((row g p.1).table[dest]?).getD 0*p.2)

def pathEffect (g : MultiDAG19) (sources : List (Nat×Int)) (dest : Nat) :=
 listSumInt (sources.map fun p=>pathSum19 g p.1 dest*p.2)

theorem all_source_effect (g : MultiDAG19) (sources : List (Nat×Int)) (dest : Nat) (top : IsTopologicalDAG19 g=true) :
 effect g sources dest=pathEffect g sources dest := by
 induction sources with
 | nil=>rfl
 | cons p ps ih=>simp only [effect,pathEffect,List.map_cons,listSumInt_cons] at ih ⊢;rw [single_path g p.1 dest top,ih]

-- The actual matrix has one cell per source × node, even for an edgeless family.
def isolatedNode : MultiNode19 := ⟨[],.constVal 0,[],0,[],0⟩
def isolated (n : Nat) : MultiDAG19 := List.replicate n isolatedNode

theorem isolated_edges (n : Nat) : edgeBudget (isolated n)=0 := by
 induction n with
 | zero=>rfl
 | succ n ih=>simp [isolated,edgeBudget,List.replicate_succ,nodeEdges19,isolatedNode,zipEdges19] at ih ⊢

theorem dense_matrix_quadratic (n : Nat) : cells (allRows (isolated n) (List.range n))=n*n := by
 simp [multi_cells,isolated]

theorem not_uniform_linear (c n : Nat) (big : c<n) :
 c*((isolated n).length+edgeBudget (isolated n))<writes (allRows (isolated n) (List.range n)) := by
 rw [multi_writes,isolated_edges]
 simp [isolated]
 exact Nat.mul_lt_mul_of_pos_right big (by omega)

-- Actual intermediate integer magnitudes for a fixed row, not a node-count-only complexity claim.
def cap (es : List (Nat×Int)) := (es.map fun p=>p.2.natAbs).sum

def growth : MultiDAG19→Nat
 | []=>1
 | n::ns=>(1+cap (nodeEdges19 n))*growth ns

def Fits (a : Array Int) (B : Nat) : Prop := ∀ i : Nat, ((a[i]?).getD (0:Int)).natAbs≤B

private theorem edge_fit (a : Array Int) (B : Nat) (fit : Fits a B) (es : List (Nat×Int)) :
 (evalEdgeDPArray19 a es).natAbs≤cap es*B := by
 induction es with
 | nil=>simp [evalEdgeDPArray19,cap]
 | cons p ps ih=>
   obtain ⟨u,j⟩:=p
   have eq : (match a[u]? with | some s=>s | none=>0)=(a[u]?).getD 0:=by cases a[u]? <;> rfl
   simp only [evalEdgeDPArray19,cap,List.map_cons,List.sum_cons]
   change ((j*(match a[u]? with | some s=>s | none=>0))+evalEdgeDPArray19 a ps).natAbs≤_
   rw [eq]
   have ee:=Int.natAbs_add_le (j*(a[u]?).getD 0) (evalEdgeDPArray19 a ps)
   rw [Int.natAbs_mul] at ee
   exact Nat.le_trans ee (by rw [Nat.add_mul];exact Nat.add_le_add (Nat.mul_le_mul_left _ (fit u)) ih)

private theorem push_fit {a : Array Int} {B C : Nat} (h : Fits a B) (hb : B≤C) (v : Int) (hv : v.natAbs≤C) : Fits (a.push v) C := by
 intro i
 by_cases ilt:i<a.size
 · have e:(a.push v)[i]?=a[i]?:=by simp [Array.getElem?_push,ilt,show i≠a.size by omega]
   rw [e];exact Nat.le_trans (h i) hb
 · by_cases ie:i=a.size
   · simp [Array.getElem?_push,ilt,ie,hv]
   · simp [Array.getElem?_push,ilt,ie]

private theorem growth_pos (g : MultiDAG19) : 0<growth g := by
 induction g with
 | nil=>simp [growth]
 | cons n ns ih=>simp [growth,ih];omega

theorem row_width (src : Nat) (g : MultiDAG19) (a : Array Int) (B : Nat) (fit : Fits a B) (bp : 1≤B) :
 Fits (rowLoop src g a).table (B*growth g) := by
 induction g generalizing a B with
 | nil=>simpa [rowLoop,growth] using fit
 | cons n ns ih=>
   have one : 1≤1+cap (nodeEdges19 n):=by omega
   have le : B≤B*(1+cap (nodeEdges19 n)):=by simpa using Nat.mul_le_mul_left B one
   have pos : 1≤B*(1+cap (nodeEdges19 n)):=Nat.le_trans bp le
   have eq : B*(1+cap (nodeEdges19 n))*growth ns=B*growth (n::ns):=by simp [growth,Nat.mul_assoc]
   by_cases h:a.size=src
   · simp only [rowLoop,h,if_true];rw [←eq];exact ih _ _ (push_fit fit le 1 (by simpa using pos)) pos
   · simp only [rowLoop,h,if_false];rw [←eq]
     apply ih _ _ (push_fit fit le _ ?_) pos
     apply Nat.le_trans (edge_fit a B fit _)
     rw [Nat.mul_comm (cap (nodeEdges19 n)) B]
     exact Nat.mul_le_mul_left _ (by omega)

theorem actual_width (g : MultiDAG19) (src : Nat) : Fits (row g src).table (growth g) := by
 have f : Fits (#[] : Array Int) 1 := by intro i;simp
 simpa [row] using row_width src g #[] 1 f (by decide)

end MultiSource500
