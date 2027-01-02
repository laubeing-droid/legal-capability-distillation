import Composite500
import MultiSource500
namespace Flow500
open Spine19 GroupD19 Composite500 BitPrimitives500

structure TableResult where
  table : Array Int
  fee : Nat

/-- Expands old graph's exact stored ordered weighted-edge evaluator. -/
def edgeExpr : List (Nat×Int)→Expr
  | []=>.literal 0
  | (p,j)::rest=>.bin .add (.bin .mul (.literal j) (.input p)) (edgeExpr rest)

theorem edge_exact (a : Array Int) (es : List (Nat×Int)) :
    (edgeExpr es).eval a=evalEdgeDPArray19 a es := by
  induction es with
  | nil=>rfl
  | cons e rest ih=>
    rcases e with ⟨p,j⟩
    simp only [edgeExpr,Expr.eval,Op.eval,evalEdgeDPArray19,ih]
    cases a[p]? <;> rfl

theorem checked_edge (a : Array Int) (aw w : Nat) (es : List (Nat×Int)) (r : Result)
    (h : (edgeExpr es).run a aw w=some r) :
    r.value=evalEdgeDPArray19 a es ∧ Binary.span w r.value :=
  ⟨(expr_run_sound a aw w _ r h).1.trans (edge_exact a es),(expr_run_sound a aw w _ r h).2⟩

def checkedWrite (a : Array Int) (aw w : Nat) (v : Int) : Option TableResult :=
  if Binary.span w v then do
    let r←appendWord a aw w v
    pure ⟨r.table,r.addressWrites+r.payloadBits⟩
  else none

theorem checked_write (a : Array Int) (aw w : Nat) (v : Int) (r : TableResult)
    (h : checkedWrite a aw w v=some r) :
    r.table=a.push v ∧ r.fee=aw+w+1 ∧ Binary.span w v ∧ a.size<2^aw := by
  unfold checkedWrite at h
  split at h
  next hs=>
    by_cases hi : a.size<2^aw
    · rw [append_word_exact a aw w v hi] at h
      change some ⟨a.push v,aw+(w+1)⟩=some r at h
      cases h
      exact ⟨rfl,by simp only;omega,hs,hi⟩
    · have hh : appendWord a aw w v=none := by simp [appendWord,hi]
      simp [hh] at h
  next=>contradiction

def rowStep (src : Nat) (a : Array Int) (aw w : Nat) (n : MultiNode19) : Option TableResult :=
  if a.size=src then checkedWrite a aw w 1 else do
    let v←(edgeExpr (nodeEdges19 n)).run a aw w
    let r←checkedWrite a aw w v.value
    pure ⟨r.table,v.fee+r.fee⟩

theorem row_step_exact (src : Nat) (a : Array Int) (aw w : Nat) (n : MultiNode19)
    (r : TableResult) (h : rowStep src a aw w n=some r) :
    r.table=dpSensStepArray19 src a n := by
  unfold rowStep at h
  unfold dpSensStepArray19
  dsimp only
  split at h
  next hs=>
    rw [if_pos hs]
    exact (checked_write _ _ _ _ _ h).1
  next hs=>
    rw [if_neg hs]
    cases hv : (edgeExpr (nodeEdges19 n)).run a aw w with
    | none=>simp [hv] at h
    | some v=>
      cases hw : checkedWrite a aw w v.value with
      | none=>simp [hv,hw] at h
      | some q=>
        simp [hv,hw] at h
        subst r
        exact ((checked_write _ _ _ _ _ hw).1).trans (congrArg (fun z=>a.push z) (checked_edge _ _ _ _ _ hv).1)

def row (src : Nat) (aw w : Nat) : MultiDAG19→Array Int→Option TableResult
  | [],a=>some ⟨a,0⟩
  | n::ns,a=>do
    let p←rowStep src a aw w n
    let q←row src aw w ns p.table
    pure ⟨q.table,p.fee+q.fee⟩

theorem row_exact (src aw w : Nat) (g : MultiDAG19) (a : Array Int) (r : TableResult)
    (h : row src aw w g a=some r) : r.table=dpSensLoopArray19 src g a := by
  induction g generalizing a r with
  | nil=>simp [row] at h;subst r;rfl
  | cons n ns ih=>
    cases hp : rowStep src a aw w n with
    | none=>simp [row,hp] at h
    | some p=>
      cases hq : row src aw w ns p.table with
      | none=>simp [row,hp,hq] at h
      | some q=>
        simp [row,hp,hq] at h
        subst r
        simp only [dpSensLoopArray19]
        rw [← row_step_exact _ _ _ _ _ _ hp]
        exact ih _ _ hq

theorem row_ref (src aw w : Nat) (g : MultiDAG19) (a : Array Int) (r : TableResult)
    (h : row src aw w g a=some r) : r.table=(MultiSource500.rowLoop src g a).table := by
  rw [MultiSource500.row_same]
  exact row_exact _ _ _ _ _ _ h

structure ReadVector where
  values : List Int
  fee : Nat

def gather (a : Array Int) (aw w : Nat) : List Nat→Option ReadVector
  | []=>some ⟨[],0⟩
  | p::ps=>do
    let v←readWord a aw w p
    if Binary.span w v.value then
      let rest←gather a aw w ps
      pure ⟨v.value::rest.values,v.addressReads+v.payloadBits+rest.fee⟩
    else none

theorem gather_exact (a : Array Int) (aw w : Nat) (ps : List Nat) (r : ReadVector)
    (h : gather a aw w ps=some r) :
    r.values=gatherParentsArray19 a ps ∧ r.fee=ps.length*(aw+w+1) := by
  induction ps generalizing r with
  | nil=>simp [gather] at h;subst r;exact ⟨rfl,by simp⟩
  | cons p ps ih=>
    cases hp : readWord a aw w p with
    | none=>simp [gather,hp] at h
    | some v=>
      by_cases hs : Binary.span w v.value
      · cases ht : gather a aw w ps with
        | none=>simp [gather,hp,hs,ht] at h
        | some rest=>
          simp [gather,hp,hs,ht] at h
          subst r
          obtain ⟨he,ha,hw⟩:=read_sound a aw w p v hp
          obtain ⟨hr,hf⟩:=ih rest ht
          constructor
          · simp only [gatherParentsArray19,List.map_cons] at hr ⊢
            rw [he,hr]
            cases a[p]? <;> rfl
          · simp only [ha,hw,hf,List.length_cons,Nat.add_mul]
            omega
      · simp [gather,hp,hs] at h

def gateStep (input a : Array Int) (aw w : Nat) (n : MultiNode19) : Option TableResult := do
  let p←gather a aw w n.parents
  let q←(gate n.op p.values).run input aw w
  let r←checkedWrite a aw w q.value
  pure ⟨r.table,p.fee+q.fee+r.fee⟩

theorem gate_step_exact (input a : Array Int) (aw w : Nat) (n : MultiNode19) (r : TableResult)
    (h : gateStep input a aw w n=some r) : r.table=evalMultiStepArray19 input a n := by
  cases hp : gather a aw w n.parents with
  | none=>simp [gateStep,hp] at h
  | some p=>
    cases hq : (gate n.op p.values).run input aw w with
    | none=>simp [gateStep,hp,hq] at h
    | some q=>
      cases hr : checkedWrite a aw w q.value with
      | none=>simp [gateStep,hp,hq,hr] at h
      | some t=>
        simp [gateStep,hp,hq,hr] at h
        subst r
        simp only [evalMultiStepArray19]
        rw [ (checked_write _ _ _ _ _ hr).1,(gate_bits_exact _ _ _ _ _ _ hq).1,(gather_exact _ _ _ _ _ hp).1]

def primal (input : Array Int) (aw w : Nat) : MultiDAG19→Array Int→Option TableResult
  | [],a=>some ⟨a,0⟩
  | n::ns,a=>do
    let p←gateStep input a aw w n
    let q←primal input aw w ns p.table
    pure ⟨q.table,p.fee+q.fee⟩

theorem primal_exact (input : Array Int) (aw w : Nat) (g : MultiDAG19)
    (a : Array Int) (r : TableResult) (h : primal input aw w g a=some r) :
    r.table=evalMultiLoopArray19 input g a := by
  induction g generalizing a r with
  | nil=>simp [primal] at h;subst r;rfl
  | cons n ns ih=>
    cases hp : gateStep input a aw w n with
    | none=>simp [primal,hp] at h
    | some p=>
      cases hq : primal input aw w ns p.table with
      | none=>simp [primal,hp,hq] at h
      | some q=>
        simp [primal,hp,hq] at h
        subst r
        simp only [evalMultiLoopArray19]
        rw [← gate_step_exact _ _ _ _ _ _ hp]
        exact ih _ _ hq

structure RowsResult where
  tables : List (Array Int)
  fee : Nat

def allRows (g : MultiDAG19) (aw w : Nat) : List Nat→Option RowsResult
  | []=>some ⟨[],0⟩
  | s::ss=>do
    let p←row s aw w g #[]
    let q←allRows g aw w ss
    pure ⟨p.table::q.tables,p.fee+q.fee⟩

theorem all_rows_exact (g : MultiDAG19) (aw w : Nat) (ss : List Nat) (r : RowsResult)
    (h : allRows g aw w ss=some r) :
    r.tables=(MultiSource500.allRows g ss).map (·.table) := by
  induction ss generalizing r with
  | nil=>simp [allRows] at h;subst r;rfl
  | cons s ss ih=>
    cases hp : row s aw w g #[] with
    | none=>simp [allRows,hp] at h
    | some p=>
      cases hq : allRows g aw w ss with
      | none=>simp [allRows,hp,hq] at h
      | some q=>
        simp [allRows,hp,hq] at h
        subst r
        simp only [MultiSource500.allRows, List.map_cons,MultiSource500.row]
        rw [row_ref _ _ _ _ _ _ hp]
        exact congrArg (List.cons ((MultiSource500.rowLoop s g #[]).table)) (ih _ hq)

end Flow500
