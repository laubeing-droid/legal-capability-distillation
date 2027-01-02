import Total500
namespace Budget500
open Spine19 GroupD19 Composite500 BitPrimitives500 Flow500 Total500

def opBudget (w : Nat) : Op→Nat
  | .add=>Binary.scanFee w (w+1)
  | .sub=>Binary.scanFee (w+1) (w+2)
  | .mul | .nearest=>Binary.fee w
  | _=>128*Binary.frameBits w

theorem op_bound (w : Nat) (o : Op) (a b : Int) (r : Result)
    (h : o.run w a b=some r) : r.fee≤opBudget w o := by
  have hd : o.domain w a b := by
    by_contra hn
    simp [Op.run,hn] at h
  rw [(op_run_exact _ _ _ _ _ h).2.2]
  cases o with
  | add=>rw [add_fee_exact];rfl
  | sub=>rw [sub_fee_exact];rfl
  | mul=>exact mul_fee_bound _ _ _ hd
  | nearest=>exact nearest_fee_bound _ _ _ hd
  | maximum=>exact Nat.le_refl _
  | absolute=>exact Nat.le_refl _
  | relu=>exact Nat.le_refl _

def budget (aw w : Nat) : Expr→Nat
  | .literal _=>w+1
  | .input _=>aw+w+1
  | .bin o x y=>budget aw w x+budget aw w y+opBudget w o

theorem expr_bound (a : Array Int) (aw w : Nat) (e : Expr) (r : Result)
    (h : e.run a aw w=some r) : r.fee≤budget aw w e := by
  induction e generalizing r with
  | literal x=>
    simp only [Expr.run] at h
    split at h
    next=>cases h;exact Nat.le_refl _
    next=>contradiction
  | input i=>
    cases hp : readWord a aw w i with
    | none=>simp [Expr.run,hp] at h
    | some p=>
      simp only [Expr.run,hp] at h
      change (if Binary.span w p.value then some ⟨p.value,p.addressReads+p.payloadBits⟩ else none)=some r at h
      split at h
      next=>
        cases h
        obtain ⟨_,ha,hw⟩:=read_sound _ _ _ _ _ hp
        simp [budget,ha,hw,Nat.add_assoc]
      next=>contradiction
  | bin o x y ix iy=>
    cases hx : x.run a aw w with
    | none=>simp [Expr.run,hx] at h
    | some u=>
      cases hy : y.run a aw w with
      | none=>simp [Expr.run,hx,hy] at h
      | some v=>
        cases ht : o.run w u.value v.value with
        | none=>simp [Expr.run,hx,hy,ht] at h
        | some t=>
          simp [Expr.run,hx,hy,ht] at h
          subst r
          simp only [budget]
          exact Nat.add_le_add (Nat.add_le_add (ix _ hx) (iy _ hy)) (op_bound _ _ _ _ _ ht)

def edgeFee (aw w : Nat) : Nat := (w+1)+(aw+w+1)+opBudget w .mul+opBudget w .add

theorem edge_budget (aw w : Nat) (es : List (Nat×Int)) :
    budget aw w (edgeExpr es)=w+1+es.length*edgeFee aw w := by
  induction es with
  | nil=>simp [edgeExpr,budget]
  | cons e es ih=>
    rcases e with ⟨u,j⟩
    simp only [edgeExpr,budget,ih,List.length_cons,Nat.add_mul,edgeFee]
    omega

theorem dot_budget (aw w : Nat) (xs ys : List Int) :
    budget aw w (dot xs ys)=w+1+min xs.length ys.length*
      (2*(w+1)+opBudget w .mul+opBudget w .add) := by
  induction xs generalizing ys with
  | nil=>simp [dot,budget]
  | cons x xs ih=>
    cases ys with
    | nil=>simp [dot,budget]
    | cons y ys=>
      have hm : min (xs.length+1) (ys.length+1)=min xs.length ys.length+1 := by omega
      simp only [dot,budget,ih,List.length_cons,hm,Nat.add_mul]
      omega

theorem hinge_budget (aw w : Nat) (x : Int) (ks : Cell18.Knots) :
    budget aw w (hinges x ks)=w+1+ks.length*
      (4*(w+1)+opBudget w .sub+opBudget w .relu+opBudget w .mul+opBudget w .add) := by
  induction ks with
  | nil=>simp [hinges,budget]
  | cons p ps ih=>
    rcases p with ⟨k,v⟩
    simp only [hinges,budget,ih,List.length_cons,Nat.add_mul]
    omega

def rowBudget (aw w : Nat) : MultiDAG19→Nat
  | []=>0
  | n::ns=>w+1+(nodeEdges19 n).length*edgeFee aw w+(aw+w+1)+rowBudget aw w ns

theorem step_bound (src : Nat) (a : Array Int) (aw w : Nat) (n : MultiNode19)
    (r : TableResult) (h : rowStep src a aw w n=some r) :
    r.fee≤w+1+(nodeEdges19 n).length*edgeFee aw w+(aw+w+1) := by
  unfold rowStep at h
  split at h
  next hs=>
    rw [(checked_write _ _ _ _ _ h).2.1]
    omega
  next hs=>
    cases hp : (edgeExpr (nodeEdges19 n)).run a aw w with
    | none=>simp [hp] at h
    | some p=>
      cases hq : checkedWrite a aw w p.value with
      | none=>simp [hp,hq] at h
      | some q=>
        simp [hp,hq] at h
        subst r
        have hb:=expr_bound _ _ _ _ _ hp
        rw [edge_budget] at hb
        have hf:=(checked_write _ _ _ _ _ hq).2.1
        dsimp only
        rw [hf]
        exact Nat.add_le_add_right hb _

theorem row_bound (src aw w : Nat) (g : MultiDAG19) (a : Array Int) (r : TableResult)
    (h : row src aw w g a=some r) : r.fee≤rowBudget aw w g := by
  induction g generalizing a r with
  | nil=>simp [row] at h;subst r;exact Nat.le_refl _
  | cons n ns ih=>
    cases hp : rowStep src a aw w n with
    | none=>simp [row,hp] at h
    | some p=>
      cases hq : row src aw w ns p.table with
      | none=>simp [row,hp,hq] at h
      | some q=>
        simp [row,hp,hq] at h
        subst r
        exact Nat.add_le_add (step_bound _ _ _ _ _ _ hp) (ih _ _ hq)

theorem all_rows_bound (g : MultiDAG19) (aw w : Nat) (ss : List Nat) (r : RowsResult)
    (h : allRows g aw w ss=some r) : r.fee≤ss.length*rowBudget aw w g := by
  induction ss generalizing r with
  | nil=>simp [allRows] at h;subst r;simp
  | cons s ss ih=>
    cases hp : row s aw w g #[] with
    | none=>simp [allRows,hp] at h
    | some p=>
      cases hq : allRows g aw w ss with
      | none=>simp [allRows,hp,hq] at h
      | some q=>
        simp [allRows,hp,hq] at h
        subst r
        have h1:=row_bound _ _ _ _ _ _ hp
        have h2:=ih _ hq
        simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
        omega

theorem row_budget_closed (aw w : Nat) (g : MultiDAG19) :
    rowBudget aw w g=g.length*(w+1+aw+w+1)+MultiSource500.edgeBudget g*edgeFee aw w := by
  induction g with
  | nil=>simp [rowBudget,MultiSource500.edgeBudget]
  | cons n ns ih=>
    simp only [rowBudget,ih,MultiSource500.edgeBudget,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem batch_bound (rs : List Recipe) (input : Array Int) (aw w : Nat) (sources : List Nat)
    (r : BatchResult) (h : batch rs input aw w sources=some r) :
    r.total≤r.gateFee+r.coefficientFee+sources.length*rowBudget aw w (rs.map (·.node)) := by
  cases hp : primal input aw w (rs.map (·.node)) #[] with
  | none=>simp [batch,hp] at h
  | some p=>
    cases hc : allCoefficients aw w rs with
    | none=>simp [batch,hp,hc] at h
    | some c=>
      cases hs : allRows (rs.map (·.node)) aw w sources with
      | none=>simp [batch,hp,hc,hs] at h
      | some s=>
        simp [batch,hp,hc,hs] at h
        subst r
        exact Nat.add_le_add_left (all_rows_bound _ _ _ _ _ hs) _

end Budget500
