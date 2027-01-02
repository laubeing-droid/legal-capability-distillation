import GroupD19
import GroupE19
import PhaseMeter471

namespace VectorPhaseBridge471
open Spine19 GroupD19 PhaseMeter471

-- Dense vector blocks are expanded into the actual old MultiNode19 affine
-- evaluator. Parent groups are actual ordered coordinate IDs, not counts.
structure MatrixRow where
  bias : Int
  weights : List Int
structure MatrixBlock where
  parents : List (List Nat)
  boxes : List Cell18.Box
  scale : Nat
  rows : List MatrixRow

def rowNode (parents : List Nat) (boxes : List Cell18.Box) (scale : Nat) (r : MatrixRow) : MultiNode19 :=
  ⟨parents,.affineDot scale r.bias r.weights,boxes,0,r.weights,0⟩

def lowerMatrix (v : MatrixBlock) : MultiDAG19 :=
  v.rows.map (rowNode v.parents.flatten v.boxes v.scale)

def edges (g : MultiDAG19) : Nat := (g.map fun n=>n.parents.length).sum

theorem edges_append (a b : MultiDAG19) : edges (a++b)=edges a+edges b := by
  simp [edges,List.sum_append]

theorem exact_matrix_shape (m : MatrixBlock) :
    (lowerMatrix m).length=m.rows.length ∧
    edges (lowerMatrix m)=m.rows.length*m.parents.flatten.length := by
  constructor
  · simp [lowerMatrix]
  · rw [edges,lowerMatrix,List.map_map]
    change (m.rows.map (fun _=>m.parents.flatten.length)).sum=_
    rw [PhaseMeter471.constant_price_sum,Nat.mul_comm]

theorem flatten_parent_bound (xs : List (List Nat)) (d : Nat)
    (h : ∀ x∈xs,x.length≤d) : xs.flatten.length≤xs.length*d := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    have a:=h x List.mem_cons_self
    have g:=ih (fun z hz=>h z (List.mem_cons_of_mem _ hz))
    simp only [List.flatten_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem matrix_dimension_bound (m : MatrixBlock) (d : Nat)
    (hr : m.rows.length≤d) (hp : ∀ x∈m.parents,x.length≤d) :
    (lowerMatrix m).length≤d ∧ edges (lowerMatrix m)≤m.parents.length*d*d := by
  rw [(exact_matrix_shape m).1,(exact_matrix_shape m).2]
  have hh:=Nat.mul_le_mul hr (flatten_parent_bound m.parents d hp)
  exact ⟨hr,by simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hh⟩

-- Frozen parent prefix remains unchanged during actual row pushes.
theorem gather_push (acc : Array Int) (ps : List Nat) (x : Int)
    (h : ∀ i∈ps,i<acc.size) :
    gatherParentsArrayChecked19 (acc.push x) ps=gatherParentsArrayChecked19 acc ps := by
  induction ps with
  | nil=>rfl
  | cons i ps ih=>
    simp only [gatherParentsArrayChecked19,Array.getElem?_push_lt (h i List.mem_cons_self),
      ih (fun j hj=>h j (List.mem_cons_of_mem _ hj)),getElem?_pos acc i (h i List.mem_cons_self)]

-- Independent vector row loop: it gathers the complete concatenated input
-- vector once; the arithmetic is exactly the original checked operator.
def fixedRows (inputs : Array Int) (parents : List Nat) (boxes : List Cell18.Box)
    (scale : Nat) (pv : List Int) : List MatrixRow→Array Int→Option (Array Int)
  | [],acc=>some acc
  | r::rs,acc=>
    if r.weights.length=parents.length && checkDomainBoxes19 boxes pv then
      match evalMultiOpArrayChecked19 inputs (.affineDot scale r.bias r.weights) pv with
      | none=>none
      | some y=>fixedRows inputs parents boxes scale pv rs (acc.push y)
    else none

theorem actual_matrix_rows_refine (inputs acc : Array Int) (ps : List Nat) (bs : List Cell18.Box)
    (scale : Nat) (pv : List Int) (rs : List MatrixRow)
    (ht : ∀ i∈ps,i<acc.size) (hg : gatherParentsArrayChecked19 acc ps=some pv) :
    evalMultiLoopArrayChecked19 inputs (rs.map (rowNode ps bs scale)) acc =
      fixedRows inputs ps bs scale pv rs acc := by
  induction rs generalizing acc with
  | nil=>rfl
  | cons r rs ih=>
    simp only [List.map_cons,evalMultiLoopArrayChecked19,evalMultiStepArrayChecked19,
      rowNode,hg,fixedRows,Bool.and_eq_true,decide_eq_true_eq]
    by_cases h1:r.weights.length=ps.length <;> by_cases h2:checkDomainBoxes19 bs pv=true
    · simp only [h1,h2,if_pos, and_true]
      cases e:evalMultiOpArrayChecked19 inputs (.affineDot scale r.bias r.weights) pv with
      | none=>rfl
      | some y=>
        exact ih (acc.push y) (fun i hi=>by rw [Array.size_push]; have hh:=ht i hi; omega)
          (by rw [gather_push acc ps y ht,hg])
    · simp [h1,h2]
    · simp [h1]
    · simp [h1]

-- ceil(log2(k*d+2)) with no constant-address or integer-width assumption.
def pad (k d : Nat) : Nat := (k*d+1).log2+1
def dotBits (b k d : Nat) : Nat := 2*b+pad k d+2

theorem pad_capacity (k d : Nat) : k*d+2≤2^pad k d := by
  unfold pad
  have h:=Nat.lt_log2_self (n:=k*d+1)
  omega

theorem actual_vector_dot_width (m : MatrixBlock) (r : MatrixRow) (pv : List Int) (b k d : Nat)
    (hk : m.parents.length≤k) (hd : ∀ x∈m.parents,x.length≤d)
    (hw : r.weights.length≤m.parents.flatten.length)
    (hb : iabs r.bias≤((2^(2*b):Nat):Int))
    (hh : ∀ w∈r.weights,iabs w≤((2^b:Nat):Int))
    (hv : ∀ x∈pv,iabs x≤((2^b:Nat):Int)) :
    iabs (r.bias+dotInt r.weights pv)≤((2^(2*b+pad k d):Nat):Int) := by
  have hlen:=Nat.le_trans (flatten_parent_bound m.parents d hd) (Nat.mul_le_mul_right d hk)
  exact accumulator_no_overflow_bitwidth19 (rowNode m.parents.flatten m.boxes m.scale r)
    (k*d) b (pad k d) r.bias r.weights pv hlen hw (by have h:=pad_capacity k d; omega) hb hh hv

-- Matrices and the actual old full LayerNorm compiler together account for
-- d² edges; LayerNorm cannot be counted as a constant scalar operator.
structure NormBlock where
  base : Nat
  parents : List Nat
  inBox : Cell18.Box
  centerBox : Cell18.Box
  squareBox : Cell18.Box
  varBox : Cell18.Box
  sigmaBox : Cell18.Box
  scale : Nat
  floor : Nat
  gamma : Int
  beta : Int
  sqrtKnots : Cell18.Knots
  sqrtDef : Nat
  normDef : Nat

def lowerNorm (v : NormBlock) : MultiDAG19 :=
  compileFullLayerNormNodes19 v.base v.parents v.inBox v.centerBox v.squareBox v.varBox v.sigmaBox
    v.scale v.floor v.gamma v.beta v.sqrtKnots v.sqrtDef v.normDef

theorem listSumNat_eq_sum (xs : List Nat) : listSumNat xs=xs.sum := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [listSumNat_cons,ih]

theorem actual_norm_shape (v : NormBlock) :
    (lowerNorm v).length=3*v.parents.length+2 ∧
    edges (lowerNorm v)=v.parents.length*v.parents.length+5*v.parents.length+1 := by
  have h:=full_layernorm_subgraph_edges_and_cost19 v.base v.parents v.inBox v.centerBox v.squareBox
    v.varBox v.sigmaBox v.scale v.floor v.gamma v.beta v.sqrtKnots v.sqrtDef v.normDef 0 0 0 0 0
  change (lowerNorm v).length=3*v.parents.length+2 ∧ _ at h
  exact ⟨h.1,by simpa [edges,totalParentEdges19,listSumNat_eq_sum,lowerNorm] using h.2.1⟩

theorem norm_dimension_bound (v : NormBlock) (d : Nat) (hd : v.parents.length≤d) (hp : 0<d) :
    (lowerNorm v).length≤5*d ∧ edges (lowerNorm v)≤7*d*d := by
  rw [(actual_norm_shape v).1,(actual_norm_shape v).2]
  have hsq:=Nat.mul_le_mul hd hd
  have hdd : d≤d*d := by
    have x:=Nat.mul_le_mul_right d (show 1≤d by omega)
    simpa using x
  have h5:=Nat.mul_le_mul_left 5 hd
  have h5d:=Nat.mul_le_mul_left 5 hdd
  have h1:1≤d*d:=by omega
  have e : 7*d*d=7*(d*d):=Nat.mul_assoc .. 
  rw [e]
  omega

-- General vector block includes arbitrary pointwise old op nodes. Their actual
-- fan and row counts are checked rather than inferred solely from a label.
inductive VecBlock where
  | matrix (m : MatrixBlock)
  | norm (v : NormBlock)
  | pointwise (ns : MultiDAG19) (arity : Nat)
def lower : VecBlock→MultiDAG19
  | .matrix m=>lowerMatrix m
  | .norm v=>lowerNorm v
  | .pointwise ns _=>ns
def portGroups : VecBlock→Nat
  | .matrix m=>m.parents.length
  | .norm _=>1
  | .pointwise _ k=>k
def shape (d : Nat) : VecBlock→Prop
  | .matrix m=>m.rows.length≤d ∧ ∀ x∈m.parents,x.length≤d
  | .norm v=>v.parents.length≤d
  | .pointwise ns k=>ns.length≤d ∧ ∀ n∈ns,n.parents.length≤k

theorem bounded_edges (g : MultiDAG19) (q : Nat) (h : ∀ n∈g,n.parents.length≤q) :
    edges g≤g.length*q := by
  induction g with
  | nil=>simp [edges]
  | cons n ns ih=>
    have h1:=h n List.mem_cons_self
    have h2:=ih (fun x hx=>h x (List.mem_cons_of_mem _ hx))
    simp only [edges,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at *
    omega

theorem block_shape (v : VecBlock) (d : Nat) (hp : 0<d) (h : shape d v) :
    (lower v).length≤5*d ∧ edges (lower v)≤(portGroups v+6)*d*d := by
  cases v with
  | matrix m=>
    have s:=matrix_dimension_bound m d h.1 h.2
    exact ⟨by change (lowerMatrix m).length≤_; omega,
      Nat.le_trans s.2 (Nat.mul_le_mul_right d (Nat.mul_le_mul_right d (by
        change m.parents.length≤m.parents.length+6; omega)))⟩
  | norm v=>exact norm_dimension_bound v d h hp
  | pointwise ns k=>
    have s:=bounded_edges ns k h.2
    have a:=Nat.mul_le_mul_right k h.1
    have b : k≤(k+6)*d := by
      have h1:=Nat.mul_le_mul_left (k+6) (show 1≤d by omega)
      simp at h1
      omega
    have c:=Nat.mul_le_mul_left d b
    have hn:=h.1
    exact ⟨by change ns.length≤_; omega,by
      change edges ns≤(k+6)*d*d
      exact Nat.le_trans s (Nat.le_trans a (by simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using c))⟩

def vecExpand (vs : List VecBlock) : MultiDAG19 := vs.flatMap lower
def vecEdges (vs : List VecBlock) : Nat := (vs.map portGroups).sum
theorem whole_vector_shape (vs : List VecBlock) (d : Nat) (hp : 0<d)
    (h : ∀ v∈vs,shape d v) :
    (vecExpand vs).length≤5*vs.length*d ∧
    edges (vecExpand vs)≤(vecEdges vs+6*vs.length)*d*d := by
  induction vs with
  | nil=>simp [vecExpand,vecEdges,edges]
  | cons v vs ih=>
    obtain ⟨h1,h2⟩:=block_shape v d hp (h v List.mem_cons_self)
    obtain ⟨h3,h4⟩:=ih (fun z hz=>h z (List.mem_cons_of_mem _ hz))
    simp only [vecExpand,List.flatMap_cons,List.length_append,edges_append,vecEdges,
      List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.add_mul,Nat.mul_one] at *
    omega

-- Exact reverse accumulator growth bound: one actual edge update takes an
-- old coordinate and adds factor*weight. Charge bits for growth along the
-- actual DAG, not just one row's fan-in.
def boundedArray (a : Array Int) (M : Nat) : Prop :=
  ∀ i : Nat, Int.natAbs (a[i]?.getD 0)≤M

theorem reverse_edge_width (factor : Int) (a : Array Int) (e : PhaseMeter471.Edge) (M b : Nat)
    (hf : factor.natAbs≤M) (ha : boundedArray a M) (he : e.weight.natAbs≤2^b) :
    boundedArray (reverseEdge factor a e).1 (M*2^(b+1)) := by
  have h1:=Int.natAbs_add_le (a[e.parent]?.getD 0) (factor*e.weight)
  rw [Int.natAbs_mul] at h1
  have h2:=Nat.mul_le_mul hf he
  have h3:=ha e.parent
  have hx : M+M*2^b≤M*2^(b+1) := by
    rw [Nat.pow_succ,←Nat.mul_assoc]
    have h4:=Nat.mul_le_mul_left M (show 1≤2^b from Nat.one_le_pow _ _ (by decide))
    simp only [Nat.mul_one] at h4
    rw [Nat.mul_two]
    omega
  have hm : M≤M*2^(b+1) := by omega
  intro i
  unfold reverseEdge
  dsimp only
  rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds]
  split
  · split
    · simpa using Nat.le_trans h1 (by omega : (a[e.parent]?.getD 0).natAbs+factor.natAbs*e.weight.natAbs≤_)
    · simp
  · exact Nat.le_trans (ha i) hm

theorem reverse_edges_width (es : List PhaseMeter471.Edge) (a : Array Int) (f : Int) (M b : Nat)
    (h : ∀ e∈es,e.weight.natAbs≤2^b) (ha : boundedArray a M) (hf : f.natAbs≤M) :
    boundedArray (walk (reverseEdge f) a es).1 (M*2^((b+1)*es.length)) := by
  induction es generalizing a M with
  | nil=>simpa [walk] using ha
  | cons e es ih=>
    have hh:=reverse_edge_width f a e M b hf ha (h e List.mem_cons_self)
    have hM:M≤M*2^(b+1):=by
      have p:=Nat.mul_le_mul_left M (show 1≤2^(b+1) from Nat.one_le_pow _ _ (by decide))
      simpa using p
    have z:=ih (reverseEdge f a e).1 (M*2^(b+1))
      (fun x hx=>h x (List.mem_cons_of_mem _ hx)) hh (Nat.le_trans hf hM)
    simp only [walk,List.length_cons,Nat.mul_add,Nat.mul_one,Nat.pow_add,Nat.mul_assoc,
      Nat.mul_comm (2^((b+1)*es.length))] at *
    simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using z

def rowEdges (rs : List CompiledRow) : Nat := (rs.map fun r=>r.parents.size).sum
theorem reverse_rows_width (rs : List CompiledRow) (a : Array Int) (M b : Nat)
    (h : ∀ r∈rs,∀ e∈r.parents.toList,e.weight.natAbs≤2^b) (ha : boundedArray a M) :
    boundedArray (walk reverseRow a rs).1 (M*2^((b+1)*rowEdges rs)) := by
  induction rs generalizing a M with
  | nil=>simpa [walk,rowEdges] using ha
  | cons r rs ih=>
    have p:=reverse_edges_width r.parents.toList a (a[r.idx]?.getD 0) M b
      (h r List.mem_cons_self) ha (ha r.idx)
    have p' : boundedArray (reverseRow a r).1 (M*2^((b+1)*r.parents.size)):=by
      simpa [reverseRow] using p
    have q:=ih (reverseRow a r).1 (M*2^((b+1)*r.parents.size))
      (fun z hz=>h z (List.mem_cons_of_mem _ hz)) p'
    simp only [walk,rowEdges,List.map_cons,List.sum_cons,Nat.mul_add,Nat.pow_add,Nat.mul_assoc] at *
    exact q

theorem actual_reverse_width (rs : List CompiledRow) (a : Array Int) (b : Nat)
    (h : ∀ r∈rs,∀ e∈r.parents.toList,e.weight.natAbs≤2^b) (ha : boundedArray a 1) :
    boundedArray (reversePass rs a).1 (2^((b+1)*rowEdges rs)) := by
  have hh:=reverse_rows_width rs.reverse a 1 b
      (fun r hr=>h r (List.mem_reverse.mp hr)) ha
  simpa [reversePass,rowEdges,List.map_reverse,List.sum_reverse] using hh

-- Actual previous scalar Jacobian DP, not a hypothetical symbolic product.
def chain : MultiDAG19 :=
  ⟨[],.inputSlot 0,[],0,[],0⟩ ::
  (List.range 8).map (fun i=>⟨[i],.affineDot 1 0 [2],[⟨-2,2⟩],0,[2],0⟩)
theorem original_fixed_width_reverse_counterexample :
    dpSensitivity19 chain 0 8=256 ∧
    (2^(dotBits 1 1 1):Nat)<256 := by decide +kernel

-- Translate actual old scalar Jacobian ports to the existing metered reverse
-- sweep. Every parent coefficient is charged; arbitrary width is explicit.
def reverseRowsFrom (i : Nat) : MultiDAG19→List CompiledRow
  | []=>[]
  | n::ns=>
    ⟨i,0,((nodeEdges19 n).map fun p=>⟨p.1,p.2⟩).toArray,#[],1,true⟩ ::
    reverseRowsFrom (i+1) ns

theorem zip_len_bound (ps : List Nat) (ws : List Int) : (zipEdges19 ps ws).length≤ps.length := by
  induction ps generalizing ws with
  | nil=>simp [zipEdges19]
  | cons p ps ih=>cases ws <;> simp [zipEdges19,ih]

theorem reverse_rows_shape (g : MultiDAG19) (i : Nat) :
    (reverseRowsFrom i g).length=g.length ∧ rowEdges (reverseRowsFrom i g)≤edges g := by
  induction g generalizing i with
  | nil=>simp [reverseRowsFrom,rowEdges,edges]
  | cons n ns ih=>
    obtain ⟨h1,h2⟩:=ih (i+1)
    have p:=zip_len_bound n.parents n.jacobian
    simp only [reverseRowsFrom,List.length_cons,rowEdges,List.map_cons,List.sum_cons,
      List.size_toArray,List.length_map,edges] at *
    exact ⟨by omega,by unfold nodeEdges19; omega⟩

theorem reverse_price_sum (rs : List CompiledRow) :
    (rs.map reverseRowPrice).sum=11*rowEdges rs+2*rs.length := by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    simp only [List.map_cons,List.sum_cons,reverseRowPrice,rowEdges,List.length_cons,
      Nat.mul_add,Nat.mul_one] at *
    omega

theorem actual_scalar_head_bound (g : MultiDAG19) (hs : List Nat) :
    (heads (reverseRowsFrom 0 g) hs).2.total≤
      (11*edges g+8*g.length+4)*hs.length := by
  rw [all_heads_exact,reverse_price_sum,(reverse_rows_shape g 0).1]
  have h:11*rowEdges (reverseRowsFrom 0 g)≤11*edges g:=
    Nat.mul_le_mul_left _ (reverse_rows_shape g 0).2
  exact Nat.mul_le_mul_right _ (by omega)

theorem actual_vector_heads_cubic (vs : List VecBlock) (d H : Nat) (hs : List Nat)
    (hp : 0<d) (hh : hs.length≤H*d) (h : ∀ v∈vs,shape d v) :
    (heads (reverseRowsFrom 0 (vecExpand vs)) hs).2.total ≤
      (11*(vecEdges vs+6*vs.length)*d*d+40*vs.length*d+4)*(H*d) := by
  obtain ⟨h1,h2⟩:=whole_vector_shape vs d hp h
  have h3:=Nat.mul_le_mul_left 11 h2
  have h4:=Nat.mul_le_mul_left 8 h1
  have e1:11*((vecEdges vs+6*vs.length)*d*d)=11*(vecEdges vs+6*vs.length)*d*d:=by simp [Nat.mul_assoc]
  have e2:8*(5*vs.length*d)=40*vs.length*d:=by simp [←Nat.mul_assoc]
  rw [e1] at h3; rw [e2] at h4
  exact Nat.le_trans (actual_scalar_head_bound _ _) (Nat.mul_le_mul (by omega) hh)


-- The original reverse sweep itself also witnesses the same overflow;
-- the actual head seed at 8 propagates to vertex 0.
theorem actual_reverse_counterexample :
    ((heads (reverseRowsFrom 0 chain) [8]).1.head?).bind (fun a=>a[0]?)=some 256 := by
  decide +kernel

def adjointBits (g : MultiDAG19) (b : Nat) : Nat :=
  max (max (b+2) ((g.length+1).log2+1)) ((b+1)*edges g+2)

theorem actual_adjoint_magnitude_bound (g : MultiDAG19) (a : Array Int) (b : Nat)
    (h : ∀ r∈reverseRowsFrom 0 g,∀ e∈r.parents.toList,e.weight.natAbs≤2^b)
    (ha : boundedArray a 1) :
    boundedArray (reversePass (reverseRowsFrom 0 g) a).1 (2^(adjointBits g b-2)) := by
  have h0:=actual_reverse_width (reverseRowsFrom 0 g) a b h ha
  have h1:=Nat.mul_le_mul_left (b+1) (reverse_rows_shape g 0).2
  have h2:(b+1)*edges g+2≤adjointBits g b := Nat.le_max_right _ _
  intro i
  exact Nat.le_trans (h0 i) (Nat.pow_le_pow_right (by decide) (by omega))

theorem actual_vector_reverse_bit_bound (vs : List VecBlock) (b d H : Nat) (hs : List Nat)
    (hp : 0<d) (hh : hs.length≤H*d) (h : ∀ v∈vs,shape d v) :
    let g:=vecExpand vs
    let aw:=(g.length+1).log2+1
    let B:=adjointBits g b
    (heads (reverseRowsFrom 0 g) hs).2.bits (b+2) B aw ≤
      (11*(vecEdges vs+6*vs.length)*d*d+40*vs.length*d+4)*(H*d)*(B*B) := by
  dsimp only
  let g:=vecExpand vs
  let B:=adjointBits g b
  have hw : b+2≤B := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have ha : (g.length+1).log2+1≤B := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have h0:=primitive_bits_bound (heads (reverseRowsFrom 0 g) hs).2 (b+2) B
      ((g.length+1).log2+1) hw ha (by omega)
  exact Nat.le_trans h0 (Nat.mul_le_mul_right _ (actual_vector_heads_cubic vs d H hs hp hh h))

end VectorPhaseBridge471
