import Spine19

namespace GroupD19
open Spine19

/-! ## 0. Total List Indexing & Summation Helpers (Pure Bare-Init Lean 4.30.0) -/

private theorem getElem?_append_left {α : Type} (xs ys : List α) :
    ∀ {i : Nat}, i < xs.length → (xs ++ ys)[i]? = xs[i]? := by
  induction xs with
  | nil =>
    intro i hi
    simp at hi
  | cons _ xs ih =>
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.length_cons] at hi
      exact ih (by omega)

private theorem getElem?_append_at {α : Type} (xs : List α) (y : α) (ys : List α) :
    (xs ++ y :: ys)[xs.length]? = some y := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
    simp only [List.length_cons, List.cons_append]
    exact ih

private theorem getElem?_some_lt {α : Type} (xs : List α) :
    ∀ {i : Nat} {v : α}, xs[i]? = some v → i < xs.length := by
  induction xs with
  | nil =>
    intro i _ h
    cases i <;> contradiction
  | cons _ xs ih =>
    intro i _ h
    cases i with
    | zero =>
      simp only [List.length_cons]
      omega
    | succ i =>
      simp only [List.length_cons]
      have hlt := ih h
      omega

private theorem getElem?_lt_some {α : Type} (xs : List α) :
    ∀ {i : Nat}, i < xs.length → ∃ v, xs[i]? = some v := by
  induction xs with
  | nil =>
    intro i hi
    simp at hi
  | cons x xs ih =>
    intro i hi
    cases i with
    | zero => exact ⟨x, rfl⟩
    | succ i =>
      simp only [List.length_cons] at hi
      exact ih (by omega)

private theorem getElem?_none_of_le {α : Type} (xs : List α) :
    ∀ {i : Nat}, xs.length ≤ i → xs[i]? = none := by
  induction xs with
  | nil =>
    intro i _
    cases i <;> rfl
  | cons _ xs ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [List.length_cons] at hi
      omega
    | succ i =>
      simp only [List.length_cons] at hi
      exact ih (by omega)

private theorem mem_of_getElem?_local {α : Type} (xs : List α) :
    ∀ {i : Nat} {v : α}, xs[i]? = some v → v ∈ xs := by
  induction xs with
  | nil =>
    intro i _ h
    cases i <;> contradiction
  | cons _ xs ih =>
    intro i v h
    cases i with
    | zero =>
      have heq := Option.some.inj h
      subst heq
      exact List.mem_cons_self
    | succ _ =>
      exact List.mem_cons_of_mem _ (ih h)

private theorem list_eq_map_of_pointwise {α β : Type} (xs : List α) (f g : α → β)
    (h : ∀ x ∈ xs, f x = g x) : xs.map f = xs.map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem list_eq_flatMap_of_pointwise {α β : Type} (xs : List α) (f g : α → List β)
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem map_append_local {α β : Type} (xs ys : List α) (f : α → β) :
    (xs ++ ys).map f = xs.map f ++ ys.map f := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
    simp only [List.cons_append, List.map_cons, ih]

private theorem nat_mul_cast_int_local (a b : Nat) :
    ((a * b : Nat) : Int) = (a : Int) * (b : Int) := by
  induction a with
  | zero => simp
  | succ aPrev ih =>
    rw [Nat.add_mul]
    have h1 : 1 * b = b := by omega
    rw [h1]
    have hcast1 : ((aPrev * b + b : Nat) : Int) = ((aPrev * b : Nat) : Int) + (b : Int) := by
      omega
    have hcast2 : ((aPrev + 1 : Nat) : Int) = (aPrev : Int) + 1 := by
      omega
    rw [hcast1, ih, hcast2, Int.add_mul, Int.one_mul]

private theorem natCast_nonneg_local (n : Nat) : (0 : Int) ≤ (n : Int) := by
  omega

private theorem natCast_le_of_le_local {a b : Nat} (h : a ≤ b) : (a : Int) ≤ (b : Int) := by
  omega

private theorem toNat_le_of_cast_le_local {z : Int} {n : Nat} (h : z ≤ (n : Int)) :
    z.toNat ≤ n := by
  omega

private theorem int_le_trans_local {a b c : Int} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  omega

private theorem evalMultiLoop19_at_step (inputs : List Int) (g : MultiDAG19) :
    ∀ (acc : List Int) (k : Nat) (node : MultiNode19),
      g[k]? = some node →
      (∀ p ∈ node.parents, p < acc.length + k) →
      (evalMultiLoop19 inputs g acc)[acc.length + k]? =
        some (evalMultiOp19 inputs node.op
          (node.parents.map (fun p => ((evalMultiLoop19 inputs g acc)[p]?).getD 0))) := by
  induction g with
  | nil =>
    intro _ k _ hk _
    cases k <;> contradiction
  | cons hd tl ih =>
    intro acc k node hk hpar
    cases k with
    | zero =>
      have heq : hd = node := Option.some.inj hk
      subst heq
      have hpar0 : ∀ p ∈ hd.parents, p < acc.length := by
        intro p hp
        have h := hpar p hp
        omega
      rw [show acc.length + 0 = acc.length by omega]
      simp only [evalMultiLoop19_cons]
      have hlenStep : acc.length < (evalMultiStep19 inputs acc hd).length := by
        simp only [evalMultiStep19, List.length_append, List.length_cons, List.length_nil]
        omega
      rw [evalMultiLoop19_prefix inputs tl (evalMultiStep19 inputs acc hd) hlenStep]
      have hat : (evalMultiStep19 inputs acc hd)[acc.length]? =
          some (evalMultiOp19 inputs hd.op (hd.parents.map (fun p => (acc[p]?).getD 0))) := by
        unfold evalMultiStep19
        exact getElem?_append_at acc _ []
      rw [hat]
      apply congrArg some
      apply congrArg (evalMultiOp19 inputs hd.op)
      apply list_eq_map_of_pointwise
      intro p hp
      have hpLt : p < acc.length := hpar0 p hp
      have hpStep : p < (evalMultiStep19 inputs acc hd).length := by omega
      rw [evalMultiLoop19_prefix inputs tl (evalMultiStep19 inputs acc hd) hpStep]
      unfold evalMultiStep19
      rw [getElem?_append_left acc _ hpLt]
    | succ kNext =>
      simp only [evalMultiLoop19_cons]
      have hlenEq : (evalMultiStep19 inputs acc hd).length + kNext = acc.length + (kNext + 1) := by
        simp only [evalMultiStep19, List.length_append, List.length_cons, List.length_nil]
        omega
      rw [← hlenEq]
      apply ih (evalMultiStep19 inputs acc hd) kNext node hk
      intro p hp
      rw [hlenEq]
      exact hpar p hp

private theorem evalMulti19_at_node (g : MultiDAG19) (inputs : List Int)
    (hTopo : IsTopologicalDAG19 g = true) {v : Nat} {node : MultiNode19}
    (hv : g[v]? = some node) :
    (evalMulti19 g inputs)[v]? =
      some (evalMultiOp19 inputs node.op
        (node.parents.map (fun p => ((evalMulti19 g inputs)[p]?).getD 0))) := by
  have hwf := (isTopologicalDAG19_iff g).mp hTopo
  unfold evalMulti19
  have hstep := evalMultiLoop19_at_step inputs g [] v node hv (by
    intro p hp
    simp only [List.length_nil, Nat.zero_add]
    exact hwf v node hv p hp)
  simpa only [List.length_nil, Nat.zero_add] using hstep

/-! ## 1. Multi-Parent, Multi-Fanout DAG Hierarchy, Refutation of Single-Predecessor Recursion,
    and Forward Operator DAG vs Joint Variable Constraint Scope Treewidth Boundary -/

/-- Counts how many incoming parent ports in `ps` reference ancestor index `u`. -/
def countOccurrencesNat (u : Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => (if p = u then 1 else 0) + countOccurrencesNat u ps

/-- Out-degree (total outgoing port fanout) of node `u` across `g : MultiDAG19`. -/
def fanoutDeg19 (g : MultiDAG19) (u : Nat) : Nat :=
  listSumNat (g.map (fun node => countOccurrencesNat u node.parents))

/-- Chain DAG predicate: topological, in-degree `<= 1`, and fanout `<= 1` everywhere. -/
def IsChainDAG19 (g : MultiDAG19) : Bool :=
  IsTopologicalDAG19 g &&
  g.all (fun node => decide (node.parents.length ≤ 1)) &&
  (List.range g.length).all (fun u => decide (fanoutDeg19 g u ≤ 1))

/-- Tree/forest DAG predicate: topological and fanout `<= 1` everywhere (no shared reconvergence). -/
def IsTreeDAG19 (g : MultiDAG19) : Bool :=
  IsTopologicalDAG19 g &&
  (List.range g.length).all (fun u => decide (fanoutDeg19 g u ≤ 1))

/-- Shared-variable / reconvergent multi-fanout predicate: topological and has an ancestor with fanout `>= 2`. -/
def HasSharedReconvergence19 (g : MultiDAG19) : Bool :=
  IsTopologicalDAG19 g &&
  (List.range g.length).any (fun u => decide (2 ≤ fanoutDeg19 g u))

/-- Explicit bag-cover / tree-decomposition width check for bounded-treewidth operator DAGs:
    every vertex `v` and every directed edge `(u -> v)` appears jointly inside at least one bag
    of cardinality `<= tw + 1`. -/
def coversAllDAGVerticesAndEdges19 (g : MultiDAG19) (bags : List (List Nat)) : Bool :=
  (List.range g.length).all (fun v =>
    match g[v]? with
    | none => true
    | some node =>
      bags.any (fun b => decide (v ∈ b)) &&
      node.parents.all (fun u => bags.any (fun b => decide (u ∈ b ∧ v ∈ b))))

def HasBoundedBagWidth19 (tw : Nat) (g : MultiDAG19) (bags : List (List Nat)) : Bool :=
  IsTopologicalDAG19 g &&
  coversAllDAGVerticesAndEdges19 g bags &&
  bags.all (fun b => decide (b.length ≤ tw + 1))

theorem chain_is_tree_dag19 (g : MultiDAG19) (h : IsChainDAG19 g = true) :
    IsTreeDAG19 g = true := by
  unfold IsChainDAG19 at h
  unfold IsTreeDAG19
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨h.1.1, h.2⟩

theorem tree_is_topological_multi_dag19 (g : MultiDAG19) (h : IsTreeDAG19 g = true) :
    IsTopologicalDAG19 g = true := by
  unfold IsTreeDAG19 at h
  simp only [Bool.and_eq_true] at h
  exact h.1

/-- Canonical 4-node reconvergent diamond `v0 -> {v1, v2} -> v3`. -/
def canonicalDiamondDAG19 (j1 j2 : Int) : MultiDAG19 :=
  [ { parents := [], op := .inputSlot 0, domainBox := [], localDef := 0, jacobian := [], hessian2 := 0 },
    { parents := [0], op := .affineDot 1 0 [j1], domainBox := [], localDef := 0, jacobian := [j1], hessian2 := 0 },
    { parents := [0], op := .affineDot 1 0 [j2], domainBox := [], localDef := 0, jacobian := [j2], hessian2 := 0 },
    { parents := [1, 2], op := .affineDot 1 0 [1, 1], domainBox := [], localDef := 0, jacobian := [1, 1], hessian2 := 0 } ]

theorem diamond_reconvergent_not_tree19 :
    let g := canonicalDiamondDAG19 1 1
    IsTopologicalDAG19 g = true ∧
    HasSharedReconvergence19 g = true ∧
    HasBoundedBagWidth19 2 g [[0, 1, 2], [1, 2, 3]] = true ∧
    IsTreeDAG19 g = false := by
  decide

/-- General `MultiDAG19` strictly exceeds binary `Graph18` arity (`parents.length = 3 > 2`)
    with single post-dot rounding via `MultiOp19.affineDot`. -/
def threeParentDotDAG19 : MultiDAG19 :=
  [ { parents := [], op := .inputSlot 0, domainBox := [], localDef := 0, jacobian := [], hessian2 := 0 },
    { parents := [], op := .inputSlot 1, domainBox := [], localDef := 0, jacobian := [], hessian2 := 0 },
    { parents := [], op := .inputSlot 2, domainBox := [], localDef := 0, jacobian := [], hessian2 := 0 },
    { parents := [0, 1, 2], op := .affineDot 1 1 [1, 1, 1], domainBox := [], localDef := 0,
      jacobian := [1, 1, 1], hessian2 := 0 } ]

theorem multi_parent_exceeds_binary_arity19 :
    IsTopologicalDAG19 threeParentDotDAG19 = true ∧
    (∃ node ∈ threeParentDotDAG19, 2 < node.parents.length) ∧
    (evalMulti19 threeParentDotDAG19 [10, 20, 30])[3]? = some 61 := by
  decide

/-! ### Formal Refutation of Single-Predecessor (`primary_predecessor`) Recursion -/

/-- Truncated single-predecessor parent projection keeping at most the first (`primary`) parent. -/
def primaryParentList19 : List Nat → List Nat
  | [] => []
  | p0 :: _ => [p0]

def evalPrimaryStep19 (inputs : List Int) (acc : List Int) (node : MultiNode19) : List Int :=
  let pVals := (primaryParentList19 node.parents).map (fun p => (acc[p]?).getD 0)
  acc ++ [evalMultiOp19 inputs node.op pVals]

def evalPrimaryLoop19 (inputs : List Int) : MultiDAG19 → List Int → List Int
  | [], acc => acc
  | node :: rest, acc => evalPrimaryLoop19 inputs rest (evalPrimaryStep19 inputs acc node)

/-- Single-predecessor (`primary_predecessor`) truncated forward evaluator. -/
def evalPrimary19 (g : MultiDAG19) (inputs : List Int) : List Int :=
  evalPrimaryLoop19 inputs g []

/-- Exact 3-node multi-parent DAG: `v0 = a = 1`, `v1 = b = 100`, `v2 = c = 1 + a + b`. -/
def redLine102DAG19 : MultiDAG19 :=
  [ { parents := [], op := .inputSlot 0, domainBox := [], localDef := 0, jacobian := [], hessian2 := 0 },
    { parents := [], op := .inputSlot 1, domainBox := [], localDef := 0, jacobian := [], hessian2 := 0 },
    { parents := [0, 1], op := .affineDot 1 1 [1, 1], domainBox := [], localDef := 0,
      jacobian := [1, 1], hessian2 := 0 } ]

/-- **Single-Predecessor Value Discrepancy Theorem (`102` vs `2`)**:
    On the 3-node multi-parent DAG `v0 = a = 1, v1 = b = 100, v2 = c = 1 + a + b`,
    single-predecessor recursion evaluates to `2` while true multi-parent evaluation is `102`
    (omitted error `= 100`, `2 != 102`). -/
theorem primary_predecessor_value_error_102_vs_2 :
    IsTopologicalDAG19 redLine102DAG19 = true ∧
    (evalMulti19 redLine102DAG19 [1, 100])[2]? = some 102 ∧
    (evalPrimary19 redLine102DAG19 [1, 100])[2]? = some 2 ∧
    iabs (102 - 2) = 100 ∧
    (2 : Int) ≠ 102 := by
  decide

/-- General algebraic impossibility: for any two nonzero parent values `a != 0` and `b != 0`,
    NEITHER choice of single primary predecessor (`1 + a` or `1 + b`) equals true multi-parent `1 + a + b`. -/
theorem no_single_predecessor_recovers_two_parent_sum19 (a b : Int)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    1 + a ≠ 1 + a + b ∧ 1 + b ≠ 1 + a + b := by
  omega

/-- Zip of parent indices and Jacobian coefficients for node error propagation. -/
def zipEdges19 : List Nat → List Int → List (Nat × Int)
  | [], _ => []
  | _, [] => []
  | u :: us, j :: js => (u, j) :: zipEdges19 us js

def nodeEdges19 (node : MultiNode19) : List (Nat × Int) :=
  zipEdges19 node.parents node.jacobian

def sumParentErrorRadii19 (radii : List Int) : List (Nat × Int) → Int
  | [] => 0
  | (u, j) :: rest => iabs j * (radii[u]?).getD 0 + sumParentErrorRadii19 radii rest

/-- Single-predecessor truncated radius propagation (accounting ONLY for the primary parent). -/
def evalPrimaryRadiiLoop19 (inputRadii : List Int) : MultiDAG19 → List Int → List Int
  | [], acc => acc
  | node :: rest, acc =>
    let rVal := match node.op with
      | .inputSlot idx => (inputRadii[idx]?).getD 0
      | _ => (node.localDef : Int) +
          sumParentErrorRadii19 acc (zipEdges19 (primaryParentList19 node.parents) node.jacobian)
    evalPrimaryRadiiLoop19 inputRadii rest (acc ++ [rVal])

def evalPrimaryRadii19 (g : MultiDAG19) (inputRadii : List Int) : List Int :=
  evalPrimaryRadiiLoop19 inputRadii g []

/-- Full multi-parent radius propagation (accounting for ALL parent edges in `node.parents`). -/
def evalFullRadiiLoop19 (inputRadii : List Int) : MultiDAG19 → List Int → List Int
  | [], acc => acc
  | node :: rest, acc =>
    let rVal := match node.op with
      | .inputSlot idx => (inputRadii[idx]?).getD 0
      | _ => (node.localDef : Int) + sumParentErrorRadii19 acc (nodeEdges19 node)
    evalFullRadiiLoop19 inputRadii rest (acc ++ [rVal])

def evalFullRadii19 (g : MultiDAG19) (inputRadii : List Int) : List Int :=
  evalFullRadiiLoop19 inputRadii g []

/-- True vs candidate 2-head multi-parent DAGs (`v2` = Action 0 head, `v3` = Action 1 head). -/
def silentFlipTrueDAG19 : MultiDAG19 :=
  [ { parents := [], op := .inputSlot 0, domainBox := [], localDef := 0, jacobian := [], hessian2 := 0 },
    { parents := [], op := .inputSlot 1, domainBox := [], localDef := 0, jacobian := [], hessian2 := 0 },
    { parents := [0, 1], op := .affineDot 1 0 [1, 1], domainBox := [], localDef := 0,
      jacobian := [1, 1], hessian2 := 0 },
    { parents := [], op := .constVal 50, domainBox := [], localDef := 0, jacobian := [], hessian2 := 0 } ]

def silentFlipCandDAG19 : MultiDAG19 :=
  [ { parents := [], op := .inputSlot 0, domainBox := [], localDef := 0, jacobian := [], hessian2 := 0 },
    { parents := [], op := .inputSlot 1, domainBox := [], localDef := 0, jacobian := [], hessian2 := 0 },
    { parents := [0, 1], op := .affineDot 1 1 [1, 1], domainBox := [], localDef := 1,
      jacobian := [1, 1], hessian2 := 0 },
    { parents := [], op := .constVal 50, domainBox := [], localDef := 0, jacobian := [], hessian2 := 0 } ]

/-- **Single-Predecessor Silent Decision Flip Theorem**:
    On the explicit 2-head multi-parent DAG (heads at `v2` for Action 0 and `v3` for Action 1)
    with true inputs `[0, 0]`, perturbed candidate inputs `[1, 100]`, and input radii `[1, 100]`:
    - True scores are `(0, 50)`, so Action 1 is the unique true winner (`0 < 50`);
    - Perturbed candidate scores are `(102, 50)`, flipping observed winner to Action 0 (`50 < 102`, gap `52`);
    - Single-predecessor radius gives `r_prim(v2) = 2`, `r_prim(v3) = 0`, falsely certifying a "safe margin"
      `2 * (2 + 0) = 4 < 52`;
    - Full multi-parent radius gives `r_full(v2) = 102`, soundly rejecting the false margin (`¬ (102 < 52)`). -/
theorem primary_predecessor_silent_decision_flip :
    let trueVals := evalMulti19 silentFlipTrueDAG19 [0, 0]
    let candVals := evalMulti19 silentFlipCandDAG19 [1, 100]
    let primRad  := evalPrimaryRadii19 silentFlipCandDAG19 [1, 100]
    let fullRad  := evalFullRadii19 silentFlipCandDAG19 [1, 100]
    IsTopologicalDAG19 silentFlipCandDAG19 = true ∧
    (trueVals[2]?).getD (0 : Int) = 0 ∧ (trueVals[3]?).getD (0 : Int) = 50 ∧
    (trueVals[2]?).getD (0 : Int) < (trueVals[3]?).getD (0 : Int) ∧
    (candVals[2]?).getD (0 : Int) = 102 ∧ (candVals[3]?).getD (0 : Int) = 50 ∧
    (candVals[3]?).getD (0 : Int) < (candVals[2]?).getD (0 : Int) ∧
    (primRad[2]?).getD (0 : Int) = 2 ∧ (primRad[3]?).getD (0 : Int) = 0 ∧
    2 * ((primRad[2]?).getD (0 : Int) + (primRad[3]?).getD (0 : Int)) <
      (candVals[2]?).getD (0 : Int) - (candVals[3]?).getD (0 : Int) ∧
    (fullRad[2]?).getD (0 : Int) = 102 ∧
    ¬ ((fullRad[2]?).getD (0 : Int) + (fullRad[3]?).getD (0 : Int) <
        (candVals[2]?).getD (0 : Int) - (candVals[3]?).getD (0 : Int)) := by
  decide

/-! ### Forward Operator Star DAG vs 3-CNF Joint Variable Constraint Scope Treewidth Boundary -/

structure Lit3CNF19 where
  varIdx   : Nat
  polarity : Bool
  deriving DecidableEq

structure Clause3CNF19 where
  l1 : Lit3CNF19
  l2 : Lit3CNF19
  l3 : Lit3CNF19
  deriving DecidableEq

abbrev Formula3CNF19 := List Clause3CNF19

def evalLit3CNF19 (assign : List Bool) (lit : Lit3CNF19) : Bool :=
  let v := (assign[lit.varIdx]?).getD false
  if lit.polarity then v else !v

def evalClause3CNF19 (assign : List Bool) (c : Clause3CNF19) : Bool :=
  evalLit3CNF19 assign c.l1 || evalLit3CNF19 assign c.l2 || evalLit3CNF19 assign c.l3

def evalFormula3CNF19 (assign : List Bool) (fml : Formula3CNF19) : Bool :=
  fml.all (evalClause3CNF19 assign)

def cnfCheckLoss19 (fml : Formula3CNF19) (assign : List Bool) : Nat :=
  if evalFormula3CNF19 assign fml then 0 else 1

def clauseVars19 (c : Clause3CNF19) : List Nat :=
  [c.l1.varIdx, c.l2.varIdx, c.l3.varIdx]

/-- Primal variable-constraint scope adjacency: two distinct variables co-occur inside a clause. -/
def PrimalScopeEdge19 (fml : Formula3CNF19) (u v : Nat) : Prop :=
  u ≠ v ∧ ∃ c ∈ fml, u ∈ clauseVars19 c ∧ v ∈ clauseVars19 c

theorem clause_triple_forms_primal_clique19 (fml : Formula3CNF19) (c : Clause3CNF19)
    (hc : c ∈ fml)
    (h12 : c.l1.varIdx ≠ c.l2.varIdx)
    (h23 : c.l2.varIdx ≠ c.l3.varIdx)
    (h13 : c.l1.varIdx ≠ c.l3.varIdx) :
    PrimalScopeEdge19 fml c.l1.varIdx c.l2.varIdx ∧
    PrimalScopeEdge19 fml c.l2.varIdx c.l3.varIdx ∧
    PrimalScopeEdge19 fml c.l1.varIdx c.l3.varIdx := by
  refine ⟨⟨h12, c, hc, ?_, ?_⟩, ⟨h23, c, hc, ?_, ?_⟩, ⟨h13, c, hc, ?_, ?_⟩⟩
  · simp [clauseVars19]
  · simp [clauseVars19]
  · simp [clauseVars19]
  · simp [clauseVars19]
  · simp [clauseVars19]
  · simp [clauseVars19]

/-- Finding a zero-loss Boolean input to the 3-CNF checker operator is equivalent to 3-SAT satisfiability. -/
theorem zero_loss_input_search_iff_3sat19 (n : Nat) (fml : Formula3CNF19) :
    (∃ assign : List Bool, assign.length = n ∧ cnfCheckLoss19 fml assign = 0) ↔
    (∃ assign : List Bool, assign.length = n ∧ evalFormula3CNF19 assign fml = true) := by
  constructor
  · rintro ⟨assign, hlen, hloss⟩
    refine ⟨assign, hlen, ?_⟩
    unfold cnfCheckLoss19 at hloss
    cases h : evalFormula3CNF19 assign fml
    · simp [h] at hloss
    · rfl
  · rintro ⟨assign, hlen, hsat⟩
    refine ⟨assign, hlen, ?_⟩
    unfold cnfCheckLoss19
    simp [hsat]

/-- Forward `(n + 1)`-node star operator DAG: `n` input leaves `0 .. n-1` feeding 1 check node `n`. -/
def buildStarCheckerDAG19 (n : Nat) : MultiDAG19 :=
  inputNodes19 n ++
  [ { parents := List.range n
      op := .residualAdd
      domainBox := []
      localDef := 0
      jacobian := List.replicate n 1
      hessian2 := 0 } ]

/-- Star operator tree-decomposition bags `[[n], [0, n], [1, n], ..., [n-1, n]]`,
    every bag having cardinality `<= 2` (operator-DAG treewidth `<= 1`). -/
def starOperatorBags19 (n : Nat) : List (List Nat) :=
  [n] :: (List.range n).map (fun i => [i, n])

/-- Linear given-input forward evaluation step count `O(m + n)` for `n` variables and `m` 3-CNF clauses. -/
def forwardStarEvalOps19 (n m : Nat) : Nat :=
  n + 3 * m + 1

/-- Explicit enumeration of all `2^w` joint Boolean bag states for a variable scope bag of width `w`. -/
def enumerateBagStates19 : Nat → List (List Bool)
  | 0 => [[]]
  | w + 1 =>
    let sub := enumerateBagStates19 w
    sub.map (fun s => false :: s) ++ sub.map (fun s => true :: s)

private theorem enumerateBagStates19_length (w : Nat) :
    (enumerateBagStates19 w).length = 2 ^ w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [enumerateBagStates19, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

/-- Explicit joint-variable bag dynamic-programming table cost accounting:
    separately tracks bag state count, local clause evaluation work, and DP table storage bits. -/
structure JointBagDPCost19 where
  bagStateCount    : Nat
  localEvalOps     : Nat
  tableStorageBits : Nat
  deriving DecidableEq

def computeJointBagDPCost19 (scopeWidth numClauses entryBits : Nat) : JointBagDPCost19 :=
  let states := (enumerateBagStates19 scopeWidth).length
  { bagStateCount    := states
    localEvalOps     := states * (3 * numClauses + 1)
    tableStorageBits := states * entryBits }

private theorem mkInputNodes19_parents_nil (k : Nat) :
    ∀ idx nd, nd ∈ mkInputNodes19 k idx → nd.parents = [] := by
  induction k with
  | zero =>
    intro _ _ hmem
    simp [mkInputNodes19] at hmem
  | succ k ih =>
    intro idx nd hmem
    simp only [mkInputNodes19] at hmem
    rcases List.mem_cons.mp hmem with rfl | htail
    · rfl
    · exact ih (idx + 1) nd htail

private theorem buildStarCheckerDAG19_isTopo (n : Nat) :
    IsTopologicalDAG19 (buildStarCheckerDAG19 n) = true := by
  apply (isTopologicalDAG19_iff _).mpr
  intro v node hv p hp
  unfold buildStarCheckerDAG19 at hv
  have hlenIn : (inputNodes19 n).length = n := by
    have h := Spine19.embedGraph18WithInputs_length n []
    unfold embedGraph18WithInputs embedGraph18Nodes at h
    simpa using h
  by_cases hlt : v < n
  · rw [getElem?_append_left (inputNodes19 n) _ (by omega)] at hv
    have hmem : node ∈ inputNodes19 n := mem_of_getElem?_local (inputNodes19 n) hv
    have hparNil : node.parents = [] := mkInputNodes19_parents_nil n 0 node hmem
    rw [hparNil] at hp
    simp at hp
  · by_cases heq : v = n
    · let chkNode : MultiNode19 :=
        { parents := List.range n, op := .residualAdd, domainBox := [],
          localDef := 0, jacobian := List.replicate n 1, hessian2 := 0 }
      have hat : (inputNodes19 n ++ [chkNode])[(inputNodes19 n).length]? = some chkNode :=
        getElem?_append_at (inputNodes19 n) chkNode []
      rw [hlenIn] at hat
      change (inputNodes19 n ++ [chkNode])[v]? = some node at hv
      rw [heq, hat] at hv
      have hnd : chkNode = node := Option.some.inj hv
      rw [← hnd] at hp; rw [heq]
      exact List.mem_range.mp hp
    · let chkNode : MultiNode19 :=
        { parents := List.range n, op := .residualAdd, domainBox := [],
          localDef := 0, jacobian := List.replicate n 1, hessian2 := 0 }
      have hge : (inputNodes19 n ++ [chkNode]).length ≤ v := by
        simp only [List.length_append, hlenIn, List.length_cons, List.length_nil]
        omega
      change (inputNodes19 n ++ [chkNode])[v]? = some node at hv
      rw [getElem?_none_of_le _ hge] at hv
      contradiction

/-- **Forward Operator DAG vs Joint Variable Constraint Scope Treewidth Boundary Theorem**:
    1. The `(n + 1)`-node 3-CNF forward star operator DAG has 1 check node, topological validity,
       star operator bags of size `<= 2` (operator-DAG treewidth `1`), and linear `O(m + n)`
       given-input forward evaluation (`n + 3*m + 1` ops);
    2. In contrast, every 3-CNF clause induces a 3-clique in the primal joint variable constraint
       scope graph, and dynamic programming over a joint variable scope bag of width `w` requires
       `2^w` bag states, `2^w * (3*m + 1)` local evaluations, and `2^w * entryBits` storage bits. -/
theorem operator_dag_vs_constraint_scope (n m w entryBits : Nat) (hEntry : 1 ≤ entryBits) :
    let gStar := buildStarCheckerDAG19 n
    let bags  := starOperatorBags19 n
    let dp    := computeJointBagDPCost19 w m entryBits
    IsTopologicalDAG19 gStar = true ∧
    gStar.length = n + 1 ∧
    (∀ b ∈ bags, b.length ≤ 2) ∧
    forwardStarEvalOps19 n m = n + 3 * m + 1 ∧
    dp.bagStateCount = 2 ^ w ∧
    dp.localEvalOps = (2 ^ w) * (3 * m + 1) ∧
    dp.tableStorageBits = (2 ^ w) * entryBits ∧
    2 ^ w ≤ dp.localEvalOps ∧
    2 ^ w ≤ dp.tableStorageBits := by
  have hlenIn : (inputNodes19 n).length = n := by
    have h := Spine19.embedGraph18WithInputs_length n []
    unfold embedGraph18WithInputs embedGraph18Nodes at h
    simpa using h
  refine ⟨buildStarCheckerDAG19_isTopo n, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold buildStarCheckerDAG19
    simp [hlenIn]
  · intro b hb
    unfold starOperatorBags19 at hb
    rcases List.mem_cons.mp hb with rfl | htail
    · simp
    · rcases List.mem_map.mp htail with ⟨_, _, rfl⟩
      simp
  · unfold computeJointBagDPCost19
    exact enumerateBagStates19_length w
  · unfold computeJointBagDPCost19
    rw [enumerateBagStates19_length w]
  · unfold computeJointBagDPCost19
    rw [enumerateBagStates19_length w]
  · unfold computeJointBagDPCost19
    rw [enumerateBagStates19_length w]
    dsimp only
    have h1 : (2 ^ w) * 1 ≤ (2 ^ w) * (3 * m + 1) :=
      Nat.mul_le_mul_left (2 ^ w) (by omega)
    omega
  · unfold computeJointBagDPCost19
    rw [enumerateBagStates19_length w]
    dsimp only
    have h1 : (2 ^ w) * 1 ≤ (2 ^ w) * entryBits :=
      Nat.mul_le_mul_left (2 ^ w) hEntry
    omega

/-! ## 2. Full Multi-Parent Operator Error, Local Jacobians, Second-Order Remainder,
    and Kink-Crossing Slope-Interval Enclosure -/

/-- Sum of `|J_{v,u}| * |delta_u|` across all parent ports of node `v`. -/
def weightedAbsSum19 : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | j :: js, d :: ds => iabs j * iabs d + weightedAbsSum19 js ds

private theorem iabs_dotInt_le_weightedAbsSum19 (js ds : List Int) :
    iabs (dotInt js ds) ≤ weightedAbsSum19 js ds := by
  induction js generalizing ds with
  | nil => simp [dotInt, weightedAbsSum19]
  | cons j js ih =>
    cases ds with
    | nil => simp [dotInt, weightedAbsSum19]
    | cons d ds =>
      simp only [dotInt_cons, weightedAbsSum19]
      have hadd := iabs_add_le (j * d) (dotInt js ds)
      rw [iabs_mul] at hadd
      have htail := ih ds
      omega

/-- **Multi-Parent First + Second-Order Perturbation Enclosure Theorem**:
    For node `v` with true value `xTrue`, candidate value `xCand`, local operator discrepancy
    `|opDisc| <= eta` (`opDisc = f_v(xCand_Pa) - fCand_v(xCand_Pa)`), parent errors
    `deltas = [x_u - xCand_u]_{u in Pa(v)}`, first-order signed Jacobians `jac`, and
    second-order remainder `rem2`:
    1. `|xTrue - xCand - sum_{u in Pa(v)} J_{v,u} * delta_u| <= eta + |rem2|`;
    2. `|xTrue - xCand| <= eta + sum_{u in Pa(v)} |J_{v,u}| * |delta_u| + |rem2|`. -/
theorem multi_parent_perturbation_enclosure
    (xTrue xCand opDisc eta rem2 : Int) (jac deltas : List Int)
    (hDecomp : xTrue - xCand = opDisc + dotInt jac deltas + rem2)
    (hOp : iabs opDisc ≤ eta) :
    iabs (xTrue - xCand - dotInt jac deltas) ≤ eta + iabs rem2 ∧
    iabs (xTrue - xCand) ≤ eta + weightedAbsSum19 jac deltas + iabs rem2 := by
  have hlin : xTrue - xCand - dotInt jac deltas = opDisc + rem2 := by omega
  have h1 : iabs (xTrue - xCand - dotInt jac deltas) ≤ eta + iabs rem2 := by
    rw [hlin]
    have ha := iabs_add_le opDisc rem2
    omega
  refine ⟨h1, ?_⟩
  have hsplit : xTrue - xCand = (opDisc + rem2) + dotInt jac deltas := by omega
  rw [hsplit]
  have hb := iabs_add_le (opDisc + rem2) (dotInt jac deltas)
  have hc := iabs_add_le opDisc rem2
  have hd := iabs_dotInt_le_weightedAbsSum19 jac deltas
  omega

/-- **Denominator-Cleared Multi-Parent Second-Order Remainder Bound**:
    When `2 * scaleS * |R_v^(2)| <= H_v * (sum_{u in Pa(v)} |delta_u|)^2` (`0 < scaleS`),
    clearing the `1 / (2 * scaleS)` denominator yields both linear-residual and full triangle bounds
    purely in exact `Int` arithmetic. -/
theorem multi_parent_second_order_cleared_bound
    (scaleS : Int) (xTrue xCand opDisc eta rem2 curvatureH : Int) (jac deltas : List Int)
    (hScale : 0 < scaleS)
    (hDecomp : xTrue - xCand = opDisc + dotInt jac deltas + rem2)
    (hOp : iabs opDisc ≤ eta)
    (hRem2 : 2 * scaleS * iabs rem2 ≤ curvatureH * (l1AbsList deltas * l1AbsList deltas)) :
    2 * scaleS * iabs (xTrue - xCand - dotInt jac deltas) ≤
      2 * scaleS * eta + curvatureH * (l1AbsList deltas * l1AbsList deltas) ∧
    2 * scaleS * iabs (xTrue - xCand) ≤
      2 * scaleS * eta + 2 * scaleS * weightedAbsSum19 jac deltas +
        curvatureH * (l1AbsList deltas * l1AbsList deltas) := by
  obtain ⟨h1, h2⟩ := multi_parent_perturbation_enclosure xTrue xCand opDisc eta rem2 jac deltas hDecomp hOp
  have h2S : 0 ≤ 2 * scaleS := by omega
  have hm1 := Int.mul_le_mul_of_nonneg_left h1 h2S
  have hm2 := Int.mul_le_mul_of_nonneg_left h2 h2S
  rw [Int.mul_add] at hm1
  rw [Int.mul_add, Int.mul_add] at hm2
  omega

/-- Concrete bilinear multiplication exact second-order decomposition (`H_v = 1`, `scaleS = 1`):
    `x1 * x2 - x1c * x2c = x2c * d1 + x1c * d2 + d1 * d2` with `2 * |d1 * d2| <= (|d1| + |d2|)^2`. -/
theorem bilinear_mul_exact_second_order19 (x1 x2 x1c x2c : Int) :
    let d1 := x1 - x1c
    let d2 := x2 - x2c
    let rem2 := d1 * d2
    x1 * x2 - x1c * x2c = dotInt [x2c, x1c] [d1, d2] + rem2 ∧
    2 * iabs rem2 ≤ l1AbsList [d1, d2] * l1AbsList [d1, d2] := by
  dsimp only
  refine ⟨?_, ?_⟩
  · simp only [dotInt_cons, dotInt_nil_left]
    grind
  · simp only [l1AbsList_cons, l1AbsList_nil, Int.add_zero]
    rw [iabs_mul]
    let a := iabs (x1 - x1c)
    let b := iabs (x2 - x2c)
    have hsq : 0 ≤ (a - b) * (a - b) := by
      by_cases hle : b ≤ a
      · exact Int.mul_nonneg (by omega) (by omega)
      · rw [← Int.neg_mul_neg (a - b) (a - b)]
        exact Int.mul_nonneg (by omega) (by omega)
    have hexp1 : (a - b) * (a - b) = a * a - a * b - (b * a - b * b) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hexp2 : (a + b) * (a + b) = a * a + a * b + (b * a + b * b) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hcomm : b * a = a * b := Int.mul_comm b a
    have habNonneg : 0 ≤ a * b :=
      Int.mul_nonneg (iabs_nonneg (x1 - x1c)) (iabs_nonneg (x2 - x2c))
    rw [hcomm] at hexp1 hexp2
    change 2 * (a * b) ≤ (a + b) * (a + b)
    omega

/-! ### Kink-Crossing Slope-Interval Calculus (`SlopeInterval19`) & Reconvergent Kink Resolution -/

/-- Closed integer generalized-slope / subdifferential interval `[lo, hi]`. -/
structure SlopeInterval19 where
  lo : Int
  hi : Int
  deriving DecidableEq

def SlopeInterval19.Holds (iv : SlopeInterval19) (z : Int) : Prop :=
  iv.lo ≤ z ∧ z ≤ iv.hi

def SlopeInterval19.point (j : Int) : SlopeInterval19 :=
  ⟨j, j⟩

def SlopeInterval19.add (a b : SlopeInterval19) : SlopeInterval19 :=
  ⟨a.lo + b.lo, a.hi + b.hi⟩

def SlopeInterval19.scale (k : Int) (iv : SlopeInterval19) : SlopeInterval19 :=
  if 0 ≤ k then ⟨k * iv.lo, k * iv.hi⟩ else ⟨k * iv.hi, k * iv.lo⟩

def SlopeInterval19.maxMag (iv : SlopeInterval19) : Int :=
  let a := iabs iv.lo
  let b := iabs iv.hi
  if a ≤ b then b else a

def sumSlopePerturbations19 : List SlopeInterval19 → List Int → SlopeInterval19
  | [], _ => ⟨0, 0⟩
  | _, [] => ⟨0, 0⟩
  | s :: ss, d :: ds => SlopeInterval19.add (SlopeInterval19.scale d s) (sumSlopePerturbations19 ss ds)

def sumMaxMagAbs19 : List SlopeInterval19 → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | s :: ss, d :: ds => s.maxMag * iabs d + sumMaxMagAbs19 ss ds

private theorem slopeInterval_holds_add {a b : SlopeInterval19} {x y : Int}
    (ha : a.Holds x) (hb : b.Holds y) :
    (SlopeInterval19.add a b).Holds (x + y) := by
  unfold SlopeInterval19.Holds SlopeInterval19.add at *
  dsimp only
  omega

private theorem slopeInterval_holds_maxMag {iv : SlopeInterval19} {z : Int}
    (h : iv.Holds z) : iabs z ≤ iv.maxMag := by
  unfold SlopeInterval19.Holds at h
  unfold SlopeInterval19.maxMag iabs
  dsimp only
  split <;> split <;> split <;> (try split) <;> omega

private theorem slopeInterval_scale_maxMag_le (d : Int) (s : SlopeInterval19) {z : Int}
    (hz : (SlopeInterval19.scale d s).Holds z) :
    iabs z ≤ s.maxMag * iabs d := by
  have hLoMag : iabs s.lo ≤ s.maxMag := by
    unfold SlopeInterval19.maxMag
    dsimp only
    split <;> omega
  have hHiMag : iabs s.hi ≤ s.maxMag := by
    unfold SlopeInterval19.maxMag
    dsimp only
    split <;> omega
  have hMulLo : iabs (d * s.lo) ≤ s.maxMag * iabs d := by
    rw [iabs_mul, Int.mul_comm (iabs d) (iabs s.lo)]
    exact Int.mul_le_mul_of_nonneg_right hLoMag (iabs_nonneg d)
  have hMulHi : iabs (d * s.hi) ≤ s.maxMag * iabs d := by
    rw [iabs_mul, Int.mul_comm (iabs d) (iabs s.hi)]
    exact Int.mul_le_mul_of_nonneg_right hHiMag (iabs_nonneg d)
  have hLoB := (iabs_le_iff (d * s.lo) (s.maxMag * iabs d)).mp hMulLo
  have hHiB := (iabs_le_iff (d * s.hi) (s.maxMag * iabs d)).mp hMulHi
  unfold SlopeInterval19.scale SlopeInterval19.Holds at hz
  by_cases hd : 0 ≤ d
  · rw [if_pos hd] at hz
    dsimp only at hz
    apply (iabs_le_iff z (s.maxMag * iabs d)).mpr
    omega
  · rw [if_neg hd] at hz
    dsimp only at hz
    apply (iabs_le_iff z (s.maxMag * iabs d)).mpr
    omega

/-- **Multi-Parent Kink-Crossing Slope-Interval Enclosure Theorem**:
    If each parent edge increment `edgeDiff_p` lies in `SlopeInterval19.scale delta_p slope_p`
    (valid across arbitrarily many piecewise-linear kinks!) and `|opDisc| <= eta`, then
    the total output perturbation lies in `[-eta, eta] + sumSlopePerturbations19 slopes deltas`
    with absolute value bounded by `eta + sum_p maxMag(slope_p) * |delta_p|`. -/
theorem kink_crossing_slope_interval_enclosure
    (opDisc eta : Int) (slopes : List SlopeInterval19) (deltas edgeDiffs : List Int)
    (hOp : iabs opDisc ≤ eta)
    (hLenSlopes : slopes.length = deltas.length)
    (hLenEdges : deltas.length = edgeDiffs.length)
    (hEdges : ∀ (idx : Nat) (s : SlopeInterval19) (d diff : Int),
      slopes[idx]? = some s → deltas[idx]? = some d → edgeDiffs[idx]? = some diff →
      (SlopeInterval19.scale d s).Holds diff) :
    (SlopeInterval19.add ⟨-eta, eta⟩ (sumSlopePerturbations19 slopes deltas)).Holds
      (opDisc + listSumInt edgeDiffs) ∧
    iabs (opDisc + listSumInt edgeDiffs) ≤ eta + sumMaxMagAbs19 slopes deltas := by
  have hSum :
      ∀ (ss : List SlopeInterval19) (ds es : List Int),
        ss.length = ds.length →
        ds.length = es.length →
        (∀ (idx : Nat) (s : SlopeInterval19) (d diff : Int),
          ss[idx]? = some s → ds[idx]? = some d → es[idx]? = some diff →
          (SlopeInterval19.scale d s).Holds diff) →
        (sumSlopePerturbations19 ss ds).Holds (listSumInt es) ∧
        iabs (listSumInt es) ≤ sumMaxMagAbs19 ss ds := by
    intro ss
    induction ss with
    | nil =>
      intro ds es hsd hde _
      cases ds with
      | nil =>
        cases es with
        | nil =>
          simp [sumSlopePerturbations19, sumMaxMagAbs19, SlopeInterval19.Holds]
        | cons _ _ => simp at hde
      | cons _ _ => simp at hsd
    | cons s ss ih =>
      intro ds es hsd hde hedge
      cases ds with
      | nil => simp at hsd
      | cons d ds =>
        cases es with
        | nil => simp at hde
        | cons diff es =>
          simp only [List.length_cons, Nat.succ.injEq] at hsd hde
          have h0 : (SlopeInterval19.scale d s).Holds diff :=
            hedge 0 s d diff rfl rfl rfl
          have htail := ih ds es hsd hde (fun idx s' d' diff' hs' hd' he' =>
            hedge (idx + 1) s' d' diff' hs' hd' he')
          simp only [sumSlopePerturbations19, listSumInt_cons, sumMaxMagAbs19]
          refine ⟨slopeInterval_holds_add h0 htail.1, ?_⟩
          have hadd := iabs_add_le diff (listSumInt es)
          have hmag := slopeInterval_scale_maxMag_le d s h0
          omega
  obtain ⟨hHoldsSum, hAbsSum⟩ := hSum slopes deltas edgeDiffs hLenSlopes hLenEdges hEdges
  have hOpBand : (⟨-eta, eta⟩ : SlopeInterval19).Holds opDisc :=
    (iabs_le_iff opDisc eta).mp hOp
  refine ⟨slopeInterval_holds_add hOpBand hHoldsSum, ?_⟩
  have hadd := iabs_add_le opDisc (listSumInt edgeDiffs)
  omega

def reluInt19 (x : Int) : Int :=
  if 0 ≤ x then x else 0

def reluSlopeInterval19 (boxLo boxHi : Int) : SlopeInterval19 :=
  if boxHi ≤ 0 then ⟨0, 0⟩
  else if 0 ≤ boxLo then ⟨1, 1⟩
  else ⟨0, 1⟩

/-- Concrete soundness of `reluSlopeInterval19` across inactive, active, and kink-straddling tubes. -/
theorem relu_kink_slope_interval_sound19 (boxLo boxHi xTrue xCand : Int)
    (hTrue : boxLo ≤ xTrue ∧ xTrue ≤ boxHi)
    (hCand : boxLo ≤ xCand ∧ xCand ≤ boxHi) :
    (SlopeInterval19.scale (xTrue - xCand) (reluSlopeInterval19 boxLo boxHi)).Holds
      (reluInt19 xTrue - reluInt19 xCand) := by
  by_cases h1 : boxHi ≤ 0 <;>
  by_cases h2 : 0 ≤ boxLo <;>
  by_cases hd : 0 ≤ xTrue - xCand <;>
  by_cases ht : 0 ≤ xTrue <;>
  by_cases hc : 0 ≤ xCand <;>
  simp only [reluSlopeInterval19, reluInt19, SlopeInterval19.scale, SlopeInterval19.Holds,
    h1, h2, hd, ht, hc, ↓reduceIte] <;>
  omega

def reluPointDeriv19 (x : Int) : Int :=
  if 0 < x then 1 else 0

/-- **ReLU Single-Point Derivative Kink Counterexample**:
    At `xBase = -eps < 0` (`0 < eps`), single-point derivative `J = 0` predicts perturbation `0`
    under step `delta = 2 * eps` to `xPert = +eps > 0` across the kink at `0`, strictly
    underestimating true perturbation `eps > 0`; meanwhile `reluSlopeInterval19` soundly encloses it. -/
theorem relu_single_point_derivative_underestimates_kink (eps : Int) (hEps : 0 < eps) :
    let xBase := -eps
    let xPert := eps
    xBase < 0 ∧
    0 < xPert ∧
    reluPointDeriv19 xBase = 0 ∧
    reluPointDeriv19 xBase * (xPert - xBase) = 0 ∧
    reluInt19 xPert - reluInt19 xBase = eps ∧
    reluPointDeriv19 xBase * (xPert - xBase) < reluInt19 xPert - reluInt19 xBase ∧
    (SlopeInterval19.scale (xPert - xBase) (reluSlopeInterval19 xBase xPert)).Holds
      (reluInt19 xPert - reluInt19 xBase) := by
  dsimp only
  have hnb : ¬ (0 < -eps) := by omega
  have hpb : 0 ≤ eps := by omega
  have hnn : ¬ (0 ≤ -eps) := by omega
  refine ⟨by omega, hEps, ?_, ?_, ?_, ?_, ?_⟩
  · unfold reluPointDeriv19
    exact if_neg hnb
  · unfold reluPointDeriv19
    rw [if_neg hnb, Int.zero_mul]
  · unfold reluInt19
    rw [if_pos hpb, if_neg hnn]
    omega
  · unfold reluPointDeriv19 reluInt19
    rw [if_neg hnb, if_pos hpb, if_neg hnn, Int.zero_mul]
    omega
  · exact relu_kink_slope_interval_sound19 (-eps) eps eps (-eps)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

/-- 4-node reconvergent ReLU diamond `v0 -> (ReLU(v0), v0) -> v1 - v2`. -/
def kinkDiamondDAG19 : MultiDAG19 :=
  [ { parents := [], op := .inputSlot 0, domainBox := [], localDef := 0, jacobian := [], hessian2 := 0 },
    { parents := [0], op := .pwlUnary 1 0 [(0, 1)], domainBox := [], localDef := 0, jacobian := [1], hessian2 := 0 },
    { parents := [0], op := .affineDot 1 0 [1], domainBox := [], localDef := 0, jacobian := [1], hessian2 := 0 },
    { parents := [1, 2], op := .affineDot 1 0 [1, -1], domainBox := [], localDef := 0, jacobian := [1, -1], hessian2 := 0 } ]

/-- **Kink-Straddling Reconvergent Diamond Theorem**:
    On `v0 -> (ReLU(v0), v0) -> h1 = v1 - v2` with `x*_0 = -1` and `x~_0 = +1` (`|delta_0| = 2`):
    - Online single-point Jacobian at `+1` gives `S_point = 1 - 1 = 0` (false zero error bound);
    - True output error is `|0 - 1| = 1 > 0`, refuting single-point cancellation across a kink;
    - Propagating `SlopeInterval19` gives `[0, 1] + [-1, -1] = [-1, 0]` (`maxMag = 1`), yielding
      sound bound `1 * 2 = 2 >= 1`, while collapsing to `[1, 1] + [-1, -1] = [0, 0]` (`maxMag = 0`)
      on non-kink active tubes `[1, 5]`. -/
theorem kink_straddling_diamond_breaks_point_cancellation :
    let trueOut := (evalMulti19 kinkDiamondDAG19 [-1])[3]?
    let candOut := (evalMulti19 kinkDiamondDAG19 [1])[3]?
    let pointSensAtPlusOne : Int := 1 - 1
    let kinkSlopeSum := SlopeInterval19.add (reluSlopeInterval19 (-1) 1) (SlopeInterval19.point (-1))
    let activeSlopeSum := SlopeInterval19.add (reluSlopeInterval19 1 5) (SlopeInterval19.point (-1))
    IsTopologicalDAG19 kinkDiamondDAG19 = true ∧
    trueOut = some 1 ∧
    candOut = some 0 ∧
    pointSensAtPlusOne = 0 ∧
    pointSensAtPlusOne * iabs ((-1) - 1) < iabs (1 - 0) ∧
    kinkSlopeSum = ⟨-1, 0⟩ ∧
    iabs (1 - 0) ≤ kinkSlopeSum.maxMag * iabs ((-1) - 1) ∧
    activeSlopeSum = ⟨0, 0⟩ ∧
    activeSlopeSum.maxMag = 0 := by
  decide

/-! ## 3. `O(|V| + |E|)` Topological DP Sensitivity = Path-Sum Equivalence
    and Shared-Ancestor Error Correlation (Positive Cancellation & Negative Variance Doubling) -/

/-- Explicit directed port-edge step `(src -> dst)` on incoming port `port` with edge Jacobian `jac`. -/
structure PortStep19 where
  src  : Nat
  dst  : Nat
  port : Nat
  jac  : Int
  deriving DecidableEq

def mkPortSteps19 (v : Nat) : Nat → List Nat → List Int → List PortStep19
  | _, [], _ => []
  | _, _, [] => []
  | pIdx, u :: us, j :: js => ⟨u, v, pIdx, j⟩ :: mkPortSteps19 v (pIdx + 1) us js

def nodePortSteps19 (v : Nat) (node : MultiNode19) : List PortStep19 :=
  mkPortSteps19 v 0 node.parents node.jacobian

def pathJacProd19 : List PortStep19 → Int
  | [] => 1
  | e :: es => e.jac * pathJacProd19 es

private theorem mem_mkPortSteps19_parents (v : Nat) :
    ∀ (pIdx : Nat) (ps : List Nat) (js : List Int) (e : PortStep19),
      e ∈ mkPortSteps19 v pIdx ps js → e.src ∈ ps ∧ e.dst = v := by
  intro pIdx ps
  induction ps generalizing pIdx with
  | nil =>
    intro _ _ hmem
    simp [mkPortSteps19] at hmem
  | cons _ us ih =>
    intro js e hmem
    cases js with
    | nil => simp [mkPortSteps19] at hmem
    | cons _ jsTail =>
      simp only [mkPortSteps19] at hmem
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact ⟨List.mem_cons_self, rfl⟩
      · obtain ⟨h1, h2⟩ := ih (pIdx + 1) jsTail e htail
        exact ⟨List.mem_cons_of_mem _ h1, h2⟩

/-- Specification-only enumeration of all directed paths `src ~> dst` in `g`
    (used solely to state the mathematical path-sum specification `pathSum19`;
    forward topological DP never calls this, and concrete `Array`-backed `dpSensitivityArray19`
    below runs in `O(|V| + |E|)` array operations!). -/
def enumValidPathsAux19 (g : MultiDAG19) (src : Nat) : Nat → Nat → List (List PortStep19)
  | 0, _ => []
  | fuel + 1, dst =>
    if dst = src then
      if dst < g.length then [[]] else []
    else
      match g[dst]? with
      | none => []
      | some node =>
        (nodePortSteps19 dst node).flatMap
          (fun e => (enumValidPathsAux19 g src fuel e.src).map (fun p => e :: p))

def enumValidPaths19 (g : MultiDAG19) (src dst : Nat) : List (List PortStep19) :=
  enumValidPathsAux19 g src (dst + 1) dst

/-- Mathematical path-sum sensitivity `sum_{pi : src ~> dst} prod_{e in pi} J_e`. -/
def pathSum19 (g : MultiDAG19) (src dst : Nat) : Int :=
  listSumInt ((enumValidPaths19 g src dst).map pathJacProd19)

private theorem enumValidPathsAux19_stable (g : MultiDAG19) (hTopo : IsTopologicalDAG19 g = true)
    (src : Nat) :
    ∀ (dst f1 f2 : Nat), dst < f1 → dst < f2 →
      enumValidPathsAux19 g src f1 dst = enumValidPathsAux19 g src f2 dst := by
  have hwf := (isTopologicalDAG19_iff g).mp hTopo
  intro dst
  refine Nat.strongRecOn (motive := fun w =>
    ∀ f1 f2, w < f1 → w < f2 →
      enumValidPathsAux19 g src f1 w = enumValidPathsAux19 g src f2 w) dst ?_
  intro w ih f1 f2 hf1 hf2
  cases f1 with
  | zero => omega
  | succ f1' =>
    cases f2 with
    | zero => omega
    | succ f2' =>
      unfold enumValidPathsAux19
      by_cases heq : w = src
      · simp [heq]
      · simp only [heq, ↓reduceIte]
        cases hw : g[w]? with
        | none => rfl
        | some node =>
          dsimp only
          apply list_eq_flatMap_of_pointwise
          intro e he
          have hpar : e.src ∈ node.parents := (mem_mkPortSteps19_parents w 0 _ _ e he).1
          have hlt : e.src < w := hwf w node hw e.src hpar
          rw [ih e.src hlt f1' f2' (by omega) (by omega)]

/-- Small-step `List` reference step for `O(|V| + |E|)` edge-level forward topological DP:
    visits each incoming parent edge `(u, j)` of node `v` once (`List` tail-append serves strictly
    as small-step inductive specification; concrete `O(|V| + |E|)` `Array` execution is provided by
    `dpSensitivityArray19` / `dpSensitivityFast19` below). -/
def evalEdgeDP19 (dpTable : List Int) : List (Nat × Int) → Int
  | [] => 0
  | (u, j) :: rest => j * (dpTable[u]?).getD 0 + evalEdgeDP19 dpTable rest

def evalEdgeFn19 (f : Nat → Int) : List (Nat × Int) → Int
  | [] => 0
  | (u, j) :: rest => j * f u + evalEdgeFn19 f rest

def dpSensStep19 (src : Nat) (dpTable : List Int) (node : MultiNode19) : List Int :=
  let v := dpTable.length
  let sVal := if v = src then 1 else evalEdgeDP19 dpTable (nodeEdges19 node)
  dpTable ++ [sVal]

def dpSensLoop19 (src : Nat) : MultiDAG19 → List Int → List Int
  | [], dpTable => dpTable
  | node :: rest, dpTable => dpSensLoop19 src rest (dpSensStep19 src dpTable node)

/-- Full single-source topological DP sensitivity reference table (paired with `Array`-backed
    `dpSensitivityArray19` below for concrete `O(|V| + |E|)` random-access execution). -/
def dpSensitivityTable19 (g : MultiDAG19) (src : Nat) : List Int :=
  dpSensLoop19 src g []

/-- Small-step `List` inductive reference specification of topological DP sensitivity `S_{dst <- src}`
    (proven equal to `O(|V| + |E|)` `Array`-backed `dpSensitivityFast19 g src dst` below). -/
def dpSensitivity19 (g : MultiDAG19) (src dst : Nat) : Int :=
  ((dpSensitivityTable19 g src)[dst]?).getD 0

/-- Abstract recurrence edge-visit counter for single-source topological DP. -/
def totalWeightedEdges19 (g : MultiDAG19) : Nat :=
  listSumNat (g.map (fun node => (nodeEdges19 node).length))

def totalParentEdges19 (g : MultiDAG19) : Nat :=
  listSumNat (g.map (fun node => node.parents.length))

def dpSensWorkLoop19 (src : Nat) : MultiDAG19 → List Int → Nat → List Int × Nat
  | [], dpTable, work => (dpTable, work)
  | node :: rest, dpTable, work =>
    let stepCost := 1 + (nodeEdges19 node).length
    dpSensWorkLoop19 src rest (dpSensStep19 src dpTable node) (work + stepCost)

def dpSensWithWork19 (g : MultiDAG19) (src : Nat) : List Int × Nat :=
  dpSensWorkLoop19 src g [] 0

private theorem zipEdges19_length_le (ps : List Nat) :
    ∀ (js : List Int), (zipEdges19 ps js).length ≤ ps.length := by
  induction ps with
  | nil =>
    intro _
    simp [zipEdges19]
  | cons _ ps ih =>
    intro js
    cases js with
    | nil => simp [zipEdges19]
    | cons _ js =>
      simp only [zipEdges19, List.length_cons]
      have h := ih js
      omega

private theorem totalWeightedEdges19_le_parents (g : MultiDAG19) :
    totalWeightedEdges19 g ≤ totalParentEdges19 g := by
  unfold totalWeightedEdges19 totalParentEdges19
  induction g with
  | nil => simp
  | cons node _ ih =>
    simp only [List.map_cons, listSumNat_cons]
    have h1 : (nodeEdges19 node).length ≤ node.parents.length :=
      zipEdges19_length_le node.parents node.jacobian
    omega

private theorem dpSensWorkLoop19_eq (src : Nat) (g : MultiDAG19) :
    ∀ (dpTable : List Int) (work : Nat),
      dpSensWorkLoop19 src g dpTable work =
        (dpSensLoop19 src g dpTable, work + g.length + totalWeightedEdges19 g) := by
  induction g with
  | nil =>
    intro dpTable work
    simp [dpSensWorkLoop19, dpSensLoop19, totalWeightedEdges19]
  | cons node _ ih =>
    intro dpTable work
    simp only [dpSensWorkLoop19, dpSensLoop19, ih, List.length_cons,
      totalWeightedEdges19, List.map_cons, listSumNat_cons]
    apply Prod.ext
    · rfl
    · omega

/-- Exact abstract recurrence edge-visit count `|V| + |E_weighted| <= |V| + |E|` of single-source
    forward topological DP (realized in `O(|V| + |E|)` concrete random-access operations by
    `Array`-backed `dpSensitivityArray19` below, whereas `List` tail-append & linear lookup
    incur `Theta(|V|^2 + |V|*|E|)` list-cell traversals). -/
theorem dpSensitivity_linear_edge_work19 (g : MultiDAG19) (src : Nat) :
    (dpSensWithWork19 g src).1 = dpSensitivityTable19 g src ∧
    (dpSensWithWork19 g src).2 = g.length + totalWeightedEdges19 g ∧
    (dpSensWithWork19 g src).2 ≤ g.length + totalParentEdges19 g := by
  unfold dpSensWithWork19 dpSensitivityTable19
  rw [dpSensWorkLoop19_eq]
  have hle := totalWeightedEdges19_le_parents g
  refine ⟨rfl, by omega, by omega⟩

private theorem dpSensLoop19_length (src : Nat) (g : MultiDAG19) (acc : List Int) :
    (dpSensLoop19 src g acc).length = acc.length + g.length := by
  induction g generalizing acc with
  | nil => simp [dpSensLoop19]
  | cons node _ ih =>
    simp only [dpSensLoop19, ih, dpSensStep19, List.length_append,
      List.length_cons, List.length_nil]
    omega

private theorem dpSensLoop19_prefix (src : Nat) (g : MultiDAG19) (acc : List Int)
    {i : Nat} (hi : i < acc.length) :
    (dpSensLoop19 src g acc)[i]? = acc[i]? := by
  induction g generalizing acc with
  | nil => rfl
  | cons node _ ih =>
    simp only [dpSensLoop19]
    have hstep : i < (dpSensStep19 src acc node).length := by
      simp only [dpSensStep19, List.length_append, List.length_cons, List.length_nil]
      omega
    rw [ih (dpSensStep19 src acc node) hstep]
    unfold dpSensStep19
    exact getElem?_append_left acc _ hi

private theorem mem_zipEdges19_fst {ps : List Nat} {js : List Int} {u : Nat} {j : Int}
    (h : (u, j) ∈ zipEdges19 ps js) : u ∈ ps := by
  induction ps generalizing js with
  | nil => simp [zipEdges19] at h
  | cons _ _ ih =>
    cases js with
    | nil => simp [zipEdges19] at h
    | cons _ _ =>
      simp only [zipEdges19] at h
      rcases List.mem_cons.mp h with heq | htail
      · cases heq
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih htail)

private theorem evalEdgeDP19_eq_fn (tbl : List Int) (f : Nat → Int) (edges : List (Nat × Int))
    (hEq : ∀ u j, (u, j) ∈ edges → (tbl[u]?).getD 0 = f u) :
    evalEdgeDP19 tbl edges = evalEdgeFn19 f edges := by
  induction edges with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨u, j⟩
    simp only [evalEdgeDP19, evalEdgeFn19]
    rw [hEq u j List.mem_cons_self,
      ih (fun u' j' hm => hEq u' j' (List.mem_cons_of_mem _ hm))]

private theorem evalEdgeFn19_congr (f1 f2 : Nat → Int) (edges : List (Nat × Int))
    (hEq : ∀ u j, (u, j) ∈ edges → f1 u = f2 u) :
    evalEdgeFn19 f1 edges = evalEdgeFn19 f2 edges := by
  induction edges with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨u, j⟩
    simp only [evalEdgeFn19]
    rw [hEq u j List.mem_cons_self,
      ih (fun u' j' hm => hEq u' j' (List.mem_cons_of_mem _ hm))]

private theorem dpSensLoop19_at_step (src : Nat) (g : MultiDAG19) :
    ∀ (acc : List Int) (k : Nat) (node : MultiNode19),
      g[k]? = some node →
      (∀ p ∈ node.parents, p < acc.length + k) →
      (dpSensLoop19 src g acc)[acc.length + k]? =
        some (if acc.length + k = src then 1
              else evalEdgeFn19 (fun u => ((dpSensLoop19 src g acc)[u]?).getD 0) (nodeEdges19 node)) := by
  induction g with
  | nil =>
    intro _ k _ hk _
    cases k <;> contradiction
  | cons hd tl ih =>
    intro acc k node hk hpar
    cases k with
    | zero =>
      have heq : hd = node := Option.some.inj hk
      subst heq
      have hpar0 : ∀ p ∈ hd.parents, p < acc.length := by
        intro p hp
        have h := hpar p hp
        omega
      rw [show acc.length + 0 = acc.length by omega]
      simp only [dpSensLoop19]
      have hlenStep : acc.length < (dpSensStep19 src acc hd).length := by
        simp only [dpSensStep19, List.length_append, List.length_cons, List.length_nil]
        omega
      rw [dpSensLoop19_prefix src tl (dpSensStep19 src acc hd) hlenStep]
      have hat : (dpSensStep19 src acc hd)[acc.length]? =
          some (if acc.length = src then 1 else evalEdgeDP19 acc (nodeEdges19 hd)) := by
        unfold dpSensStep19
        exact getElem?_append_at acc _ []
      rw [hat]
      apply congrArg some
      by_cases hsrc : acc.length = src
      · simp [hsrc]
      · simp only [hsrc, ↓reduceIte]
        apply evalEdgeDP19_eq_fn
        intro u j huj
        have huPar : u ∈ hd.parents := mem_zipEdges19_fst huj
        have huLt : u < acc.length := hpar0 u huPar
        have huStep : u < (dpSensStep19 src acc hd).length := by omega
        rw [dpSensLoop19_prefix src tl (dpSensStep19 src acc hd) huStep]
        unfold dpSensStep19
        rw [getElem?_append_left acc _ huLt]
    | succ kNext =>
      simp only [dpSensLoop19]
      have hlenEq : (dpSensStep19 src acc hd).length + kNext = acc.length + (kNext + 1) := by
        simp only [dpSensStep19, List.length_append, List.length_cons, List.length_nil]
        omega
      rw [← hlenEq]
      apply ih (dpSensStep19 src acc hd) kNext node hk
      intro p hp
      rw [hlenEq]
      exact hpar p hp

private theorem dpSensitivity19_at_node (g : MultiDAG19) (src : Nat)
    (hTopo : IsTopologicalDAG19 g = true) {v : Nat} {node : MultiNode19}
    (hv : g[v]? = some node) :
    dpSensitivity19 g src v =
      (if v = src then 1 else evalEdgeFn19 (dpSensitivity19 g src) (nodeEdges19 node)) := by
  have hwf := (isTopologicalDAG19_iff g).mp hTopo
  unfold dpSensitivity19 dpSensitivityTable19
  have hstep := dpSensLoop19_at_step src g [] v node hv (by
    intro p hp
    simp only [List.length_nil, Nat.zero_add]
    exact hwf v node hv p hp)
  simp only [List.length_nil, Nat.zero_add] at hstep
  rw [hstep]
  rfl

private theorem listSumInt_flatMap_map {α β : Type} (xs : List α)
    (k : α → List β) (f : β → Int) :
    listSumInt ((xs.flatMap k).map f) =
      listSumInt (xs.map (fun x => listSumInt ((k x).map f))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, map_append_local, listSumInt_append,
      List.map_cons, listSumInt_cons, ih]

private theorem listSumInt_map_cons_pathJac (e : PortStep19) (ps : List (List PortStep19)) :
    listSumInt ((ps.map (fun p => e :: p)).map pathJacProd19) =
      e.jac * listSumInt (ps.map pathJacProd19) := by
  induction ps with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.map_cons, listSumInt_cons, pathJacProd19, ih, Int.mul_add]

private theorem portSteps_sum_eq_evalEdgeFn19 (f : Nat → Int) (v : Nat) :
    ∀ (pIdx : Nat) (ps : List Nat) (js : List Int),
      listSumInt ((mkPortSteps19 v pIdx ps js).map (fun e => e.jac * f e.src)) =
        evalEdgeFn19 f (zipEdges19 ps js) := by
  intro pIdx ps
  induction ps generalizing pIdx with
  | nil =>
    intro _
    rfl
  | cons _ _ ih =>
    intro js
    cases js with
    | nil => rfl
    | cons _ jsTail =>
      simp only [mkPortSteps19, zipEdges19, List.map_cons, listSumInt_cons,
        evalEdgeFn19, ih (pIdx + 1) jsTail]

/-- **Topological DP Sensitivity = Path-Sum Equivalence Theorem**:
    For every topological `MultiDAG19` `g` and every node pair `(src, dst)`,
    forward topological DP `dpSensitivity19 g src dst` (realized in `O(|V| + |E|)` concrete
    array operations by `dpSensitivityArray19` / `dpSensitivityFast19` below with zero path enumeration)
    equals `pathSum19 g src dst` (sum of edge-Jacobian products over all directed paths `src ~> dst`). -/
theorem dpSensitivity_eq_pathSum (g : MultiDAG19)
    (hTopo : IsTopologicalDAG19 g = true) (src dst : Nat) :
    dpSensitivity19 g src dst = pathSum19 g src dst := by
  have hwf := (isTopologicalDAG19_iff g).mp hTopo
  refine Nat.strongRecOn (motive := fun w => dpSensitivity19 g src w = pathSum19 g src w) dst ?_
  intro w ih
  by_cases hEq : w = src
  · subst hEq
    by_cases hLt : w < g.length
    · obtain ⟨node, hw⟩ := getElem?_lt_some g hLt
      rw [dpSensitivity19_at_node g w hTopo hw]
      simp [pathSum19, enumValidPaths19, enumValidPathsAux19, hLt, pathJacProd19]
    · have hLe : g.length ≤ w := by omega
      have hTblLe : (dpSensitivityTable19 g w).length ≤ w := by
        unfold dpSensitivityTable19
        rw [dpSensLoop19_length, List.length_nil]
        omega
      unfold dpSensitivity19
      rw [getElem?_none_of_le _ hTblLe]
      simp [pathSum19, enumValidPaths19, enumValidPathsAux19, hLt]
  · cases hw : g[w]? with
    | none =>
      have hLe : g.length ≤ w := by
        by_cases hLt : w < g.length
        · obtain ⟨_, hsome⟩ := getElem?_lt_some g hLt
          rw [hw] at hsome
          contradiction
        · omega
      have hTblLe : (dpSensitivityTable19 g src).length ≤ w := by
        unfold dpSensitivityTable19
        rw [dpSensLoop19_length, List.length_nil]
        omega
      unfold dpSensitivity19
      rw [getElem?_none_of_le _ hTblLe]
      simp [pathSum19, enumValidPaths19, enumValidPathsAux19, hEq, hw]
    | some node =>
      rw [dpSensitivity19_at_node g src hTopo hw]
      simp only [hEq, ↓reduceIte]
      unfold pathSum19 enumValidPaths19
      conv =>
        rhs
        unfold enumValidPathsAux19
      simp only [hEq, ↓reduceIte, hw]
      have hrew :
          (nodePortSteps19 w node).flatMap
            (fun e => (enumValidPathsAux19 g src w e.src).map (fun p => e :: p)) =
          (nodePortSteps19 w node).flatMap
            (fun e => (enumValidPaths19 g src e.src).map (fun p => e :: p)) := by
        apply list_eq_flatMap_of_pointwise
        intro e he
        have hpar : e.src ∈ node.parents := (mem_mkPortSteps19_parents w 0 _ _ e he).1
        have hlt : e.src < w := hwf w node hw e.src hpar
        unfold enumValidPaths19
        rw [enumValidPathsAux19_stable g hTopo src e.src w (e.src + 1) hlt (by omega)]
      rw [hrew, listSumInt_flatMap_map]
      have hmap :
          (nodePortSteps19 w node).map
            (fun x => listSumInt (((enumValidPaths19 g src x.src).map (fun p => x :: p)).map pathJacProd19)) =
          (nodePortSteps19 w node).map (fun e => e.jac * pathSum19 g src e.src) := by
        apply list_eq_map_of_pointwise
        intro e _
        rw [listSumInt_map_cons_pathJac]
        rfl
      rw [hmap]
      unfold nodePortSteps19
      rw [portSteps_sum_eq_evalEdgeFn19 (pathSum19 g src) w 0 node.parents node.jacobian]
      unfold nodeEdges19
      apply evalEdgeFn19_congr
      intro u j huj
      have huPar : u ∈ node.parents := mem_zipEdges19_fst huj
      have huLt : u < w := hwf w node hw u huPar
      exact ih u huLt

/-- Concrete `O(1)` random-access `Array` edge-accumulation step for forward sensitivity DP. -/
def evalEdgeDPArray19 (dpArr : Array Int) : List (Nat × Int) → Int
  | [] => 0
  | (u, j) :: rest =>
    let su := match dpArr[u]? with | some s => s | none => 0
    j * su + evalEdgeDPArray19 dpArr rest

def dpSensStepArray19 (src : Nat) (dpArr : Array Int) (node : MultiNode19) : Array Int :=
  let v := dpArr.size
  let sVal := if v = src then 1 else evalEdgeDPArray19 dpArr (nodeEdges19 node)
  dpArr.push sVal

def dpSensLoopArray19 (src : Nat) : MultiDAG19 → Array Int → Array Int
  | [], dpArr => dpArr
  | node :: rest, dpArr => dpSensLoopArray19 src rest (dpSensStepArray19 src dpArr node)

/-- Concrete `Array`-backed `O(|V| + |E|)` forward topological sensitivity DP table:
    uses `O(1)` `dpArr[u]?` reads and amortized `O(1)` `Array.push` writes with zero `List` copying. -/
def dpSensitivityArray19 (g : MultiDAG19) (src : Nat) : Array Int :=
  dpSensLoopArray19 src g #[]

/-- Concrete `Array`-backed `O(|V| + |E|)` single-pair sensitivity query `S_{dst <- src}`. -/
def dpSensitivityFast19 (g : MultiDAG19) (src dst : Nat) : Int :=
  match (dpSensitivityArray19 g src)[dst]? with
  | some s => s
  | none => 0

private theorem array_getElem?_eq_toList_local {α : Type} (arr : Array α) (i : Nat) :
    arr[i]? = arr.toList[i]? := by
  simp

private theorem array_push_toList_local {α : Type} (arr : Array α) (v : α) :
    (arr.push v).toList = arr.toList ++ [v] := by
  simp

private theorem array_size_eq_toList_length_local {α : Type} (arr : Array α) :
    arr.size = arr.toList.length := by
  simp

private theorem match_opt_zero_eq_getD_local (o : Option Int) :
    (match o with | some s => s | none => 0) = o.getD 0 := by
  cases o <;> rfl

private theorem evalEdgeDPArray19_eq_toList (dpArr : Array Int) (edges : List (Nat × Int)) :
    evalEdgeDPArray19 dpArr edges = evalEdgeDP19 dpArr.toList edges := by
  induction edges with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨u, j⟩
    simp only [evalEdgeDPArray19, evalEdgeDP19, ih,
      match_opt_zero_eq_getD_local, array_getElem?_eq_toList_local]

private theorem dpSensStepArray19_toList (src : Nat) (dpArr : Array Int) (node : MultiNode19) :
    (dpSensStepArray19 src dpArr node).toList = dpSensStep19 src dpArr.toList node := by
  unfold dpSensStepArray19 dpSensStep19
  rw [array_push_toList_local, array_size_eq_toList_length_local, evalEdgeDPArray19_eq_toList]

private theorem dpSensLoopArray19_toList (src : Nat) (g : MultiDAG19) (dpArr : Array Int) :
    (dpSensLoopArray19 src g dpArr).toList = dpSensLoop19 src g dpArr.toList := by
  induction g generalizing dpArr with
  | nil => rfl
  | cons node rest ih =>
    simp only [dpSensLoopArray19, dpSensLoop19]
    rw [ih (dpSensStepArray19 src dpArr node), dpSensStepArray19_toList]

/-- **Concrete `Array`-Backed `O(|V| + |E|)` DP Sensitivity Equivalence to `List` Spec & `pathSum19`**:
    `(dpSensitivityArray19 g src).toList` equals `dpSensitivityTable19 g src` identically, and
    `dpSensitivityFast19 g src dst` equals `pathSum19 g src dst` on every topological `MultiDAG19`. -/
theorem dpSensitivityArray19_eq_table_and_pathSum (g : MultiDAG19)
    (hTopo : IsTopologicalDAG19 g = true) (src dst : Nat) :
    (dpSensitivityArray19 g src).toList = dpSensitivityTable19 g src ∧
    dpSensitivityFast19 g src dst = dpSensitivity19 g src dst ∧
    dpSensitivityFast19 g src dst = pathSum19 g src dst := by
  have hTbl : (dpSensitivityArray19 g src).toList = dpSensitivityTable19 g src := by
    unfold dpSensitivityArray19 dpSensitivityTable19
    rw [dpSensLoopArray19_toList]
  have hFast : dpSensitivityFast19 g src dst = dpSensitivity19 g src dst := by
    unfold dpSensitivityFast19 dpSensitivity19
    rw [match_opt_zero_eq_getD_local, array_getElem?_eq_toList_local, hTbl]
  refine ⟨hTbl, hFast, ?_⟩
  rw [hFast]
  exact dpSensitivity_eq_pathSum g hTopo src dst

/-- `k`-stage chained diamond ladder (`|V| = 3*k + 1`, `|E| = 4*k`):
    has `2^k` directed paths from `0` to `3*k`, yet `dpSensitivityTable19` runs in `7*k + 1` steps. -/
def diamondLadder19 : Nat → MultiDAG19
  | 0 =>
    [ { parents := [], op := .inputSlot 0, domainBox := [], localDef := 0, jacobian := [], hessian2 := 0 } ]
  | k + 1 =>
    let hub := 3 * k
    diamondLadder19 k ++
    [ { parents := [hub], op := .affineDot 1 0 [1], domainBox := [], localDef := 0, jacobian := [1], hessian2 := 0 },
      { parents := [hub], op := .affineDot 1 0 [1], domainBox := [], localDef := 0, jacobian := [1], hessian2 := 0 },
      { parents := [hub + 1, hub + 2], op := .affineDot 1 0 [1, 1], domainBox := [], localDef := 0,
        jacobian := [1, 1], hessian2 := 0 } ]

private theorem diamondLadder19_length (k : Nat) :
    (diamondLadder19 k).length = 3 * k + 1 := by
  induction k with
  | zero => rfl
  | succ _ ih =>
    simp only [diamondLadder19, List.length_append, ih, List.length_cons, List.length_nil]
    omega

private theorem diamondLadder19_edges (k : Nat) :
    totalParentEdges19 (diamondLadder19 k) = 4 * k := by
  induction k with
  | zero => rfl
  | succ _ ih =>
    unfold diamondLadder19
    unfold totalParentEdges19 at ih ⊢
    rw [map_append_local, listSumNat_append, ih]
    dsimp only [List.map]
    simp only [List.length_cons, List.length_nil, listSumNat_cons, listSumNat_nil]
    omega

private theorem isTopoFrom19_append_local (base : Nat) (g1 g2 : MultiDAG19) :
    isTopoFrom19 base (g1 ++ g2) =
      (isTopoFrom19 base g1 && isTopoFrom19 (base + g1.length) g2) := by
  induction g1 generalizing base with
  | nil => simp [isTopoFrom19]
  | cons node rest ih =>
    simp only [List.cons_append, List.length_cons, isTopoFrom19, ih (base + 1)]
    rw [show base + (rest.length + 1) = base + 1 + rest.length by omega]
    cases node.parents.all (fun p => decide (p < base)) <;> simp

private theorem diamondLadder19_isTopo (k : Nat) :
    IsTopologicalDAG19 (diamondLadder19 k) = true := by
  induction k with
  | zero => rfl
  | succ _ ih =>
    unfold IsTopologicalDAG19 at ih ⊢
    simp only [diamondLadder19, isTopoFrom19_append_local, ih, diamondLadder19_length,
      Nat.zero_add, Bool.true_and]
    simp [isTopoFrom19, decide_eq_true_eq]
    omega

private theorem dpSensLoop19_append (src : Nat) (g1 g2 : MultiDAG19) (acc : List Int) :
    dpSensLoop19 src (g1 ++ g2) acc = dpSensLoop19 src g2 (dpSensLoop19 src g1 acc) := by
  induction g1 generalizing acc with
  | nil => rfl
  | cons node _ ih =>
    simp only [List.cons_append, dpSensLoop19]
    exact ih (dpSensStep19 src acc node)

private theorem diamondLadder19_dp_pow (k : Nat) :
    dpSensitivity19 (diamondLadder19 k) 0 (3 * k) = ((2 ^ k : Nat) : Int) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold dpSensitivity19 dpSensitivityTable19 at ih ⊢
    simp only [diamondLadder19]
    rw [dpSensLoop19_append]
    have hlen : (dpSensLoop19 0 (diamondLadder19 k) []).length = 3 * k + 1 := by
      rw [dpSensLoop19_length, diamondLadder19_length, List.length_nil]
      omega
    have hhub : ((dpSensLoop19 0 (diamondLadder19 k) [])[3 * k]?).getD 0 = ((2 ^ k : Nat) : Int) := ih
    generalize dpSensLoop19 0 (diamondLadder19 k) [] = tbl at hlen hhub ⊢
    simp only [dpSensLoop19, dpSensStep19, hlen]
    have h1 : ¬ (3 * k + 1 = 0) := by omega
    have h2 : ¬ (3 * k + 1 + 1 = 0) := by omega
    have h3 : ¬ (3 * k + 1 + 1 + 1 = 0) := by omega
    simp only [List.length_append, List.length_cons, List.length_nil, hlen,
      h1, h2, h3, ↓reduceIte, nodeEdges19, zipEdges19, evalEdgeDP19]
    have hp0 : (tbl ++ [1 * (tbl[3 * k]?).getD 0 + 0])[3 * k]? = tbl[3 * k]? :=
      getElem?_append_left tbl _ (by omega)
    rw [hp0, hhub]
    generalize hvA : (1 * ((2 ^ k : Nat) : Int) + 0 : Int) = vA
    have hpA1 : ((tbl ++ [vA]) ++ [vA])[3 * k + 1]? = some vA := by
      rw [getElem?_append_left (tbl ++ [vA]) _
        (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]; omega)]
      have h := getElem?_append_at tbl vA []
      simpa only [hlen] using h
    have hpA2 : ((tbl ++ [vA]) ++ [vA])[3 * k + 2]? = some vA := by
      have h := getElem?_append_at (tbl ++ [vA]) vA []
      have hl : (tbl ++ [vA]).length = 3 * k + 2 := by
        simp only [List.length_append, List.length_cons, List.length_nil, hlen]
      simpa only [hl] using h
    have hpEnd : (((tbl ++ [vA]) ++ [vA]) ++
        [1 * (((tbl ++ [vA]) ++ [vA])[3 * k + 1]?).getD 0 +
          (1 * (((tbl ++ [vA]) ++ [vA])[3 * k + 2]?).getD 0 + 0)])[3 * (k + 1)]? =
        some (1 * (((tbl ++ [vA]) ++ [vA])[3 * k + 1]?).getD 0 +
          (1 * (((tbl ++ [vA]) ++ [vA])[3 * k + 2]?).getD 0 + 0)) := by
      have h := getElem?_append_at ((tbl ++ [vA]) ++ [vA])
        (1 * (((tbl ++ [vA]) ++ [vA])[3 * k + 1]?).getD 0 +
          (1 * (((tbl ++ [vA]) ++ [vA])[3 * k + 2]?).getD 0 + 0)) []
      have hl : ((tbl ++ [vA]) ++ [vA]).length = 3 * (k + 1) := by
        simp only [List.length_append, List.length_cons, List.length_nil, hlen]
        omega
      simpa only [hl] using h
    rw [hpEnd, hpA1, hpA2, ← hvA]
    have hpow2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ]
      omega
    rw [hpow2]
    simp only [Option.getD_some]
    omega

/-- **Exponential Path-Count vs Linear `O(|V| + |E|)` DP Theorem**:
    On `diamondLadder19 k` (`3*k + 1` vertices, `4*k` edges, unit edge weights),
    `pathSum19` sums `2^k` unit paths while `dpSensWithWork19` executes `<= 7*k + 1` operations. -/
theorem diamond_ladder_exponential_paths_vs_linear_dp19 (k : Nat) :
    let g := diamondLadder19 k
    IsTopologicalDAG19 g = true ∧
    g.length = 3 * k + 1 ∧
    totalParentEdges19 g = 4 * k ∧
    pathSum19 g 0 (3 * k) = ((2 ^ k : Nat) : Int) ∧
    (dpSensWithWork19 g 0).2 ≤ 7 * k + 1 := by
  have hTopo := diamondLadder19_isTopo k
  have hLen := diamondLadder19_length k
  have hEdg := diamondLadder19_edges k
  have hDP := diamondLadder19_dp_pow k
  have hEq := dpSensitivity_eq_pathSum (diamondLadder19 k) hTopo 0 (3 * k)
  have hWork := (dpSensitivity_linear_edge_work19 (diamondLadder19 k) 0).2.2
  refine ⟨hTopo, hLen, hEdg, ?_, ?_⟩
  · rw [← hEq]
    exact hDP
  · omega

/-! ### Global Correlated Error Telescope & Shared-Ancestor Diamond Theorems -/

def sumRangeInt19 : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | m + 1, f => sumRangeInt19 m f + f m

private theorem dpSensitivity19_zero_of_lt (g : MultiDAG19)
    (hTopo : IsTopologicalDAG19 g = true) (src : Nat) :
    ∀ (w : Nat), w < src → dpSensitivity19 g src w = 0 := by
  have hwf := (isTopologicalDAG19_iff g).mp hTopo
  intro w
  refine Nat.strongRecOn (motive := fun z => z < src → dpSensitivity19 g src z = 0) w ?_
  intro z ih hzLt
  cases hz : g[z]? with
  | none =>
    have hLe : g.length ≤ z := by
      by_cases hLt : z < g.length
      · obtain ⟨_, hs⟩ := getElem?_lt_some g hLt
        rw [hz] at hs
        contradiction
      · omega
    have hTblLe : (dpSensitivityTable19 g src).length ≤ z := by
      unfold dpSensitivityTable19
      rw [dpSensLoop19_length, List.length_nil]
      omega
    unfold dpSensitivity19
    rw [getElem?_none_of_le _ hTblLe]
    rfl
  | some node =>
    rw [dpSensitivity19_at_node g src hTopo hz]
    have hne : ¬ (z = src) := by omega
    simp only [hne, ↓reduceIte]
    have hzero : evalEdgeFn19 (dpSensitivity19 g src) (nodeEdges19 node) =
        evalEdgeFn19 (fun _ => 0) (nodeEdges19 node) := by
      apply evalEdgeFn19_congr
      intro u j huj
      have huPar : u ∈ node.parents := mem_zipEdges19_fst huj
      have huLt : u < z := hwf z node hz u huPar
      exact ih u huLt (by omega)
    rw [hzero]
    induction (nodeEdges19 node) with
    | nil => rfl
    | cons hd _ ihE =>
      rcases hd with ⟨_, j⟩
      simp only [evalEdgeFn19, Int.mul_zero, Int.zero_add, ihE]

private theorem sumRangeInt19_trim_above (f : Nat → Int) (k : Nat) :
    ∀ (m : Nat), k ≤ m → (∀ u, k ≤ u → u < m → f u = 0) →
      sumRangeInt19 m f = sumRangeInt19 k f := by
  intro m
  induction m with
  | zero =>
    intro hk _
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | succ m ih =>
    intro hk hzero
    by_cases heq : k = m + 1
    · subst heq
      rfl
    · have hkm : k ≤ m := by omega
      simp only [sumRangeInt19]
      rw [hzero m hkm (by omega), Int.add_zero]
      exact ih hkm (fun u hu1 hu2 => hzero u hu1 (by omega))

private theorem sumRangeInt19_add (m : Nat) (f1 f2 : Nat → Int) :
    sumRangeInt19 m (fun u => f1 u + f2 u) = sumRangeInt19 m f1 + sumRangeInt19 m f2 := by
  induction m with
  | zero => rfl
  | succ _ ih =>
    simp only [sumRangeInt19, ih]
    omega

private theorem sumRangeInt19_mul_left (m : Nat) (c : Int) (f : Nat → Int) :
    sumRangeInt19 m (fun u => c * f u) = c * sumRangeInt19 m f := by
  induction m with
  | zero => simp [sumRangeInt19]
  | succ _ ih =>
    simp only [sumRangeInt19, ih, Int.mul_add]

private theorem evalEdgeFn19_sumRange_swap (m : Nat) (s : Nat → Nat → Int)
    (tau : Nat → Int) (edges : List (Nat × Int)) :
    evalEdgeFn19 (fun x => sumRangeInt19 m (fun u => s u x * tau u)) edges =
      sumRangeInt19 m (fun u => evalEdgeFn19 (s u) edges * tau u) := by
  induction edges with
  | nil =>
    simp only [evalEdgeFn19]
    induction m with
    | zero => rfl
    | succ _ ih =>
      unfold sumRangeInt19
      dsimp only
      rw [← ih, Int.zero_mul, Int.add_zero]
  | cons hd tl ih =>
    rcases hd with ⟨x, j⟩
    simp only [evalEdgeFn19, ih]
    rw [← sumRangeInt19_mul_left, ← sumRangeInt19_add]
    have hpt : ∀ u, j * (s u x * tau u) + evalEdgeFn19 (s u) tl * tau u =
        (j * s u x + evalEdgeFn19 (s u) tl) * tau u := by
      intro u
      rw [Int.add_mul, Int.mul_assoc]
    have hcongr : ∀ k (g1 g2 : Nat → Int), (∀ u < k, g1 u = g2 u) →
        sumRangeInt19 k g1 = sumRangeInt19 k g2 := by
      intro k
      induction k with
      | zero => intros; rfl
      | succ k ihK =>
        intro g1 g2 hfg
        simp only [sumRangeInt19, hfg k (by omega), ihK g1 g2 (fun u hu => hfg u (by omega))]
    exact hcongr m _ _ (fun u _ => hpt u)

/-- **Global Correlated Error Telescope Identity**:
    In any topological `MultiDAG19` `g`, if node perturbations `delta` satisfy
    `delta v = localTau v + sum_{(u, j) in edges(v)} j * delta u` at every node `v < g.length`,
    then `delta w = sum_{u < g.length} dpSensitivity19 g u w * localTau u` (capturing exact
    signed cross-path cancellation and amplification from every shared ancestor `u`). -/
theorem global_correlated_error_telescope19 (g : MultiDAG19)
    (hTopo : IsTopologicalDAG19 g = true)
    (delta localTau : Nat → Int)
    (hRec : ∀ v node, g[v]? = some node →
      delta v = localTau v + evalEdgeFn19 delta (nodeEdges19 node))
    (w : Nat) (hw : w < g.length) :
    delta w = sumRangeInt19 g.length (fun u => dpSensitivity19 g u w * localTau u) := by
  have hwf := (isTopologicalDAG19_iff g).mp hTopo
  have hPrefix : ∀ z, z < g.length →
      delta z = sumRangeInt19 (z + 1) (fun u => dpSensitivity19 g u z * localTau u) := by
    intro z
    refine Nat.strongRecOn (motive := fun q => q < g.length →
      delta q = sumRangeInt19 (q + 1) (fun u => dpSensitivity19 g u q * localTau u)) z ?_
    intro q ih hqLt
    obtain ⟨node, hqNode⟩ := getElem?_lt_some g hqLt
    rw [hRec q node hqNode]
    have hEdgeEq :
        evalEdgeFn19 delta (nodeEdges19 node) =
        evalEdgeFn19 (fun x => sumRangeInt19 q (fun u => dpSensitivity19 g u x * localTau u))
          (nodeEdges19 node) := by
      apply evalEdgeFn19_congr
      intro x j hxj
      have hxPar : x ∈ node.parents := mem_zipEdges19_fst hxj
      have hxLt : x < q := hwf q node hqNode x hxPar
      rw [ih x hxLt (by omega)]
      symm
      apply sumRangeInt19_trim_above _ (x + 1) q (by omega)
      intro u huLo _
      rw [dpSensitivity19_zero_of_lt g hTopo u x (by omega), Int.zero_mul]
    rw [hEdgeEq, evalEdgeFn19_sumRange_swap]
    have hCollapse :
        sumRangeInt19 q (fun u => evalEdgeFn19 (dpSensitivity19 g u) (nodeEdges19 node) * localTau u) =
        sumRangeInt19 q (fun u => dpSensitivity19 g u q * localTau u) := by
      have hcongr : ∀ k (g1 g2 : Nat → Int), (∀ u < k, g1 u = g2 u) →
          sumRangeInt19 k g1 = sumRangeInt19 k g2 := by
        intro k
        induction k with
        | zero => intros; rfl
        | succ k ihK =>
          intro g1 g2 hfg
          simp only [sumRangeInt19, hfg k (by omega), ihK g1 g2 (fun u hu => hfg u (by omega))]
      apply hcongr
      intro u huLt
      rw [dpSensitivity19_at_node g u hTopo hqNode]
      have hne : ¬ (q = u) := by omega
      simp [hne]
    rw [hCollapse]
    have hSelf : dpSensitivity19 g q q = 1 := by
      rw [dpSensitivity19_at_node g q hTopo hqNode]
      simp
    simp only [sumRangeInt19, hSelf, Int.one_mul]
    omega
  rw [hPrefix w hw]
  symm
  apply sumRangeInt19_trim_above _ (w + 1) g.length (by omega)
  intro u huLo _
  rw [dpSensitivity19_zero_of_lt g hTopo u w (by omega), Int.zero_mul]

/-- Correlated signed-sensitivity deterministic upper bound `|delta w| <= sum_u |S_{w <- u}| * tauBound(u)`. -/
theorem global_correlated_error_bound19 (g : MultiDAG19)
    (hTopo : IsTopologicalDAG19 g = true)
    (delta localTau tauBound : Nat → Int)
    (hRec : ∀ v node, g[v]? = some node →
      delta v = localTau v + evalEdgeFn19 delta (nodeEdges19 node))
    (hTau : ∀ u, u < g.length → iabs (localTau u) ≤ tauBound u)
    (w : Nat) (hw : w < g.length) :
    iabs (delta w) ≤ sumRangeInt19 g.length (fun u => iabs (dpSensitivity19 g u w) * tauBound u) := by
  rw [global_correlated_error_telescope19 g hTopo delta localTau hRec w hw]
  have hSumBound : ∀ m, m ≤ g.length →
      iabs (sumRangeInt19 m (fun u => dpSensitivity19 g u w * localTau u)) ≤
        sumRangeInt19 m (fun u => iabs (dpSensitivity19 g u w) * tauBound u) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [sumRangeInt19]
    | succ m ih =>
      intro hm
      simp only [sumRangeInt19]
      have hadd := iabs_add_le
        (sumRangeInt19 m (fun u => dpSensitivity19 g u w * localTau u))
        (dpSensitivity19 g m w * localTau m)
      rw [iabs_mul] at hadd
      have hmul := Int.mul_le_mul_of_nonneg_left (hTau m (by omega))
        (iabs_nonneg (dpSensitivity19 g m w))
      have hprev := ih (by omega)
      omega
  exact hSumBound g.length (Nat.le_refl _)

/-- **Hand-Calculable Diamond Constructive Cancellation Positive Theorem**:
    Shared parent perturbation `delta_0 = 5` splits along two branches of `canonicalDiamondDAG19 2 (-2)`
    with Jacobians `+2` and `-2` (`v3 = v1 + v2`):
    - Naive independent triangle bound gives `|+2|*5 + |-2|*5 = 20`;
    - Signed correlated DP sensitivity gives `S_{3 <- 0} = 2 + (-2) = 0`, certifying exact error `0`! -/
theorem diamond_constructive_cancellation_positive :
    let g := canonicalDiamondDAG19 2 (-2)
    let naiveTriangleBound : Int := iabs 2 * 5 + iabs (-2) * 5
    let signedDPSens := dpSensitivity19 g 0 3
    let correlatedBound := iabs signedDPSens * 5
    IsTopologicalDAG19 g = true ∧
    HasSharedReconvergence19 g = true ∧
    naiveTriangleBound = 20 ∧
    signedDPSens = 0 ∧
    pathSum19 g 0 3 = 0 ∧
    correlatedBound = 0 ∧
    (evalMulti19 g [5])[3]? = some 0 ∧
    (evalMulti19 g [0])[3]? = some 0 ∧
    correlatedBound < naiveTriangleBound := by
  decide

/-- **Hand-Calculable Diamond Correlated Amplification Negative Theorem**:
    Shared parent zero-mean perturbation `delta_0 in {-3, +3}` along two `+1` branches
    (`canonicalDiamondDAG19 1 1`) has:
    - Mean `( -3 + 3 ) = 0` and per-branch variance `((-3)^2 + 3^2) / 2 = 9`;
    - Naive independent-parent variance sum `9 + 9 = 18`;
    - True second moment `E[(delta_0 + delta_0)^2] = ((-6)^2 + 6^2) / 2 = 36 = 2 * 18 > 18`! -/
theorem diamond_correlated_amplification_negative :
    let g := canonicalDiamondDAG19 1 1
    let outNeg := ((evalMulti19 g [-3])[3]?).getD 0
    let outPos := ((evalMulti19 g [3])[3]?).getD 0
    let branchSecondMoment := ((-3 : Int) * (-3) + 3 * 3) / 2
    let naiveIndepVariance := branchSecondMoment + branchSecondMoment
    let trueSecondMoment   := (outNeg * outNeg + outPos * outPos) / 2
    IsTopologicalDAG19 g = true ∧
    (-3 : Int) + 3 = 0 ∧
    dpSensitivity19 g 0 3 = 2 ∧
    outNeg = -6 ∧
    outPos = 6 ∧
    branchSecondMoment = 9 ∧
    naiveIndepVariance = 18 ∧
    trueSecondMoment = 36 ∧
    trueSecondMoment = 2 * naiveIndepVariance ∧
    naiveIndepVariance < trueSecondMoment := by
  decide

/-- General `k`-branch shared-ancestor variance amplification (`k >= 2`, `sigmaSq > 0`):
    true correlated variance `k^2 * sigmaSq` is strictly `k` times naive independent `k * sigmaSq`. -/
theorem shared_fanout_k_variance_amplification19 (k sigmaSq : Nat)
    (hk : 2 ≤ k) (hSigma : 0 < sigmaSq) :
    let naiveIndepVar := k * sigmaSq
    let trueCorrelatedVar := (k * k) * sigmaSq
    trueCorrelatedVar = k * naiveIndepVar ∧ naiveIndepVar < trueCorrelatedVar := by
  dsimp only
  refine ⟨Nat.mul_assoc k k sigmaSq, ?_⟩
  have hpos : 0 < k * sigmaSq := by
    have hm : 2 * 1 ≤ k * sigmaSq := Nat.mul_le_mul hk hSigma
    omega
  have hle : 2 * (k * sigmaSq) ≤ k * (k * sigmaSq) :=
    Nat.mul_le_mul_right (k * sigmaSq) hk
  have hlt : k * sigmaSq < k * (k * sigmaSq) := by omega
  rw [← Nat.mul_assoc] at hlt
  exact hlt

/-! ## 4. Shared Certificates, Graph Relocation, Interval Refutation, Stability Margin & Local Proof Reuse -/

/-- Tight closed integer interval `[lo, hi]` for non-symmetric node value & tube certificates. -/
structure TightInterval19 where
  lo : Int
  hi : Int
  deriving DecidableEq

def TightInterval19.mem (iv : TightInterval19) (x : Int) : Prop :=
  iv.lo ≤ x ∧ x ≤ iv.hi

def TightInterval19.subset (a b : TightInterval19) : Prop :=
  b.lo ≤ a.lo ∧ a.hi ≤ b.hi

def TightInterval19.subsetBool (a b : TightInterval19) : Bool :=
  decide (b.lo ≤ a.lo ∧ a.hi ≤ b.hi)

def bandToInterval19 (center rad : Int) : TightInterval19 :=
  ⟨center - rad, center + rad⟩

/-! ### Descendant Cone Specification & Exact Zero-Recomputation Reuse Outside `Desc(U)` -/

/-- Small-step `List` inductive reference step for descendant-cone propagation (`List` tail-append
    specification; `Array.push` execution realizes `O(|V| + |E|)` traversal). -/
def descConeStep19 (editedSet : List Nat) (flags : List Bool) (node : MultiNode19) : List Bool :=
  let v := flags.length
  let dirty := decide (v ∈ editedSet) || node.parents.any (fun u => (flags[u]?).getD false)
  flags ++ [dirty]

def descConeLoop19 (editedSet : List Nat) : MultiDAG19 → List Bool → List Bool
  | [], flags => flags
  | node :: rest, flags => descConeLoop19 editedSet rest (descConeStep19 editedSet flags node)

def descConeFlags19 (g : MultiDAG19) (editedSet : List Nat) : List Bool :=
  descConeLoop19 editedSet g []

def inDescCone19 (g : MultiDAG19) (editedSet : List Nat) (v : Nat) : Bool :=
  ((descConeFlags19 g editedSet)[v]?).getD false

/-- Structural directed reachability `u ~> v` along `MultiNode19.parents`. -/
inductive DAGReach19 (g : MultiDAG19) : Nat → Nat → Prop where
  | refl {u : Nat} : u < g.length → DAGReach19 g u u
  | step {u p v : Nat} {node : MultiNode19} :
      g[v]? = some node → p ∈ node.parents → DAGReach19 g u p → DAGReach19 g u v

private theorem descConeLoop19_prefix (editedSet : List Nat) (g : MultiDAG19) (flags : List Bool)
    {i : Nat} (hi : i < flags.length) :
    (descConeLoop19 editedSet g flags)[i]? = flags[i]? := by
  induction g generalizing flags with
  | nil => rfl
  | cons node _ ih =>
    simp only [descConeLoop19]
    have hstep : i < (descConeStep19 editedSet flags node).length := by
      simp only [descConeStep19, List.length_append, List.length_cons, List.length_nil]
      omega
    rw [ih (descConeStep19 editedSet flags node) hstep]
    unfold descConeStep19
    exact getElem?_append_left flags _ hi

private theorem descConeLoop19_at_step (editedSet : List Nat) (g : MultiDAG19) :
    ∀ (flags : List Bool) (k : Nat) (node : MultiNode19),
      g[k]? = some node →
      (∀ p ∈ node.parents, p < flags.length + k) →
      (descConeLoop19 editedSet g flags)[flags.length + k]? =
        some (decide (flags.length + k ∈ editedSet) ||
          node.parents.any (fun u => ((descConeLoop19 editedSet g flags)[u]?).getD false)) := by
  induction g with
  | nil =>
    intro _ k _ hk _
    cases k <;> contradiction
  | cons hd tl ih =>
    intro flags k node hk hpar
    cases k with
    | zero =>
      have heq : hd = node := Option.some.inj hk
      subst heq
      have hpar0 : ∀ p ∈ hd.parents, p < flags.length := by
        intro p hp
        have h := hpar p hp
        omega
      rw [show flags.length + 0 = flags.length by omega]
      simp only [descConeLoop19]
      have hlenStep : flags.length < (descConeStep19 editedSet flags hd).length := by
        simp only [descConeStep19, List.length_append, List.length_cons, List.length_nil]
        omega
      rw [descConeLoop19_prefix editedSet tl (descConeStep19 editedSet flags hd) hlenStep]
      have hat : (descConeStep19 editedSet flags hd)[flags.length]? =
          some (decide (flags.length ∈ editedSet) ||
            hd.parents.any (fun u => (flags[u]?).getD false)) := by
        unfold descConeStep19
        exact getElem?_append_at flags _ []
      rw [hat]
      apply congrArg some
      have hany :
          hd.parents.any (fun u => (flags[u]?).getD false) =
          hd.parents.any (fun u => ((descConeLoop19 editedSet tl (descConeStep19 editedSet flags hd))[u]?).getD false) := by
        have haux : ∀ (ps : List Nat),
            (∀ p ∈ ps, p < flags.length) →
            ps.any (fun u => (flags[u]?).getD false) =
            ps.any (fun u => ((descConeLoop19 editedSet tl (descConeStep19 editedSet flags hd))[u]?).getD false) := by
          intro ps
          induction ps with
          | nil => intros; rfl
          | cons p ps ihP =>
            intro hltP
            have hpLt : p < flags.length := hltP p List.mem_cons_self
            have hpStep : p < (descConeStep19 editedSet flags hd).length := by omega
            dsimp only [List.any]
            rw [descConeLoop19_prefix editedSet tl (descConeStep19 editedSet flags hd) hpStep]
            have hHead : (descConeStep19 editedSet flags hd)[p]? = flags[p]? := by
              unfold descConeStep19
              exact getElem?_append_left flags _ hpLt
            rw [hHead, ihP (fun q hq => hltP q (List.mem_cons_of_mem _ hq))]
        exact haux hd.parents hpar0
      rw [hany]
    | succ kNext =>
      simp only [descConeLoop19]
      have hlenEq : (descConeStep19 editedSet flags hd).length + kNext = flags.length + (kNext + 1) := by
        simp only [descConeStep19, List.length_append, List.length_cons, List.length_nil]
        omega
      rw [← hlenEq]
      apply ih (descConeStep19 editedSet flags hd) kNext node hk
      intro p hp
      rw [hlenEq]
      exact hpar p hp

private theorem inDescCone19_at_node (g : MultiDAG19) (editedSet : List Nat)
    (hTopo : IsTopologicalDAG19 g = true) {v : Nat} {node : MultiNode19}
    (hv : g[v]? = some node) :
    inDescCone19 g editedSet v =
      (decide (v ∈ editedSet) || node.parents.any (fun u => inDescCone19 g editedSet u)) := by
  have hwf := (isTopologicalDAG19_iff g).mp hTopo
  unfold inDescCone19 descConeFlags19
  have hstep := descConeLoop19_at_step editedSet g [] v node hv (by
    intro p hp
    simp only [List.length_nil, Nat.zero_add]
    exact hwf v node hv p hp)
  simp only [List.length_nil, Nat.zero_add] at hstep
  rw [hstep]
  rfl

/-- Exact equivalence between `O(|V| + |E|)` Boolean cone propagation `inDescCone19` and
    directed path reachability from the edited subset `editedSet`. -/
theorem descCone_iff_reachable_from_edit19 (g : MultiDAG19)
    (hTopo : IsTopologicalDAG19 g = true) (editedSet : List Nat)
    (v : Nat) (hvLt : v < g.length) :
    inDescCone19 g editedSet v = true ↔ ∃ u ∈ editedSet, DAGReach19 g u v := by
  have hwf := (isTopologicalDAG19_iff g).mp hTopo
  revert hvLt
  refine Nat.strongRecOn (motive := fun w => w < g.length →
    (inDescCone19 g editedSet w = true ↔ ∃ u ∈ editedSet, DAGReach19 g u w)) v ?_
  intro w ih hwLt
  obtain ⟨node, hwNode⟩ := getElem?_lt_some g hwLt
  rw [inDescCone19_at_node g editedSet hTopo hwNode]
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
  constructor
  · intro hOr
    rcases hOr with hIn | ⟨p, hpMem, hpFlag⟩
    · exact ⟨w, hIn, DAGReach19.refl hwLt⟩
    · have hpLt : p < w := hwf w node hwNode p hpMem
      obtain ⟨u, huIn, hReach⟩ := (ih p hpLt (by omega)).mp hpFlag
      exact ⟨u, huIn, DAGReach19.step hwNode hpMem hReach⟩
  · rintro ⟨u, huIn, hReach⟩
    cases hReach with
    | refl _ => exact Or.inl huIn
    | step hwNode' hpMem' hSub =>
      cases hwNode.symm.trans hwNode'
      have hpLt := hwf w node hwNode _ hpMem'
      exact Or.inr ⟨_, hpMem', (ih _ hpLt (by omega)).mpr ⟨u, huIn, hSub⟩⟩

/-- The descendant cone `Desc(U)` is set-identical before and after any local edit restricted to `U`. -/
theorem descCone_invariant_under_local_edit19 (gOld gNew : MultiDAG19)
    (editedSet : List Nat)
    (hTopoOld : IsTopologicalDAG19 gOld = true)
    (hTopoNew : IsTopologicalDAG19 gNew = true)
    (hLen : gNew.length = gOld.length)
    (hUnedited : ∀ v, v < gNew.length → v ∉ editedSet → gNew[v]? = gOld[v]?)
    (v : Nat) (hvLt : v < gNew.length) :
    inDescCone19 gNew editedSet v = inDescCone19 gOld editedSet v := by
  have hwfNew := (isTopologicalDAG19_iff gNew).mp hTopoNew
  revert hvLt
  refine Nat.strongRecOn (motive := fun w => w < gNew.length →
    inDescCone19 gNew editedSet w = inDescCone19 gOld editedSet w) v ?_
  intro w ih hwLt
  obtain ⟨nodeNew, hwNew⟩ := getElem?_lt_some gNew hwLt
  have hwLtOld : w < gOld.length := by omega
  obtain ⟨nodeOld, hwOld⟩ := getElem?_lt_some gOld hwLtOld
  rw [inDescCone19_at_node gNew editedSet hTopoNew hwNew,
      inDescCone19_at_node gOld editedSet hTopoOld hwOld]
  by_cases hIn : w ∈ editedSet
  · simp [hIn]
  · have hSame : gNew[w]? = gOld[w]? := hUnedited w hwLt hIn
    rw [hwNew, hwOld] at hSame
    have hNodeEq : nodeNew = nodeOld := Option.some.inj hSame
    subst hNodeEq
    have hDecFalse : decide (w ∈ editedSet) = false :=
      Bool.eq_false_iff.mpr (fun ht => hIn (of_decide_eq_true ht))
    rw [hDecFalse]
    change nodeNew.parents.any (fun u => inDescCone19 gNew editedSet u) =
      nodeNew.parents.any (fun u => inDescCone19 gOld editedSet u)
    have hany : ∀ (ps : List Nat),
        (∀ p ∈ ps, p < w) →
        ps.any (fun u => inDescCone19 gNew editedSet u) =
        ps.any (fun u => inDescCone19 gOld editedSet u) := by
      intro ps
      induction ps with
      | nil => intros; rfl
      | cons p ps ihP =>
        intro hltP
        have hpLt : p < w := hltP p List.mem_cons_self
        dsimp only [List.any]
        rw [ih p hpLt (by omega), ihP (fun q hq => hltP q (List.mem_cons_of_mem _ hq))]
    exact hany nodeNew.parents (fun p hp => hwfNew w nodeNew hwNew p hp)

/-- Small-step `List` inductive specification of forward node certificate `(center, radius)`
    propagation on `MultiDAG19`: combines `evalMulti19` center evaluation with full multi-parent
    error radius propagation. -/
def evalCertStep19 (inputs inputRadii : List Int) (certs : List (Int × Int))
    (node : MultiNode19) : List (Int × Int) :=
  let pVals := node.parents.map (fun p => ((certs[p]?).map Prod.fst).getD 0)
  let cVal  := evalMultiOp19 inputs node.op pVals
  let rVal  := match node.op with
    | .inputSlot idx => (inputRadii[idx]?).getD 0
    | _ =>
      let rList := certs.map Prod.snd
      (node.localDef : Int) + sumParentErrorRadii19 rList (nodeEdges19 node)
  certs ++ [(cVal, rVal)]

def evalCertLoop19 (inputs inputRadii : List Int) :
    MultiDAG19 → List (Int × Int) → List (Int × Int)
  | [], certs => certs
  | node :: rest, certs => evalCertLoop19 inputs inputRadii rest (evalCertStep19 inputs inputRadii certs node)

def evalCerts19 (g : MultiDAG19) (inputs inputRadii : List Int) : List (Int × Int) :=
  evalCertLoop19 inputs inputRadii g []

private theorem evalCertLoop19_prefix (inputs inputRadii : List Int) (g : MultiDAG19)
    (certs : List (Int × Int)) {i : Nat} (hi : i < certs.length) :
    (evalCertLoop19 inputs inputRadii g certs)[i]? = certs[i]? := by
  induction g generalizing certs with
  | nil => rfl
  | cons node _ ih =>
    simp only [evalCertLoop19]
    have hstep : i < (evalCertStep19 inputs inputRadii certs node).length := by
      simp only [evalCertStep19, List.length_append, List.length_cons, List.length_nil]
      omega
    rw [ih (evalCertStep19 inputs inputRadii certs node) hstep]
    unfold evalCertStep19
    exact getElem?_append_left certs _ hi

private theorem sumParentErrorRadii19_map_eq (certs : List (Int × Int)) (f : Nat → Int)
    (edges : List (Nat × Int))
    (hEq : ∀ u j, (u, j) ∈ edges → ((certs[u]?).map Prod.snd).getD 0 = f u) :
    sumParentErrorRadii19 (certs.map Prod.snd) edges =
      listSumInt (edges.map (fun uj => iabs uj.2 * f uj.1)) := by
  induction edges with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨u, j⟩
    simp only [sumParentErrorRadii19, List.map_cons, listSumInt_cons]; rw [show (certs.map Prod.snd)[u]? = (certs[u]?).map Prod.snd by simp]
    rw [hEq u j List.mem_cons_self,
      ih (fun u' j' hm => hEq u' j' (List.mem_cons_of_mem _ hm))]

private theorem evalCertLoop19_at_step (inputs inputRadii : List Int) (g : MultiDAG19) :
    ∀ (certs : List (Int × Int)) (k : Nat) (node : MultiNode19),
      g[k]? = some node →
      (∀ p ∈ node.parents, p < certs.length + k) →
      (evalCertLoop19 inputs inputRadii g certs)[certs.length + k]? =
        some (
          evalMultiOp19 inputs node.op
            (node.parents.map (fun p => (((evalCertLoop19 inputs inputRadii g certs)[p]?).map Prod.fst).getD 0)),
          match node.op with
          | .inputSlot idx => (inputRadii[idx]?).getD 0
          | _ =>
            (node.localDef : Int) +
              listSumInt ((nodeEdges19 node).map (fun uj =>
                iabs uj.2 * (((evalCertLoop19 inputs inputRadii g certs)[uj.1]?).map Prod.snd).getD 0))
        ) := by
  induction g with
  | nil =>
    intro _ k _ hk _
    cases k <;> contradiction
  | cons hd tl ih =>
    intro certs k node hk hpar
    cases k with
    | zero =>
      have heq : hd = node := Option.some.inj hk
      subst heq
      have hpar0 : ∀ p ∈ hd.parents, p < certs.length := by
        intro p hp
        have h := hpar p hp
        omega
      rw [show certs.length + 0 = certs.length by omega]
      simp only [evalCertLoop19]
      have hlenStep : certs.length < (evalCertStep19 inputs inputRadii certs hd).length := by
        simp only [evalCertStep19, List.length_append, List.length_cons, List.length_nil]
        omega
      rw [evalCertLoop19_prefix inputs inputRadii tl (evalCertStep19 inputs inputRadii certs hd) hlenStep]
      have hat : (evalCertStep19 inputs inputRadii certs hd)[certs.length]? =
          some (
            evalMultiOp19 inputs hd.op (hd.parents.map (fun p => ((certs[p]?).map Prod.fst).getD 0)),
            match hd.op with
            | .inputSlot idx => (inputRadii[idx]?).getD 0
            | _ => (hd.localDef : Int) + sumParentErrorRadii19 (certs.map Prod.snd) (nodeEdges19 hd)
          ) := by
        unfold evalCertStep19
        exact getElem?_append_at certs _ []
      rw [hat]
      apply congrArg some
      apply Prod.ext
      · apply congrArg (evalMultiOp19 inputs hd.op)
        apply list_eq_map_of_pointwise
        intro p hp
        have hpLt : p < certs.length := hpar0 p hp
        have hpStep : p < (evalCertStep19 inputs inputRadii certs hd).length := by omega
        rw [evalCertLoop19_prefix inputs inputRadii tl (evalCertStep19 inputs inputRadii certs hd) hpStep]
        unfold evalCertStep19
        rw [getElem?_append_left certs _ hpLt]
      · cases hd.op <;> (try rfl) <;> {
          dsimp only
          apply congrArg (fun z => (hd.localDef : Int) + z)
          apply sumParentErrorRadii19_map_eq certs
            (fun u => (((evalCertLoop19 inputs inputRadii tl
              (evalCertStep19 inputs inputRadii certs hd))[u]?).map Prod.snd).getD 0)
            (nodeEdges19 hd)
          intro u j huj
          have huPar : u ∈ hd.parents := mem_zipEdges19_fst huj
          have huLt : u < certs.length := hpar0 u huPar
          have huStep : u < (evalCertStep19 inputs inputRadii certs hd).length := by omega
          rw [evalCertLoop19_prefix inputs inputRadii tl (evalCertStep19 inputs inputRadii certs hd) huStep]
          unfold evalCertStep19
          rw [getElem?_append_left certs _ huLt]
        }
    | succ kNext =>
      simp only [evalCertLoop19]
      have hlenEq : (evalCertStep19 inputs inputRadii certs hd).length + kNext =
          certs.length + (kNext + 1) := by
        simp only [evalCertStep19, List.length_append, List.length_cons, List.length_nil]
        omega
      rw [← hlenEq]
      apply ih (evalCertStep19 inputs inputRadii certs hd) kNext node hk
      intro p hp
      rw [hlenEq]
      exact hpar p hp

private theorem evalCerts19_at_node (g : MultiDAG19) (inputs inputRadii : List Int)
    (hTopo : IsTopologicalDAG19 g = true) {v : Nat} {node : MultiNode19}
    (hv : g[v]? = some node) :
    (evalCerts19 g inputs inputRadii)[v]? =
      some (
        evalMultiOp19 inputs node.op
          (node.parents.map (fun p => (((evalCerts19 g inputs inputRadii)[p]?).map Prod.fst).getD 0)),
        match node.op with
        | .inputSlot idx => (inputRadii[idx]?).getD 0
        | _ =>
          (node.localDef : Int) +
            listSumInt ((nodeEdges19 node).map (fun uj =>
              iabs uj.2 * (((evalCerts19 g inputs inputRadii)[uj.1]?).map Prod.snd).getD 0))
      ) := by
  have hwf := (isTopologicalDAG19_iff g).mp hTopo
  unfold evalCerts19
  have hstep := evalCertLoop19_at_step inputs inputRadii g [] v node hv (by
    intro p hp
    simp only [List.length_nil, Nat.zero_add]
    exact hwf v node hv p hp)
  simpa only [List.length_nil, Nat.zero_add] using hstep

/-- **Local Edit Outside Descendant Cone Exact Reuse Theorem (`outside_descendant_cone_exact_reuse`)**:
    Under any local edit restricted to `editedSet` (`U <= V`), for every node `v` outside `Desc(U)`
    (`inDescCone19 gNew editedSet v = false`), BOTH its evaluated value `(evalMulti19 _ inputs)[v]?`
    AND its `(center, radius)` error certificate `(evalCerts19 _ inputs inputRadii)[v]?`
    are bit-identical between `gNew` and `gOld` with zero recomputation. -/
theorem outside_descendant_cone_exact_reuse
    (gOld gNew : MultiDAG19) (editedSet : List Nat) (inputs inputRadii : List Int)
    (hTopoOld : IsTopologicalDAG19 gOld = true)
    (hTopoNew : IsTopologicalDAG19 gNew = true)
    (hLen : gNew.length = gOld.length)
    (hUnedited : ∀ v, v < gNew.length → v ∉ editedSet → gNew[v]? = gOld[v]?)
    (v : Nat) (hvLt : v < gNew.length)
    (hOutside : inDescCone19 gNew editedSet v = false) :
    (evalMulti19 gNew inputs)[v]? = (evalMulti19 gOld inputs)[v]? ∧
    (evalCerts19 gNew inputs inputRadii)[v]? = (evalCerts19 gOld inputs inputRadii)[v]? := by
  have hwfNew := (isTopologicalDAG19_iff gNew).mp hTopoNew
  revert hvLt hOutside
  refine Nat.strongRecOn (motive := fun w =>
    w < gNew.length → inDescCone19 gNew editedSet w = false →
      (evalMulti19 gNew inputs)[w]? = (evalMulti19 gOld inputs)[w]? ∧
      (evalCerts19 gNew inputs inputRadii)[w]? = (evalCerts19 gOld inputs inputRadii)[w]?) v ?_
  intro w ih hwLt hwOut
  obtain ⟨node, hwNew⟩ := getElem?_lt_some gNew hwLt
  have hConeEq := hwOut
  rw [inDescCone19_at_node gNew editedSet hTopoNew hwNew] at hConeEq
  have hwNotIn : w ∉ editedSet := by
    intro hIn
    have hd : decide (w ∈ editedSet) = true := decide_eq_true_eq.mpr hIn
    rw [hd] at hConeEq
    contradiction
  have hwParentsClean : node.parents.any (fun u => inDescCone19 gNew editedSet u) = false := by
    cases hpAny : node.parents.any (fun u => inDescCone19 gNew editedSet u) with
    | false => rfl
    | true =>
      simp [hpAny] at hConeEq
  have hwOld : gOld[w]? = some node := by
    rw [← hUnedited w hwLt hwNotIn]
    exact hwNew
  have hParClean : ∀ p ∈ node.parents, inDescCone19 gNew editedSet p = false := by
    intro p hp
    cases hfp : inDescCone19 gNew editedSet p with
    | false => rfl
    | true =>
      have hanyTrue : node.parents.any (fun u => inDescCone19 gNew editedSet u) = true :=
        List.any_eq_true.mpr ⟨p, hp, hfp⟩
      rw [hanyTrue] at hwParentsClean
      contradiction
  refine ⟨?_, ?_⟩
  · rw [evalMulti19_at_node gNew inputs hTopoNew hwNew,
        evalMulti19_at_node gOld inputs hTopoOld hwOld]
    apply congrArg some
    apply congrArg (evalMultiOp19 inputs node.op)
    apply list_eq_map_of_pointwise
    intro p hp
    have hpLt : p < w := hwfNew w node hwNew p hp
    rw [(ih p hpLt (by omega) (hParClean p hp)).1]
  · rw [evalCerts19_at_node gNew inputs inputRadii hTopoNew hwNew,
        evalCerts19_at_node gOld inputs inputRadii hTopoOld hwOld]
    apply congrArg some
    apply Prod.ext
    · apply congrArg (evalMultiOp19 inputs node.op)
      apply list_eq_map_of_pointwise
      intro p hp
      have hpLt : p < w := hwfNew w node hwNew p hp
      rw [(ih p hpLt (by omega) (hParClean p hp)).2]
    · cases node.op <;> (try rfl) <;> {
        dsimp only
        apply congrArg (fun z => (node.localDef : Int) + z)
        have hmapEq :
            (nodeEdges19 node).map
              (fun uj => iabs uj.2 * (((evalCerts19 gNew inputs inputRadii)[uj.1]?).map Prod.snd).getD 0) =
            (nodeEdges19 node).map
              (fun uj => iabs uj.2 * (((evalCerts19 gOld inputs inputRadii)[uj.1]?).map Prod.snd).getD 0) := by
          apply list_eq_map_of_pointwise
          intro uj huj
          rcases uj with ⟨u, j⟩
          have huPar : u ∈ node.parents := mem_zipEdges19_fst huj
          have huLt : u < w := hwfNew w node hwNew u huPar
          rw [(ih u huLt (by omega) (hParClean u huPar)).2]
        rw [hmapEq]
      }

/-! ### Early Cutoff Reuse Under Independent Cartesian Cutset Stability Tubes,
    Interval Refutation, and Hand-Calculated 6-Node Positive & Negative Examples -/

/-- **Early Cutoff Reuse Theorem (`early_cutoff_reuse`, Cartesian Cutset Tube Formulation)**:
    Let `cutset` (`C`) separate downstream region `postCut` (`Post(C)`) from `editedSet` (`U`)
    so every parent `p` of `w in Post(C)` satisfies `p < w` and lies in `(V \ Desc(U)) union C union Post(C)`.
    Assume `tube : Nat -> TightInterval19` is certified under **independent Cartesian parent perturbations**
    on `Post(C)` (`∀ p in Pa(w), true' p in tube p ∧ cand' p in tube p => true' w in tube w ∧ cand' w in tube w`).
    If the local edit keeps every cutset node `c in C` inside its stability margin tube (`I'_c <= tube c`),
    then without re-evaluating `Post(C)`:
    1. Every `w in Post(C)` keeps both true and candidate values inside `tube w`;
    2. Every downstream protected root decision `hStar` whose stability tube strictly dominates rival `hRival`
       (`(tube hRival).hi < (tube hStar).lo`) remains invariant in both true and candidate evaluations. -/
theorem early_cutoff_reuse
    (parentsOf : Nat → List Nat)
    (cleanOutside postCut cutset : Nat → Prop)
    (tube newInterval : Nat → TightInterval19)
    (trueValNew candValNew : Nat → Int)
    (hTopoPost : ∀ w, postCut w → ∀ p ∈ parentsOf w, p < w)
    (hCutSeparates : ∀ w, postCut w → ∀ p ∈ parentsOf w, cleanOutside p ∨ cutset p ∨ postCut p)
    (hCleanSound : ∀ u, cleanOutside u → (tube u).mem (trueValNew u) ∧ (tube u).mem (candValNew u))
    (hCutEnclosed : ∀ c, cutset c → (newInterval c).mem (trueValNew c) ∧ (newInterval c).mem (candValNew c))
    (hCutWithinTube : ∀ c, cutset c → (newInterval c).subset (tube c))
    (hCartesianStep : ∀ w, postCut w →
      (∀ p ∈ parentsOf w, (tube p).mem (trueValNew p) ∧ (tube p).mem (candValNew p)) →
      (tube w).mem (trueValNew w) ∧ (tube w).mem (candValNew w))
    (hStar hRival : Nat)
    (hStarIn : cleanOutside hStar ∨ cutset hStar ∨ postCut hStar)
    (hRivalIn : cleanOutside hRival ∨ cutset hRival ∨ postCut hRival)
    (hTubeMargin : (tube hRival).hi < (tube hStar).lo) :
    (∀ w, postCut w → (tube w).mem (trueValNew w) ∧ (tube w).mem (candValNew w)) ∧
    trueValNew hRival < trueValNew hStar ∧
    candValNew hRival < candValNew hStar := by
  have hCutTube : ∀ c, cutset c → (tube c).mem (trueValNew c) ∧ (tube c).mem (candValNew c) := by
    intro c hc
    obtain ⟨ht, hca⟩ := hCutEnclosed c hc
    have hsub := hCutWithinTube c hc
    unfold TightInterval19.mem TightInterval19.subset at *
    omega
  have hPostAll : ∀ w, postCut w → (tube w).mem (trueValNew w) ∧ (tube w).mem (candValNew w) := by
    intro w
    refine Nat.strongRecOn (motive := fun z =>
      postCut z → (tube z).mem (trueValNew z) ∧ (tube z).mem (candValNew z)) w ?_
    intro z ih hzPost
    apply hCartesianStep z hzPost
    intro p hp
    rcases hCutSeparates z hzPost p hp with hCl | hCu | hPo
    · exact hCleanSound p hCl
    · exact hCutTube p hCu
    · exact ih p (hTopoPost z hzPost p hp) hPo
  have hAny : ∀ v, cleanOutside v ∨ cutset v ∨ postCut v →
      (tube v).mem (trueValNew v) ∧ (tube v).mem (candValNew v) := by
    intro v hv
    rcases hv with h1 | h2 | h3
    · exact hCleanSound v h1
    · exact hCutTube v h2
    · exact hPostAll v h3
  obtain ⟨hStarT, hStarC⟩ := hAny hStar hStarIn
  obtain ⟨hRivT, hRivC⟩ := hAny hRival hRivalIn
  unfold TightInterval19.mem at hStarT hStarC hRivT hRivC
  refine ⟨hPostAll, by omega, by omega⟩

/-- Sum of `S_{h <- c} * drift_c` across cutset `C` for explicit Cartesian sensitivity margin check. -/
def cutsetWeightedSum19 (sens : Nat → Int) (val : Nat → Int) : List Nat → Int
  | [] => 0
  | c :: cs => sens c * val c + cutsetWeightedSum19 sens val cs

private theorem cutsetWeightedSum19_mono (sens v1 v2 : Nat → Int) (cutset : List Nat)
    (hSensNonneg : ∀ c ∈ cutset, 0 ≤ sens c)
    (hLe : ∀ c ∈ cutset, v1 c ≤ v2 c) :
    cutsetWeightedSum19 sens v1 cutset ≤ cutsetWeightedSum19 sens v2 cutset := by
  induction cutset with
  | nil => simp [cutsetWeightedSum19]
  | cons c cs ih =>
    simp only [cutsetWeightedSum19]
    have hhead := Int.mul_le_mul_of_nonneg_left (hLe c List.mem_cons_self)
      (hSensNonneg c List.mem_cons_self)
    have htail := ih (fun x hx => hSensNonneg x (List.mem_cons_of_mem _ hx))
      (fun x hx => hLe x (List.mem_cons_of_mem _ hx))
    omega

/-- **Explicit Cartesian Cutset Sensitivity Margin Criterion**:
    If each cutset node `c in C` satisfies `|x~'_c - x~_c| + r'_c <= r_c + mu_c` and the certified
    independent Cartesian cutset margin satisfies
    `sum_{c in C} (S_star(c) + S_rival(c)) * (r_c + mu_c) + etaStar + etaRival < y~_star - y~_rival`,
    then any downstream readout bounded by `(S_star, etaStar)` and `(S_rival, etaRival)` strictly
    preserves winner `hStar` without re-evaluating `Desc(C)`. -/
theorem cartesian_cutset_margin_early_cutoff19
    (cutset : List Nat)
    (sStar sRival oldCenter newCenter oldRad margin newRad : Nat → Int)
    (yOldStar yOldRival yNewStar yNewRival etaStar etaRival : Int)
    (hSensNonneg : ∀ c ∈ cutset, 0 ≤ sStar c ∧ 0 ≤ sRival c)
    (hTubePass : ∀ c ∈ cutset, iabs (newCenter c - oldCenter c) + newRad c ≤ oldRad c + margin c)
    (hStarDrift : iabs (yNewStar - yOldStar) ≤
      cutsetWeightedSum19 sStar (fun c => iabs (newCenter c - oldCenter c) + newRad c) cutset + etaStar)
    (hRivalDrift : iabs (yNewRival - yOldRival) ≤
      cutsetWeightedSum19 sRival (fun c => iabs (newCenter c - oldCenter c) + newRad c) cutset + etaRival)
    (hCertifiedMargin :
      cutsetWeightedSum19 (fun c => sStar c + sRival c) (fun c => oldRad c + margin c) cutset +
        etaStar + etaRival < yOldStar - yOldRival) :
    yNewRival < yNewStar := by
  have hmStar := cutsetWeightedSum19_mono sStar
    (fun c => iabs (newCenter c - oldCenter c) + newRad c)
    (fun c => oldRad c + margin c) cutset
    (fun c hc => (hSensNonneg c hc).1) hTubePass
  have hmRiv := cutsetWeightedSum19_mono sRival
    (fun c => iabs (newCenter c - oldCenter c) + newRad c)
    (fun c => oldRad c + margin c) cutset
    (fun c hc => (hSensNonneg c hc).2) hTubePass
  have hCombineAll :
      ∀ cs : List Nat,
        cutsetWeightedSum19 sStar (fun c => oldRad c + margin c) cs +
        cutsetWeightedSum19 sRival (fun c => oldRad c + margin c) cs =
        cutsetWeightedSum19 (fun c => sStar c + sRival c) (fun c => oldRad c + margin c) cs := by
    intro cs
    induction cs with
    | nil => rfl
    | cons _ _ ih =>
      unfold cutsetWeightedSum19
      rw [← ih, Int.add_mul]
      omega
  have hCombine := hCombineAll cutset
  have hbStar := (iabs_le_iff _ _).mp hStarDrift
  have hbRiv  := (iabs_le_iff _ _).mp hRivalDrift
  omega

/-- **Marginal-Only Cutset Counterexample (Necessity of Independent Cartesian Cutset Tube)**:
    On `u in [-5, 5]`, `v1 = u, v2 = u`, `h1 = 10 + v1 - v2`, `h2 = 6`, editing `U = {v1}` to `v1' = -u`
    keeps BOTH marginal cutset intervals `I'_{v1} = [-5, 5]` and `I'_{v2} = [-5, 5]` identical, yet
    destroys pre-edit correlation and flips the winner at `u = 5` (`h1' = 0 < 6 = h2`),
    proving why independent Cartesian cutset certification is strictly necessary. -/
theorem marginal_cutset_without_cartesian_flips_winner19 :
    let tubeV1 : TightInterval19 := ⟨-5, 5⟩
    let tubeV2 : TightInterval19 := ⟨-5, 5⟩
    let newIvV1 : TightInterval19 := ⟨-5, 5⟩
    let newIvV2 : TightInterval19 := ⟨-5, 5⟩
    let uWitness : Int := 5
    let oldH1 := 10 + uWitness - uWitness
    let newH1 := 10 + (-uWitness) - uWitness
    let rivalH2 : Int := 6
    newIvV1.subset tubeV1 ∧
    newIvV2.subset tubeV2 ∧
    rivalH2 < oldH1 ∧
    newH1 < rivalH2 := by
  unfold TightInterval19.subset
  dsimp only
  omega

/-- **Interval Refutation Soundness Theorem (`interval_refutation_sound19`)**:
    1. Box refutation: if node `w`'s perturbed interval `iv` is disjoint from `domainBox`, no enclosed
       value can lie in `domainBox`;
    2. Winner refutation: if `ivStar.hi <= ivRival.lo`, no enclosed pair `(yStar, yRival)` can have
       `yRival < yStar`. -/
theorem interval_refutation_sound19
    (iv ivStar ivRival : TightInterval19) (box : Cell18.Box)
    (x yStar yRival : Int) :
    ((iv.hi < box.lo ∨ box.hi < iv.lo) → iv.mem x → ¬ box.covers x) ∧
    (ivStar.hi ≤ ivRival.lo → ivStar.mem yStar → ivRival.mem yRival → ¬ (yRival < yStar)) := by
  unfold TightInterval19.mem Cell18.Box.covers
  refine ⟨?_, ?_⟩
  · intro _ _ _
    omega
  · intro _ _ _
    omega

/-- Hand-calculated 6-node multi-parent DAG (`v0..v5`) parameterized by edge weight `w1` at cutset `v3`:
    - `v0 = 10`, `v1 = 1`;
    - `v2 = 2 * v0 = 20` (exact statutory protected root outside `Desc({3})`, `r_2 = 0, mu_2 = 0`);
    - `v3 = v0 + w1 * v1` (cutset `C = {3}`, baseline `w1 = 1 => x~_3 = 11, r_3 = 1, mu_3 = 2 => tube = [8, 14]`);
    - `v4 = 2 * v3` (downstream heavy action-0 head in `Post(C) = {4}`, `tube = [16, 28]`);
    - `v5 = v0 + 5 = 15` (rival action-1 head outside `Desc({3})`, `tube = [15, 15]`). -/
def sixNodeReuseDAG19 (w1 : Int) : MultiDAG19 :=
  [ { parents := [], op := .inputSlot 0, domainBox := [], localDef := 0, jacobian := [], hessian2 := 0 },
    { parents := [], op := .inputSlot 1, domainBox := [], localDef := 0, jacobian := [], hessian2 := 0 },
    { parents := [0], op := .affineDot 1 0 [2], domainBox := [], localDef := 0, jacobian := [2], hessian2 := 0 },
    { parents := [0, 1], op := .affineDot 1 0 [1, w1], domainBox := [], localDef := 1, jacobian := [1, w1], hessian2 := 0 },
    { parents := [3], op := .affineDot 1 0 [2], domainBox := [], localDef := 0, jacobian := [2], hessian2 := 0 },
    { parents := [0], op := .affineDot 1 5 [1], domainBox := [], localDef := 0, jacobian := [1], hessian2 := 0 } ]

/-- **Hand-Calculated 6-Node Early-Cutoff Positive Example (`early_cutoff_6node_positive_example`)**:
    Local edit `U = {3}` pruning `w1 : 1 |-> 0` keeps `I'_3 = [9, 11]` strictly within `tube_3 = [8, 14]`,
    leaves `v0, v1, v2 (exact statutory root = 20), v5 (= 15)` outside `Desc({3})`, and preserves
    action-0 victory (`v4 = 20 > 15 = v5`) without re-evaluating `Post({3}) = {4}`! -/
theorem early_cutoff_6node_positive_example :
    let gBase := sixNodeReuseDAG19 1
    let gEdit := sixNodeReuseDAG19 0
    let valsBase := evalMulti19 gBase [10, 1]
    let valsEdit := evalMulti19 gEdit [10, 1]
    let tube3 : TightInterval19 := ⟨8, 14⟩
    let newIv3 : TightInterval19 := bandToInterval19 ((valsEdit[3]?).getD 0) 1
    IsTopologicalDAG19 gEdit = true ∧
    inDescCone19 gEdit [3] 2 = false ∧
    inDescCone19 gEdit [3] 5 = false ∧
    inDescCone19 gEdit [3] 3 = true ∧
    inDescCone19 gEdit [3] 4 = true ∧
    (valsBase[2]?).getD 0 = 20 ∧ (valsEdit[2]?).getD 0 = 20 ∧
    (valsBase[3]?).getD 0 = 11 ∧ (valsEdit[3]?).getD 0 = 10 ∧
    newIv3 = ⟨9, 11⟩ ∧
    TightInterval19.subsetBool newIv3 tube3 = true ∧
    (valsEdit[5]?).getD 0 < (valsEdit[4]?).getD 0 := by
  decide

/-- **Hand-Calculated 6-Node Margin-Breach Negative & Interval Refutation Example (`margin_breach_6node_negative_example`)**:
    Local edit `U = {3}` changing `w1 : 1 |-> -5` shifts `I''_3 = [4, 6]`, breaching `tube_3 = [8, 14]`.
    Mandatory re-evaluation of `Post({3}) = {4}` exposes `x''_4 = 10`, `I''_4 = [8, 12]` with `12 <= 15 = x''_5`,
    refuting action-0 victory as the protected root decision flips from action 0 (`22 > 15`) to action 1 (`10 < 15`)! -/
theorem margin_breach_6node_negative_example :
    let gBase   := sixNodeReuseDAG19 1
    let gBreach := sixNodeReuseDAG19 (-5)
    let valsBase   := evalMulti19 gBase [10, 1]
    let valsBreach := evalMulti19 gBreach [10, 1]
    let tube3   : TightInterval19 := ⟨8, 14⟩
    let newIv3  : TightInterval19 := bandToInterval19 ((valsBreach[3]?).getD 0) 1
    let newIv4  : TightInterval19 := bandToInterval19 ((valsBreach[4]?).getD 0) 2
    let ivRival5 : TightInterval19 := ⟨15, 15⟩
    IsTopologicalDAG19 gBreach = true ∧
    (valsBase[5]?).getD 0 < (valsBase[4]?).getD 0 ∧
    newIv3 = ⟨4, 6⟩ ∧
    TightInterval19.subsetBool newIv3 tube3 = false ∧
    (valsBreach[4]?).getD 0 = 10 ∧
    (valsBreach[5]?).getD 0 = 15 ∧
    newIv4.hi ≤ ivRival5.lo ∧
    (valsBreach[4]?).getD 0 < (valsBreach[5]?).getD 0 := by
  decide

/-! ### Active-Cone Graph Slicing & Relocation (`relocateDAG19_preserves_roots`) -/

def setTrueAt19 : List Bool → Nat → List Bool
  | [], _ => []
  | _ :: bs, 0 => true :: bs
  | b :: bs, i + 1 => b :: setTrueAt19 bs i

def setManyTrue19 : List Bool → List Nat → List Bool
  | bs, [] => bs
  | bs, idx :: rest => setManyTrue19 (setTrueAt19 bs idx) rest

def revMarkFrom19 : Nat → MultiDAG19 → List Bool → List Bool
  | _, [], initMask => initMask
  | v, node :: rest, initMask =>
    let afterMask := revMarkFrom19 (v + 1) rest initMask
    if (afterMask[v]?).getD false then
      setManyTrue19 afterMask node.parents
    else
      afterMask

def reverseReachMask19 (g : MultiDAG19) (roots : List Nat) : List Bool :=
  revMarkFrom19 0 g (setManyTrue19 (List.replicate g.length false) roots)

/-- Small-step `List` inductive specification of order-preserving active-cone compaction
    and parent index relocation (`Array.push` execution realizes `O(|V| + |E|)` compaction). -/
def compactLoop19 : MultiDAG19 → List Bool → List Nat → MultiDAG19 → MultiDAG19 × List Nat
  | [], _, reloc, gOut => (gOut, reloc)
  | _, [], reloc, gOut => (gOut, reloc)
  | node :: restG, keepFlag :: restK, reloc, gOut =>
    let newIdx := gOut.length
    let relocNext := reloc ++ [newIdx]
    if keepFlag then
      let nodeNew : MultiNode19 :=
        { node with parents := node.parents.map (fun u => (reloc[u]?).getD 0) }
      compactLoop19 restG restK relocNext (gOut ++ [nodeNew])
    else
      compactLoop19 restG restK relocNext gOut

/-- Active-cone slicer and order-preserving index relocator `(gReloc, relocMap)`. -/
def relocateDAG19 (g : MultiDAG19) (roots : List Nat) : MultiDAG19 × List Nat :=
  compactLoop19 g (reverseReachMask19 g roots) [] []

private theorem setTrueAt19_length (bs : List Bool) (idx : Nat) :
    (setTrueAt19 bs idx).length = bs.length := by
  induction bs generalizing idx with
  | nil => rfl
  | cons _ _ ih =>
    cases idx with
    | zero => rfl
    | succ i => simp [setTrueAt19, ih]

private theorem setTrueAt19_self (bs : List Bool) :
    ∀ {idx : Nat}, idx < bs.length → (setTrueAt19 bs idx)[idx]? = some true := by
  induction bs with
  | nil =>
    intro idx h
    simp at h
  | cons _ _ ih =>
    intro idx h
    cases idx with
    | zero => rfl
    | succ _ =>
      simp only [List.length_cons] at h
      exact ih (by omega)

private theorem setTrueAt19_other (bs : List Bool) :
    ∀ {idx j : Nat}, j ≠ idx → (setTrueAt19 bs idx)[j]? = bs[j]? := by
  induction bs with
  | nil =>
    intros
    rfl
  | cons _ _ ih =>
    intro idx j hne
    cases idx with
    | zero =>
      cases j with
      | zero => exact False.elim (hne rfl)
      | succ _ => rfl
    | succ _ =>
      cases j with
      | zero => rfl
      | succ _ => exact ih (by omega)

private theorem setTrueAt19_mono (bs : List Bool) {idx j : Nat}
    (h : bs[j]? = some true) : (setTrueAt19 bs idx)[j]? = some true := by
  by_cases heq : j = idx
  · subst heq
    exact setTrueAt19_self bs (getElem?_some_lt bs h)
  · rw [setTrueAt19_other bs heq]
    exact h

private theorem setManyTrue19_length (bs : List Bool) (idxs : List Nat) :
    (setManyTrue19 bs idxs).length = bs.length := by
  induction idxs generalizing bs with
  | nil => rfl
  | cons _ _ ih =>
    simp only [setManyTrue19, ih, setTrueAt19_length]

private theorem setManyTrue19_mono (bs : List Bool) (idxs : List Nat) {j : Nat}
    (h : bs[j]? = some true) : (setManyTrue19 bs idxs)[j]? = some true := by
  induction idxs generalizing bs with
  | nil => exact h
  | cons idx _ ih =>
    exact ih (setTrueAt19 bs idx) (setTrueAt19_mono bs h)

private theorem setManyTrue19_mem (bs : List Bool) (idxs : List Nat) {u : Nat}
    (hu : u ∈ idxs) (hLt : u < bs.length) :
    (setManyTrue19 bs idxs)[u]? = some true := by
  induction idxs generalizing bs with
  | nil => simp at hu
  | cons idx rest ih =>
    simp only [setManyTrue19]
    rcases List.mem_cons.mp hu with rfl | htail
    · exact setManyTrue19_mono (setTrueAt19 bs u) rest (setTrueAt19_self bs hLt)
    · apply ih (setTrueAt19 bs idx) htail
      rw [setTrueAt19_length]
      exact hLt

private theorem setManyTrue19_unchanged_ge (bs : List Bool) (idxs : List Nat) {v j : Nat}
    (hBelow : ∀ p ∈ idxs, p < v) (hGe : v ≤ j) :
    (setManyTrue19 bs idxs)[j]? = bs[j]? := by
  induction idxs generalizing bs with
  | nil => rfl
  | cons idx _ ih =>
    simp only [setManyTrue19]
    have hlt : idx < v := hBelow idx List.mem_cons_self
    rw [ih (setTrueAt19 bs idx) (fun p hp => hBelow p (List.mem_cons_of_mem _ hp))]
    exact setTrueAt19_other bs (by omega)

private theorem revMarkFrom19_length (v : Nat) (g : MultiDAG19) (initMask : List Bool) :
    (revMarkFrom19 v g initMask).length = initMask.length := by
  induction g generalizing v with
  | nil => rfl
  | cons _ _ ih =>
    unfold revMarkFrom19
    dsimp only
    split
    · rw [setManyTrue19_length, ih (v + 1)]
    · exact ih (v + 1)

private theorem revMarkFrom19_mono (v : Nat) (g : MultiDAG19) (initMask : List Bool) {j : Nat}
    (h : initMask[j]? = some true) : (revMarkFrom19 v g initMask)[j]? = some true := by
  induction g generalizing v with
  | nil => exact h
  | cons _ _ ih =>
    unfold revMarkFrom19
    dsimp only
    split
    · exact setManyTrue19_mono _ _ (ih (v + 1))
    · exact ih (v + 1)

private theorem revMarkFrom19_parent_closed (base : Nat) (gSub : MultiDAG19) (initMask : List Bool)
    (hTopo : isTopoFrom19 base gSub = true)
    (hLen : base + gSub.length ≤ initMask.length) :
    ∀ (k : Nat) (node : MultiNode19),
      gSub[k]? = some node →
      (revMarkFrom19 base gSub initMask)[base + k]? = some true →
      ∀ p ∈ node.parents, (revMarkFrom19 base gSub initMask)[p]? = some true := by
  induction gSub generalizing base with
  | nil =>
    intro k _ hk
    cases k <;> contradiction
  | cons hd tl ih =>
    simp only [isTopoFrom19, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hTopo
    obtain ⟨hHdPar, hTlTopo⟩ := hTopo
    simp only [List.length_cons] at hLen
    let afterMask := revMarkFrom19 (base + 1) tl initMask
    have hAfterLen : afterMask.length = initMask.length := revMarkFrom19_length (base + 1) tl initMask
    have hResGe : ∀ (j : Nat), base ≤ j → (revMarkFrom19 base (hd :: tl) initMask)[j]? = afterMask[j]? := by
      intro j hj
      unfold revMarkFrom19
      change (if (afterMask[base]?).getD false then setManyTrue19 afterMask hd.parents else afterMask)[j]? =
        afterMask[j]?
      split
      · exact setManyTrue19_unchanged_ge afterMask hd.parents hHdPar hj
      · rfl
    have hResMono : ∀ (j : Nat), afterMask[j]? = some true →
        (revMarkFrom19 base (hd :: tl) initMask)[j]? = some true := by
      intro j hj
      unfold revMarkFrom19
      change (if (afterMask[base]?).getD false then setManyTrue19 afterMask hd.parents else afterMask)[j]? =
        some true
      split
      · exact setManyTrue19_mono afterMask hd.parents hj
      · exact hj
    intro k node hk hKeep p hp
    cases k with
    | zero =>
      have heq := Option.some.inj hk
      subst heq
      rw [show base + 0 = base by omega] at hKeep
      have hAfterBase : afterMask[base]? = some true := by
        rw [← hResGe base (Nat.le_refl base)]
        exact hKeep
      have hCond : (afterMask[base]?).getD false = true := by
        rw [hAfterBase]
        rfl
      unfold revMarkFrom19
      change (if (afterMask[base]?).getD false then setManyTrue19 afterMask hd.parents else afterMask)[p]? =
        some true
      rw [if_pos hCond]
      have hpLt : p < afterMask.length := by
        have hpb := hHdPar p hp
        rw [hAfterLen]
        omega
      exact setManyTrue19_mem afterMask hd.parents hp hpLt
    | succ k' =>
      have hIdxEq : base + (k' + 1) = (base + 1) + k' := by omega
      rw [hIdxEq] at hKeep
      have hAfterK : afterMask[(base + 1) + k']? = some true := by
        rw [← hResGe ((base + 1) + k') (by omega)]
        exact hKeep
      have hParentAfter := ih (base + 1) hTlTopo (by omega) k' node hk hAfterK p hp
      exact hResMono p hParentAfter

private def CompactLoopInv19 (inputs : List Int)
    (accOrig : List Int) (keepPrefix : List Bool) (reloc : List Nat) (gOut : MultiDAG19) : Prop :=
  accOrig.length = reloc.length ∧
  keepPrefix.length = reloc.length ∧
  IsTopologicalDAG19 gOut = true ∧
  gOut.length ≤ reloc.length ∧
  ∀ u, u < reloc.length →
    keepPrefix[u]? = some true →
    ∃ uNew, reloc[u]? = some uNew ∧ uNew < gOut.length ∧
      (evalMulti19 gOut inputs)[uNew]? = accOrig[u]?

private theorem compactLoop19_sound (inputs : List Int) (gRem : MultiDAG19) :
    ∀ (kRem keepPrefix : List Bool) (accOrig : List Int) (reloc : List Nat) (gOut : MultiDAG19),
      gRem.length = kRem.length →
      isTopoFrom19 reloc.length gRem = true →
      (∀ (idx : Nat) (nd : MultiNode19), gRem[idx]? = some nd →
        (keepPrefix ++ kRem)[reloc.length + idx]? = some true →
        ∀ p ∈ nd.parents, (keepPrefix ++ kRem)[p]? = some true) →
      CompactLoopInv19 inputs accOrig keepPrefix reloc gOut →
      let res := compactLoop19 gRem kRem reloc gOut
      CompactLoopInv19 inputs (evalMultiLoop19 inputs gRem accOrig)
        (keepPrefix ++ kRem) res.2 res.1 := by
  induction gRem with
  | nil =>
    intro kRem keepPrefix accOrig reloc gOut hLen _ _ hInv
    cases kRem with
    | nil =>
      simpa [compactLoop19, evalMultiLoop19] using hInv
    | cons _ _ => simp at hLen
  | cons node restG ih =>
    intro kRem keepPrefix accOrig reloc gOut hLen hTopo hClosed hInv
    cases kRem with
    | nil => simp at hLen
    | cons flag restK =>
      simp only [List.length_cons, Nat.succ.injEq] at hLen
      simp only [isTopoFrom19, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hTopo
      obtain ⟨hNodeParLt, hRestTopo⟩ := hTopo
      obtain ⟨hAccLen, hKeepLen, hOutTopo, hOutLe, hMap⟩ := hInv
      let accNext := evalMultiStep19 inputs accOrig node
      let relocNext := reloc ++ [gOut.length]
      let keepNext := keepPrefix ++ [flag]
      have hKeepAssoc : keepPrefix ++ (flag :: restK) = keepNext ++ restK :=
        (List.append_assoc keepPrefix [flag] restK).symm
      have hRelocNextLen : relocNext.length = reloc.length + 1 :=
        @List.length_append Nat reloc [gOut.length]
      cases flag with
      | false =>
        simp only [compactLoop19, Bool.false_eq_true, ↓reduceIte, evalMultiLoop19_cons]
        rw [hKeepAssoc]
        apply ih restK keepNext accNext relocNext gOut hLen
        · rw [hRelocNextLen]
          exact hRestTopo
        · intro idx nd hnd hkp p hp
          rw [← hKeepAssoc] at hkp ⊢
          rw [hRelocNextLen, show reloc.length + 1 + idx = reloc.length + (idx + 1) by omega] at hkp
          exact hClosed (idx + 1) nd hnd hkp p hp
        · refine ⟨?_, ?_, hOutTopo, ?_, ?_⟩
          · change (accOrig ++ [evalMultiOp19 inputs node.op (node.parents.map (fun p => (accOrig[p]?).getD 0))]).length =
              (reloc ++ [gOut.length]).length
            simp only [List.length_append, List.length_cons, List.length_nil, hAccLen]
          · change (keepPrefix ++ [false]).length = (reloc ++ [gOut.length]).length
            simp only [List.length_append, List.length_cons, List.length_nil, hKeepLen]
          · change gOut.length ≤ (reloc ++ [gOut.length]).length
            simp only [List.length_append, List.length_cons, List.length_nil]
            omega
          · intro u huLt huKeep
            by_cases huOld : u < reloc.length
            · rw [getElem?_append_left keepPrefix [false] (by omega)] at huKeep
              obtain ⟨uNew, hRelU, huNewLt, hEvalU⟩ := hMap u huOld huKeep
              refine ⟨uNew, ?_, huNewLt, ?_⟩
              · rw [getElem?_append_left reloc [gOut.length] huOld]
                exact hRelU
              · rw [hEvalU]
                symm
                exact getElem?_append_left accOrig
                  [evalMultiOp19 inputs node.op (node.parents.map (fun p => (accOrig[p]?).getD 0))]
                  (by omega)
            · have huEq : u = keepPrefix.length := by
                change u < (reloc ++ [gOut.length]).length at huLt
                simp only [List.length_append, List.length_cons, List.length_nil] at huLt
                omega
              subst huEq
              have hat : (keepPrefix ++ [false])[keepPrefix.length]? = some false :=
                getElem?_append_at keepPrefix false []
              rw [hat] at huKeep
              contradiction
      | true =>
        simp only [compactLoop19, ↓reduceIte, evalMultiLoop19_cons]
        let nodeNew : MultiNode19 :=
          { node with parents := node.parents.map (fun u => (reloc[u]?).getD 0) }
        let gOutNext := gOut ++ [nodeNew]
        have hNodeClosed : ∀ p ∈ node.parents, keepPrefix[p]? = some true := by
          intro p hp
          have hpLt : p < reloc.length := hNodeParLt p hp
          have hSelfTrue : (keepPrefix ++ (true :: restK))[reloc.length + 0]? = some true := by
            rw [show reloc.length + 0 = keepPrefix.length by omega]
            exact getElem?_append_at keepPrefix true restK
          have hpAll := hClosed 0 node rfl hSelfTrue p hp
          rw [getElem?_append_left keepPrefix (true :: restK) (by omega)] at hpAll
          exact hpAll
        have hOutNextTopo : IsTopologicalDAG19 gOutNext = true := by
          unfold IsTopologicalDAG19 at hOutTopo ⊢
          change isTopoFrom19 0 (gOut ++ [nodeNew]) = true
          rw [isTopoFrom19_append_local, hOutTopo]
          simp only [Nat.zero_add, Bool.true_and, isTopoFrom19, Bool.and_true,
            List.all_eq_true, decide_eq_true_eq]
          intro pNew hpNew
          change pNew ∈ node.parents.map (fun u => (reloc[u]?).getD 0) at hpNew
          rcases List.mem_map.mp hpNew with ⟨u, huPar, rfl⟩
          obtain ⟨uNew, hRelU, huNewLt, _⟩ := hMap u (hNodeParLt u huPar) (hNodeClosed u huPar)
          rw [hRelU]
          exact huNewLt
        have hEvalOutPrefix : ∀ j, j < gOut.length →
            (evalMulti19 gOutNext inputs)[j]? = (evalMulti19 gOut inputs)[j]? := by
          intro j hj
          unfold evalMulti19
          change (evalMultiLoop19 inputs (gOut ++ [nodeNew]) [])[j]? =
            (evalMultiLoop19 inputs gOut [])[j]?
          rw [evalMultiLoop19_append]
          have hlen1 : (evalMultiLoop19 inputs gOut []).length = gOut.length := by
            rw [evalMultiLoop19_length, List.length_nil, Nat.zero_add]
          exact evalMultiLoop19_prefix inputs [nodeNew] (evalMultiLoop19 inputs gOut []) (by omega)
        have hNewValEq :
            (evalMulti19 gOutNext inputs)[gOut.length]? = accNext[accOrig.length]? := by
          unfold evalMulti19
          change (evalMultiLoop19 inputs (gOut ++ [nodeNew]) [])[gOut.length]? =
            accNext[accOrig.length]?
          rw [evalMultiLoop19_append]
          simp only [evalMultiLoop19_cons, evalMultiLoop19_nil]
          let outPrev := evalMultiLoop19 inputs gOut []
          have houtLen : outPrev.length = gOut.length := by
            change (evalMultiLoop19 inputs gOut []).length = gOut.length
            rw [evalMultiLoop19_length, List.length_nil, Nat.zero_add]
          have hatOut : (evalMultiStep19 inputs outPrev nodeNew)[gOut.length]? =
              some (evalMultiOp19 inputs node.op
                (nodeNew.parents.map (fun p' => (outPrev[p']?).getD 0))) := by
            rw [← houtLen]
            unfold evalMultiStep19
            exact getElem?_append_at outPrev _ []
          have hatOrig : accNext[accOrig.length]? =
              some (evalMultiOp19 inputs node.op
                (node.parents.map (fun u => (accOrig[u]?).getD 0))) :=
            getElem?_append_at accOrig _ []
          rw [hatOut, hatOrig]
          apply congrArg some
          apply congrArg (evalMultiOp19 inputs node.op)
          change (node.parents.map (fun u => (reloc[u]?).getD 0)).map
              (fun p' => (outPrev[p']?).getD 0) =
            node.parents.map (fun u => (accOrig[u]?).getD 0)
          rw [List.map_map]
          apply list_eq_map_of_pointwise
          intro u huPar
          obtain ⟨uNew, hRelU, _, hEvalU⟩ := hMap u (hNodeParLt u huPar) (hNodeClosed u huPar)
          change (outPrev[((reloc[u]?).getD 0)]?).getD 0 = (accOrig[u]?).getD 0
          rw [hRelU]
          simp only [Option.getD_some]
          change ((evalMulti19 gOut inputs)[uNew]?).getD 0 = (accOrig[u]?).getD 0
          rw [hEvalU]
        rw [hKeepAssoc]
        apply ih restK keepNext accNext relocNext gOutNext hLen
        · rw [hRelocNextLen]
          exact hRestTopo
        · intro idx nd hnd hkp p hp
          rw [← hKeepAssoc] at hkp ⊢
          rw [hRelocNextLen, show reloc.length + 1 + idx = reloc.length + (idx + 1) by omega] at hkp
          exact hClosed (idx + 1) nd hnd hkp p hp
        · refine ⟨?_, ?_, hOutNextTopo, ?_, ?_⟩
          · change (accOrig ++ [evalMultiOp19 inputs node.op (node.parents.map (fun p => (accOrig[p]?).getD 0))]).length =
              (reloc ++ [gOut.length]).length
            simp only [List.length_append, List.length_cons, List.length_nil, hAccLen]
          · change (keepPrefix ++ [true]).length = (reloc ++ [gOut.length]).length
            simp only [List.length_append, List.length_cons, List.length_nil, hKeepLen]
          · change (gOut ++ [nodeNew]).length ≤ relocNext.length
            simp only [List.length_append, List.length_cons, List.length_nil, hRelocNextLen]
            omega
          · intro u huLt huKeep
            by_cases huOld : u < reloc.length
            · rw [getElem?_append_left keepPrefix [true] (by omega)] at huKeep
              obtain ⟨uNew, hRelU, huNewLt, hEvalU⟩ := hMap u huOld huKeep
              refine ⟨uNew, ?_, ?_, ?_⟩
              · rw [getElem?_append_left reloc [gOut.length] huOld]
                exact hRelU
              · change uNew < (gOut ++ [nodeNew]).length
                simp only [List.length_append, List.length_cons, List.length_nil]
                omega
              · rw [hEvalOutPrefix uNew huNewLt, hEvalU]
                symm
                exact getElem?_append_left accOrig
                  [evalMultiOp19 inputs node.op (node.parents.map (fun p => (accOrig[p]?).getD 0))]
                  (by omega)
            · have huEq : u = reloc.length := by
                change u < (reloc ++ [gOut.length]).length at huLt
                simp only [List.length_append, List.length_cons, List.length_nil] at huLt
                omega
              subst huEq
              refine ⟨gOut.length, ?_, ?_, ?_⟩
              · exact getElem?_append_at reloc gOut.length []
              · change gOut.length < (gOut ++ [nodeNew]).length
                simp
              · rw [← hAccLen]
                exact hNewValEq

private theorem relocateDAG19_inv (g : MultiDAG19) (roots : List Nat) (inputs : List Int)
    (hTopo : IsTopologicalDAG19 g = true) :
    let keep := reverseReachMask19 g roots
    let res  := relocateDAG19 g roots
    CompactLoopInv19 inputs (evalMulti19 g inputs) keep res.2 res.1 := by
  dsimp only
  unfold relocateDAG19
  have hKeepLen : (reverseReachMask19 g roots).length = g.length := by
    unfold reverseReachMask19
    rw [revMarkFrom19_length, setManyTrue19_length, List.length_replicate]
  have hClosed :
      ∀ (idx : Nat) (nd : MultiNode19), g[idx]? = some nd →
        ([] ++ reverseReachMask19 g roots)[0 + idx]? = some true →
        ∀ p ∈ nd.parents, ([] ++ reverseReachMask19 g roots)[p]? = some true := by
    intro idx nd hnd hkp p hp
    simp only [List.nil_append] at hkp ⊢
    unfold reverseReachMask19 at hkp ⊢
    exact revMarkFrom19_parent_closed 0 g (setManyTrue19 (List.replicate g.length false) roots)
      hTopo (by rw [setManyTrue19_length, List.length_replicate]; omega) idx nd hnd hkp p hp
  have hInitInv : CompactLoopInv19 inputs [] [] [] [] := by
    refine ⟨rfl, rfl, rfl, Nat.le_refl 0, ?_⟩
    intro u hu
    simp at hu
  have hRes := compactLoop19_sound inputs g (reverseReachMask19 g roots) [] [] [] []
    hKeepLen.symm hTopo hClosed hInitInv
  simpa only [List.nil_append, evalMulti19] using hRes

/-- Relocated active-cone sub-DAG preserves strict topological well-formedness. -/
theorem relocateDAG19_isTopological (g : MultiDAG19) (roots : List Nat)
    (hTopo : IsTopologicalDAG19 g = true) :
    IsTopologicalDAG19 (relocateDAG19 g roots).1 = true :=
  (relocateDAG19_inv g roots [] hTopo).2.2.1

/-- Relocated active-cone sub-DAG never increases vertex count (`|V_act| <= |V|`). -/
theorem relocateDAG19_length_le (g : MultiDAG19) (roots : List Nat)
    (hTopo : IsTopologicalDAG19 g = true) :
    (relocateDAG19 g roots).1.length ≤ g.length := by
  have hInv := relocateDAG19_inv g roots [] hTopo
  have hEvalLen : (evalMulti19 g []).length = g.length := evalMulti19_length g []
  have hRelLen := hInv.1
  have hOutLe  := hInv.2.2.2.1
  omega

/-- **Graph Relocation Semantics Preservation Theorem (`relocateDAG19_preserves_roots`)**:
    For every topological `MultiDAG19` `g`, root list `roots`, input vector `inputs`, and root
    `r in roots` (`r < g.length`), `relocateDAG19 g roots` maps `r` to a valid relocated index
    `rNew < gReloc.length` whose evaluated output equals `(evalMulti19 g inputs)[r]?` bit-for-bit. -/
theorem relocateDAG19_preserves_roots (g : MultiDAG19) (roots : List Nat)
    (inputs : List Int) (hTopo : IsTopologicalDAG19 g = true)
    (r : Nat) (hrMem : r ∈ roots) (hrLt : r < g.length) :
    let res := relocateDAG19 g roots
    ∃ rNew, res.2[r]? = some rNew ∧ rNew < res.1.length ∧
      (evalMulti19 res.1 inputs)[rNew]? = (evalMulti19 g inputs)[r]? := by
  dsimp only
  have hInv := relocateDAG19_inv g roots inputs hTopo
  have hEvalLen : (evalMulti19 g inputs).length = g.length := evalMulti19_length g inputs
  have hRelLen : (relocateDAG19 g roots).2.length = g.length := by
    have h1 := hInv.1
    omega
  have hrKeep : (reverseReachMask19 g roots)[r]? = some true := by
    unfold reverseReachMask19
    apply revMarkFrom19_mono
    apply setManyTrue19_mem _ _ hrMem
    rw [List.length_replicate]
    exact hrLt
  exact hInv.2.2.2.2 r (by omega) hrKeep

/-! ## 5. Fan-In Accumulator No-Overflow Bitwidth, Quadratic List-Append vs Concrete Array Execution,
    Strict Zero-Default Guard Preservation, Full Vector LayerNorm Subgraph & Polynomial Complexity -/

private theorem dotInt_iabs_bound_by_fanin (ws xs : List Int) (M : Int)
    (hM : 0 ≤ M)
    (hW : ∀ w ∈ ws, iabs w ≤ M)
    (hX : ∀ x ∈ xs, iabs x ≤ M) :
    iabs (dotInt ws xs) ≤ (ws.length : Int) * (M * M) := by
  induction ws generalizing xs with
  | nil => simp [dotInt]
  | cons w ws ih =>
    have hMM : 0 ≤ M * M := Int.mul_nonneg hM hM
    cases xs with
    | nil =>
      simp only [dotInt_nil_right, iabs_zero]
      exact Int.mul_nonneg (by omega) hMM
    | cons x xsTail =>
      simp only [dotInt_cons, List.length_cons]
      have hadd := iabs_add_le (w * x) (dotInt ws xsTail)
      have hwx : iabs (w * x) ≤ M * M := by
        rw [iabs_mul]
        have h1 := Int.mul_le_mul_of_nonneg_right (hW w List.mem_cons_self) (iabs_nonneg x)
        have h2 := Int.mul_le_mul_of_nonneg_left (hX x List.mem_cons_self) hM
        omega
      have htail := ih xsTail (fun w' hw' => hW w' (List.mem_cons_of_mem _ hw'))
        (fun x' hx' => hX x' (List.mem_cons_of_mem _ hx'))
      rw [show ((ws.length + 1 : Nat) : Int) = (ws.length : Int) + 1 by omega,
        Int.add_mul, Int.one_mul]
      omega

/-- **Fan-In Bounded No-Overflow Accumulator Theorem**:
    For any `MultiNode19` with `node.parents.length <= kMax` and `weights.length <= node.parents.length`,
    when weights and parent activations lie in `[-2^b, 2^b]` (covering signed two's-complement extreme
    `(-2^(b-1))^2 = +2^(2b-2) <= 2^(2b)`) and `|bias| <= 2^(2b)` with `kMax + 1 <= 2^padBits`,
    the exact unrounded `affineDot` accumulator `bias + dotInt weights pVals` strictly fits within
    `2^(2*b + padBits)` without wraparound prior to its single `Delta.nearest` (`Int.ediv`) rounding. -/
theorem accumulator_no_overflow_bitwidth19
    (node : MultiNode19) (kMax b padBits : Nat)
    (bias : Int) (weights pVals : List Int)
    (hFanIn : node.parents.length ≤ kMax)
    (hWLen : weights.length ≤ node.parents.length)
    (hPad : kMax + 1 ≤ 2 ^ padBits)
    (hBias : iabs bias ≤ ((2 ^ (2 * b) : Nat) : Int))
    (hWeights : ∀ w ∈ weights, iabs w ≤ ((2 ^ b : Nat) : Int))
    (hPVals : ∀ x ∈ pVals, iabs x ≤ ((2 ^ b : Nat) : Int)) :
    iabs (bias + dotInt weights pVals) ≤ ((2 ^ (2 * b + padBits) : Nat) : Int) := by
  have hM : 0 ≤ ((2 ^ b : Nat) : Int) := natCast_nonneg_local (2 ^ b)
  have hDot := dotInt_iabs_bound_by_fanin weights pVals ((2 ^ b : Nat) : Int) hM hWeights hPVals
  have hProdSq : ((2 ^ b : Nat) : Int) * ((2 ^ b : Nat) : Int) = ((2 ^ (2 * b) : Nat) : Int) := by
    have hNat : (2 ^ b) * (2 ^ b) = 2 ^ (2 * b) := by
      rw [← Nat.pow_add, show b + b = 2 * b by omega]
    rw [← nat_mul_cast_int_local (2 ^ b) (2 ^ b), hNat]
  rw [hProdSq] at hDot
  have hK : (weights.length : Int) ≤ (kMax : Int) := by omega
  have hDotK : (weights.length : Int) * ((2 ^ (2 * b) : Nat) : Int) ≤
      (kMax : Int) * ((2 ^ (2 * b) : Nat) : Int) :=
    Int.mul_le_mul_of_nonneg_right hK (natCast_nonneg_local (2 ^ (2 * b)))
  have hAdd := iabs_add_le bias (dotInt weights pVals)
  have hTot : iabs (bias + dotInt weights pVals) ≤
      ((kMax + 1 : Nat) : Int) * ((2 ^ (2 * b) : Nat) : Int) := by
    rw [show ((kMax + 1 : Nat) : Int) = (kMax : Int) + 1 by omega, Int.add_mul, Int.one_mul]
    omega
  have hCapNat : (kMax + 1) * (2 ^ (2 * b)) ≤ 2 ^ (2 * b + padBits) := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ (2 * b)) (2 ^ padBits)]
    exact Nat.mul_le_mul_right (2 ^ (2 * b)) hPad
  have hCapInt : ((kMax + 1 : Nat) : Int) * ((2 ^ (2 * b) : Nat) : Int) ≤
      ((2 ^ (2 * b + padBits) : Nat) : Int) := by
    rw [← nat_mul_cast_int_local]
    exact natCast_le_of_le_local hCapNat
  exact int_le_trans_local hTot hCapInt

/-- Exact cumulative list-cell copy count `0 + 1 + ... + (n - 1)` incurred by `n` steps of
    `List` tail-append `acc ++ [val]` in small-step `evalMulti19` even when `|E| = 0`. -/
def listCopyTotal19 : Nat → Nat
  | 0 => 0
  | n + 1 => listCopyTotal19 n + n

/-- **Quadratic List Tail-Append Copy Identity (`2 * listCopyTotal19 n = n * (n - 1)`)**:
    Proves that `List` tail-append `evalMulti19` performs `n * (n - 1) / 2` cell copies
    even on an `|E| = 0` graph (hence `evalMulti19` serves strictly as small-step inductive
    reference semantics, while actual `O(|V| + |E|)` execution and cost billing bind to
    `Spine19.evalMultiArrayChecked19` and `Spine19.dagArrayExecCost19`). -/
theorem list_tail_append_quadratic_copies19 (n : Nat) :
    2 * listCopyTotal19 n = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [listCopyTotal19]
    cases m with
    | zero => rfl
    | succ k =>
      rw [Nat.mul_add, ih]
      have hsub1 : k + 1 - 1 = k := by omega
      have hsub2 : k + 2 - 1 = k + 1 := by omega
      rw [hsub1, hsub2, Nat.mul_comm 2 (k + 1), ← Nat.mul_add, Nat.mul_comm (k + 2) (k + 1)]

/-- Malformed graphs (`WellFormedDAG19 = false`) are deterministically rejected with `none`
    by the concrete `Array`-backed checked evaluator (never silently substituting `0`). -/
theorem malformed_dag_rejected_by_checked_array19 (g : MultiDAG19) (inputs : Array Int)
    (hBad : WellFormedDAG19 inputs.size g = false) :
    evalMultiArrayChecked19 g inputs = none := by
  unfold evalMultiArrayChecked19
  rw [hBad]
  rfl

/-- Successful `evalMultiArrayChecked19` execution guarantees strict arity/input/box well-formedness
    (`WellFormedDAG19 = true`, `AllNodesInDomainBox19 = true`) and exact agreement with `evalMulti19`. -/
theorem array_checked_eval_sound_and_eq_list19 (g : MultiDAG19) (inputs outArr : Array Int)
    (hOk : evalMultiArrayChecked19 g inputs = some outArr) :
    WellFormedDAG19 inputs.size g = true ∧
    AllNodesInDomainBox19 g inputs.toList = true ∧
    outArr.toList = evalMulti19 g inputs.toList := by
  have hEq := Spine19.evalMultiArrayChecked19_toList_eq g inputs
  rw [hOk] at hEq
  dsimp only [Option.map] at hEq
  obtain ⟨hwf, hbox, hvals⟩ := Spine19.evalMultiChecked19_sound hEq.symm
  have hsize : inputs.size = inputs.toList.length := by simp
  rw [hsize]
  exact ⟨hwf, hbox, hvals⟩

private theorem wellFormedDAGFrom19_append_local (numInputs base : Nat) (g1 g2 : MultiDAG19) :
    wellFormedDAGFrom19 numInputs base (g1 ++ g2) =
      (wellFormedDAGFrom19 numInputs base g1 && wellFormedDAGFrom19 numInputs (base + g1.length) g2) := by
  induction g1 generalizing base with
  | nil => simp [wellFormedDAGFrom19]
  | cons node rest ih =>
    simp only [List.cons_append, List.length_cons, wellFormedDAGFrom19, ih (base + 1)]
    rw [show base + (rest.length + 1) = base + 1 + rest.length by omega]
    cases WellFormedNode19 numInputs base node <;> simp

private theorem allStepsInBoxLoop19_append_local (inputs : List Int) (g1 g2 : MultiDAG19)
    (acc : List Int) :
    allStepsInBoxLoop19 inputs (g1 ++ g2) acc =
      (allStepsInBoxLoop19 inputs g1 acc &&
        allStepsInBoxLoop19 inputs g2 (evalMultiLoop19 inputs g1 acc)) := by
  induction g1 generalizing acc with
  | nil => simp [allStepsInBoxLoop19, evalMultiLoop19]
  | cons node rest ih =>
    simp only [List.cons_append, allStepsInBoxLoop19, evalMultiLoop19_cons,
      ih (evalMultiStep19 inputs acc node)]
    cases checkDomainBoxes19 node.domainBox (node.parents.map (fun p => (acc[p]?).getD 0)) <;> simp

private theorem compactLoop19_preserves_wf_and_boxes (numInputs : Nat) (inputs : List Int)
    (gRem : MultiDAG19) :
    ∀ (kRem keepPrefix : List Bool) (accOrig : List Int) (reloc : List Nat) (gOut : MultiDAG19),
      gRem.length = kRem.length →
      inputs.length = numInputs →
      wellFormedDAGFrom19 numInputs reloc.length gRem = true →
      allStepsInBoxLoop19 inputs gRem accOrig = true →
      (∀ (idx : Nat) (nd : MultiNode19), gRem[idx]? = some nd →
        (keepPrefix ++ kRem)[reloc.length + idx]? = some true →
        ∀ p ∈ nd.parents, (keepPrefix ++ kRem)[p]? = some true) →
      CompactLoopInv19 inputs accOrig keepPrefix reloc gOut →
      WellFormedDAG19 numInputs gOut = true →
      AllNodesInDomainBox19 gOut inputs = true →
      let res := compactLoop19 gRem kRem reloc gOut
      WellFormedDAG19 numInputs res.1 = true ∧
      AllNodesInDomainBox19 res.1 inputs = true := by
  induction gRem with
  | nil =>
    intro kRem _ _ _ gOut hLen _ _ _ _ _ hWfOut hBoxOut
    cases kRem with
    | nil => exact ⟨hWfOut, hBoxOut⟩
    | cons _ _ => simp at hLen
  | cons node restG ih =>
    intro kRem keepPrefix accOrig reloc gOut hLen hInLen hWfRem hBoxRem hClosed hInv hWfOut hBoxOut
    cases kRem with
    | nil => simp at hLen
    | cons flag restK =>
      simp only [List.length_cons, Nat.succ.injEq] at hLen
      simp only [wellFormedDAGFrom19, Bool.and_eq_true] at hWfRem
      obtain ⟨hWfNode, hWfRest⟩ := hWfRem
      simp only [allStepsInBoxLoop19, Bool.and_eq_true] at hBoxRem
      obtain ⟨hBoxNode, hBoxRest⟩ := hBoxRem
      simp only [WellFormedNode19, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hWfNode
      obtain ⟨⟨⟨hNodeParLt, hDomLen⟩, hJacLen⟩, hArity⟩ := hWfNode
      obtain ⟨hAccLen, hKeepLen, hOutTopo, hOutLe, hMap⟩ := hInv
      let accNext := evalMultiStep19 inputs accOrig node
      let relocNext := reloc ++ [gOut.length]
      let keepNext := keepPrefix ++ [flag]
      have hKeepAssoc : keepPrefix ++ (flag :: restK) = keepNext ++ restK :=
        (List.append_assoc keepPrefix [flag] restK).symm
      have hRelocNextLen : relocNext.length = reloc.length + 1 :=
        @List.length_append Nat reloc [gOut.length]
      cases flag with
      | false =>
        simp only [compactLoop19, Bool.false_eq_true, ↓reduceIte]
        have hInvNext : CompactLoopInv19 inputs accNext keepNext relocNext gOut := by
          refine ⟨?_, ?_, hOutTopo, ?_, ?_⟩
          · change (accOrig ++ [evalMultiOp19 inputs node.op (node.parents.map (fun p => (accOrig[p]?).getD 0))]).length =
              (reloc ++ [gOut.length]).length
            simp only [List.length_append, List.length_cons, List.length_nil, hAccLen]
          · change (keepPrefix ++ [false]).length = (reloc ++ [gOut.length]).length
            simp only [List.length_append, List.length_cons, List.length_nil, hKeepLen]
          · change gOut.length ≤ (reloc ++ [gOut.length]).length
            simp only [List.length_append, List.length_cons, List.length_nil]
            omega
          · intro u huLt huKeep
            by_cases huOld : u < reloc.length
            · rw [getElem?_append_left keepPrefix [false] (by omega)] at huKeep
              obtain ⟨uNew, hRelU, huNewLt, hEvalU⟩ := hMap u huOld huKeep
              refine ⟨uNew, ?_, huNewLt, ?_⟩
              · rw [getElem?_append_left reloc [gOut.length] huOld]
                exact hRelU
              · rw [hEvalU]
                symm
                exact getElem?_append_left accOrig
                  [evalMultiOp19 inputs node.op (node.parents.map (fun p => (accOrig[p]?).getD 0))]
                  (by omega)
            · have huEq : u = keepPrefix.length := by
                change u < (reloc ++ [gOut.length]).length at huLt
                simp only [List.length_append, List.length_cons, List.length_nil] at huLt
                omega
              subst huEq
              have hat : (keepPrefix ++ [false])[keepPrefix.length]? = some false :=
                getElem?_append_at keepPrefix false []
              rw [hat] at huKeep
              contradiction
        apply ih restK keepNext accNext relocNext gOut hLen hInLen
        · rw [hRelocNextLen]; exact hWfRest
        · exact hBoxRest
        · intro idx nd hnd hkp p hp
          rw [← hKeepAssoc] at hkp ⊢
          rw [hRelocNextLen, show reloc.length + 1 + idx = reloc.length + (idx + 1) by omega] at hkp
          exact hClosed (idx + 1) nd hnd hkp p hp
        · exact hInvNext
        · exact hWfOut
        · exact hBoxOut
      | true =>
        simp only [compactLoop19, ↓reduceIte]
        let nodeNew : MultiNode19 :=
          { node with parents := node.parents.map (fun u => (reloc[u]?).getD 0) }
        let gOutNext := gOut ++ [nodeNew]
        have hNodeClosed : ∀ p ∈ node.parents, keepPrefix[p]? = some true := by
          intro p hp
          have hpLt : p < reloc.length := hNodeParLt p hp
          have hSelfTrue : (keepPrefix ++ (true :: restK))[reloc.length + 0]? = some true := by
            rw [show reloc.length + 0 = keepPrefix.length by omega]
            exact getElem?_append_at keepPrefix true restK
          have hpAll := hClosed 0 node rfl hSelfTrue p hp
          rw [getElem?_append_left keepPrefix (true :: restK) (by omega)] at hpAll
          exact hpAll
        have hWfOutNext : WellFormedDAG19 numInputs gOutNext = true := by
          unfold WellFormedDAG19 at hWfOut ⊢
          change wellFormedDAGFrom19 numInputs 0 (gOut ++ [nodeNew]) = true
          rw [wellFormedDAGFrom19_append_local, hWfOut]
          simp only [Nat.zero_add, Bool.true_and, wellFormedDAGFrom19, WellFormedNode19,
            Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, trivial⟩
          · intro pNew hpNew
            change pNew ∈ node.parents.map (fun u => (reloc[u]?).getD 0) at hpNew
            rcases List.mem_map.mp hpNew with ⟨u, huPar, rfl⟩
            obtain ⟨uNew, hRelU, huNewLt, _⟩ := hMap u (hNodeParLt u huPar) (hNodeClosed u huPar)
            rw [hRelU]
            exact huNewLt
          · change node.domainBox.length = (node.parents.map (fun u => (reloc[u]?).getD 0)).length
            rw [List.length_map]
            exact hDomLen
          · change node.jacobian.length = (node.parents.map (fun u => (reloc[u]?).getD 0)).length
            rw [List.length_map]
            exact hJacLen
          · change WellFormedOpArity19 numInputs (node.parents.map (fun u => (reloc[u]?).getD 0)).length node.op = true
            rw [List.length_map]
            exact hArity
        have hPValsEq :
            nodeNew.parents.map (fun p' => ((evalMulti19 gOut inputs)[p']?).getD 0) =
            node.parents.map (fun u => (accOrig[u]?).getD 0) := by
          change (node.parents.map (fun u => (reloc[u]?).getD 0)).map
              (fun p' => ((evalMulti19 gOut inputs)[p']?).getD 0) =
            node.parents.map (fun u => (accOrig[u]?).getD 0)
          rw [List.map_map]
          apply list_eq_map_of_pointwise
          intro u huPar
          obtain ⟨uNew, hRelU, _, hEvalU⟩ := hMap u (hNodeParLt u huPar) (hNodeClosed u huPar)
          change ((evalMulti19 gOut inputs)[((reloc[u]?).getD 0)]?).getD 0 = (accOrig[u]?).getD 0
          rw [hRelU]
          simp only [Option.getD_some]
          rw [hEvalU]
        have hBoxOutNext : AllNodesInDomainBox19 gOutNext inputs = true := by
          unfold AllNodesInDomainBox19 at hBoxOut ⊢
          change allStepsInBoxLoop19 inputs (gOut ++ [nodeNew]) [] = true
          rw [allStepsInBoxLoop19_append_local, hBoxOut]
          simp only [Bool.true_and, allStepsInBoxLoop19, Bool.and_eq_true]
          refine ⟨?_, trivial⟩
          change checkDomainBoxes19 node.domainBox
            (nodeNew.parents.map (fun p' => ((evalMulti19 gOut inputs)[p']?).getD 0)) = true
          rw [hPValsEq]
          exact hBoxNode
        have hOneStep := compactLoop19_sound inputs [node] [true] keepPrefix accOrig reloc gOut
          rfl
          (by
            simp only [isTopoFrom19, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
            exact ⟨hNodeParLt, trivial⟩)
          (by
            intro idx nd hnd hkp p hp
            cases idx with
            | zero =>
              have heq := Option.some.inj hnd
              subst heq
              have hpLt : p < reloc.length := hNodeParLt p hp
              rw [getElem?_append_left keepPrefix [true] (by omega)]
              exact hNodeClosed p hp
            | succ idx' => cases idx' <;> contradiction)
          ⟨hAccLen, hKeepLen, hOutTopo, hOutLe, hMap⟩
        simp only [compactLoop19, ↓reduceIte, evalMultiLoop19_cons, evalMultiLoop19_nil] at hOneStep
        apply ih restK keepNext accNext relocNext gOutNext hLen hInLen
        · rw [hRelocNextLen]; exact hWfRest
        · exact hBoxRest
        · intro idx nd hnd hkp p hp
          rw [← hKeepAssoc] at hkp ⊢
          rw [hRelocNextLen, show reloc.length + 1 + idx = reloc.length + (idx + 1) by omega] at hkp
          exact hClosed (idx + 1) nd hnd hkp p hp
        · exact hOneStep
        · exact hWfOutNext
        · exact hBoxOutNext

/-- **Checked Array Evaluation Preservation Under Graph Relocation**:
    Whenever `evalMultiArrayChecked19 g inputs = some outArr` succeeds (zero silent defaults,
    all nodes arity-valid and inside domain boxes), `relocateDAG19 g roots` ALSO passes
    `evalMultiArrayChecked19` (`= some relocArr`) and preserves every root `r in roots` (`r < g.length`). -/
theorem relocateDAG19_preserves_checked_array_roots
    (g : MultiDAG19) (roots : List Nat) (inputs outArr : Array Int)
    (hOk : evalMultiArrayChecked19 g inputs = some outArr)
    (r : Nat) (hrMem : r ∈ roots) (hrLt : r < g.length) :
    let res := relocateDAG19 g roots
    ∃ relocArr rNew,
      evalMultiArrayChecked19 res.1 inputs = some relocArr ∧
      WellFormedDAG19 inputs.size res.1 = true ∧
      res.2[r]? = some rNew ∧
      rNew < relocArr.size ∧
      relocArr.toList[rNew]? = outArr.toList[r]? := by
  dsimp only
  obtain ⟨hwf, hbox, hOutList⟩ := array_checked_eval_sound_and_eq_list19 g inputs outArr hOk
  have hTopo : IsTopologicalDAG19 g = true :=
    Spine19.wellFormedDAG19_implies_topological inputs.size g hwf
  have hKeepLen : (reverseReachMask19 g roots).length = g.length := by
    unfold reverseReachMask19
    rw [revMarkFrom19_length, setManyTrue19_length, List.length_replicate]
  have hClosed :
      ∀ (idx : Nat) (nd : MultiNode19), g[idx]? = some nd →
        ([] ++ reverseReachMask19 g roots)[0 + idx]? = some true →
        ∀ p ∈ nd.parents, ([] ++ reverseReachMask19 g roots)[p]? = some true := by
    intro idx nd hnd hkp p hp
    simp only [List.nil_append] at hkp ⊢
    unfold reverseReachMask19 at hkp ⊢
    exact revMarkFrom19_parent_closed 0 g (setManyTrue19 (List.replicate g.length false) roots)
      hTopo (by rw [setManyTrue19_length, List.length_replicate]; omega) idx nd hnd hkp p hp
  have hInitInv : CompactLoopInv19 inputs.toList [] [] [] [] := by
    refine ⟨rfl, rfl, rfl, Nat.le_refl 0, ?_⟩
    intro u hu
    simp at hu
  have hInLen : inputs.toList.length = inputs.size := by simp
  obtain ⟨hWfReloc, hBoxReloc⟩ :=
    compactLoop19_preserves_wf_and_boxes inputs.size inputs.toList g
      (reverseReachMask19 g roots) [] [] [] []
      hKeepLen.symm hInLen hwf hbox hClosed hInitInv rfl rfl
  change WellFormedDAG19 inputs.size (relocateDAG19 g roots).1 = true at hWfReloc
  change AllNodesInDomainBox19 (relocateDAG19 g roots).1 inputs.toList = true at hBoxReloc
  have hWfRelocList : WellFormedDAG19 inputs.toList.length (relocateDAG19 g roots).1 = true := by
    rw [hInLen]
    exact hWfReloc
  have hCheckedList : evalMultiChecked19 (relocateDAG19 g roots).1 inputs.toList =
      some (evalMulti19 (relocateDAG19 g roots).1 inputs.toList) :=
    Spine19.wellFormedDAG_evalChecked_eq_some (relocateDAG19 g roots).1 inputs.toList
      hWfRelocList hBoxReloc
  have hMapEq := Spine19.evalMultiArrayChecked19_toList_eq (relocateDAG19 g roots).1 inputs
  rw [hCheckedList] at hMapEq
  cases hArrOpt : evalMultiArrayChecked19 (relocateDAG19 g roots).1 inputs with
  | none =>
    rw [hArrOpt] at hMapEq
    contradiction
  | some relocArr =>
    rw [hArrOpt] at hMapEq
    dsimp only [Option.map] at hMapEq
    have hRelocList : relocArr.toList = evalMulti19 (relocateDAG19 g roots).1 inputs.toList :=
      Option.some.inj hMapEq
    obtain ⟨rNew, hMapR, hrNewLt, hValEq⟩ :=
      relocateDAG19_preserves_roots g roots inputs.toList hTopo r hrMem hrLt
    have hSizeEq : relocArr.size = (relocateDAG19 g roots).1.length := by
      have hs : relocArr.size = relocArr.toList.length := by simp
      rw [hs, hRelocList, evalMulti19_length]
    refine ⟨relocArr, rNew, rfl, hWfReloc, hMapR, by omega, ?_⟩
    rw [hRelocList, hOutList, hValEq]

private theorem compactLoop19_cost_le (bitWidth : Nat) (gRem : MultiDAG19) :
    ∀ (kRem : List Bool) (reloc : List Nat) (gOut : MultiDAG19),
      leCostVec19 (dagArrayExecCost19 bitWidth (compactLoop19 gRem kRem reloc gOut).1)
        (CostVec19.add (dagArrayExecCost19 bitWidth gOut) (dagArrayExecCost19 bitWidth gRem)) := by
  induction gRem with
  | nil =>
    intro kRem reloc gOut
    simp only [compactLoop19, dagArrayExecCost19_nil]
    cases dagArrayExecCost19 bitWidth gOut
    unfold CostVec19.zero CostVec19.add leCostVec19
    dsimp only
    omega
  | cons node restG ih =>
    intro kRem reloc gOut
    cases kRem with
    | nil =>
      simp only [compactLoop19]
      cases dagArrayExecCost19 bitWidth gOut
      cases dagArrayExecCost19 bitWidth (node :: restG)
      unfold CostVec19.add leCostVec19
      dsimp only
      omega
    | cons flag restK =>
      cases flag with
      | false =>
        simp only [compactLoop19, Bool.false_eq_true, ↓reduceIte, dagArrayExecCost19_cons]
        have hSub := ih restK (reloc ++ [gOut.length]) gOut
        have hStep :
            leCostVec19
              (CostVec19.add (dagArrayExecCost19 bitWidth gOut) (dagArrayExecCost19 bitWidth restG))
              (CostVec19.add (dagArrayExecCost19 bitWidth gOut)
                (CostVec19.add (multiNodeArrayExecCost19 bitWidth node)
                  (dagArrayExecCost19 bitWidth restG))) := by
          cases dagArrayExecCost19 bitWidth gOut
          cases multiNodeArrayExecCost19 bitWidth node
          cases dagArrayExecCost19 bitWidth restG
          unfold CostVec19.add leCostVec19
          dsimp only
          omega
        exact leCostVec19_trans hSub hStep
      | true =>
        simp only [compactLoop19, ↓reduceIte, dagArrayExecCost19_cons]
        let nodeNew : MultiNode19 :=
          { node with parents := node.parents.map (fun u => (reloc[u]?).getD 0) }
        have hNodeCostEq :
            multiNodeArrayExecCost19 bitWidth nodeNew =
            multiNodeArrayExecCost19 bitWidth node := by
          unfold multiNodeArrayExecCost19
          have hplen : nodeNew.parents.length = node.parents.length := by
            change (node.parents.map (fun u => (reloc[u]?).getD 0)).length = node.parents.length
            rw [List.length_map]
          have hop : nodeNew.op = node.op := rfl
          rw [hplen, hop]
        have hSub := ih restK (reloc ++ [gOut.length]) (gOut ++ [nodeNew])
        rw [dagArrayExecCost19_append, dagArrayExecCost19_cons, dagArrayExecCost19_nil,
          hNodeCostEq] at hSub
        have hAssoc :
            CostVec19.add
              (CostVec19.add (dagArrayExecCost19 bitWidth gOut)
                (CostVec19.add (multiNodeArrayExecCost19 bitWidth node) CostVec19.zero))
              (dagArrayExecCost19 bitWidth restG) =
            CostVec19.add (dagArrayExecCost19 bitWidth gOut)
              (CostVec19.add (multiNodeArrayExecCost19 bitWidth node)
                (dagArrayExecCost19 bitWidth restG)) := by
          cases dagArrayExecCost19 bitWidth gOut
          cases multiNodeArrayExecCost19 bitWidth node
          cases dagArrayExecCost19 bitWidth restG
          simp only [CostVec19.zero, CostVec19.add, Nat.add_zero, Nat.add_assoc]
        rw [hAssoc] at hSub
        exact hSub

/-- **Active-Cone Relocation Monotonically Reduces Shared `dagArrayExecCost19`**:
    Relocating `g` to its active ancestor cone never increases any of the 7 cost components
    of the shared concrete execution meter `Spine19.dagArrayExecCost19`. -/
theorem relocateDAG19_reduces_array_exec_cost19
    (bitWidth : Nat) (g : MultiDAG19) (roots : List Nat) :
    leCostVec19 (dagArrayExecCost19 bitWidth (relocateDAG19 g roots).1)
      (dagArrayExecCost19 bitWidth g) := by
  unfold relocateDAG19
  have h := compactLoop19_cost_le bitWidth g (reverseReachMask19 g roots) [] []
  rw [dagArrayExecCost19_nil] at h
  have hZeroAdd : CostVec19.add CostVec19.zero (dagArrayExecCost19 bitWidth g) =
      dagArrayExecCost19 bitWidth g := by
    cases dagArrayExecCost19 bitWidth g
    simp [CostVec19.zero, CostVec19.add]
  rw [hZeroAdd] at h
  exact h

def nodeKnotCount19 (node : MultiNode19) : Nat :=
  match node.op with
  | .pwlUnary _ _ knots => knots.length
  | _ => 0

def totalKnots19 (g : MultiDAG19) : Nat :=
  listSumNat (g.map nodeKnotCount19)

/-- Honest polynomial certificate construction & online verification complexity vector (`certComplexity19`),
    explicitly summing all `|E|` parent edges, all PWL knot entries, node bitwidth `b`,
    certified accumulator bitwidth `b_c = 2*b + padBits + 2`, and active memory words `activeWords`. -/
def certComplexity19 (g : MultiDAG19)
    (numHeads bitWidth padBits activeWords : Nat) : CostVec19 :=
  let numV    := g.length
  let numE    := totalParentEdges19 g
  let numK    := totalKnots19 g
  let accBits := 2 * bitWidth + padBits + 2
  let certSteps := (numHeads + 1) * (numV + numE) + numK
  { arithOps  := numV + numE
    bitOps    := (numV + numE) * bitWidth * accBits + certSteps * accBits * accBits
    memBytes  := (numV + numE + numK) * bitWidth + (numV * (numHeads + 2) + 2 * activeWords) * accBits
    lutBytes  := numK * bitWidth
    certOps   := certSteps
    rescueOps := 0
    humanOps  := 0 }

/-- Combined concrete `evalMultiArrayChecked19` online execution + certificate complexity vector,
    binding `GroupD19` directly to `Spine19.dagArrayExecCost19`. -/
def fullDAGCertAndArrayExecCost19 (g : MultiDAG19)
    (numHeads bitWidth padBits activeWords : Nat) : CostVec19 :=
  CostVec19.add (dagArrayExecCost19 bitWidth g)
    (certComplexity19 g numHeads bitWidth padBits activeWords)

private theorem listSumNat_map_const {α : Type} (xs : List α) (c : Nat) :
    listSumNat (xs.map (fun _ => c)) = xs.length * c := by
  induction xs with
  | nil => simp
  | cons _ rest ih =>
    simp only [List.map_cons, listSumNat_cons, ih, List.length_cons]
    rw [Nat.add_mul]
    omega

private theorem dagArrayExecCost19_length_le_arith (bitWidth : Nat) (g : MultiDAG19) :
    g.length ≤ (dagArrayExecCost19 bitWidth g).arithOps := by
  induction g with
  | nil => simp [dagArrayExecCost19, CostVec19.zero]
  | cons node rest ih =>
    simp only [List.length_cons, dagArrayExecCost19_cons, CostVec19.add]
    have hNodePos : 1 ≤ (multiNodeArrayExecCost19 bitWidth node).arithOps := by
      unfold multiNodeArrayExecCost19
      cases node.op <;> dsimp only <;> omega
    omega

/-- Widened multi-precision accumulator bitwidth `bw + 2*kBits + 2` proven sufficient to hold
    all `k`-vector LayerNorm squared centering & variance intermediates (`<= 4*k^3*2^(2*bw) + floor^2`)
    without wraparound. -/
def layerNormWidenedAccBits19 (bw kBits : Nat) : Nat :=
  bw + 2 * kBits + 2

/-- **Full `k`-Vector `LayerNorm` Subgraph Edge & Widened-Bitwidth Cost Accounting Theorem**:
    `compileFullLayerNormNodes19` explicitly materializes all `3*k + 2` mean-centering, squaring,
    variance-plus-floor, square-root, and quotient nodes along with all `k^2 + 5*k + 1` parent edges,
    and bills every node and edge in both `dagArrayExecCost19` and `certComplexity19` at the
    widened multi-precision intermediate bitwidth `lnAccBits = layerNormWidenedAccBits19 bitWidth kBits`
    (`= bitWidth + 2*kBits + 2`), never under-billing squared variance intermediates at narrow `bitWidth`. -/
theorem full_layernorm_subgraph_edges_and_cost19
    (baseIdx : Nat) (inParents : List Nat)
    (inBox centeredBox sqBox varBox sigmaBox : Cell18.Box)
    (scaleDiv epsFloor : Nat) (gamma beta : Int) (sqrtKnots : Cell18.Knots)
    (sqrtDef normDef numHeads bitWidth kBits padBits activeWords : Nat) :
    let k := inParents.length
    let lnAccBits := layerNormWidenedAccBits19 bitWidth kBits
    let lnDAG := compileFullLayerNormNodes19 baseIdx inParents inBox centeredBox sqBox varBox sigmaBox
      scaleDiv epsFloor gamma beta sqrtKnots sqrtDef normDef
    let execC := dagArrayExecCost19 lnAccBits lnDAG
    let certC := certComplexity19 lnDAG numHeads lnAccBits padBits activeWords
    lnDAG.length = 3 * k + 2 ∧
    totalParentEdges19 lnDAG = k * k + 5 * k + 1 ∧
    bitWidth < lnAccBits ∧
    3 * k + 2 ≤ execC.arithOps ∧
    k * k + 5 * k + 1 ≤ certC.arithOps ∧
    leCostVec19 execC (fullDAGCertAndArrayExecCost19 lnDAG numHeads lnAccBits padBits activeWords) := by
  dsimp only
  let k := inParents.length
  let lnAccBits := layerNormWidenedAccBits19 bitWidth kBits
  let lnDAG := compileFullLayerNormNodes19 baseIdx inParents inBox centeredBox sqBox varBox sigmaBox
    scaleDiv epsFloor gamma beta sqrtKnots sqrtDef normDef
  have hLen : lnDAG.length = 3 * k + 2 :=
    Spine19.compileFullLayerNormNodes19_length baseIdx inParents inBox centeredBox sqBox varBox sigmaBox
      scaleDiv epsFloor gamma beta sqrtKnots sqrtDef normDef
  have hEdges : totalParentEdges19 lnDAG = k * k + 5 * k + 1 := by
    change listSumNat ((compileFullLayerNormNodes19 baseIdx inParents inBox centeredBox sqBox varBox sigmaBox
      scaleDiv epsFloor gamma beta sqrtKnots sqrtDef normDef).map (fun node => node.parents.length)) =
      k * k + 5 * k + 1
    unfold compileFullLayerNormNodes19
    dsimp only
    rw [map_append_local, map_append_local, map_append_local,
      listSumNat_append, listSumNat_append, listSumNat_append]
    simp only [List.map_map]
    have hRangeLen : (rangeFrom19 0 k).length = k := rangeFrom19_length 0 k
    have hC : listSumNat ((rangeFrom19 0 k).map ((fun node : MultiNode19 => node.parents.length) ∘
        fun i => { parents := inParents, op := .affineDot 1 0 (centeringWeights19 k i),
                   domainBox := List.replicate k inBox, localDef := 0,
                   jacobian := centeringWeights19 k i, hessian2 := 0 })) = k * k := by
      change listSumNat ((rangeFrom19 0 k).map (fun _ => inParents.length)) = k * k
      rw [listSumNat_map_const, hRangeLen]
    have hSq : listSumNat ((rangeFrom19 0 k).map ((fun node : MultiNode19 => node.parents.length) ∘
        fun i => { parents := [baseIdx + i, baseIdx + i], op := .elemMul 1,
                   domainBox := [centeredBox, centeredBox], localDef := 0,
                   jacobian := [centeredBox.mag, centeredBox.mag], hessian2 := 2 })) = k * 2 := by
      change listSumNat ((rangeFrom19 0 k).map (fun _ => 2)) = k * 2
      rw [listSumNat_map_const, hRangeLen]
    have hOut : listSumNat ((rangeFrom19 0 k).map ((fun node : MultiNode19 => node.parents.length) ∘
        fun i => { parents := [baseIdx + i, baseIdx + 2 * k + 1],
                   op := .layerNorm scaleDiv epsFloor (gamma * (k : Int)) beta,
                   domainBox := [centeredBox, sigmaBox], localDef := normDef,
                   jacobian := [iabs (gamma * (k : Int)), centeredBox.mag], hessian2 := 2 })) = k * 2 := by
      change listSumNat ((rangeFrom19 0 k).map (fun _ => 2)) = k * 2
      rw [listSumNat_map_const, hRangeLen]
    rw [hC, hSq, hOut]
    dsimp only [List.map]
    simp only [List.length_map, rangeFrom19_length, List.length_cons, List.length_nil,
      listSumNat_cons, listSumNat_nil]
    have hkDef : inParents.length = k := rfl
    rw [hkDef]
    omega
  have hWidenLt : bitWidth < lnAccBits := by
    change bitWidth < layerNormWidenedAccBits19 bitWidth kBits
    unfold layerNormWidenedAccBits19
    omega
  have hArithExec : 3 * k + 2 ≤ (dagArrayExecCost19 lnAccBits lnDAG).arithOps := by
    rw [← hLen]
    exact dagArrayExecCost19_length_le_arith lnAccBits lnDAG
  have hArithCert : k * k + 5 * k + 1 ≤
      (certComplexity19 lnDAG numHeads lnAccBits padBits activeWords).arithOps := by
    unfold certComplexity19
    dsimp only
    rw [hLen, hEdges]
    omega
  have hLeFull : leCostVec19 (dagArrayExecCost19 lnAccBits lnDAG)
      (fullDAGCertAndArrayExecCost19 lnDAG numHeads lnAccBits padBits activeWords) := by
    unfold fullDAGCertAndArrayExecCost19
    cases dagArrayExecCost19 lnAccBits lnDAG
    cases certComplexity19 lnDAG numHeads lnAccBits padBits activeWords
    unfold CostVec19.add leCostVec19
    dsimp only
    omega
  exact ⟨hLen, hEdges, hWidenLt, hArithExec, hArithCert, hLeFull⟩

/-- **Honest Polynomial Certificate Complexity Accounting Theorem**:
    `certComplexity19` accounts for all `|E|` parent edges, scales strictly with bitwidth `b` and
    accumulator bitwidth `2*b + padBits + 2`, charges full LUT residency `totalKnots * b` plus
    `2 * activeWords * accBits` active memory words, and satisfies an explicit polynomial upper bound
    in `(|V| + |E| + totalKnots)`, `numHeads`, `bitWidth`, `padBits`, and `activeWords`. -/
theorem certComplexity19_honest_polynomial_bound
    (g : MultiDAG19) (numHeads bitWidth padBits activeWords : Nat) :
    let c := certComplexity19 g numHeads bitWidth padBits activeWords
    let accBits := 2 * bitWidth + padBits + 2
    let sizeVEK := g.length + totalParentEdges19 g + totalKnots19 g
    totalParentEdges19 g ≤ c.arithOps ∧
    g.length + totalParentEdges19 g ≤ c.certOps ∧
    totalKnots19 g * bitWidth = c.lutBytes ∧
    c.lutBytes + 2 * activeWords * accBits ≤ c.memBytes ∧
    (g.length + totalParentEdges19 g) * bitWidth * accBits ≤ c.bitOps ∧
    c.certOps ≤ (numHeads + 2) * sizeVEK ∧
    c.bitOps ≤ (numHeads + 3) * sizeVEK * accBits * accBits := by
  dsimp only
  unfold certComplexity19
  dsimp only
  let numV := g.length
  let numE := totalParentEdges19 g
  let numK := totalKnots19 g
  let accBits := 2 * bitWidth + padBits + 2
  have h1 : numE ≤ numV + numE := by omega
  have h2 : numV + numE ≤ (numHeads + 1) * (numV + numE) + numK := by
    have hm : 1 * (numV + numE) ≤ (numHeads + 1) * (numV + numE) :=
      Nat.mul_le_mul_right (numV + numE) (by omega)
    omega
  have hCertPoly : (numHeads + 1) * (numV + numE) + numK ≤
      (numHeads + 2) * (numV + numE + numK) := by
    rw [Nat.mul_add (numHeads + 2) (numV + numE) numK]
    have ha : (numHeads + 1) * (numV + numE) ≤ (numHeads + 2) * (numV + numE) :=
      Nat.mul_le_mul_right (numV + numE) (by omega)
    have hb : 1 * numK ≤ (numHeads + 2) * numK :=
      Nat.mul_le_mul_right numK (by omega)
    omega
  have hBitPoly :
      (numV + numE) * bitWidth * accBits +
        ((numHeads + 1) * (numV + numE) + numK) * accBits * accBits ≤
      (numHeads + 3) * (numV + numE + numK) * accBits * accBits := by
    have hbw : bitWidth ≤ accBits := by change bitWidth ≤ 2 * bitWidth + padBits + 2; omega
    have hTerm1 : (numV + numE) * bitWidth * accBits ≤
        (numV + numE + numK) * accBits * accBits := by
      have ha : (numV + numE) * bitWidth ≤ (numV + numE + numK) * accBits :=
        Nat.mul_le_mul (by omega) hbw
      exact Nat.mul_le_mul_right accBits ha
    have hTerm2 : ((numHeads + 1) * (numV + numE) + numK) * accBits * accBits ≤
        ((numHeads + 2) * (numV + numE + numK)) * accBits * accBits :=
      Nat.mul_le_mul_right accBits (Nat.mul_le_mul_right accBits hCertPoly)
    have hSplit : (numHeads + 3) * (numV + numE + numK) * accBits * accBits =
        (numV + numE + numK) * accBits * accBits +
        ((numHeads + 2) * (numV + numE + numK)) * accBits * accBits := by
      have hs : (numHeads + 3) * (numV + numE + numK) =
          1 * (numV + numE + numK) + (numHeads + 2) * (numV + numE + numK) := by
        rw [← Nat.add_mul]
        exact congrArg (fun z => z * (numV + numE + numK)) (by omega : numHeads + 3 = 1 + (numHeads + 2))
      rw [hs, Nat.add_mul, Nat.add_mul]
      have hone : 1 * (numV + numE + numK) = numV + numE + numK := by omega
      rw [hone]
    omega
  refine ⟨h1, h2, rfl, ?_, ?_, hCertPoly, hBitPoly⟩
  · have hkn : numK * bitWidth ≤ (numV + numE + numK) * bitWidth :=
      Nat.mul_le_mul_right bitWidth (by omega)
    change numK * bitWidth + 2 * activeWords * accBits ≤
      (numV + numE + numK) * bitWidth + (numV * (numHeads + 2) + 2 * activeWords) * accBits
    rw [Nat.add_mul (numV * (numHeads + 2)) (2 * activeWords) accBits]
    omega
  · omega

/-! ### Bounded Binary-Search `intSqrtFastD19`, Shared-Once `LayerNorm` Executor,
    Widened Intermediate Bitwidth Proof & Checked Success-Path-Only Billing -/

/-- Bounded binary-search integer square-root loop running in exactly `steps` halving steps
    (eliminating unary `n + 1 -> n` recursion whose cost `Theta(2^(2*bw))` is exponential in bitwidth). -/
def bsearchSqrtD19 : Nat → Nat → Nat → Nat → Nat
  | 0, lo, _, _ => lo
  | steps + 1, lo, hi, n =>
    let mid := (lo + hi) / 2
    if mid * mid ≤ n then bsearchSqrtD19 steps mid hi n
    else bsearchSqrtD19 steps lo mid n

/-- Fast `O(accBits)` floor integer square root over `[0, 2^accBits)` executing exactly `accBits` steps. -/
def intSqrtFastD19 (accBits n : Nat) : Nat :=
  bsearchSqrtD19 accBits 0 (2 ^ accBits) n

private theorem pow2_pos_local (m : Nat) : 0 < 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ]
    omega

private theorem pow2_mono_local {a b : Nat} (hab : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  have hsplit : b = a + (b - a) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ 2 ^ (b - a) := pow2_pos_local (b - a)
  have hm := Nat.mul_le_mul_left (2 ^ a) hpos
  omega

private theorem bsearchSqrtD19_inv (steps : Nat) :
    ∀ (lo hi n : Nat),
      lo < hi →
      hi - lo ≤ 2 ^ steps →
      lo * lo ≤ n →
      n < hi * hi →
      let s := bsearchSqrtD19 steps lo hi n
      s * s ≤ n ∧ n < (s + 1) * (s + 1) := by
  induction steps with
  | zero =>
    intro lo hi n hlt hspan hlo hhi
    dsimp only [bsearchSqrtD19]
    change hi - lo ≤ 1 at hspan
    have heq : hi = lo + 1 := by omega
    subst heq
    exact ⟨hlo, hhi⟩
  | succ t ih =>
    intro lo hi n hlt hspan hlo hhi
    have hpow : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by
      rw [Nat.pow_succ]
      omega
    by_cases hgap : hi = lo + 1
    · subst hgap
      have hmid : (lo + (lo + 1)) / 2 = lo := by omega
      dsimp only [bsearchSqrtD19]
      rw [hmid, if_pos hlo]
      exact ih lo (lo + 1) n (by omega) (by omega) hlo hhi
    · have hmidLo : lo < (lo + hi) / 2 := by omega
      have hmidHi : (lo + hi) / 2 < hi := by omega
      have hspan1 : hi - (lo + hi) / 2 ≤ 2 ^ t := by omega
      have hspan2 : (lo + hi) / 2 - lo ≤ 2 ^ t := by omega
      dsimp only [bsearchSqrtD19]
      by_cases hcmp : ((lo + hi) / 2) * ((lo + hi) / 2) ≤ n
      · rw [if_pos hcmp]
        exact ih ((lo + hi) / 2) hi n hmidHi hspan1 hcmp hhi
      · rw [if_neg hcmp]
        have hltMid : n < ((lo + hi) / 2) * ((lo + hi) / 2) := by omega
        exact ih lo ((lo + hi) / 2) n hmidLo hspan2 hlo hltMid

private theorem floor_sqrt_unique_local {s1 s2 n : Nat}
    (h1 : s1 * s1 ≤ n ∧ n < (s1 + 1) * (s1 + 1))
    (h2 : s2 * s2 ≤ n ∧ n < (s2 + 1) * (s2 + 1)) :
    s1 = s2 := by
  by_cases hlt1 : s1 < s2
  · have hle1 : s1 + 1 ≤ s2 := by omega
    have hm1 := Nat.mul_le_mul hle1 hle1
    omega
  · by_cases hlt2 : s2 < s1
    · have hle2 : s2 + 1 ≤ s1 := by omega
      have hm2 := Nat.mul_le_mul hle2 hle2
      omega
    · omega

/-- **Binary-Search `O(accBits)` Integer Square Root Equivalence Theorem**:
    For every `n < (2^accBits)^2`, `intSqrtFastD19 accBits n` (executing strictly `accBits` halving steps,
    linear in bitwidth) equals the inductive reference specification `Spine19.intSqrt19 n`. -/
theorem intSqrtFastD19_eq_intSqrt19 (accBits n : Nat)
    (hBound : n < (2 ^ accBits) * (2 ^ accBits)) :
    intSqrtFastD19 accBits n = intSqrt19 n := by
  have hpos : 0 < 2 ^ accBits := pow2_pos_local accBits
  have hFastSpec := bsearchSqrtD19_inv accBits 0 (2 ^ accBits) n hpos (by omega) (by omega) hBound
  have hRefSpec := Spine19.intSqrt19_spec n
  exact floor_sqrt_unique_local hFastSpec hRefSpec

/-- Shared-once `O(k + accBits)` `k`-vector LayerNorm executor: computes centered vector `cs`,
    scaled variance-plus-floor `varArg`, and binary-search `intSqrtFastD19 accBits varArg` ONCE
    before mapping the `k` normalized coordinates (never recomputing variance/sqrt per coordinate). -/
def fullLayerNormFastD19 (accBits scaleDiv epsFloor : Nat) (gamma beta : Int)
    (xs : List Int) : List Int :=
  let k := xs.length
  let cs := centerVec19 xs
  let f := if epsFloor = 0 then 1 else epsFloor
  let varArg := k * (sumSqInt19 cs).toNat + f * f
  let sigma := (intSqrtFastD19 accBits varArg : Int)
  let denom := sigma * effScale19 scaleDiv
  let gScale := gamma * (k : Int)
  cs.map (fun ci => beta + Delta.nearest denom (gScale * ci))

private theorem iabs_sub_le_local (a b : Int) :
    iabs (a - b) ≤ iabs a + iabs b := by
  unfold iabs
  split <;> split <;> split <;> omega

private theorem listSumInt_iabs_le_local (xs : List Int) (M : Int)
    (hX : ∀ x ∈ xs, iabs x ≤ M) :
    iabs (listSumInt xs) ≤ (xs.length : Int) * M := by
  induction xs with
  | nil =>
    dsimp only [listSumInt, List.length]
    unfold iabs
    split <;> omega
  | cons x rest ih =>
    simp only [listSumInt_cons, List.length_cons]
    have hadd := iabs_add_le x (listSumInt rest)
    have hx := hX x List.mem_cons_self
    have htl := ih (fun y hy => hX y (List.mem_cons_of_mem _ hy))
    rw [show ((rest.length + 1 : Nat) : Int) = (rest.length : Int) + 1 by omega,
      Int.add_mul, Int.one_mul]
    omega

private theorem sumSqInt19_le_local (cs : List Int) (C : Nat)
    (hC : ∀ c ∈ cs, iabs c ≤ (C : Int)) :
    sumSqInt19 cs ≤ ((cs.length * (C * C) : Nat) : Int) := by
  induction cs with
  | nil =>
    dsimp only [sumSqInt19, List.length]
    omega
  | cons c rest ih =>
    dsimp only [sumSqInt19, List.length]
    have hc := hC c List.mem_cons_self
    have htl := ih (fun y hy => hC y (List.mem_cons_of_mem _ hy))
    have hsqPos : 0 ≤ c * c := by
      by_cases h0 : 0 ≤ c
      · exact Int.mul_nonneg h0 h0
      · rw [← Int.neg_mul_neg c c]
        exact Int.mul_nonneg (by omega) (by omega)
    have hsqAbs : c * c = iabs (c * c) := by
      unfold iabs
      split <;> omega
    rw [hsqAbs, iabs_mul]
    have hm1 := Int.mul_le_mul_of_nonneg_right hc (iabs_nonneg c)
    have hm2 := Int.mul_le_mul_of_nonneg_left hc (by omega : 0 ≤ (C : Int))
    have hCC : (C : Int) * (C : Int) = ((C * C : Nat) : Int) :=
      (nat_mul_cast_int_local C C).symm
    have hStepNat : (rest.length + 1) * (C * C) = C * C + rest.length * (C * C) := by
      rw [Nat.add_mul]
      omega
    rw [hStepNat]
    omega

private theorem sq_mul_sq_local (a b : Nat) :
    a * (a * (b * b)) = (a * b) * (a * b) := by
  have hinner : a * (b * b) = b * (a * b) := by
    have hc : a * b * b = b * a * b :=
      congrArg (fun z => z * b) (Nat.mul_comm a b)
    rw [← Nat.mul_assoc a b b, hc, Nat.mul_assoc b a b]
  rw [hinner, ← Nat.mul_assoc a b (a * b)]

/-- **Shared-Once Fast `LayerNorm` Equivalence & Widened Intermediate Bitwidth Theorem**:
    When `xs.length <= 2^kBits`, `|x_i| <= 2^bw`, and `(if epsFloor = 0 then 1 else epsFloor) <= 2^(bw + kBits)`:
    1. Every centered value `ci in centerVec19 xs` satisfies `|ci| <= 2 * k * 2^bw <= 2^(bw + kBits + 1)`;
    2. The variance-plus-floor square-root argument `varArg` strictly fits inside `(2^accBits)^2`
       for widened accumulator bitwidth `accBits = layerNormWidenedAccBits19 bw kBits` (`= bw + 2*kBits + 2`);
    3. `intSqrtFastD19 accBits varArg = fullLayerNormSigma19 epsFloor xs`;
    4. Shared-once `fullLayerNormFastD19` equals `Spine19.fullLayerNormVec19` coordinate-for-coordinate. -/
theorem fullLayerNormFastD19_widened_accBits_and_equiv19
    (bw kBits scaleDiv epsFloor : Nat) (gamma beta : Int) (xs : List Int)
    (hk : xs.length ≤ 2 ^ kBits)
    (hX : ∀ x ∈ xs, iabs x ≤ ((2 ^ bw : Nat) : Int))
    (hFloor : (if epsFloor = 0 then 1 else epsFloor) ≤ 2 ^ (bw + kBits)) :
    let k := xs.length
    let accBits := layerNormWidenedAccBits19 bw kBits
    let f := if epsFloor = 0 then 1 else epsFloor
    let varArg := fullLayerNormVarNat19 xs + f * f
    (∀ ci ∈ centerVec19 xs,
      iabs ci ≤ ((2 * k * (2 ^ bw) : Nat) : Int) ∧
      iabs ci ≤ ((2 ^ (bw + kBits + 1) : Nat) : Int)) ∧
    varArg < (2 ^ accBits) * (2 ^ accBits) ∧
    intSqrtFastD19 accBits varArg = fullLayerNormSigma19 epsFloor xs ∧
    fullLayerNormFastD19 accBits scaleDiv epsFloor gamma beta xs =
      fullLayerNormVecFast19 accBits scaleDiv epsFloor gamma beta xs ∧
    fullLayerNormFastD19 accBits scaleDiv epsFloor gamma beta xs =
      fullLayerNormVec19 scaleDiv epsFloor gamma beta xs := by
  dsimp only
  let k := xs.length
  let accBits := layerNormWidenedAccBits19 bw kBits
  let f := if epsFloor = 0 then 1 else epsFloor
  let Cmax := 2 ^ (bw + kBits + 1)
  have h2kPow : 2 * k * (2 ^ bw) ≤ Cmax := by
    have h1 : 2 * k ≤ 2 * (2 ^ kBits) := Nat.mul_le_mul_left 2 hk
    have h2 : 2 * (2 ^ kBits) = 2 ^ (kBits + 1) := by
      rw [Nat.pow_succ]
      omega
    rw [h2] at h1
    have h3 := Nat.mul_le_mul_right (2 ^ bw) h1
    rw [← Nat.pow_add, show kBits + 1 + bw = bw + kBits + 1 by omega] at h3
    exact h3
  have hCenterBound : ∀ ci ∈ centerVec19 xs,
      iabs ci ≤ ((2 * k * (2 ^ bw) : Nat) : Int) ∧
      iabs ci ≤ (Cmax : Int) := by
    intro ci hci
    unfold centerVec19 at hci
    rcases List.mem_map.mp hci with ⟨xi, hxi, rfl⟩
    unfold centerCoord19
    have hsub := iabs_sub_le_local ((k : Int) * xi) (listSumInt xs)
    rw [iabs_mul] at hsub
    have hkAbs : iabs (k : Int) = (k : Int) := by
      unfold iabs
      split <;> omega
    rw [hkAbs] at hsub
    have hm1 := Int.mul_le_mul_of_nonneg_left (hX xi hxi) (by omega : 0 ≤ (k : Int))
    have hsum : iabs (listSumInt xs) ≤ (k : Int) * ((2 ^ bw : Nat) : Int) :=
      listSumInt_iabs_le_local xs ((2 ^ bw : Nat) : Int) hX
    have h2kEq : (k : Int) * ((2 ^ bw : Nat) : Int) + (k : Int) * ((2 ^ bw : Nat) : Int) =
        ((2 * k * (2 ^ bw) : Nat) : Int) := by
      have h2kCast : ((2 * k : Nat) : Int) = (k : Int) + (k : Int) := by omega
      rw [nat_mul_cast_int_local (2 * k) (2 ^ bw), h2kCast, Int.add_mul]
    have hFirst : iabs ((k : Int) * xi - listSumInt xs) ≤ ((2 * k * (2 ^ bw) : Nat) : Int) := by
      omega
    exact ⟨hFirst, int_le_trans_local hFirst (natCast_le_of_le_local h2kPow)⟩
  have hCsLen : (centerVec19 xs).length = k := by
    unfold centerVec19
    rw [List.length_map]
  have hSumSqInt := sumSqInt19_le_local (centerVec19 xs) Cmax (fun c hc => (hCenterBound c hc).2)
  rw [hCsLen] at hSumSqInt
  have hToNatLe : (sumSqInt19 (centerVec19 xs)).toNat ≤ k * (Cmax * Cmax) :=
    toNat_le_of_cast_le_local hSumSqInt
  have hVarLe1 : fullLayerNormVarNat19 xs ≤ (2 ^ kBits) * ((2 ^ kBits) * (Cmax * Cmax)) := by
    unfold fullLayerNormVarNat19
    have hInner := Nat.mul_le_mul hk (Nat.le_refl (Cmax * Cmax))
    have hMid : (sumSqInt19 (centerVec19 xs)).toNat ≤ (2 ^ kBits) * (Cmax * Cmax) :=
      Nat.le_trans hToNatLe hInner
    exact Nat.mul_le_mul hk hMid
  let H := 2 ^ (bw + 2 * kBits + 1)
  have hKC : (2 ^ kBits) * Cmax = H := by
    change (2 ^ kBits) * (2 ^ (bw + kBits + 1)) = 2 ^ (bw + 2 * kBits + 1)
    rw [← Nat.pow_add]
    apply congrArg (fun e => 2 ^ e)
    omega
  have hVarLeH : fullLayerNormVarNat19 xs ≤ H * H := by
    rw [← hKC, ← sq_mul_sq_local (2 ^ kBits) Cmax]
    exact hVarLe1
  have hfLeH : f ≤ H :=
    Nat.le_trans hFloor (pow2_mono_local (by omega))
  have hfSqLe : f * f ≤ H * H := Nat.mul_le_mul hfLeH hfLeH
  have h2H : 2 ^ accBits = H + H := by
    change 2 ^ (bw + 2 * kBits + 2) = H + H
    rw [show bw + 2 * kBits + 2 = (bw + 2 * kBits + 1) + 1 by omega, Nat.pow_succ]
    change H * 2 = H + H
    omega
  have hSq2H : (2 ^ accBits) * (2 ^ accBits) = H * H + H * H + (H * H + H * H) := by
    rw [h2H, Nat.add_mul, Nat.mul_add]
  have hHPos : 1 ≤ H := pow2_pos_local (bw + 2 * kBits + 1)
  have hHHPos : 1 ≤ H * H := Nat.mul_le_mul hHPos hHPos
  have hVarArgLt : fullLayerNormVarNat19 xs + f * f < (2 ^ accBits) * (2 ^ accBits) := by
    rw [hSq2H]
    omega
  have hSigmaEq :
      intSqrtFastD19 accBits (fullLayerNormVarNat19 xs + f * f) =
        fullLayerNormSigma19 epsFloor xs := by
    unfold fullLayerNormSigma19 fullLayerNormRadicand19
    exact intSqrtFastD19_eq_intSqrt19 accBits (fullLayerNormVarNat19 xs + f * f) hVarArgLt
  have hSpineFastEq :
      fullLayerNormVecFast19 accBits scaleDiv epsFloor gamma beta xs =
        fullLayerNormVec19 scaleDiv epsFloor gamma beta xs :=
    Spine19.fullLayerNormVecFast19_eq_fullLayerNormVec19 accBits scaleDiv epsFloor
      gamma beta xs hVarArgLt
  have hVecEq :
      fullLayerNormFastD19 accBits scaleDiv epsFloor gamma beta xs =
        fullLayerNormVec19 scaleDiv epsFloor gamma beta xs := by
    unfold fullLayerNormFastD19 fullLayerNormVec19
    dsimp only
    change (centerVec19 xs).map
        (fun ci => beta + Delta.nearest
          ((intSqrtFastD19 accBits (fullLayerNormVarNat19 xs + f * f) : Int) * effScale19 scaleDiv)
          (gamma * (xs.length : Int) * ci)) =
      xs.map (fullLayerNormCoord19 scaleDiv epsFloor gamma beta xs)
    rw [hSigmaEq]
    unfold centerVec19
    rw [List.map_map]
    apply list_eq_map_of_pointwise
    intro xi _
    rfl
  exact ⟨hCenterBound, hVarArgLt, hSigmaEq, hVecEq.trans hSpineFastEq.symm, hVecEq⟩

/-- Structural bitwidth envelope on `MultiNode19` ensuring parent domain boxes lie in `[-2^bw, 2^bw]`,
    fan-in fits in `2^fanBits`, and `affineDot` weights/biases lie in `[-2^bw, 2^bw]` / `[-2^(2*bw), 2^(2*bw)]`. -/
def NodeBoundedByBitWidth19 (bw fanBits : Nat) (node : MultiNode19) : Prop :=
  node.parents.length + 1 ≤ 2 ^ fanBits ∧
  (∀ bx ∈ node.domainBox,
    -((2 ^ bw : Nat) : Int) ≤ bx.lo ∧ bx.hi ≤ ((2 ^ bw : Nat) : Int)) ∧
  match node.op with
  | .affineDot _ bias ws =>
    ws.length ≤ node.parents.length ∧
    iabs bias ≤ ((2 ^ (2 * bw) : Nat) : Int) ∧
    (∀ w ∈ ws, iabs w ≤ ((2 ^ bw : Nat) : Int))
  | _ => True

/-- Whole-DAG bitwidth envelope predicate across all nodes of `g`. -/
def DAGBoundedByBitWidth19 (bw fanBits : Nat) (g : MultiDAG19) : Prop :=
  ∀ node ∈ g, NodeBoundedByBitWidth19 bw fanBits node

/-- Proven widened intermediate bitwidth `2*bw + fanBits + 2` covering `elemMul` products `2^(2*bw)`,
    fan-in `affineDot` accumulators `2^(2*bw + fanBits)`, and LayerNorm intermediates. -/
def widenedDAGBitWidth19 (bw fanBits : Nat) : Nat :=
  2 * bw + fanBits + 2

/-- Success-path-only concrete array execution cost certificate:
    returns `none` whenever `evalMultiArrayChecked19 g inputs` rejects malformed or out-of-box inputs,
    and bills `dagArrayExecCost19` at the widened intermediate bitwidth strictly on verified runs. -/
def checkedSuccessArrayCost19 (bw fanBits : Nat) (g : MultiDAG19) (inputs : Array Int) :
    Option CostVec19 :=
  match evalMultiArrayChecked19 g inputs with
  | none => none
  | some _ => some (dagArrayExecCost19 (widenedDAGBitWidth19 bw fanBits) g)

private theorem checkDomainBoxes19_iabs_le (boxes : List Cell18.Box) (pVals : List Int) (M : Int)
    (hBoxes : ∀ bx ∈ boxes, -M ≤ bx.lo ∧ bx.hi ≤ M)
    (hChk : checkDomainBoxes19 boxes pVals = true) :
    ∀ x ∈ pVals, iabs x ≤ M := by
  induction boxes generalizing pVals with
  | nil =>
    cases pVals with
    | nil =>
      intro _ hx
      simp at hx
    | cons _ _ =>
      simp [checkDomainBoxes19] at hChk
  | cons bx bs ih =>
    cases pVals with
    | nil =>
      simp [checkDomainBoxes19] at hChk
    | cons x xs =>
      simp only [checkDomainBoxes19, Bool.and_eq_true, decide_eq_true_eq] at hChk
      obtain ⟨⟨hLo, hHi⟩, hRest⟩ := hChk
      have hBx := hBoxes bx List.mem_cons_self
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hTail
      · unfold iabs
        split <;> omega
      · exact ih xs (fun b' hb' => hBoxes b' (List.mem_cons_of_mem _ hb')) hRest y hTail

private theorem allStepsInBoxLoop19_at_step (inputs : List Int) (g : MultiDAG19) :
    ∀ (acc : List Int) (k : Nat) (node : MultiNode19),
      g[k]? = some node →
      (∀ p ∈ node.parents, p < acc.length + k) →
      allStepsInBoxLoop19 inputs g acc = true →
      checkDomainBoxes19 node.domainBox
        (node.parents.map (fun p => ((evalMultiLoop19 inputs g acc)[p]?).getD 0)) = true := by
  induction g with
  | nil =>
    intro _ k _ hk
    cases k <;> contradiction
  | cons hd tl ih =>
    intro acc k node hk hpar hbox
    simp only [allStepsInBoxLoop19, Bool.and_eq_true] at hbox
    obtain ⟨hChkHd, hBoxTl⟩ := hbox
    cases k with
    | zero =>
      have heq := Option.some.inj hk
      subst heq
      have hmapEq :
          hd.parents.map (fun p => ((evalMultiLoop19 inputs (hd :: tl) acc)[p]?).getD 0) =
          hd.parents.map (fun p => (acc[p]?).getD 0) := by
        apply list_eq_map_of_pointwise
        intro p hp
        have hpLt : p < acc.length := by
          have h := hpar p hp
          omega
        simp only [evalMultiLoop19_cons]
        have hpStep : p < (evalMultiStep19 inputs acc hd).length := by
          simp only [evalMultiStep19, List.length_append, List.length_cons, List.length_nil]
          omega
        rw [evalMultiLoop19_prefix inputs tl (evalMultiStep19 inputs acc hd) hpStep]
        unfold evalMultiStep19
        rw [getElem?_append_left acc _ hpLt]
      rw [hmapEq]
      exact hChkHd
    | succ kNext =>
      simp only [evalMultiLoop19_cons]
      have hlenEq : (evalMultiStep19 inputs acc hd).length + kNext =
          acc.length + (kNext + 1) := by
        simp only [evalMultiStep19, List.length_append, List.length_cons, List.length_nil]
        omega
      apply ih (evalMultiStep19 inputs acc hd) kNext node hk _ hBoxTl
      intro p hp
      rw [hlenEq]
      exact hpar p hp

/-- **Checked-Array Success-Path-Only Billing & Widened Intermediate Bitwidth Theorem**:
    1. On any rejected run (`evalMultiArrayChecked19 g inputs = none`), `checkedSuccessArrayCost19`
       returns `none` (never issuing execution cost certificates for malformed or out-of-box graphs);
    2. On any verified run (`evalMultiArrayChecked19 g inputs = some outArr`) under
       `DAGBoundedByBitWidth19 bw fanBits g`:
       - `WellFormedDAG19 inputs.size g = true` and `AllNodesInDomainBox19 g inputs.toList = true`;
       - `outArr.toList = (evalMultiArray19 g inputs).toList` and `outArr.toList = evalMulti19 g inputs.toList`;
       - Every evaluated parent input at every node `v` satisfies `|x| <= 2^bw`, every pairwise
         product satisfies `|x * y| <= 2^(widenedDAGBitWidth19 bw fanBits)`, and every `affineDot`
         pre-rounding accumulator fits inside `2^(widenedDAGBitWidth19 bw fanBits)` without overflow;
       - `checkedSuccessArrayCost19` bills `dagArrayExecCost19` at `widenedDAGBitWidth19 bw fanBits`. -/
theorem checked_array_widened_bitwidth_billing19
    (bw fanBits : Nat) (g : MultiDAG19) (inputs : Array Int) :
    (evalMultiArrayChecked19 g inputs = none →
      checkedSuccessArrayCost19 bw fanBits g inputs = none) ∧
    (∀ outArr : Array Int,
      evalMultiArrayChecked19 g inputs = some outArr →
      DAGBoundedByBitWidth19 bw fanBits g →
      let wBits := widenedDAGBitWidth19 bw fanBits
      WellFormedDAG19 inputs.size g = true ∧
      AllNodesInDomainBox19 g inputs.toList = true ∧
      outArr.toList = (evalMultiArray19 g inputs).toList ∧
      outArr.toList = evalMulti19 g inputs.toList ∧
      checkedSuccessArrayCost19 bw fanBits g inputs =
        some (dagArrayExecCost19 wBits g) ∧
      ∀ (v : Nat) (node : MultiNode19), g[v]? = some node →
        let pVals := node.parents.map (fun p => ((evalMulti19 g inputs.toList)[p]?).getD 0)
        (∀ x ∈ pVals, iabs x ≤ ((2 ^ bw : Nat) : Int)) ∧
        (∀ x ∈ pVals, ∀ y ∈ pVals, iabs (x * y) ≤ ((2 ^ wBits : Nat) : Int)) ∧
        (∀ (scaleDiv : Nat) (bias : Int) (ws : List Int),
          node.op = .affineDot scaleDiv bias ws →
          iabs (bias + dotInt ws pVals) ≤ ((2 ^ wBits : Nat) : Int))) := by
  refine ⟨?_, ?_⟩
  · intro hNone
    unfold checkedSuccessArrayCost19
    rw [hNone]
  · intro outArr hOk hBounded
    dsimp only
    obtain ⟨hwf, hbox, hOutList⟩ := array_checked_eval_sound_and_eq_list19 g inputs outArr hOk
    have hArrEq : outArr.toList = (evalMultiArray19 g inputs).toList := by
      rw [hOutList, Spine19.evalMultiArray19_toList_eq]
    have hCostSome :
        checkedSuccessArrayCost19 bw fanBits g inputs =
          some (dagArrayExecCost19 (widenedDAGBitWidth19 bw fanBits) g) := by
      unfold checkedSuccessArrayCost19
      rw [hOk]
    have hTopo : IsTopologicalDAG19 g = true :=
      Spine19.wellFormedDAG19_implies_topological inputs.size g hwf
    have hTopoProp := (isTopologicalDAG19_iff g).mp hTopo
    refine ⟨hwf, hbox, hArrEq, hOutList, hCostSome, ?_⟩
    intro v node hv
    have hMemNode : node ∈ g := mem_of_getElem?_local g hv
    obtain ⟨hFan, hBoxes, hOpB⟩ := hBounded node hMemNode
    have hChkNode :
        checkDomainBoxes19 node.domainBox
          (node.parents.map (fun p => ((evalMulti19 g inputs.toList)[p]?).getD 0)) = true := by
      unfold AllNodesInDomainBox19 at hbox
      unfold evalMulti19
      exact allStepsInBoxLoop19_at_step inputs.toList g [] v node hv (by
        intro p hp
        simp only [List.length_nil, Nat.zero_add]
        exact hTopoProp v node hv p hp) hbox
    have hPVals :
        ∀ x ∈ node.parents.map (fun p => ((evalMulti19 g inputs.toList)[p]?).getD 0),
          iabs x ≤ ((2 ^ bw : Nat) : Int) :=
      checkDomainBoxes19_iabs_le node.domainBox _ ((2 ^ bw : Nat) : Int) hBoxes hChkNode
    have hWiden2 : 2 ^ (2 * bw) ≤ 2 ^ widenedDAGBitWidth19 bw fanBits :=
      pow2_mono_local (by unfold widenedDAGBitWidth19; omega)
    have hWidenDot : 2 ^ (2 * bw + fanBits) ≤ 2 ^ widenedDAGBitWidth19 bw fanBits :=
      pow2_mono_local (by unfold widenedDAGBitWidth19; omega)
    refine ⟨hPVals, ?_, ?_⟩
    · intro x hx y hy
      rw [iabs_mul]
      have hxB := hPVals x hx
      have hyB := hPVals y hy
      have hm1 := Int.mul_le_mul_of_nonneg_right hxB (iabs_nonneg y)
      have hm2 := Int.mul_le_mul_of_nonneg_left hyB (natCast_nonneg_local (2 ^ bw))
      have hSqPow : ((2 ^ bw : Nat) : Int) * ((2 ^ bw : Nat) : Int) = ((2 ^ (2 * bw) : Nat) : Int) := by
        have hNat : (2 ^ bw) * (2 ^ bw) = 2 ^ (2 * bw) := by
          rw [← Nat.pow_add, show bw + bw = 2 * bw by omega]
        rw [← nat_mul_cast_int_local (2 ^ bw) (2 ^ bw), hNat]
      rw [hSqPow] at hm2
      exact int_le_trans_local (int_le_trans_local hm1 hm2) (natCast_le_of_le_local hWiden2)
    · intro scaleDiv bias ws hOpEq
      rw [hOpEq] at hOpB
      dsimp only at hOpB
      obtain ⟨hWsLen, hBiasB, hWsB⟩ := hOpB
      have hAcc := accumulator_no_overflow_bitwidth19 node node.parents.length bw fanBits
        bias ws (node.parents.map (fun p => ((evalMulti19 g inputs.toList)[p]?).getD 0))
        (Nat.le_refl _) hWsLen hFan hBiasB hWsB hPVals
      exact int_le_trans_local hAcc (natCast_le_of_le_local hWidenDot)

end GroupD19
