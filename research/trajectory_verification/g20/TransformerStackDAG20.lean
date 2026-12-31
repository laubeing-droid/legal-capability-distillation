import Closure19

namespace TransformerStackDAG20
open Spine19

/-! ## 0. Modular `MultiDAG19` Composition Algebra & Bare-`Init` Helpers -/

private theorem getElem?_append_left20 {α : Type} (xs ys : List α) :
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

private theorem getElem?_append_right20 {α : Type} (xs ys : List α) :
    ∀ (j : Nat), (xs ++ ys)[xs.length + j]? = ys[j]? := by
  induction xs with
  | nil =>
    intro j
    simp
  | cons _ xs ih =>
    intro j
    simp only [List.length_cons, List.cons_append]
    have hIdx : xs.length + 1 + j = (xs.length + j) + 1 := by omega
    rw [hIdx]
    exact ih j

private theorem getElem?_append_at20 {α : Type} (xs : List α) (y : α) (ys : List α) :
    (xs ++ y :: ys)[xs.length]? = some y := by
  have h := getElem?_append_right20 xs (y :: ys) 0
  have h0 : xs.length + 0 = xs.length := by omega
  rw [h0] at h
  exact h

private theorem getElem?_some_lt20 {α : Type} (xs : List α) :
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

private theorem getElem?_of_lt20 {α : Type} (xs : List α) :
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

private theorem getElem?_map20 {α β : Type} (f : α → β) :
    ∀ (xs : List α) (i : Nat),
      (xs.map f)[i]? =
        match xs[i]? with
        | some v => some (f v)
        | none => none := by
  intro xs
  induction xs with
  | nil =>
    intro i
    cases i <;> rfl
  | cons _ rest ih =>
    intro i
    cases i with
    | zero => rfl
    | succ j => exact ih j

private theorem map_append20 {α β : Type} (f : α → β) (xs ys : List α) :
    (xs ++ ys).map f = xs.map f ++ ys.map f := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.cons_append, List.map_cons, ih]

private theorem map_map20 {α β γ : Type} (f : α → β) (g : β → γ) (xs : List α) :
    (xs.map f).map g = xs.map (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons _ rest ih =>
    simp only [List.map_cons, ih]

private theorem mem_map_inv20 {α β : Type} (f : α → β) :
    ∀ (xs : List α) {y : β}, y ∈ xs.map f → ∃ x, x ∈ xs ∧ f x = y
  | [], _, h => by cases h
  | x :: rest, y, h => by
    simp only [List.map_cons] at h
    rcases List.mem_cons.mp h with hEq | hTail
    · exact ⟨x, List.mem_cons_self, hEq.symm⟩
    · obtain ⟨z, hzMem, hzEq⟩ := mem_map_inv20 f rest hTail
      exact ⟨z, List.mem_cons_of_mem x hzMem, hzEq⟩

private theorem take_self_length20 {α : Type} :
    ∀ (xs : List α), xs.take xs.length = xs
  | [] => rfl
  | x :: rest => by
    change x :: rest.take rest.length = x :: rest
    exact congrArg (List.cons x) (take_self_length20 rest)

private theorem take_zero20 {α : Type} (xs : List α) : xs.take 0 = [] := by
  cases xs <;> rfl

private theorem drop_zero20 {α : Type} (xs : List α) : xs.drop 0 = xs := by
  cases xs <;> rfl

private theorem take_succ_of_getElem?20 {α : Type} :
    ∀ (ys : List α) (idx : Nat) (y : α),
      ys[idx]? = some y → ys.take (idx + 1) = ys.take idx ++ [y]
  | [], idx, _, h => by cases idx <;> contradiction
  | head :: tl, 0, y, h => by
    have heq : head = y := Option.some.inj h
    subst heq
    rfl
  | head :: tl, j + 1, y, h => by
    change head :: tl.take (j + 1) = (head :: tl.take j) ++ [y]
    rw [List.cons_append]
    exact congrArg (List.cons head) (take_succ_of_getElem?20 tl j y h)

private theorem drop_of_getElem?20 {α : Type} :
    ∀ (ys : List α) (idx : Nat) (y : α),
      ys[idx]? = some y → ys.drop idx = y :: ys.drop (idx + 1)
  | [], idx, _, h => by cases idx <;> contradiction
  | head :: _, 0, y, h => by
    have heq : head = y := Option.some.inj h
    subst heq
    rfl
  | _ :: tl, j + 1, y, h =>
    drop_of_getElem?20 tl j y h

private theorem length_append20 {α : Type} (xs ys : List α) :
    (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => simp
  | cons _ rest ih =>
    simp only [List.cons_append, List.length_cons, ih]
    omega

private theorem rangeFrom19_getElem?20 :
    ∀ (count start i : Nat), i < count →
      (rangeFrom19 start count)[i]? = some (start + i)
  | 0, _, _, hi => by omega
  | count + 1, start, 0, _ => by
    simp only [rangeFrom19, Nat.add_zero]
    rfl
  | count + 1, start, i + 1, hi => by
    simp only [rangeFrom19]
    have hrec := rangeFrom19_getElem?20 count (start + 1) i (by omega)
    have hEq : start + 1 + i = start + (i + 1) := by omega
    rw [hEq] at hrec
    exact hrec

private theorem mem_rangeFrom19_bounds20 :
    ∀ (count start x : Nat), x ∈ rangeFrom19 start count →
      start ≤ x ∧ x < start + count
  | 0, _, _, h => by simp [rangeFrom19] at h
  | count + 1, start, x, h => by
    simp only [rangeFrom19] at h
    rcases List.mem_cons.mp h with rfl | hTail
    · omega
    · have hb := mem_rangeFrom19_bounds20 count (start + 1) x hTail
      omega

private theorem nat_mul_cast_int20 (a b : Nat) :
    ((a * b : Nat) : Int) = (a : Int) * (b : Int) := by
  induction a with
  | zero => simp
  | succ aPrev ih =>
    rw [Nat.add_mul]
    have h1b : 1 * b = b := by omega
    rw [h1b]
    have hc1 : ((aPrev * b + b : Nat) : Int) = ((aPrev * b : Nat) : Int) + (b : Int) := by omega
    have hc2 : ((aPrev + 1 : Nat) : Int) = (aPrev : Int) + 1 := by omega
    rw [hc1, ih, hc2, Int.add_mul, Int.one_mul]

private theorem iabs_sub_le20 (a b : Int) : iabs (a - b) ≤ iabs a + iabs b := by
  have ha := (iabs_le_iff a (iabs a)).mp (Int.le_refl (iabs a))
  have hb := (iabs_le_iff b (iabs b)).mp (Int.le_refl (iabs b))
  apply (iabs_le_iff (a - b) (iabs a + iabs b)).mpr
  omega

private theorem sq_nonneg20 (z : Int) : 0 ≤ z * z := by
  by_cases hz : 0 ≤ z
  · exact Int.mul_nonneg hz hz
  · rw [← Int.neg_mul_neg z z]
    exact Int.mul_nonneg (by omega : 0 ≤ -z) (by omega : 0 ≤ -z)

private theorem interval_up_nonneg20 (x S : Int) (hx : 0 ≤ x) (hS : 0 < S) :
    0 ≤ Interval.up x S := by
  have hEn := Interval.enough x S hS
  by_cases hge : 0 ≤ Interval.up x S
  · exact hge
  · have hle : Interval.up x S ≤ -1 := by omega
    have hm := Int.mul_le_mul_of_nonneg_left hle (by omega : 0 ≤ S)
    rw [Int.mul_neg, Int.mul_one] at hm
    omega

private theorem nearest_diff_le_up20 (S a b r : Int) (hPos : 0 < S)
    (hDiff : iabs (a - b) ≤ r) :
    iabs (Delta.nearest S a - Delta.nearest S b) ≤ Interval.up r S :=
  Lattice.cast S a b r (Interval.up r S) hPos hDiff (Interval.enough r S hPos)

private theorem nearest_affine_gain_bound20 (S a b L e d0 : Int)
    (hPos : 0 < S) (hENonneg : 0 ≤ e)
    (hDiff : iabs (a - b) ≤ L * e + d0) :
    iabs (Delta.nearest S a - Delta.nearest S b) ≤
      Interval.up L S * e + Interval.up d0 S := by
  have hLam : L ≤ S * Interval.up L S := Interval.enough L S hPos
  have hDel : d0 ≤ S * Interval.up d0 S := Interval.enough d0 S hPos
  have hMulE : L * e ≤ S * (Interval.up L S * e) := by
    have hm := Int.mul_le_mul_of_nonneg_right hLam hENonneg
    rw [Int.mul_assoc S (Interval.up L S) e] at hm
    exact hm
  have hComb : L * e + d0 ≤ S * (Interval.up L S * e + Interval.up d0 S) := by
    rw [Int.mul_add S (Interval.up L S * e) (Interval.up d0 S)]
    omega
  exact Lattice.cast S a b (L * e + d0) (Interval.up L S * e + Interval.up d0 S)
    hPos hDiff hComb

private theorem bool_and_assoc20 (a b c : Bool) :
    (a && (b && c)) = ((a && b) && c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem wellFormedDAGFrom19_append20 (numInputs : Nat) (g1 g2 : MultiDAG19) :
    ∀ (v : Nat),
      wellFormedDAGFrom19 numInputs v (g1 ++ g2) =
        (wellFormedDAGFrom19 numInputs v g1 && wellFormedDAGFrom19 numInputs (v + g1.length) g2) := by
  induction g1 with
  | nil =>
    intro v
    change wellFormedDAGFrom19 numInputs v g2 =
      (true && wellFormedDAGFrom19 numInputs (v + 0) g2)
    have hv : v + 0 = v := by omega
    rw [hv, Bool.true_and]
  | cons node rest ih =>
    intro v
    simp only [List.cons_append, wellFormedDAGFrom19, List.length_cons]
    rw [ih (v + 1)]
    have hIdx : v + (rest.length + 1) = v + 1 + rest.length := by omega
    rw [hIdx, bool_and_assoc20]

private theorem wellFormedDAGFrom19_rangeFrom_map20 (numInputs : Nat)
    (mkNode : Nat → MultiNode19) :
    ∀ (count start base : Nat),
      (∀ i, start ≤ i → i < start + count →
        WellFormedNode19 numInputs (base + (i - start)) (mkNode i) = true) →
      wellFormedDAGFrom19 numInputs base ((rangeFrom19 start count).map mkNode) = true := by
  intro count
  induction count with
  | zero =>
    intro _ _ _
    rfl
  | succ m ih =>
    intro start base hNodes
    simp only [rangeFrom19, List.map_cons, wellFormedDAGFrom19, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · have h0 := hNodes start (by omega) (by omega)
      have hSub : base + (start - start) = base := by omega
      rw [hSub] at h0
      exact h0
    · apply ih (start + 1) (base + 1)
      intro i hiLo hiHi
      have h1 := hNodes i (by omega) (by omega)
      have hSub : (base + 1) + (i - (start + 1)) = base + (i - start) := by omega
      rw [hSub]
      exact h1

private theorem wellFormedDAGFrom19_map_zero20 (numInputs base count : Nat)
    (mkNode : Nat → MultiNode19)
    (hNodes : ∀ i, i < count → WellFormedNode19 numInputs (base + i) (mkNode i) = true) :
    wellFormedDAGFrom19 numInputs base ((rangeFrom19 0 count).map mkNode) = true := by
  apply wellFormedDAGFrom19_rangeFrom_map20 numInputs mkNode count 0 base
  intro i _ hiHi
  have hSub : i - 0 = i := by omega
  rw [hSub]
  exact hNodes i (by omega)

private theorem totalParentEdges19_append20 (g1 g2 : MultiDAG19) :
    GroupD19.totalParentEdges19 (g1 ++ g2) =
      GroupD19.totalParentEdges19 g1 + GroupD19.totalParentEdges19 g2 := by
  unfold GroupD19.totalParentEdges19
  rw [map_append20, listSumNat_append]

private theorem totalKnots19_append20 (g1 g2 : MultiDAG19) :
    GroupD19.totalKnots19 (g1 ++ g2) =
      GroupD19.totalKnots19 g1 + GroupD19.totalKnots19 g2 := by
  unfold GroupD19.totalKnots19
  rw [map_append20, listSumNat_append]

private theorem listSumNat_map_const20 {α : Type} (xs : List α) (c : Nat) :
    listSumNat (xs.map (fun _ => c)) = xs.length * c := by
  induction xs with
  | nil => simp
  | cons _ rest ih =>
    simp only [List.map_cons, listSumNat_cons, ih, List.length_cons]
    rw [Nat.add_mul]
    omega

private theorem dagArrayExecCost19_lutBytes_eq20 (bitWidth : Nat) (g : MultiDAG19) :
    let bw := if bitWidth = 0 then 1 else bitWidth
    let wordBytes := bw / 8 + 1
    (dagArrayExecCost19 bitWidth g).lutBytes = 2 * GroupD19.totalKnots19 g * wordBytes := by
  dsimp only
  let bw := if bitWidth = 0 then 1 else bitWidth
  let wordBytes := bw / 8 + 1
  induction g with
  | nil =>
    simp [dagArrayExecCost19, CostVec19.zero, GroupD19.totalKnots19]
  | cons node rest ih =>
    simp only [dagArrayExecCost19_cons, CostVec19.add, GroupD19.totalKnots19,
      List.map_cons, listSumNat_cons]
    rw [ih]
    have hNodeLut :
        (multiNodeArrayExecCost19 bitWidth node).lutBytes =
          2 * GroupD19.nodeKnotCount19 node * wordBytes := by
      unfold multiNodeArrayExecCost19 GroupD19.nodeKnotCount19
      cases node.op <;> dsimp only <;> omega
    rw [hNodeLut, Nat.mul_add 2 (GroupD19.nodeKnotCount19 node), Nat.add_mul]
    rfl

private theorem evalMultiLoop19_append20 (inputs : List Int) (g1 g2 : MultiDAG19) (acc : List Int) :
    evalMultiLoop19 inputs (g1 ++ g2) acc =
      evalMultiLoop19 inputs g2 (evalMultiLoop19 inputs g1 acc) := by
  induction g1 generalizing acc with
  | nil => rfl
  | cons node rest ih =>
    simp only [List.cons_append, evalMultiLoop19_cons]
    exact ih (evalMultiStep19 inputs acc node)

private theorem evalMultiLoop19_length20 (inputs : List Int) (g : MultiDAG19) (acc : List Int) :
    (evalMultiLoop19 inputs g acc).length = acc.length + g.length := by
  induction g generalizing acc with
  | nil => simp [evalMultiLoop19]
  | cons node rest ih =>
    simp only [evalMultiLoop19_cons, List.length_cons]
    rw [ih (evalMultiStep19 inputs acc node)]
    unfold evalMultiStep19
    rw [length_append20]
    simp only [List.length_cons, List.length_nil]
    omega

private theorem evalMultiLoop19_prefix20 (inputs : List Int) (g : MultiDAG19) :
    ∀ (acc : List Int) {i : Nat}, i < acc.length →
      (evalMultiLoop19 inputs g acc)[i]? = acc[i]? := by
  induction g with
  | nil =>
    intro _ _ _
    rfl
  | cons node rest ih =>
    intro acc i hi
    simp only [evalMultiLoop19_cons]
    have hStepLen : i < (evalMultiStep19 inputs acc node).length := by
      unfold evalMultiStep19
      rw [length_append20]
      simp only [List.length_cons, List.length_nil]
      omega
    rw [ih (evalMultiStep19 inputs acc node) hStepLen]
    unfold evalMultiStep19
    exact getElem?_append_left20 acc _ hi

private theorem allStepsInBoxLoop19_append20 (inputs : List Int) (g1 g2 : MultiDAG19) :
    ∀ (acc : List Int),
      allStepsInBoxLoop19 inputs (g1 ++ g2) acc =
        (allStepsInBoxLoop19 inputs g1 acc &&
          allStepsInBoxLoop19 inputs g2 (evalMultiLoop19 inputs g1 acc)) := by
  induction g1 with
  | nil =>
    intro acc
    simp [allStepsInBoxLoop19, evalMultiLoop19]
  | cons node rest ih =>
    intro acc
    simp only [List.cons_append, allStepsInBoxLoop19, evalMultiLoop19_cons]
    rw [ih (evalMultiStep19 inputs acc node), bool_and_assoc20]

/-! ## 1. Composable `MultiDAG19` Block Laws, Embedding Projection & Universal Sub-DAG Splicer -/

/-- **Modular `MultiDAG19` Block Composition Theorem**:
    Appending two sub-DAG blocks `g1 ++ g2` at node offset `v` composes `wellFormedDAGFrom19`,
    `allStepsInBoxLoop19`, `totalParentEdges19`, `totalKnots19`, and `dagArrayExecCost19.lutBytes`
    additively and homomorphically without path re-enumeration. -/
theorem modularDAGBlockComposition20
    (numInputs bitWidth v : Nat) (inputs acc : List Int) (g1 g2 : MultiDAG19) :
    let bw := if bitWidth = 0 then 1 else bitWidth
    let wordBytes := bw / 8 + 1
    wellFormedDAGFrom19 numInputs v (g1 ++ g2) =
      (wellFormedDAGFrom19 numInputs v g1 && wellFormedDAGFrom19 numInputs (v + g1.length) g2) ∧
    allStepsInBoxLoop19 inputs (g1 ++ g2) acc =
      (allStepsInBoxLoop19 inputs g1 acc &&
        allStepsInBoxLoop19 inputs g2 (evalMultiLoop19 inputs g1 acc)) ∧
    GroupD19.totalParentEdges19 (g1 ++ g2) =
      GroupD19.totalParentEdges19 g1 + GroupD19.totalParentEdges19 g2 ∧
    GroupD19.totalKnots19 (g1 ++ g2) =
      GroupD19.totalKnots19 g1 + GroupD19.totalKnots19 g2 ∧
    (dagArrayExecCost19 bitWidth (g1 ++ g2)).lutBytes =
      2 * (GroupD19.totalKnots19 g1 + GroupD19.totalKnots19 g2) * wordBytes := by
  dsimp only
  refine ⟨wellFormedDAGFrom19_append20 numInputs g1 g2 v,
          allStepsInBoxLoop19_append20 inputs g1 g2 acc,
          totalParentEdges19_append20 g1 g2,
          totalKnots19_append20 g1 g2, ?_⟩
  rw [dagArrayExecCost19_lutBytes_eq20 bitWidth (g1 ++ g2), totalKnots19_append20]

/-- White-box token embedding table lookup mapping discrete token IDs `tokenIds` (`length = S`)
    against an integer embedding table `embTable : List (List Int)` into flattened `S * dModel`
    front feature coordinates (padding missing/short rows cleanly to `dModel` zeros). -/
def lookupTokenEmbeddingTable20 (embTable : List (List Int)) (dModel : Nat)
    (tokenIds : List Nat) : List Int :=
  tokenIds.flatMap (fun tokId =>
    let row := (embTable[tokId]?).getD []
    (rangeFrom19 0 dModel).map (fun d => (row[d]?).getD 0))

/-- Front token-embedding slot projection specification mapping `numInputs` front feature slots
    into `seqLen * dModel` initial token hidden states (`rows.length = seqLen * dModel`). -/
structure EmbeddingStageSpec20 where
  numInputs   : Nat
  seqLen      : Nat
  dModel      : Nat
  embScaleDiv : Nat
  inBox       : Cell18.Box
  /-- `(bias, weightRow)` for each `(tokenIdx, channelIdx)` in `[0, seqLen * dModel)`. -/
  rows        : List (Int × List Int)
  deriving DecidableEq

def ValidEmbeddingStageSpec20 (emb : EmbeddingStageSpec20) : Prop :=
  0 < emb.embScaleDiv ∧
  emb.rows.length = emb.seqLen * emb.dModel ∧
  ∀ r ∈ emb.rows, r.2.length = emb.numInputs

/-- Compiles Stage A (front `inputSlot` leaves `0 .. numInputs - 1` followed by `seqLen * dModel`
    embedding `.affineDot` projection nodes) into `(embDAG, outTokenNodeIds)`. -/
def compileEmbeddingStage20 (emb : EmbeddingStageSpec20) : MultiDAG19 × List Nat :=
  let leaves := inputNodes19 emb.numInputs
  let inParents := rangeFrom19 0 emb.numInputs
  let projNodes : MultiDAG19 :=
    emb.rows.map (fun r =>
      { parents   := inParents
        op        := .affineDot emb.embScaleDiv r.1 r.2
        domainBox := List.replicate emb.numInputs emb.inBox
        localDef  := 0
        jacobian  := r.2
        hessian2  := 0 })
  let g := leaves ++ projNodes
  let outIds := rangeFrom19 emb.numInputs emb.rows.length
  (g, outIds)

private theorem wellFormedDAGFrom19_inputNodes20 (numInputs : Nat) :
    WellFormedDAG19 numInputs (inputNodes19 numInputs) = true := by
  have hAux : ∀ (rem idx : Nat), idx + rem = numInputs →
      wellFormedDAGFrom19 numInputs idx (mkInputNodes19 rem idx) = true := by
    intro rem
    induction rem with
    | zero =>
      intro _ _
      rfl
    | succ m ih =>
      intro idx hSum
      simp only [mkInputNodes19, wellFormedDAGFrom19, WellFormedNode19,
        WellFormedOpArity19, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, ⟨rfl, by omega⟩⟩, ?_⟩
      exact ih (idx + 1) (by omega)
  unfold WellFormedDAG19 inputNodes19
  exact hAux numInputs 0 (by omega)

private theorem inputNodes19_edges_zero20 (n : Nat) :
    GroupD19.totalParentEdges19 (inputNodes19 n) = 0 := by
  have hAux : ∀ (rem idx : Nat),
      listSumNat ((mkInputNodes19 rem idx).map (fun node => node.parents.length)) = 0 := by
    intro rem
    induction rem with
    | zero =>
      intro _
      rfl
    | succ m ih =>
      intro idx
      simp only [mkInputNodes19, List.map_cons, listSumNat_cons, List.length_nil, Nat.zero_add]
      exact ih (idx + 1)
  unfold GroupD19.totalParentEdges19 inputNodes19
  exact hAux n 0

private theorem inputNodes19_knots_zero20 (n : Nat) :
    GroupD19.totalKnots19 (inputNodes19 n) = 0 := by
  have hAux : ∀ (rem idx : Nat),
      listSumNat ((mkInputNodes19 rem idx).map GroupD19.nodeKnotCount19) = 0 := by
    intro rem
    induction rem with
    | zero =>
      intro _
      rfl
    | succ m ih =>
      intro idx
      simp only [mkInputNodes19, List.map_cons, listSumNat_cons,
        GroupD19.nodeKnotCount19, Nat.zero_add]
      exact ih (idx + 1)
  unfold GroupD19.totalKnots19 inputNodes19
  exact hAux n 0

private theorem wellFormedDAGFrom19_list_map20 (numInputs : Nat) {α : Type}
    (f : α → MultiNode19) :
    ∀ (xs : List α) (base : Nat),
      (∀ x ∈ xs, ∀ v, base ≤ v → WellFormedNode19 numInputs v (f x) = true) →
      wellFormedDAGFrom19 numInputs base (xs.map f) = true := by
  intro xs
  induction xs with
  | nil =>
    intro _ _
    rfl
  | cons x rest ih =>
    intro base hAll
    simp only [List.map_cons, wellFormedDAGFrom19, Bool.and_eq_true]
    refine ⟨hAll x List.mem_cons_self base (Nat.le_refl base), ?_⟩
    apply ih (base + 1)
    intro y hy v hv
    exact hAll y (List.mem_cons_of_mem x hy) v (by omega)

/-- **Stage-A Embedding Projection Well-Formedness & Exact Complexity Theorem**:
    `compileEmbeddingStage20` produces a well-formed topological `MultiDAG19` of exact node count
    `numInputs + seqLen * dModel`, edge count `(seqLen * dModel) * numInputs`, and `0` LUT knots. -/
theorem compileEmbeddingStage20_wellFormed_and_complexity
    (emb : EmbeddingStageSpec20) (hValid : ValidEmbeddingStageSpec20 emb) :
    let res := compileEmbeddingStage20 emb
    WellFormedDAG19 emb.numInputs res.1 = true ∧
    res.1.length = emb.numInputs + emb.seqLen * emb.dModel ∧
    GroupD19.totalParentEdges19 res.1 = (emb.seqLen * emb.dModel) * emb.numInputs ∧
    GroupD19.totalKnots19 res.1 = 0 ∧
    res.2.length = emb.seqLen * emb.dModel ∧
    (∀ q ∈ res.2, q < res.1.length) := by
  obtain ⟨hScale, hRowsLen, hRowW⟩ := hValid
  dsimp only
  unfold compileEmbeddingStage20
  dsimp only
  have hLeavesLen : (inputNodes19 emb.numInputs).length = emb.numInputs := by
    unfold inputNodes19
    have hLen (n i : Nat) : (mkInputNodes19 n i).length = n := by
      induction n generalizing i with
      | zero => rfl
      | succ n ih => simp only [mkInputNodes19, List.length_cons, ih]
    exact hLen emb.numInputs 0
  have hLeavesWf : wellFormedDAGFrom19 emb.numInputs 0 (inputNodes19 emb.numInputs) = true :=
    wellFormedDAGFrom19_inputNodes20 emb.numInputs
  let mkProj : Int × List Int → MultiNode19 := fun r =>
    { parents   := rangeFrom19 0 emb.numInputs
      op        := .affineDot emb.embScaleDiv r.1 r.2
      domainBox := List.replicate emb.numInputs emb.inBox
      localDef  := 0
      jacobian  := r.2
      hessian2  := 0 }
  have hProjWf : wellFormedDAGFrom19 emb.numInputs emb.numInputs (emb.rows.map mkProj) = true := by
    apply wellFormedDAGFrom19_list_map20 emb.numInputs mkProj emb.rows emb.numInputs
    intro r hr v hv
    have hrLen : r.2.length = emb.numInputs := hRowW r hr
    simp only [mkProj, WellFormedNode19, WellFormedOpArity19, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq, List.length_replicate, rangeFrom19_length]
    refine ⟨⟨⟨?_, by trivial⟩, hrLen⟩, ⟨hScale, hrLen.symm⟩⟩
    intro p hp
    have hb := mem_rangeFrom19_bounds20 emb.numInputs 0 p hp
    omega
  have hWf : WellFormedDAG19 emb.numInputs
      (inputNodes19 emb.numInputs ++ emb.rows.map mkProj) = true := by
    unfold WellFormedDAG19
    rw [wellFormedDAGFrom19_append20, hLeavesWf, hLeavesLen]
    simp only [Nat.zero_add, Bool.true_and]
    exact hProjWf
  have hTotalLen : (inputNodes19 emb.numInputs ++ emb.rows.map mkProj).length =
      emb.numInputs + emb.seqLen * emb.dModel := by
    rw [length_append20, hLeavesLen, List.length_map, hRowsLen]
  have hEdges : GroupD19.totalParentEdges19
      (inputNodes19 emb.numInputs ++ emb.rows.map mkProj) =
      (emb.seqLen * emb.dModel) * emb.numInputs := by
    rw [totalParentEdges19_append20, inputNodes19_edges_zero20, Nat.zero_add]
    unfold GroupD19.totalParentEdges19
    rw [map_map20]
    change listSumNat (emb.rows.map (fun _ => (rangeFrom19 0 emb.numInputs).length)) =
      (emb.seqLen * emb.dModel) * emb.numInputs
    simp only [rangeFrom19_length]
    rw [listSumNat_map_const20, hRowsLen]
  have hKnots : GroupD19.totalKnots19
      (inputNodes19 emb.numInputs ++ emb.rows.map mkProj) = 0 := by
    rw [totalKnots19_append20, inputNodes19_knots_zero20, Nat.zero_add]
    unfold GroupD19.totalKnots19
    rw [map_map20]
    change listSumNat (emb.rows.map (fun _ => 0)) = 0
    rw [listSumNat_map_const20, Nat.mul_zero]
  refine ⟨hWf, hTotalLen, hEdges, hKnots, ?_, ?_⟩
  · rw [rangeFrom19_length, hRowsLen]
  · intro q hq
    have hb := mem_rangeFrom19_bounds20 emb.rows.length emb.numInputs q hq
    rw [hTotalLen, ← hRowsLen]
    omega

/-- Splices a single standalone `MultiNode19` onto upstream parent indices `inParents` at global
    DAG offset `baseIdx`: `.inputSlot idx` becomes a zero-loss single-parent `.residualAdd` wire
    reading `(inParents[idx]?).getD 0`, while every internal node shifts its parent indices by
    `+ baseIdx` and preserves its exact operator, domain boxes, local defect, and Jacobians. -/
def spliceSingleNode20 (wireBox : Cell18.Box) (baseIdx : Nat) (inParents : List Nat)
    (nd : MultiNode19) : MultiNode19 :=
  match nd.op with
  | .inputSlot idx =>
    { parents   := [(inParents[idx]?).getD 0]
      op        := .residualAdd
      domainBox := [wireBox]
      localDef  := 0
      jacobian  := [1]
      hessian2  := 0 }
  | _ =>
    { nd with parents := nd.parents.map (fun q => baseIdx + q) }

/-- Splices an entire standalone `MultiDAG19` onto upstream parent nodes `inParents` at `baseIdx`. -/
def spliceSubDAGNodes20 (wireBox : Cell18.Box) (baseIdx : Nat) (inParents : List Nat)
    (subDAG : MultiDAG19) : MultiDAG19 :=
  subDAG.map (spliceSingleNode20 wireBox baseIdx inParents)

private theorem spliceSubDAGLoop_wf_and_eval20
    (numInputsOuter M baseIdx : Nat) (wireBox : Cell18.Box)
    (inputsOuter : List Int) (inParents : List Nat)
    (hInLen : inParents.length = M)
    (hInLt : ∀ p ∈ inParents, p < baseIdx)
    (accPrefix : List Int)
    (hPrefixLen : accPrefix.length = baseIdx) :
    let upstreamVals := inParents.map (fun p => (accPrefix[p]?).getD 0)
    ∀ (rem : MultiDAG19) (subAcc : List Int),
      wellFormedDAGFrom19 M subAcc.length rem = true →
      wellFormedDAGFrom19 numInputsOuter (baseIdx + subAcc.length)
        (spliceSubDAGNodes20 wireBox baseIdx inParents rem) = true ∧
      evalMultiLoop19 inputsOuter
        (spliceSubDAGNodes20 wireBox baseIdx inParents rem)
        (accPrefix ++ subAcc) =
      accPrefix ++ evalMultiLoop19 upstreamVals rem subAcc := by
  dsimp only
  let upstreamVals := inParents.map (fun p => (accPrefix[p]?).getD 0)
  intro rem
  induction rem with
  | nil =>
    intro subAcc _
    exact ⟨rfl, rfl⟩
  | cons nd rest ih =>
    intro subAcc hWfSub
    simp only [wellFormedDAGFrom19, WellFormedNode19, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq] at hWfSub
    obtain ⟨⟨⟨⟨hParSub, hBoxLen⟩, hJacLen⟩, hAritySub⟩, hWfRest⟩ := hWfSub
    have hHeadWfAndVal :
        WellFormedNode19 numInputsOuter (baseIdx + subAcc.length)
          (spliceSingleNode20 wireBox baseIdx inParents nd) = true ∧
        evalMultiStep19 inputsOuter (accPrefix ++ subAcc)
          (spliceSingleNode20 wireBox baseIdx inParents nd) =
        (accPrefix ++ subAcc) ++
          [evalMultiOp19 upstreamVals nd.op
            (nd.parents.map (fun q => (subAcc[q]?).getD 0))] := by
      cases hOp : nd.op with
      | inputSlot slotIdx =>
        rw [hOp] at hAritySub
        simp only [WellFormedOpArity19, decide_eq_true_eq] at hAritySub
        obtain ⟨hParZero, hSlotLtM⟩ := hAritySub
        have hSlotLtIn : slotIdx < inParents.length := by omega
        obtain ⟨pUp, hpUp⟩ := getElem?_of_lt20 inParents hSlotLtIn
        have hpUpMem : pUp ∈ inParents := by
          have hAux : ∀ (xs : List Nat) (i : Nat) (v : Nat), xs[i]? = some v → v ∈ xs := by
            intro xs
            induction xs with
            | nil => intro i _ h; cases i <;> contradiction
            | cons x tl ihx =>
              intro i v h
              cases i with
              | zero =>
                have heq : x = v := Option.some.inj h
                subst heq
                exact List.mem_cons_self
              | succ j => exact List.mem_cons_of_mem x (ihx j v h)
          exact hAux inParents slotIdx pUp hpUp
        have hpUpLtBase : pUp < baseIdx := hInLt pUp hpUpMem
        simp only [spliceSingleNode20, hOp]
        rw [hpUp]
        simp only [Option.getD_some]
        refine ⟨?_, ?_⟩
        · simp only [WellFormedNode19, WellFormedOpArity19, Bool.and_eq_true,
            List.all_eq_true, decide_eq_true_eq, List.length_cons, List.length_nil]
          refine ⟨⟨⟨?_, by trivial⟩, by trivial⟩, by decide⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hNil
          · omega
          · cases hNil
        · have hParNil : nd.parents = [] := by
            simpa using hParZero
          rw [hParNil]
          unfold evalMultiStep19
          dsimp only [List.map]
          have hLookupAcc : (accPrefix ++ subAcc)[pUp]? = accPrefix[pUp]? :=
            getElem?_append_left20 accPrefix subAcc (by omega)
          have hLookupUp : upstreamVals[slotIdx]? = some ((accPrefix[pUp]?).getD 0) := by
            change (inParents.map (fun p => (accPrefix[p]?).getD 0))[slotIdx]? =
              some ((accPrefix[pUp]?).getD 0)
            rw [getElem?_map20, hpUp]
          rw [hLookupAcc]
          simp only [evalMultiOp19, listSumInt_cons, listSumInt_nil, Int.add_zero, hLookupUp]
          rfl
      | constVal w =>
        simp only [spliceSingleNode20, hOp]
        rw [hOp] at hAritySub
        refine ⟨?_, ?_⟩
        · simp only [WellFormedNode19, Bool.and_eq_true, List.all_eq_true,
            decide_eq_true_eq, List.length_map]
          refine ⟨⟨⟨?_, hBoxLen⟩, hJacLen⟩, hAritySub⟩
          intro p hp
          obtain ⟨q, hqMem, hqEq⟩ := mem_map_inv20 (fun q => baseIdx + q) nd.parents hp
          have hqLt := hParSub q hqMem
          omega
        · unfold evalMultiStep19
          have hMapVals :
              (nd.parents.map (fun q => baseIdx + q)).map
                (fun p => ((accPrefix ++ subAcc)[p]?).getD 0) =
              nd.parents.map (fun q => (subAcc[q]?).getD 0) := by
            rw [map_map20]
            have hPt : ∀ (qs : List Nat),
                qs.map (fun q => ((accPrefix ++ subAcc)[baseIdx + q]?).getD 0) =
                qs.map (fun q => (subAcc[q]?).getD 0) := by
              intro qs
              induction qs with
              | nil => rfl
              | cons q tl ihq =>
                simp only [List.map_cons]
                rw [← hPrefixLen, getElem?_append_right20 accPrefix subAcc q, hPrefixLen, ihq]
            exact hPt nd.parents
          rw [hMapVals]
          rfl
      | affineDot sDiv bias ws =>
        simp only [spliceSingleNode20, hOp]
        rw [hOp] at hAritySub
        refine ⟨?_, ?_⟩
        · simp only [WellFormedNode19, Bool.and_eq_true, List.all_eq_true,
            decide_eq_true_eq, List.length_map]
          refine ⟨⟨⟨?_, hBoxLen⟩, hJacLen⟩, hAritySub⟩
          intro p hp
          obtain ⟨q, hqMem, hqEq⟩ := mem_map_inv20 (fun q => baseIdx + q) nd.parents hp
          have hqLt := hParSub q hqMem
          omega
        · unfold evalMultiStep19
          rw [map_map20]
          have hPt : ∀ (qs : List Nat),
              qs.map (fun q => ((accPrefix ++ subAcc)[baseIdx + q]?).getD 0) =
              qs.map (fun q => (subAcc[q]?).getD 0) := by
            intro qs
            induction qs with
            | nil => rfl
            | cons q tl ihq =>
              simp only [List.map_cons]
              rw [← hPrefixLen, getElem?_append_right20 accPrefix subAcc q, hPrefixLen, ihq]
          rw [hPt nd.parents]
          rfl
      | elemMul sDiv =>
        simp only [spliceSingleNode20, hOp]
        rw [hOp] at hAritySub
        refine ⟨?_, ?_⟩
        · simp only [WellFormedNode19, Bool.and_eq_true, List.all_eq_true,
            decide_eq_true_eq, List.length_map]
          refine ⟨⟨⟨?_, hBoxLen⟩, hJacLen⟩, hAritySub⟩
          intro p hp
          obtain ⟨q, hqMem, hqEq⟩ := mem_map_inv20 (fun q => baseIdx + q) nd.parents hp
          have hqLt := hParSub q hqMem
          omega
        · unfold evalMultiStep19
          rw [map_map20]
          have hPt : ∀ (qs : List Nat),
              qs.map (fun q => ((accPrefix ++ subAcc)[baseIdx + q]?).getD 0) =
              qs.map (fun q => (subAcc[q]?).getD 0) := by
            intro qs
            induction qs with
            | nil => rfl
            | cons q tl ihq =>
              simp only [List.map_cons]
              rw [← hPrefixLen, getElem?_append_right20 accPrefix subAcc q, hPrefixLen, ihq]
          rw [hPt nd.parents]
          rfl
      | layerNorm sDiv eFl gam bet =>
        simp only [spliceSingleNode20, hOp]
        rw [hOp] at hAritySub
        refine ⟨?_, ?_⟩
        · simp only [WellFormedNode19, Bool.and_eq_true, List.all_eq_true,
            decide_eq_true_eq, List.length_map]
          refine ⟨⟨⟨?_, hBoxLen⟩, hJacLen⟩, hAritySub⟩
          intro p hp
          obtain ⟨q, hqMem, hqEq⟩ := mem_map_inv20 (fun q => baseIdx + q) nd.parents hp
          have hqLt := hParSub q hqMem
          omega
        · unfold evalMultiStep19
          rw [map_map20]
          have hPt : ∀ (qs : List Nat),
              qs.map (fun q => ((accPrefix ++ subAcc)[baseIdx + q]?).getD 0) =
              qs.map (fun q => (subAcc[q]?).getD 0) := by
            intro qs
            induction qs with
            | nil => rfl
            | cons q tl ihq =>
              simp only [List.map_cons]
              rw [← hPrefixLen, getElem?_append_right20 accPrefix subAcc q, hPrefixLen, ihq]
          rw [hPt nd.parents]
          rfl
      | pwlUnary sDiv bias ks =>
        simp only [spliceSingleNode20, hOp]
        rw [hOp] at hAritySub
        refine ⟨?_, ?_⟩
        · simp only [WellFormedNode19, Bool.and_eq_true, List.all_eq_true,
            decide_eq_true_eq, List.length_map]
          refine ⟨⟨⟨?_, hBoxLen⟩, hJacLen⟩, hAritySub⟩
          intro p hp
          obtain ⟨q, hqMem, hqEq⟩ := mem_map_inv20 (fun q => baseIdx + q) nd.parents hp
          have hqLt := hParSub q hqMem
          omega
        · unfold evalMultiStep19
          rw [map_map20]
          have hPt : ∀ (qs : List Nat),
              qs.map (fun q => ((accPrefix ++ subAcc)[baseIdx + q]?).getD 0) =
              qs.map (fun q => (subAcc[q]?).getD 0) := by
            intro qs
            induction qs with
            | nil => rfl
            | cons q tl ihq =>
              simp only [List.map_cons]
              rw [← hPrefixLen, getElem?_append_right20 accPrefix subAcc q, hPrefixLen, ihq]
          rw [hPt nd.parents]
          rfl
      | residualAdd =>
        simp only [spliceSingleNode20, hOp]
        rw [hOp] at hAritySub
        refine ⟨?_, ?_⟩
        · simp only [WellFormedNode19, Bool.and_eq_true, List.all_eq_true,
            decide_eq_true_eq, List.length_map]
          refine ⟨⟨⟨?_, hBoxLen⟩, hJacLen⟩, hAritySub⟩
          intro p hp
          obtain ⟨q, hqMem, hqEq⟩ := mem_map_inv20 (fun q => baseIdx + q) nd.parents hp
          have hqLt := hParSub q hqMem
          omega
        · unfold evalMultiStep19
          rw [map_map20]
          have hPt : ∀ (qs : List Nat),
              qs.map (fun q => ((accPrefix ++ subAcc)[baseIdx + q]?).getD 0) =
              qs.map (fun q => (subAcc[q]?).getD 0) := by
            intro qs
            induction qs with
            | nil => rfl
            | cons q tl ihq =>
              simp only [List.map_cons]
              rw [← hPrefixLen, getElem?_append_right20 accPrefix subAcc q, hPrefixLen, ihq]
          rw [hPt nd.parents]
          rfl
    let nextVal := evalMultiOp19 upstreamVals nd.op
      (nd.parents.map (fun q => (subAcc[q]?).getD 0))
    have hNextLen : (subAcc ++ [nextVal]).length = subAcc.length + 1 := by
      rw [length_append20]
      simp only [List.length_cons, List.length_nil]
    have hWfRest' : wellFormedDAGFrom19 M (subAcc ++ [nextVal]).length rest = true := by
      rw [hNextLen]
      exact hWfRest
    obtain ⟨hTailWf, hTailEval⟩ := ih (subAcc ++ [nextVal]) hWfRest'
    rw [hNextLen] at hTailWf
    have hIdxShift : baseIdx + (subAcc.length + 1) = baseIdx + subAcc.length + 1 := by omega
    rw [hIdxShift] at hTailWf
    simp only [spliceSubDAGNodes20, List.map_cons, wellFormedDAGFrom19,
      Bool.and_eq_true, evalMultiLoop19_cons]
    refine ⟨⟨hHeadWfAndVal.1, hTailWf⟩, ?_⟩
    rw [hHeadWfAndVal.2, List.append_assoc accPrefix subAcc [nextVal]]
    exact hTailEval

/-- **Universal Standalone Sub-DAG Splicing Theorem (`spliceSubDAGNodes20_wellFormed_and_eval_eq`)**:
    Any standalone well-formed `MultiDAG19` over `M` inputs (`WellFormedDAG19 M subDAG = true`,
    such as an independently compiled multi-head or window-landmark attention DAG) splices cleanly
    onto any `M` upstream parent nodes `inParents` (`∀ p ∈ inParents, p < baseIdx`) at offset `baseIdx`,
    preserving `wellFormedDAGFrom19 = true`, node count, knot count, and exact node-for-node values! -/
theorem spliceSubDAGNodes20_wellFormed_and_eval_eq
    (numInputsOuter M baseIdx : Nat) (wireBox : Cell18.Box)
    (inputsOuter accPrefix : List Int) (inParents : List Nat)
    (subDAG : MultiDAG19)
    (hInLen : inParents.length = M)
    (hInLt : ∀ p ∈ inParents, p < baseIdx)
    (hPrefixLen : accPrefix.length = baseIdx)
    (hSubWf : WellFormedDAG19 M subDAG = true) :
    let spliced := spliceSubDAGNodes20 wireBox baseIdx inParents subDAG
    let upstreamVals := inParents.map (fun p => (accPrefix[p]?).getD 0)
    spliced.length = subDAG.length ∧
    GroupD19.totalKnots19 spliced = GroupD19.totalKnots19 subDAG ∧
    wellFormedDAGFrom19 numInputsOuter baseIdx spliced = true ∧
    evalMultiLoop19 inputsOuter spliced accPrefix =
      accPrefix ++ evalMulti19 subDAG upstreamVals ∧
    (∀ k, k < subDAG.length →
      (evalMultiLoop19 inputsOuter spliced accPrefix)[baseIdx + k]? =
        (evalMulti19 subDAG upstreamVals)[k]?) := by
  dsimp only
  have hMain := spliceSubDAGLoop_wf_and_eval20 numInputsOuter M baseIdx wireBox
    inputsOuter inParents hInLen hInLt accPrefix hPrefixLen subDAG [] hSubWf
  have hBase0 : baseIdx + ([] : List Int).length = baseIdx := by simp
  have hAppNil : accPrefix ++ ([] : List Int) = accPrefix := List.append_nil accPrefix
  rw [hBase0, hAppNil] at hMain
  have hKnots : GroupD19.totalKnots19 (spliceSubDAGNodes20 wireBox baseIdx inParents subDAG) =
      GroupD19.totalKnots19 subDAG := by
    unfold GroupD19.totalKnots19 spliceSubDAGNodes20
    rw [map_map20]
    have hPt : ∀ (g : MultiDAG19),
        g.map (fun nd => GroupD19.nodeKnotCount19 (spliceSingleNode20 wireBox baseIdx inParents nd)) =
        g.map GroupD19.nodeKnotCount19 := by
      intro g
      induction g with
      | nil => rfl
      | cons nd tl ih =>
        simp only [List.map_cons, ih]
        apply congrArg (fun c => c :: tl.map GroupD19.nodeKnotCount19)
        unfold spliceSingleNode20 GroupD19.nodeKnotCount19
        cases nd.op <;> rfl
    rw [hPt subDAG]
  refine ⟨List.length_map _, hKnots, hMain.1, hMain.2, ?_⟩
  intro k _
  rw [hMain.2, ← hPrefixLen]
  exact getElem?_append_right20 accPrefix
    (evalMulti19 subDAG (inParents.map (fun p => (accPrefix[p]?).getD 0))) k

/-! ## 2. Constructive SwiGLU / GeLU Gated FFN Compiler, Box Residency & Cross-Lipschitz Bound -/

/-- White-box matrix difference `L_infinity` operator norm certifier:
    computes `max_i (sum_j |W_orig[i,j] - W_comp[i,j]|) * boxMag` directly from two explicit
    integer weight matrices (evaluates to `0` on identical matrices, and gives an exact computable
    residual bound when a low-rank factorized product `A * B` replaces `W_orig`). -/
def rowDiffL120 : List Int → List Int → Int
  | [], [] => 0
  | w1 :: r1, w2 :: r2 => iabs (w1 - w2) + rowDiffL120 r1 r2
  | w1 :: r1, [] => iabs w1 + rowDiffL120 r1 []
  | [], w2 :: r2 => iabs w2 + rowDiffL120 [] r2

def maxMatrixRowDiffL120 : List (List Int) → List (List Int) → Int
  | [], [] => 0
  | r1 :: m1, r2 :: m2 =>
    let cur := rowDiffL120 r1 r2
    let rest := maxMatrixRowDiffL120 m1 m2
    if rest ≤ cur then cur else rest
  | r1 :: m1, [] =>
    let cur := rowDiffL120 r1 []
    let rest := maxMatrixRowDiffL120 m1 []
    if rest ≤ cur then cur else rest
  | [], r2 :: m2 =>
    let cur := rowDiffL120 [] r2
    let rest := maxMatrixRowDiffL120 [] m2
    if rest ≤ cur then cur else rest

def certifyMatrixResidualLinf20 (wOrig wComp : List (List Int)) (boxMag : Int) : Int :=
  maxMatrixRowDiffL120 wOrig wComp * (if 0 ≤ boxMag then boxMag else 0)

private theorem rowDiffL120_self (r : List Int) : rowDiffL120 r r = 0 := by
  induction r with
  | nil => simp [rowDiffL120]
  | cons w rest ih =>
    simp only [rowDiffL120, Int.sub_self, iabs_zero, Int.zero_add]
    exact ih

private theorem maxMatrixRowDiffL120_self (m : List (List Int)) :
    maxMatrixRowDiffL120 m m = 0 := by
  induction m with
  | nil => simp [maxMatrixRowDiffL120]
  | cons r rest ih =>
    simp only [maxMatrixRowDiffL120, rowDiffL120_self, ih]
    rfl

private theorem dotInt_rowDiff_bound20 :
    ∀ (r1 r2 xs : List Int) (M : Int),
      0 ≤ M →
      r1.length = xs.length →
      r2.length = xs.length →
      (∀ x ∈ xs, iabs x ≤ M) →
      iabs (dotInt r1 xs - dotInt r2 xs) ≤ rowDiffL120 r1 r2 * M
  | [], [], [], _, _, _, _, _ => by
    simp [dotInt, rowDiffL120]
  | w1 :: r1, w2 :: r2, x :: xs, M, hM, hL1, hL2, hXs => by
    simp only [List.length_cons] at hL1 hL2
    simp only [dotInt_cons, rowDiffL120, Int.add_mul]
    have hSplit : (w1 * x + dotInt r1 xs) - (w2 * x + dotInt r2 xs) =
        (w1 - w2) * x + (dotInt r1 xs - dotInt r2 xs) := by
      rw [Int.sub_mul]
      omega
    rw [hSplit]
    have hTri := iabs_add_le ((w1 - w2) * x) (dotInt r1 xs - dotInt r2 xs)
    rw [iabs_mul] at hTri
    have hx := hXs x List.mem_cons_self
    have hHead := Int.mul_le_mul_of_nonneg_left hx (iabs_nonneg (w1 - w2))
    have hTail := dotInt_rowDiff_bound20 r1 r2 xs M hM (by omega) (by omega)
      (fun y hy => hXs y (List.mem_cons_of_mem x hy))
    omega
  | [], _ :: _, _ :: _, _, _, hL1, _, _ => by simp at hL1
  | _ :: _, [], _ :: _, _, _, _, hL2, _ => by simp at hL2
  | _ :: _, _, [], _, _, hL1, _, _ => by simp at hL1
  | [], _ :: _, [], _, _, _, hL2, _ => by simp at hL2

/-- **White-Box Matrix Residual Soundness & Zero-Self Theorem**:
    `certifyMatrixResidualLinf20 W W M = 0` identically on unfactorized matrices, and for any
    compiled/factorized weight matrix `wComp` (e.g. `A * B`), bounds `|dotInt rOrig x - dotInt rComp x|`
    by `certifyMatrixResidualLinf20 wOrig wComp M` across every row index `i` and `|x_j| ≤ M`. -/
theorem certifyMatrixResidualLinf20_sound_and_zero_self
    (wOrig wComp : List (List Int)) (xs : List Int) (M : Int)
    (hM : 0 ≤ M)
    (hXs : ∀ x ∈ xs, iabs x ≤ M) :
    certifyMatrixResidualLinf20 wOrig wOrig M = 0 ∧
    (∀ (i : Nat) (r1 r2 : List Int),
      wOrig[i]? = some r1 →
      wComp[i]? = some r2 →
      r1.length = xs.length →
      r2.length = xs.length →
      iabs (dotInt r1 xs - dotInt r2 xs) ≤ certifyMatrixResidualLinf20 wOrig wComp M) := by
  refine ⟨?_, ?_⟩
  · unfold certifyMatrixResidualLinf20
    rw [maxMatrixRowDiffL120_self, Int.zero_mul]
  · intro i r1 r2 hr1 hr2 hL1 hL2
    have hRowLe : ∀ (m1 m2 : List (List Int)) (idx : Nat) (a1 a2 : List Int),
        m1[idx]? = some a1 → m2[idx]? = some a2 →
        rowDiffL120 a1 a2 ≤ maxMatrixRowDiffL120 m1 m2 := by
      intro m1
      induction m1 with
      | nil =>
        intro _ idx _ _ h1 _
        cases idx <;> contradiction
      | cons hd1 tl1 ih =>
        intro m2 idx a1 a2 h1 h2
        cases m2 with
        | nil =>
          cases idx <;> contradiction
        | cons hd2 tl2 =>
          cases idx with
          | zero =>
            have he1 : hd1 = a1 := Option.some.inj h1
            have he2 : hd2 = a2 := Option.some.inj h2
            subst he1; subst he2
            simp only [maxMatrixRowDiffL120]
            split <;> omega
          | succ idxNext =>
            have hSub := ih tl2 idxNext a1 a2 h1 h2
            simp only [maxMatrixRowDiffL120]
            split <;> omega
    have hLeMax := hRowLe wOrig wComp i r1 r2 hr1 hr2
    have hDot := dotInt_rowDiff_bound20 r1 r2 xs M hM hL1 hL2 hXs
    unfold certifyMatrixResidualLinf20
    rw [if_pos hM]
    have hMul := Int.mul_le_mul_of_nonneg_right hLeMax hM
    exact Int.le_trans hDot hMul

/-- Maximum `L1` row norm across a list of `(bias, weightRow)` affine rows. -/
def maxAffineRowL120 : List (Int × List Int) → Int
  | [] => 0
  | (_, ws) :: rest =>
    let cur := l1AbsList ws
    let tl := maxAffineRowL120 rest
    if tl ≤ cur then cur else tl

private theorem maxAffineRowL120_nonneg (rows : List (Int × List Int)) :
    0 ≤ maxAffineRowL120 rows := by
  induction rows with
  | nil => exact Int.le_refl 0
  | cons r rest ih =>
    obtain ⟨_, ws⟩ := r
    simp only [maxAffineRowL120]
    have hw := l1AbsList_nonneg ws
    split <;> omega

private theorem mem_l1_le_maxAffineRowL120 {b : Int} {ws : List Int}
    {rows : List (Int × List Int)} (h : (b, ws) ∈ rows) :
    l1AbsList ws ≤ maxAffineRowL120 rows := by
  induction rows with
  | nil => cases h
  | cons r rest ih =>
    obtain ⟨_, _⟩ := r
    simp only [maxAffineRowL120]
    rcases List.mem_cons.mp h with hEq | hTail
    · cases hEq
      split <;> omega
    · have hSub := ih hTail
      split <;> omega

/-- White-box specification for a tokenwise SwiGLU or GeLU gated feedforward subnetwork
    `W_down ( phi_act(W_gate h) ⊙ (W_up h) )`:
    - `gateRows` (`dFF` rows of width `dIn`),
    - constructive PWL activation `actKnots` (e.g. Swish/SiLU or GeLU spline),
    - `upRows` (`dFF` rows of width `dIn`; setting constant unit rows recovers standard GeLU FFN),
    - two-parent Hadamard multiplication `.elemMul mulScaleDiv`,
    - `downRows` (`dOut` rows of width `dFF`). -/
structure SwiGLUFFNSpec20 where
  dIn          : Nat
  dFF          : Nat
  dOut         : Nat
  gateScaleDiv : Nat
  gateRows     : List (Int × List Int)
  actScaleDiv  : Nat
  actBias      : Int
  actKnots     : Cell18.Knots
  actLocalDef  : Nat
  upScaleDiv   : Nat
  upRows       : List (Int × List Int)
  mulScaleDiv  : Nat
  downScaleDiv : Nat
  downRows     : List (Int × List Int)
  inBox        : Cell18.Box
  preActBox    : Cell18.Box
  actOutBox    : Cell18.Box
  upOutBox     : Cell18.Box
  prodOutBox   : Cell18.Box
  deriving DecidableEq

def ValidSwiGLUFFNSpec20 (spec : SwiGLUFFNSpec20) : Prop :=
  0 < spec.gateScaleDiv ∧
  0 < spec.actScaleDiv ∧
  0 < spec.upScaleDiv ∧
  0 < spec.mulScaleDiv ∧
  0 < spec.downScaleDiv ∧
  spec.gateRows.length = spec.dFF ∧
  spec.upRows.length = spec.dFF ∧
  spec.downRows.length = spec.dOut ∧
  (∀ r ∈ spec.gateRows, r.2.length = spec.dIn) ∧
  (∀ r ∈ spec.upRows, r.2.length = spec.dIn) ∧
  (∀ r ∈ spec.downRows, r.2.length = spec.dFF)

/-- **Executable Finite Compiler `compileSwiGLUFFNToDAG20`**:
    Compiles `W_down ( phi_act(W_gate h) ⊙ (W_up h) )` at global node offset `baseIdx` over
    `inParents` (`length = spec.dIn`) into 5 topological stages of primitive `MultiNode19`s:
    1. `gateProj` (`dFF` `.affineDot` nodes at `baseIdx .. baseIdx + dFF - 1`),
    2. `gateAct` (`dFF` `.pwlUnary` nodes at `baseIdx + dFF .. baseIdx + 2*dFF - 1`),
    3. `upProj` (`dFF` `.affineDot` nodes at `baseIdx + 2*dFF .. baseIdx + 3*dFF - 1`),
    4. `hadamardMul` (`dFF` two-parent `.elemMul` nodes at `baseIdx + 3*dFF .. baseIdx + 4*dFF - 1`),
    5. `downProj` (`dOut` `.affineDot` nodes at `baseIdx + 4*dFF .. baseIdx + 4*dFF + dOut - 1`),
    returning `(ffnNodes, outNodeIds)`. -/
def compileSwiGLUFFNToDAG20 (baseIdx : Nat) (inParents : List Nat)
    (spec : SwiGLUFFNSpec20) : MultiDAG19 × List Nat :=
  let idxsFF := rangeFrom19 0 spec.dFF
  let gateNodes : MultiDAG19 :=
    spec.gateRows.map (fun r =>
      { parents   := inParents
        op        := .affineDot spec.gateScaleDiv r.1 r.2
        domainBox := List.replicate spec.dIn spec.inBox
        localDef  := 0
        jacobian  := r.2
        hessian2  := 0 })
  let actNodes : MultiDAG19 :=
    idxsFF.map (fun j =>
      { parents   := [baseIdx + j]
        op        := .pwlUnary spec.actScaleDiv spec.actBias spec.actKnots
        domainBox := [spec.preActBox]
        localDef  := spec.actLocalDef
        jacobian  := [Cell18.variation spec.actKnots]
        hessian2  := 0 })
  let upNodes : MultiDAG19 :=
    spec.upRows.map (fun r =>
      { parents   := inParents
        op        := .affineDot spec.upScaleDiv r.1 r.2
        domainBox := List.replicate spec.dIn spec.inBox
        localDef  := 0
        jacobian  := r.2
        hessian2  := 0 })
  let mulNodes : MultiDAG19 :=
    idxsFF.map (fun j =>
      { parents   := [baseIdx + spec.dFF + j, baseIdx + 2 * spec.dFF + j]
        op        := .elemMul spec.mulScaleDiv
        domainBox := [spec.actOutBox, spec.upOutBox]
        localDef  := 0
        jacobian  := [spec.upOutBox.mag, spec.actOutBox.mag]
        hessian2  := 2 })
  let prodParents := rangeFrom19 (baseIdx + 3 * spec.dFF) spec.dFF
  let downNodes : MultiDAG19 :=
    spec.downRows.map (fun r =>
      { parents   := prodParents
        op        := .affineDot spec.downScaleDiv r.1 r.2
        domainBox := List.replicate spec.dFF spec.prodOutBox
        localDef  := 0
        jacobian  := r.2
        hessian2  := 0 })
  let allNodes := gateNodes ++ actNodes ++ upNodes ++ mulNodes ++ downNodes
  let outIds := rangeFrom19 (baseIdx + 4 * spec.dFF) spec.dOut
  (allNodes, outIds)

/-- Functional fixed-point reference semantics of the compiled SwiGLU / GeLU FFN block. -/
def evalSwiGLUFFNRef20 (spec : SwiGLUFFNSpec20) (hVec : List Int) : List Int :=
  let preGate := spec.gateRows.map (fun r =>
    Delta.nearest (effScale19 spec.gateScaleDiv) (r.1 + dotInt r.2 hVec))
  let gateAct := preGate.map (fun z =>
    evalPWL19 spec.actScaleDiv spec.actBias spec.actKnots z)
  let upOut := spec.upRows.map (fun r =>
    Delta.nearest (effScale19 spec.upScaleDiv) (r.1 + dotInt r.2 hVec))
  let prodOut := (rangeFrom19 0 spec.dFF).map (fun j =>
    let gVal := (gateAct[j]?).getD 0
    let uVal := (upOut[j]?).getD 0
    Delta.nearest (effScale19 spec.mulScaleDiv) (gVal * uVal))
  spec.downRows.map (fun r =>
    Delta.nearest (effScale19 spec.downScaleDiv) (r.1 + dotInt r.2 prodOut))

/-- **SwiGLU / GeLU Gated FFN Well-Formedness & Exact Complexity Theorem**:
    `compileSwiGLUFFNToDAG20` emits a well-formed topological sub-DAG with exact node count
    `4 * dFF + dOut`, exact parent edge count `(2 * dIn + dOut + 3) * dFF`, exact knot count
    `dFF * actKnots.length`, and `dOut` valid output node indices `< baseIdx + (4 * dFF + dOut)`. -/
theorem compileSwiGLUFFNToDAG20_wellFormed_and_complexity
    (numInputs baseIdx : Nat) (inParents : List Nat) (spec : SwiGLUFFNSpec20)
    (hValid : ValidSwiGLUFFNSpec20 spec)
    (hInLen : inParents.length = spec.dIn)
    (hInLt : ∀ p ∈ inParents, p < baseIdx) :
    let res := compileSwiGLUFFNToDAG20 baseIdx inParents spec
    wellFormedDAGFrom19 numInputs baseIdx res.1 = true ∧
    res.1.length = 4 * spec.dFF + spec.dOut ∧
    GroupD19.totalParentEdges19 res.1 = (2 * spec.dIn + spec.dOut + 3) * spec.dFF ∧
    GroupD19.totalKnots19 res.1 = spec.dFF * spec.actKnots.length ∧
    res.2.length = spec.dOut ∧
    (∀ q ∈ res.2, q < baseIdx + res.1.length) := by
  obtain ⟨hGs, hAs, hUs, hMs, hDs, hGLen, hULen, hDLen, hGRow, hURow, hDRow⟩ := hValid
  dsimp only
  unfold compileSwiGLUFFNToDAG20
  dsimp only
  let gateNodes : MultiDAG19 :=
    spec.gateRows.map (fun r =>
      { parents := inParents, op := .affineDot spec.gateScaleDiv r.1 r.2,
        domainBox := List.replicate spec.dIn spec.inBox, localDef := 0,
        jacobian := r.2, hessian2 := 0 })
  let actNodes : MultiDAG19 :=
    (rangeFrom19 0 spec.dFF).map (fun j =>
      { parents := [baseIdx + j], op := .pwlUnary spec.actScaleDiv spec.actBias spec.actKnots,
        domainBox := [spec.preActBox], localDef := spec.actLocalDef,
        jacobian := [Cell18.variation spec.actKnots], hessian2 := 0 })
  let upNodes : MultiDAG19 :=
    spec.upRows.map (fun r =>
      { parents := inParents, op := .affineDot spec.upScaleDiv r.1 r.2,
        domainBox := List.replicate spec.dIn spec.inBox, localDef := 0,
        jacobian := r.2, hessian2 := 0 })
  let mulNodes : MultiDAG19 :=
    (rangeFrom19 0 spec.dFF).map (fun j =>
      { parents := [baseIdx + spec.dFF + j, baseIdx + 2 * spec.dFF + j],
        op := .elemMul spec.mulScaleDiv, domainBox := [spec.actOutBox, spec.upOutBox],
        localDef := 0, jacobian := [spec.upOutBox.mag, spec.actOutBox.mag], hessian2 := 2 })
  let downNodes : MultiDAG19 :=
    spec.downRows.map (fun r =>
      { parents := rangeFrom19 (baseIdx + 3 * spec.dFF) spec.dFF,
        op := .affineDot spec.downScaleDiv r.1 r.2,
        domainBox := List.replicate spec.dFF spec.prodOutBox,
        localDef := 0, jacobian := r.2, hessian2 := 0 })
  have hLen1 : gateNodes.length = spec.dFF := by
    change (spec.gateRows.map _).length = spec.dFF
    rw [List.length_map, hGLen]
  have hLen2 : actNodes.length = spec.dFF := by
    change ((rangeFrom19 0 spec.dFF).map _).length = spec.dFF
    rw [List.length_map, rangeFrom19_length]
  have hLen3 : upNodes.length = spec.dFF := by
    change (spec.upRows.map _).length = spec.dFF
    rw [List.length_map, hULen]
  have hLen4 : mulNodes.length = spec.dFF := by
    change ((rangeFrom19 0 spec.dFF).map _).length = spec.dFF
    rw [List.length_map, rangeFrom19_length]
  have hLen5 : downNodes.length = spec.dOut := by
    change (spec.downRows.map _).length = spec.dOut
    rw [List.length_map, hDLen]
  have hWf1 : wellFormedDAGFrom19 numInputs baseIdx gateNodes = true := by
    apply wellFormedDAGFrom19_list_map20 numInputs _ spec.gateRows baseIdx
    intro r hr v hv
    have hrW := hGRow r hr
    simp only [WellFormedNode19, WellFormedOpArity19, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq, List.length_replicate]
    refine ⟨⟨⟨?_, hInLen.symm⟩, ?_⟩, ⟨hGs, ?_⟩⟩
    · intro p hp
      have hpLt := hInLt p hp
      omega
    · omega
    · omega
  have hWf2 : wellFormedDAGFrom19 numInputs (baseIdx + spec.dFF) actNodes = true := by
    apply wellFormedDAGFrom19_map_zero20 numInputs (baseIdx + spec.dFF) spec.dFF
    intro j hj
    simp only [WellFormedNode19, WellFormedOpArity19, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq, List.length_cons, List.length_nil]
    refine ⟨⟨⟨?_, by trivial⟩, by trivial⟩, ⟨hAs, by trivial⟩⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hNil
    · omega
    · cases hNil
  have hWf3 : wellFormedDAGFrom19 numInputs (baseIdx + 2 * spec.dFF) upNodes = true := by
    apply wellFormedDAGFrom19_list_map20 numInputs _ spec.upRows (baseIdx + 2 * spec.dFF)
    intro r hr v hv
    have hrW := hURow r hr
    simp only [WellFormedNode19, WellFormedOpArity19, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq, List.length_replicate]
    refine ⟨⟨⟨?_, hInLen.symm⟩, ?_⟩, ⟨hUs, ?_⟩⟩
    · intro p hp
      have hpLt := hInLt p hp
      omega
    · omega
    · omega
  have hWf4 : wellFormedDAGFrom19 numInputs (baseIdx + 3 * spec.dFF) mulNodes = true := by
    apply wellFormedDAGFrom19_map_zero20 numInputs (baseIdx + 3 * spec.dFF) spec.dFF
    intro j hj
    simp only [WellFormedNode19, WellFormedOpArity19, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq, List.length_cons, List.length_nil]
    refine ⟨⟨⟨?_, by trivial⟩, by trivial⟩, ⟨hMs, by trivial⟩⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hTail
    · omega
    · rcases List.mem_cons.mp hTail with rfl | hNil
      · omega
      · cases hNil
  have hWf5 : wellFormedDAGFrom19 numInputs (baseIdx + 4 * spec.dFF) downNodes = true := by
    apply wellFormedDAGFrom19_list_map20 numInputs _ spec.downRows (baseIdx + 4 * spec.dFF)
    intro r hr v hv
    have hrW := hDRow r hr
    simp only [WellFormedNode19, WellFormedOpArity19, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq, List.length_replicate, rangeFrom19_length]
    refine ⟨⟨⟨?_, by trivial⟩, hrW⟩, ⟨hDs, hrW.symm⟩⟩
    intro p hp
    have hb := mem_rangeFrom19_bounds20 spec.dFF (baseIdx + 3 * spec.dFF) p hp
    omega
  have hTotalLen :
      (gateNodes ++ actNodes ++ upNodes ++ mulNodes ++ downNodes).length =
        4 * spec.dFF + spec.dOut := by
    rw [length_append20, length_append20, length_append20, length_append20,
      hLen1, hLen2, hLen3, hLen4, hLen5]
    omega
  have hWfAll : wellFormedDAGFrom19 numInputs baseIdx
      (gateNodes ++ actNodes ++ upNodes ++ mulNodes ++ downNodes) = true := by
    rw [wellFormedDAGFrom19_append20, wellFormedDAGFrom19_append20,
      wellFormedDAGFrom19_append20, wellFormedDAGFrom19_append20]
    simp only [length_append20, hLen1, hLen2, hLen3, hLen4]
    rw [hWf1]
    have hO2 : baseIdx + (spec.dFF + spec.dFF) = baseIdx + 2 * spec.dFF := by omega
    have hO3 : baseIdx + (spec.dFF + spec.dFF + spec.dFF) = baseIdx + 3 * spec.dFF := by omega
    have hO4 : baseIdx + (spec.dFF + spec.dFF + spec.dFF + spec.dFF) =
        baseIdx + 4 * spec.dFF := by omega
    rw [hO2, hO3, hO4, hWf2, hWf3, hWf4, hWf5]
    rfl
  have hEdgesAll : GroupD19.totalParentEdges19
      (gateNodes ++ actNodes ++ upNodes ++ mulNodes ++ downNodes) =
      (2 * spec.dIn + spec.dOut + 3) * spec.dFF := by
    rw [totalParentEdges19_append20, totalParentEdges19_append20,
      totalParentEdges19_append20, totalParentEdges19_append20]
    have hE1 : GroupD19.totalParentEdges19 gateNodes = spec.dFF * spec.dIn := by
      unfold GroupD19.totalParentEdges19
      change listSumNat ((spec.gateRows.map _).map (fun (nd : MultiNode19) => nd.parents.length)) =
        spec.dFF * spec.dIn
      rw [map_map20]
      change listSumNat (spec.gateRows.map (fun _ => inParents.length)) = spec.dFF * spec.dIn
      rw [hInLen, listSumNat_map_const20, hGLen]
    have hE2 : GroupD19.totalParentEdges19 actNodes = spec.dFF * 1 := by
      unfold GroupD19.totalParentEdges19
      change listSumNat (((rangeFrom19 0 spec.dFF).map _).map (fun (nd : MultiNode19) => nd.parents.length)) =
        spec.dFF * 1
      rw [map_map20]
      change listSumNat ((rangeFrom19 0 spec.dFF).map (fun _ => 1)) = spec.dFF * 1
      rw [listSumNat_map_const20, rangeFrom19_length]
    have hE3 : GroupD19.totalParentEdges19 upNodes = spec.dFF * spec.dIn := by
      unfold GroupD19.totalParentEdges19
      change listSumNat ((spec.upRows.map _).map (fun (nd : MultiNode19) => nd.parents.length)) =
        spec.dFF * spec.dIn
      rw [map_map20]
      change listSumNat (spec.upRows.map (fun _ => inParents.length)) = spec.dFF * spec.dIn
      rw [hInLen, listSumNat_map_const20, hULen]
    have hE4 : GroupD19.totalParentEdges19 mulNodes = spec.dFF * 2 := by
      unfold GroupD19.totalParentEdges19
      change listSumNat (((rangeFrom19 0 spec.dFF).map _).map (fun (nd : MultiNode19) => nd.parents.length)) =
        spec.dFF * 2
      rw [map_map20]
      change listSumNat ((rangeFrom19 0 spec.dFF).map (fun _ => 2)) = spec.dFF * 2
      rw [listSumNat_map_const20, rangeFrom19_length]
    have hE5 : GroupD19.totalParentEdges19 downNodes = spec.dOut * spec.dFF := by
      unfold GroupD19.totalParentEdges19
      change listSumNat ((spec.downRows.map _).map (fun (nd : MultiNode19) => nd.parents.length)) =
        spec.dOut * spec.dFF
      rw [map_map20]
      change listSumNat (spec.downRows.map
        (fun _ => (rangeFrom19 (baseIdx + 3 * spec.dFF) spec.dFF).length)) = spec.dOut * spec.dFF
      simp only [rangeFrom19_length]
      rw [listSumNat_map_const20, hDLen]
    rw [hE1, hE2, hE3, hE4, hE5]
    rw [Nat.add_mul (2 * spec.dIn + spec.dOut) 3 spec.dFF,
        Nat.add_mul (2 * spec.dIn) spec.dOut spec.dFF,
        Nat.mul_assoc 2 spec.dIn spec.dFF,
        Nat.mul_comm spec.dIn spec.dFF]
    omega
  have hKnotsAll : GroupD19.totalKnots19
      (gateNodes ++ actNodes ++ upNodes ++ mulNodes ++ downNodes) =
      spec.dFF * spec.actKnots.length := by
    rw [totalKnots19_append20, totalKnots19_append20,
      totalKnots19_append20, totalKnots19_append20]
    have hK1 : GroupD19.totalKnots19 gateNodes = 0 := by
      unfold GroupD19.totalKnots19
      change listSumNat ((spec.gateRows.map _).map GroupD19.nodeKnotCount19) = 0
      rw [map_map20]
      change listSumNat (spec.gateRows.map (fun _ => 0)) = 0
      rw [listSumNat_map_const20, Nat.mul_zero]
    have hK2 : GroupD19.totalKnots19 actNodes = spec.dFF * spec.actKnots.length := by
      unfold GroupD19.totalKnots19
      change listSumNat (((rangeFrom19 0 spec.dFF).map _).map GroupD19.nodeKnotCount19) =
        spec.dFF * spec.actKnots.length
      rw [map_map20]
      change listSumNat ((rangeFrom19 0 spec.dFF).map (fun _ => spec.actKnots.length)) =
        spec.dFF * spec.actKnots.length
      rw [listSumNat_map_const20, rangeFrom19_length]
    have hK3 : GroupD19.totalKnots19 upNodes = 0 := by
      unfold GroupD19.totalKnots19
      change listSumNat ((spec.upRows.map _).map GroupD19.nodeKnotCount19) = 0
      rw [map_map20]
      change listSumNat (spec.upRows.map (fun _ => 0)) = 0
      rw [listSumNat_map_const20, Nat.mul_zero]
    have hK4 : GroupD19.totalKnots19 mulNodes = 0 := by
      unfold GroupD19.totalKnots19
      change listSumNat (((rangeFrom19 0 spec.dFF).map _).map GroupD19.nodeKnotCount19) = 0
      rw [map_map20]
      change listSumNat ((rangeFrom19 0 spec.dFF).map (fun _ => 0)) = 0
      rw [listSumNat_map_const20, Nat.mul_zero]
    have hK5 : GroupD19.totalKnots19 downNodes = 0 := by
      unfold GroupD19.totalKnots19
      change listSumNat ((spec.downRows.map _).map GroupD19.nodeKnotCount19) = 0
      rw [map_map20]
      change listSumNat (spec.downRows.map (fun _ => 0)) = 0
      rw [listSumNat_map_const20, Nat.mul_zero]
    rw [hK1, hK2, hK3, hK4, hK5]
    omega
  refine ⟨hWfAll, hTotalLen, hEdgesAll, hKnotsAll, rangeFrom19_length _ _, ?_⟩
  intro q hq
  have hb := mem_rangeFrom19_bounds20 spec.dOut (baseIdx + 4 * spec.dFF) q hq
  rw [hTotalLen]
  omega

private theorem checkDomainBoxes19_replicate20 (b : Cell18.Box) :
    ∀ (vals : List Int),
      (∀ v ∈ vals, b.lo ≤ v ∧ v ≤ b.hi) →
      checkDomainBoxes19 (List.replicate vals.length b) vals = true
  | [], _ => rfl
  | v :: vs, hAll => by
    simp only [List.replicate, checkDomainBoxes19,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hAll v List.mem_cons_self,
      checkDomainBoxes19_replicate20 b vs (fun u hu => hAll u (List.mem_cons_of_mem v hu))⟩

private theorem evalAffineBankLoop20 {baseIdx : Nat} (inputs : List Int) (scaleDiv : Nat)
    (inBox : Cell18.Box) (inParents : List Nat) (dWidth : Nat)
    (hInLen : inParents.length = dWidth)
    (hInLt : ∀ p ∈ inParents, p < baseIdx) :
    ∀ (rows : List (Int × List Int)) (acc : List Int),
      baseIdx ≤ acc.length →
      (∀ v ∈ inParents.map (fun p => (acc[p]?).getD 0), inBox.lo ≤ v ∧ v ≤ inBox.hi) →
      let nodes : MultiDAG19 := rows.map (fun r =>
        { parents := inParents, op := .affineDot scaleDiv r.1 r.2,
          domainBox := List.replicate dWidth inBox, localDef := 0,
          jacobian := r.2, hessian2 := 0 })
      let pVals := inParents.map (fun p => (acc[p]?).getD 0)
      allStepsInBoxLoop19 inputs nodes acc = true ∧
      evalMultiLoop19 inputs nodes acc =
        acc ++ rows.map (fun r =>
          Delta.nearest (effScale19 scaleDiv) (r.1 + dotInt r.2 pVals)) := by
  intro rows
  induction rows with
  | nil =>
    intro acc _ _
    dsimp only
    exact ⟨rfl, (List.append_nil acc).symm⟩
  | cons r rest ih =>
    intro acc hBaseLe hBoxIn
    dsimp only
    let pVals := inParents.map (fun p => (acc[p]?).getD 0)
    have hpValsLen : pVals.length = dWidth := by
      change (inParents.map _).length = dWidth
      rw [List.length_map, hInLen]
    have hBoxCur : checkDomainBoxes19 (List.replicate dWidth inBox) pVals = true := by
      rw [← hpValsLen]
      exact checkDomainBoxes19_replicate20 inBox pVals hBoxIn
    let outVal := Delta.nearest (effScale19 scaleDiv) (r.1 + dotInt r.2 pVals)
    have hStepEq :
        evalMultiStep19 inputs acc
          { parents := inParents, op := .affineDot scaleDiv r.1 r.2,
            domainBox := List.replicate dWidth inBox, localDef := 0,
            jacobian := r.2, hessian2 := 0 } = acc ++ [outVal] := rfl
    have hPresVals :
        inParents.map (fun p => ((acc ++ [outVal])[p]?).getD 0) = pVals := by
      have hPt : ∀ (ps : List Nat),
          (∀ p ∈ ps, p < acc.length) →
          ps.map (fun p => ((acc ++ [outVal])[p]?).getD 0) =
          ps.map (fun p => (acc[p]?).getD 0) := by
        intro ps
        induction ps with
        | nil => intro _; rfl
        | cons p tl ihp =>
          intro hpAll
          have hpLt : p < acc.length := hpAll p List.mem_cons_self
          simp only [List.map_cons, getElem?_append_left20 acc [outVal] hpLt]
          rw [ihp (fun q hq => hpAll q (List.mem_cons_of_mem p hq))]
      exact hPt inParents (fun p hp => Nat.lt_of_lt_of_le (hInLt p hp) hBaseLe)
    have hNextLe : baseIdx ≤ (acc ++ [outVal]).length := by
      rw [length_append20]
      simp only [List.length_cons, List.length_nil]
      omega
    have hBoxNext :
        ∀ v ∈ inParents.map (fun p => ((acc ++ [outVal])[p]?).getD 0),
          inBox.lo ≤ v ∧ v ≤ inBox.hi := by
      rw [hPresVals]
      exact hBoxIn
    obtain ⟨hBoxTail, hEvalTail⟩ := ih (acc ++ [outVal]) hNextLe hBoxNext
    rw [hPresVals] at hEvalTail
    simp only [List.map_cons, allStepsInBoxLoop19, Bool.and_eq_true, evalMultiLoop19_cons]
    rw [hStepEq]
    refine ⟨⟨hBoxCur, hBoxTail⟩, ?_⟩
    rw [hEvalTail, List.append_assoc]
    rfl

private theorem map_rangeFrom_lookup_append20 {start : Nat} (prefixList vals : List Int)
    (hLen : prefixList.length = start) :
    (rangeFrom19 start vals.length).map (fun q => ((prefixList ++ vals)[q]?).getD 0) = vals := by
  have hAux : ∀ (k : Nat), k ≤ vals.length →
      (rangeFrom19 (start + k) (vals.length - k)).map
        (fun q => ((prefixList ++ vals)[q]?).getD 0) = vals.drop k := by
    intro k hk
    generalize hRem : vals.length - k = rem
    induction rem generalizing k with
    | zero =>
      have hkEq : k = vals.length := by omega
      subst hkEq
      have hDropAll : ∀ (ys : List Int), ys.drop ys.length = [] := by
        intro ys
        induction ys with
        | nil => rfl
        | cons _ tl ihy => exact ihy
      simp only [rangeFrom19, List.map_nil, hDropAll vals]
    | succ m ih =>
      have hkLt : k < vals.length := by omega
      obtain ⟨v, hv⟩ := getElem?_of_lt20 vals hkLt
      simp only [rangeFrom19, List.map_cons]
      have hLookup : (prefixList ++ vals)[start + k]? = some v := by
        rw [← hLen, getElem?_append_right20 prefixList vals k]
        exact hv
      rw [hLookup]
      simp only [Option.getD_some]
      have hTail := ih (k + 1) (by omega) (by omega)
      have hShift : start + (k + 1) = start + k + 1 := by omega
      rw [hShift] at hTail
      rw [hTail]
      exact (drop_of_getElem?20 vals k v hv).symm
  have h0 := hAux 0 (Nat.zero_le _)
  have hStart0 : start + 0 = start := by omega
  have hSub0 : vals.length - 0 = vals.length := by omega
  rw [hStart0, hSub0, drop_zero20 vals] at h0
  exact h0

/-- **SwiGLU / GeLU Gated FFN Domain-Box Residency & Exact Evaluation Semantics Theorem**:
    Whenever upstream values `hVals` at `inParents` (`acc.length = baseIdx`) and the 4 intermediate
    stage vectors reside in their certified boxes `(inBox, preActBox, actOutBox, upOutBox, prodOutBox)`,
    all `4 * dFF + dOut` compiled nodes pass `allStepsInBoxLoop19 = true` and the output indices
    evaluate to the exact fixed-point reference vector `evalSwiGLUFFNRef20 spec hVals`. -/
theorem compileSwiGLUFFNToDAG20_domainBox_and_semantics
    (baseIdx : Nat) (inputs acc : List Int) (inParents : List Nat)
    (spec : SwiGLUFFNSpec20)
    (hValid : ValidSwiGLUFFNSpec20 spec)
    (hAccLen : acc.length = baseIdx)
    (hInLen : inParents.length = spec.dIn)
    (hInLt : ∀ p ∈ inParents, p < baseIdx)
    (hInBox : ∀ v ∈ inParents.map (fun p => (acc[p]?).getD 0),
      spec.inBox.lo ≤ v ∧ v ≤ spec.inBox.hi)
    (hPreBox :
      let hVals := inParents.map (fun p => (acc[p]?).getD 0)
      ∀ z ∈ spec.gateRows.map (fun r =>
        Delta.nearest (effScale19 spec.gateScaleDiv) (r.1 + dotInt r.2 hVals)),
        spec.preActBox.lo ≤ z ∧ z ≤ spec.preActBox.hi)
    (hActBox :
      let hVals := inParents.map (fun p => (acc[p]?).getD 0)
      let preGate := spec.gateRows.map (fun r =>
        Delta.nearest (effScale19 spec.gateScaleDiv) (r.1 + dotInt r.2 hVals))
      ∀ g ∈ preGate.map (fun z => evalPWL19 spec.actScaleDiv spec.actBias spec.actKnots z),
        spec.actOutBox.lo ≤ g ∧ g ≤ spec.actOutBox.hi)
    (hUpBox :
      let hVals := inParents.map (fun p => (acc[p]?).getD 0)
      ∀ u ∈ spec.upRows.map (fun r =>
        Delta.nearest (effScale19 spec.upScaleDiv) (r.1 + dotInt r.2 hVals)),
        spec.upOutBox.lo ≤ u ∧ u ≤ spec.upOutBox.hi)
    (hProdBox :
      let hVals := inParents.map (fun p => (acc[p]?).getD 0)
      let preGate := spec.gateRows.map (fun r =>
        Delta.nearest (effScale19 spec.gateScaleDiv) (r.1 + dotInt r.2 hVals))
      let gateAct := preGate.map (fun z => evalPWL19 spec.actScaleDiv spec.actBias spec.actKnots z)
      let upOut := spec.upRows.map (fun r =>
        Delta.nearest (effScale19 spec.upScaleDiv) (r.1 + dotInt r.2 hVals))
      ∀ p ∈ (rangeFrom19 0 spec.dFF).map (fun j =>
        Delta.nearest (effScale19 spec.mulScaleDiv)
          (((gateAct[j]?).getD 0) * ((upOut[j]?).getD 0))),
        spec.prodOutBox.lo ≤ p ∧ p ≤ spec.prodOutBox.hi) :
    let res := compileSwiGLUFFNToDAG20 baseIdx inParents spec
    let hVals := inParents.map (fun p => (acc[p]?).getD 0)
    let accEnd := evalMultiLoop19 inputs res.1 acc
    allStepsInBoxLoop19 inputs res.1 acc = true ∧
    res.2.map (fun q => (accEnd[q]?).getD 0) = evalSwiGLUFFNRef20 spec hVals := by
  obtain ⟨_, _, _, _, _, hGLen, hULen, hDLen, _, _, _⟩ := hValid
  dsimp only at hPreBox hActBox hUpBox hProdBox ⊢
  let hVals := inParents.map (fun p => (acc[p]?).getD 0)
  let preGate := spec.gateRows.map (fun r =>
    Delta.nearest (effScale19 spec.gateScaleDiv) (r.1 + dotInt r.2 hVals))
  let gateAct := preGate.map (fun z => evalPWL19 spec.actScaleDiv spec.actBias spec.actKnots z)
  let upOut := spec.upRows.map (fun r =>
    Delta.nearest (effScale19 spec.upScaleDiv) (r.1 + dotInt r.2 hVals))
  let prodOut := (rangeFrom19 0 spec.dFF).map (fun j =>
    Delta.nearest (effScale19 spec.mulScaleDiv)
      (((gateAct[j]?).getD 0) * ((upOut[j]?).getD 0)))
  let downOut := spec.downRows.map (fun r =>
    Delta.nearest (effScale19 spec.downScaleDiv) (r.1 + dotInt r.2 prodOut))
  have hPreLen : preGate.length = spec.dFF := by
    change (spec.gateRows.map _).length = spec.dFF
    rw [List.length_map, hGLen]
  have hActLen : gateAct.length = spec.dFF := by
    change (preGate.map _).length = spec.dFF
    rw [List.length_map, hPreLen]
  have hUpOutLen : upOut.length = spec.dFF := by
    change (spec.upRows.map _).length = spec.dFF
    rw [List.length_map, hULen]
  have hProdLen : prodOut.length = spec.dFF := by
    change ((rangeFrom19 0 spec.dFF).map _).length = spec.dFF
    rw [List.length_map, rangeFrom19_length]
  have hDownLen : downOut.length = spec.dOut := by
    change (spec.downRows.map _).length = spec.dOut
    rw [List.length_map, hDLen]
  -- Stage 1: gateProj
  obtain ⟨hBox1, hEval1⟩ :=
    evalAffineBankLoop20 (baseIdx := baseIdx) inputs spec.gateScaleDiv spec.inBox
      inParents spec.dIn hInLen hInLt spec.gateRows acc (by omega) hInBox
  let acc1 := acc ++ preGate
  have hAcc1Len : acc1.length = baseIdx + spec.dFF := by
    change (acc ++ preGate).length = baseIdx + spec.dFF
    rw [length_append20, hAccLen, hPreLen]
  -- Stage 2: gateAct
  have hStage2 :
      ∀ (k : Nat), k ≤ spec.dFF →
        let remNodes : MultiDAG19 := (rangeFrom19 k (spec.dFF - k)).map (fun j =>
          { parents := [baseIdx + j],
            op := .pwlUnary spec.actScaleDiv spec.actBias spec.actKnots,
            domainBox := [spec.preActBox], localDef := spec.actLocalDef,
            jacobian := [Cell18.variation spec.actKnots], hessian2 := 0 })
        allStepsInBoxLoop19 inputs remNodes (acc1 ++ gateAct.take k) = true ∧
        evalMultiLoop19 inputs remNodes (acc1 ++ gateAct.take k) = acc1 ++ gateAct := by
    intro k hk
    generalize hRem : spec.dFF - k = rem
    induction rem generalizing k with
    | zero =>
      have hkEq : k = spec.dFF := by omega
      subst hkEq
      have hTakeAll : gateAct.take spec.dFF = gateAct := by
        rw [← hActLen]
        exact take_self_length20 gateAct
      dsimp only
      simp only [rangeFrom19, List.map_nil, hTakeAll]
      exact ⟨rfl, rfl⟩
    | succ m ih =>
      have hkLt : k < spec.dFF := by omega
      obtain ⟨zVal, hzVal⟩ := getElem?_of_lt20 preGate (by omega : k < preGate.length)
      have hzMem : zVal ∈ preGate := by
        have hMemAux : ∀ (xs : List Int) (i : Nat) (v : Int), xs[i]? = some v → v ∈ xs := by
          intro xs
          induction xs with
          | nil => intro i _ h; cases i <;> contradiction
          | cons x tl ihx =>
            intro i v h
            cases i with
            | zero =>
              have heq : x = v := Option.some.inj h
              subst heq
              exact List.mem_cons_self
            | succ j => exact List.mem_cons_of_mem x (ihx j v h)
        exact hMemAux preGate k zVal hzVal
      have hzInBox := hPreBox zVal hzMem
      have hLookupZ : (acc1 ++ gateAct.take k)[baseIdx + k]? = some zVal := by
        have hLt1 : baseIdx + k < acc1.length := by omega
        rw [getElem?_append_left20 acc1 (gateAct.take k) hLt1]
        change (acc ++ preGate)[baseIdx + k]? = some zVal
        rw [← hAccLen, getElem?_append_right20 acc preGate k]
        exact hzVal
      have hActAtK : gateAct[k]? =
          some (evalPWL19 spec.actScaleDiv spec.actBias spec.actKnots zVal) := by
        change (preGate.map _)[k]? = _
        rw [getElem?_map20, hzVal]
      have hTakeSucc : gateAct.take (k + 1) =
          gateAct.take k ++ [evalPWL19 spec.actScaleDiv spec.actBias spec.actKnots zVal] :=
        take_succ_of_getElem?20 gateAct k _ hActAtK
      dsimp only
      simp only [rangeFrom19, List.map_cons, allStepsInBoxLoop19,
        Bool.and_eq_true, evalMultiLoop19_cons]
      have hBoxStep :
          checkDomainBoxes19 [spec.preActBox]
            ([baseIdx + k].map (fun p => ((acc1 ++ gateAct.take k)[p]?).getD 0)) = true := by
        simp only [List.map_cons, List.map_nil, hLookupZ, Option.getD_some,
          checkDomainBoxes19, Bool.and_true, decide_eq_true_eq]
        exact hzInBox
      have hStepVal :
          evalMultiStep19 inputs (acc1 ++ gateAct.take k)
            { parents := [baseIdx + k],
              op := .pwlUnary spec.actScaleDiv spec.actBias spec.actKnots,
              domainBox := [spec.preActBox], localDef := spec.actLocalDef,
              jacobian := [Cell18.variation spec.actKnots], hessian2 := 0 } =
          acc1 ++ gateAct.take (k + 1) := by
        unfold evalMultiStep19
        simp only [List.map_cons, List.map_nil, hLookupZ, Option.getD_some, evalMultiOp19]
        rw [List.append_assoc, hTakeSucc]
        rfl
      rw [hStepVal]
      obtain ⟨hBT, hET⟩ := ih (k + 1) (by omega) (by omega)
      exact ⟨⟨hBoxStep, hBT⟩, hET⟩
  have hS2 := hStage2 0 (Nat.zero_le _)
  dsimp only at hS2
  have hSub20 : spec.dFF - 0 = spec.dFF := by omega
  rw [hSub20, take_zero20 gateAct, List.append_nil] at hS2
  let acc2 := acc1 ++ gateAct
  have hAcc2Len : acc2.length = baseIdx + 2 * spec.dFF := by
    change (acc1 ++ gateAct).length = baseIdx + 2 * spec.dFF
    rw [length_append20, hAcc1Len, hActLen]
    omega
  -- Stage 3: upProj
  have hInValsAcc2 : inParents.map (fun p => (acc2[p]?).getD 0) = hVals := by
    have hPt : ∀ (ps : List Nat),
        (∀ p ∈ ps, p < acc.length) →
        ps.map (fun p => ((acc ++ preGate ++ gateAct)[p]?).getD 0) =
        ps.map (fun p => (acc[p]?).getD 0) := by
      intro ps
      induction ps with
      | nil => intro _; rfl
      | cons p tl ihp =>
        intro hpAll
        have hp1 : p < acc.length := hpAll p List.mem_cons_self
        have hp2 : p < (acc ++ preGate).length := by rw [length_append20]; omega
        simp only [List.map_cons,
          getElem?_append_left20 (acc ++ preGate) gateAct hp2,
          getElem?_append_left20 acc preGate hp1]
        rw [ihp (fun q hq => hpAll q (List.mem_cons_of_mem p hq))]
    exact hPt inParents (fun p hp => by rw [hAccLen]; exact hInLt p hp)
  obtain ⟨hBox3, hEval3⟩ :=
    evalAffineBankLoop20 (baseIdx := baseIdx) inputs spec.upScaleDiv spec.inBox
      inParents spec.dIn hInLen hInLt spec.upRows acc2 (by omega)
      (by rw [hInValsAcc2]; exact hInBox)
  -- outer `let`s of `evalAffineBankLoop20` already reduced by `obtain`
  rw [hInValsAcc2] at hEval3
  let acc3 := acc2 ++ upOut
  have hAcc3Len : acc3.length = baseIdx + 3 * spec.dFF := by
    change (acc2 ++ upOut).length = baseIdx + 3 * spec.dFF
    rw [length_append20, hAcc2Len, hUpOutLen]
    omega
  -- Stage 4: hadamardMul
  have hStage4 :
      ∀ (k : Nat), k ≤ spec.dFF →
        let remNodes : MultiDAG19 := (rangeFrom19 k (spec.dFF - k)).map (fun j =>
          { parents := [baseIdx + spec.dFF + j, baseIdx + 2 * spec.dFF + j],
            op := .elemMul spec.mulScaleDiv, domainBox := [spec.actOutBox, spec.upOutBox],
            localDef := 0, jacobian := [spec.upOutBox.mag, spec.actOutBox.mag], hessian2 := 2 })
        allStepsInBoxLoop19 inputs remNodes (acc3 ++ prodOut.take k) = true ∧
        evalMultiLoop19 inputs remNodes (acc3 ++ prodOut.take k) = acc3 ++ prodOut := by
    intro k hk
    generalize hRem : spec.dFF - k = rem
    induction rem generalizing k with
    | zero =>
      have hkEq : k = spec.dFF := by omega
      subst hkEq
      have hTakeAll : prodOut.take spec.dFF = prodOut := by
        rw [← hProdLen]
        exact take_self_length20 prodOut
      dsimp only
      simp only [rangeFrom19, List.map_nil, hTakeAll]
      exact ⟨rfl, rfl⟩
    | succ m ih =>
      have hkLt : k < spec.dFF := by omega
      obtain ⟨gVal, hgVal⟩ := getElem?_of_lt20 gateAct (by omega : k < gateAct.length)
      obtain ⟨uVal, huVal⟩ := getElem?_of_lt20 upOut (by omega : k < upOut.length)
      have hMemAux : ∀ (xs : List Int) (i : Nat) (v : Int), xs[i]? = some v → v ∈ xs := by
        intro xs
        induction xs with
        | nil => intro i _ h; cases i <;> contradiction
        | cons x tl ihx =>
          intro i v h
          cases i with
          | zero =>
            have heq : x = v := Option.some.inj h
            subst heq
            exact List.mem_cons_self
          | succ j => exact List.mem_cons_of_mem x (ihx j v h)
      have hgBox := hActBox gVal (hMemAux gateAct k gVal hgVal)
      have huBox := hUpBox uVal (hMemAux upOut k uVal huVal)
      have hLookupG : (acc3 ++ prodOut.take k)[baseIdx + spec.dFF + k]? = some gVal := by
        have hLt3 : baseIdx + spec.dFF + k < acc3.length := by omega
        rw [getElem?_append_left20 acc3 (prodOut.take k) hLt3]
        have hLt2 : baseIdx + spec.dFF + k < acc2.length := by omega
        change (acc2 ++ upOut)[baseIdx + spec.dFF + k]? = some gVal
        rw [getElem?_append_left20 acc2 upOut hLt2]
        change (acc1 ++ gateAct)[baseIdx + spec.dFF + k]? = some gVal
        rw [← hAcc1Len, getElem?_append_right20 acc1 gateAct k]
        exact hgVal
      have hLookupU : (acc3 ++ prodOut.take k)[baseIdx + 2 * spec.dFF + k]? = some uVal := by
        have hLt3 : baseIdx + 2 * spec.dFF + k < acc3.length := by omega
        rw [getElem?_append_left20 acc3 (prodOut.take k) hLt3]
        change (acc2 ++ upOut)[baseIdx + 2 * spec.dFF + k]? = some uVal
        rw [← hAcc2Len, getElem?_append_right20 acc2 upOut k]
        exact huVal
      have hProdAtK : prodOut[k]? =
          some (Delta.nearest (effScale19 spec.mulScaleDiv) (gVal * uVal)) := by
        change ((rangeFrom19 0 spec.dFF).map _)[k]? = _
        rw [getElem?_map20, rangeFrom19_getElem?20 spec.dFF 0 k hkLt]
        dsimp only
        have h0k : 0 + k = k := by omega
        rw [h0k, hgVal, huVal]
        rfl
      have hTakeSucc : prodOut.take (k + 1) =
          prodOut.take k ++ [Delta.nearest (effScale19 spec.mulScaleDiv) (gVal * uVal)] :=
        take_succ_of_getElem?20 prodOut k _ hProdAtK
      dsimp only
      simp only [rangeFrom19, List.map_cons, allStepsInBoxLoop19,
        Bool.and_eq_true, evalMultiLoop19_cons]
      have hBoxStep :
          checkDomainBoxes19 [spec.actOutBox, spec.upOutBox]
            ([baseIdx + spec.dFF + k, baseIdx + 2 * spec.dFF + k].map
              (fun p => ((acc3 ++ prodOut.take k)[p]?).getD 0)) = true := by
        simp only [List.map_cons, List.map_nil, hLookupG, hLookupU, Option.getD_some,
          checkDomainBoxes19, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hgBox, huBox⟩
      have hStepVal :
          evalMultiStep19 inputs (acc3 ++ prodOut.take k)
            { parents := [baseIdx + spec.dFF + k, baseIdx + 2 * spec.dFF + k],
              op := .elemMul spec.mulScaleDiv, domainBox := [spec.actOutBox, spec.upOutBox],
              localDef := 0, jacobian := [spec.upOutBox.mag, spec.actOutBox.mag], hessian2 := 2 } =
          acc3 ++ prodOut.take (k + 1) := by
        unfold evalMultiStep19
        simp only [List.map_cons, List.map_nil, hLookupG, hLookupU,
          Option.getD_some, evalMultiOp19]
        rw [List.append_assoc, ← hTakeSucc]
      rw [hStepVal]
      obtain ⟨hBT, hET⟩ := ih (k + 1) (by omega) (by omega)
      exact ⟨⟨hBoxStep, hBT⟩, hET⟩
  have hS4 := hStage4 0 (Nat.zero_le _)
  dsimp only at hS4
  have hSub40 : spec.dFF - 0 = spec.dFF := by omega
  rw [hSub40, take_zero20 prodOut, List.append_nil] at hS4
  let acc4 := acc3 ++ prodOut
  have hAcc4Len : acc4.length = baseIdx + 4 * spec.dFF := by
    change (acc3 ++ prodOut).length = baseIdx + 4 * spec.dFF
    rw [length_append20, hAcc3Len, hProdLen]
    omega
  -- Stage 5: downProj
  let prodParents := rangeFrom19 (baseIdx + 3 * spec.dFF) spec.dFF
  have hProdParentsVals :
      prodParents.map (fun p => (acc4[p]?).getD 0) = prodOut := by
    have hEq := map_rangeFrom_lookup_append20 (start := baseIdx + 3 * spec.dFF) acc3 prodOut hAcc3Len
    rw [hProdLen] at hEq
    exact hEq
  have hProdParentsLt : ∀ p ∈ prodParents, p < baseIdx + 4 * spec.dFF := by
    intro p hp
    have hb := mem_rangeFrom19_bounds20 spec.dFF (baseIdx + 3 * spec.dFF) p hp
    omega
  obtain ⟨hBox5, hEval5⟩ :=
    evalAffineBankLoop20 (baseIdx := baseIdx + 4 * spec.dFF) inputs spec.downScaleDiv
      spec.prodOutBox prodParents spec.dFF (rangeFrom19_length _ _) hProdParentsLt
      spec.downRows acc4 (by omega) (by rw [hProdParentsVals]; exact hProdBox)
  -- outer `let`s of `evalAffineBankLoop20` already reduced by `obtain`
  rw [hProdParentsVals] at hEval5
  -- Combine all 5 stages
  unfold compileSwiGLUFFNToDAG20
  dsimp only
  rw [allStepsInBoxLoop19_append20, allStepsInBoxLoop19_append20,
    allStepsInBoxLoop19_append20, allStepsInBoxLoop19_append20]
  simp only [evalMultiLoop19_append20]
  rw [hBox1, hEval1]
  change (true && allStepsInBoxLoop19 inputs _ acc1 && _ && _ && _) = true ∧ _
  rw [hS2.1, hS2.2]
  change (true && true && allStepsInBoxLoop19 inputs _ acc2 && _ && _) = true ∧ _
  rw [hBox3, hEval3]
  change (true && true && true && allStepsInBoxLoop19 inputs _ acc3 && _) = true ∧ _
  rw [hS4.1, hS4.2]
  change (true && true && true && true && allStepsInBoxLoop19 inputs _ acc4) = true ∧
    (rangeFrom19 (baseIdx + 4 * spec.dFF) spec.dOut).map
      (fun q => ((evalMultiLoop19 inputs _ acc4)[q]?).getD 0) = evalSwiGLUFFNRef20 spec hVals
  rw [hBox5, hEval5]
  refine ⟨rfl, ?_⟩
  have hOutEq := map_rangeFrom_lookup_append20 (start := baseIdx + 4 * spec.dFF) acc4 downOut hAcc4Len
  rw [hDownLen] at hOutEq
  exact hOutEq

/-- **SwiGLU / Gated-FFN Hadamard Cross-Lipschitz Perturbation Theorem**:
    Derives the exact bilinear cross-perturbation decomposition
    `gTrue * uTrue - gHat * uHat = gHat * (uTrue - uHat) + uHat * (gTrue - gHat) + (gTrue - gHat) * (uTrue - uHat)`
    via `GroupD19.bilinear_mul_exact_second_order19`, proving both the unscaled bound
    `|gTrue * uTrue - gHat * uHat| ≤ |gHat| * deltaU + |uHat| * deltaG + deltaG * deltaU`
    and the fixed-point rounded `.elemMul mulScaleDiv` bound! -/
theorem swiGLUHadamardCrossLipschitzBound20
    (mulScaleDiv : Nat) (gTrue uTrue gHat uHat deltaG deltaU magG magU : Int)
    (hDg : iabs (gTrue - gHat) ≤ deltaG)
    (hDu : iabs (uTrue - uHat) ≤ deltaU)
    (hMagG : iabs gHat ≤ magG)
    (hMagU : iabs uHat ≤ magU) :
    let crossRaw := iabs gHat * deltaU + iabs uHat * deltaG + deltaG * deltaU
    let crossBox := magG * deltaU + magU * deltaG + deltaG * deltaU
    gTrue * uTrue - gHat * uHat =
      gHat * (uTrue - uHat) + uHat * (gTrue - gHat) + (gTrue - gHat) * (uTrue - uHat) ∧
    iabs (gTrue * uTrue - gHat * uHat) ≤ crossRaw ∧
    crossRaw ≤ crossBox ∧
    iabs (Delta.nearest (effScale19 mulScaleDiv) (gTrue * uTrue) -
          Delta.nearest (effScale19 mulScaleDiv) (gHat * uHat)) ≤
      Interval.up crossBox (effScale19 mulScaleDiv) := by
  dsimp only
  have hDgNonneg : 0 ≤ deltaG := Int.le_trans (iabs_nonneg _) hDg
  have hDuNonneg : 0 ≤ deltaU := Int.le_trans (iabs_nonneg _) hDu
  obtain ⟨hDecomp, _⟩ := GroupD19.bilinear_mul_exact_second_order19 gTrue uTrue gHat uHat
  -- outer `let`s of `bilinear_mul_exact_second_order19` already reduced by `obtain`
  simp only [dotInt_cons, dotInt_nil_left, Int.add_zero] at hDecomp
  have hId : gTrue * uTrue - gHat * uHat =
      gHat * (uTrue - uHat) + uHat * (gTrue - gHat) + (gTrue - gHat) * (uTrue - uHat) := by
    rw [hDecomp]
    omega
  have hTri1 := iabs_add_le
    (gHat * (uTrue - uHat) + uHat * (gTrue - gHat))
    ((gTrue - gHat) * (uTrue - uHat))
  have hTri2 := iabs_add_le (gHat * (uTrue - uHat)) (uHat * (gTrue - gHat))
  rw [iabs_mul] at hTri1
  rw [iabs_mul, iabs_mul] at hTri2
  have hm1 : iabs gHat * iabs (uTrue - uHat) ≤ iabs gHat * deltaU :=
    Int.mul_le_mul_of_nonneg_left hDu (iabs_nonneg gHat)
  have hm2 : iabs uHat * iabs (gTrue - gHat) ≤ iabs uHat * deltaG :=
    Int.mul_le_mul_of_nonneg_left hDg (iabs_nonneg uHat)
  have hm3 : iabs (gTrue - gHat) * iabs (uTrue - uHat) ≤ deltaG * deltaU := by
    have ha := Int.mul_le_mul_of_nonneg_right hDg (iabs_nonneg (uTrue - uHat))
    have hb := Int.mul_le_mul_of_nonneg_left hDu hDgNonneg
    exact Int.le_trans ha hb
  have hRaw : iabs (gTrue * uTrue - gHat * uHat) ≤
      iabs gHat * deltaU + iabs uHat * deltaG + deltaG * deltaU := by
    rw [hId]
    omega
  have hBox1 : iabs gHat * deltaU ≤ magG * deltaU :=
    Int.mul_le_mul_of_nonneg_right hMagG hDuNonneg
  have hBox2 : iabs uHat * deltaG ≤ magU * deltaG :=
    Int.mul_le_mul_of_nonneg_right hMagU hDgNonneg
  have hBoxLe :
      iabs gHat * deltaU + iabs uHat * deltaG + deltaG * deltaU ≤
        magG * deltaU + magU * deltaG + deltaG * deltaU := by
    omega
  have hNear := nearest_diff_le_up20 (effScale19 mulScaleDiv) (gTrue * uTrue) (gHat * uHat)
    (magG * deltaU + magU * deltaG + deltaG * deltaU)
    (effScale19_pos mulScaleDiv) (Int.le_trans hRaw hBoxLe)
  exact ⟨hId, hRaw, hBoxLe, hNear⟩

/-- Closed-form white-box Lipschitz gain `Lambda_ffn` of a compiled SwiGLU / GeLU FFN block
    over upstream input perturbation envelope `0 ≤ eIn ≤ eCap`:
    accounts for `W_gate`, constructive PWL knot variation `Cell18.variation actKnots`, `W_up`,
    the bilinear cross-Lipschitz envelope `(actOutBox.mag * lamUp + upOutBox.mag * lamAct + lamAct * lamUp * eCap)`,
    and `W_down`, all properly scaled by fixed-point divisors via `Interval.up`. -/
def swiGLUFFNGainLambda20 (spec : SwiGLUFFNSpec20) (eCap : Int) : Int :=
  let eCapPos := if 0 ≤ eCap then eCap else 0
  let lamGate := Interval.up (maxAffineRowL120 spec.gateRows) (effScale19 spec.gateScaleDiv)
  let lamAct := Interval.up (Cell18.variation spec.actKnots * lamGate) (effScale19 spec.actScaleDiv)
  let lamUp := Interval.up (maxAffineRowL120 spec.upRows) (effScale19 spec.upScaleDiv)
  let magG := if 0 ≤ spec.actOutBox.mag then spec.actOutBox.mag else 0
  let magU := if 0 ≤ spec.upOutBox.mag then spec.upOutBox.mag else 0
  let numMulGain := magG * lamUp + magU * lamAct + (lamAct * lamUp) * eCapPos
  let lamMul := Interval.up numMulGain (effScale19 spec.mulScaleDiv)
  Interval.up (maxAffineRowL120 spec.downRows * lamMul) (effScale19 spec.downScaleDiv)

/-- Closed-form white-box local operator defect `delta_ffn` of a compiled SwiGLU / GeLU FFN block
    (from PWL activation approximation error `etaAct`, optional white-box matrix factorization
    residuals `resGate, resUp, resDown`, bilinear cross-defect terms, and rounding scales). -/
def swiGLUFFNLocalDelta20 (spec : SwiGLUFFNSpec20) (eCap etaAct resGate resUp resDown : Int) : Int :=
  let eCapPos := if 0 ≤ eCap then eCap else 0
  let etaPos := if 0 ≤ etaAct then etaAct else 0
  let rgPos := if 0 ≤ resGate then resGate else 0
  let ruPos := if 0 ≤ resUp then resUp else 0
  let rdPos := if 0 ≤ resDown then resDown else 0
  let lamGate := Interval.up (maxAffineRowL120 spec.gateRows) (effScale19 spec.gateScaleDiv)
  let delGate := Interval.up rgPos (effScale19 spec.gateScaleDiv)
  let lamAct := Interval.up (Cell18.variation spec.actKnots * lamGate) (effScale19 spec.actScaleDiv)
  let delAct := Interval.up (Cell18.variation spec.actKnots * delGate) (effScale19 spec.actScaleDiv) + etaPos
  let lamUp := Interval.up (maxAffineRowL120 spec.upRows) (effScale19 spec.upScaleDiv)
  let delUp := Interval.up ruPos (effScale19 spec.upScaleDiv)
  let magG := if 0 ≤ spec.actOutBox.mag then spec.actOutBox.mag else 0
  let magU := if 0 ≤ spec.upOutBox.mag then spec.upOutBox.mag else 0
  let crossConst :=
    magG * delUp + magU * delAct +
      (lamAct * delUp + delAct * lamUp) * eCapPos + delAct * delUp
  let delMul := Interval.up crossConst (effScale19 spec.mulScaleDiv)
  Interval.up (maxAffineRowL120 spec.downRows * delMul + rdPos) (effScale19 spec.downScaleDiv)

/-- Ideal teacher gated-FFN evaluation (allowing distinct original unfactorized matrices
    `origGateRows, origUpRows, origDownRows` and ideal activation `phiTrue : Int → Int`). -/
def evalSwiGLUFFNIdeal20 (spec : SwiGLUFFNSpec20)
    (origGateRows origUpRows origDownRows : List (Int × List Int))
    (phiTrue : Int → Int) (hTrue : List Int) : List Int :=
  let preGate := origGateRows.map (fun r =>
    Delta.nearest (effScale19 spec.gateScaleDiv) (r.1 + dotInt r.2 hTrue))
  let gateAct := preGate.map phiTrue
  let upOut := origUpRows.map (fun r =>
    Delta.nearest (effScale19 spec.upScaleDiv) (r.1 + dotInt r.2 hTrue))
  let prodOut := (rangeFrom19 0 spec.dFF).map (fun j =>
    let gVal := (gateAct[j]?).getD 0
    let uVal := (upOut[j]?).getD 0
    Delta.nearest (effScale19 spec.mulScaleDiv) (gVal * uVal))
  origDownRows.map (fun r =>
    Delta.nearest (effScale19 spec.downScaleDiv) (r.1 + dotInt r.2 prodOut))

private theorem vecClose_of_pointwise20 (E : Int) :
    ∀ (xs ys : List Int),
      xs.length = ys.length →
      (∀ idx, idx < xs.length → iabs (((xs[idx]?).getD 0) - ((ys[idx]?).getD 0)) ≤ E) →
      VecClose19 E xs ys
  | [], [], _, _ => VecClose19.nil
  | _ :: _, [], hLen, _ => by simp at hLen
  | [], _ :: _, hLen, _ => by simp at hLen
  | x :: xs, y :: ys, hLen, hPt => by
    simp only [List.length_cons] at hLen
    have h0 := hPt 0 (by simp)
    apply VecClose19.cons h0
    apply vecClose_of_pointwise20 E xs ys (by omega)
    intro idx hIdx
    have hSucc := hPt (idx + 1) (by simp; omega)
    exact hSucc

private theorem cell18_variation_nonneg20 : ∀ (ks : Cell18.Knots), 0 ≤ Cell18.variation ks
  | [] => Int.le_refl 0
  | (_, w) :: rest => by
    simp only [Cell18.variation]
    have hw := iabs_nonneg w
    have hRest := cell18_variation_nonneg20 rest
    omega

/-- **Closed-Form Local Perturbation Theorem for Compiled SwiGLU / GeLU Gated FFN
    (`compiledSwiGLUFFNLocalPerturbationBound20`)**:
    Given upstream hidden perturbation `VecClose19 eIn hTrue hHat` (`0 ≤ eIn ≤ eCap`), constructive
    PWL activation error `|phiTrue z - evalPWL19 z| ≤ etaAct`, and white-box matrix factorization
    residuals `resGate, resUp, resDown` (all `= 0` when `orig*Rows = spec.*Rows`), every output
    coordinate `i < spec.dOut` satisfies
    `|ffnIdeal[i] - ffnCompiled[i]| ≤ swiGLUFFNGainLambda20 spec eCap * eIn + swiGLUFFNLocalDelta20 ...`! -/
theorem compiledSwiGLUFFNLocalPerturbationBound20
    (spec : SwiGLUFFNSpec20)
    (origGateRows origUpRows origDownRows : List (Int × List Int))
    (phiTrue : Int → Int)
    (hTrue hHat : List Int)
    (eIn eCap etaAct resGate resUp resDown : Int)
    (hValid : ValidSwiGLUFFNSpec20 spec)
    (hENonneg : 0 ≤ eIn)
    (hECap : eIn ≤ eCap)
    (hEtaNonneg : 0 ≤ etaAct)
    (hRgNonneg : 0 ≤ resGate)
    (hRuNonneg : 0 ≤ resUp)
    (hRdNonneg : 0 ≤ resDown)
    (hMagGNonneg : 0 ≤ spec.actOutBox.mag)
    (hMagUNonneg : 0 ≤ spec.upOutBox.mag)
    (hCloseIn : VecClose19 eIn hTrue hHat)
    (hActApprox : ∀ z : Int,
      iabs (phiTrue z - evalPWL19 spec.actScaleDiv spec.actBias spec.actKnots z) ≤ etaAct)
    (hOrigGateLen : origGateRows.length = spec.dFF)
    (hOrigUpLen : origUpRows.length = spec.dFF)
    (hOrigDownLen : origDownRows.length = spec.dOut)
    (hGateRes : ∀ j, j < spec.dFF →
      ∀ rOrig rComp, origGateRows[j]? = some rOrig → spec.gateRows[j]? = some rComp →
        rOrig.1 = rComp.1 ∧ iabs (dotInt rOrig.2 hTrue - dotInt rComp.2 hTrue) ≤ resGate)
    (hUpRes : ∀ j, j < spec.dFF →
      ∀ rOrig rComp, origUpRows[j]? = some rOrig → spec.upRows[j]? = some rComp →
        rOrig.1 = rComp.1 ∧ iabs (dotInt rOrig.2 hTrue - dotInt rComp.2 hTrue) ≤ resUp)
    (hActBoxHat : ∀ g ∈ (spec.gateRows.map (fun r =>
        Delta.nearest (effScale19 spec.gateScaleDiv) (r.1 + dotInt r.2 hHat))).map
        (fun z => evalPWL19 spec.actScaleDiv spec.actBias spec.actKnots z),
      iabs g ≤ spec.actOutBox.mag)
    (hUpBoxHat : ∀ u ∈ spec.upRows.map (fun r =>
        Delta.nearest (effScale19 spec.upScaleDiv) (r.1 + dotInt r.2 hHat)),
      iabs u ≤ spec.upOutBox.mag)
    (hDownRes : ∀ (prodTrue : List Int) (i : Nat), i < spec.dOut →
      ∀ rOrig rComp, origDownRows[i]? = some rOrig → spec.downRows[i]? = some rComp →
        rOrig.1 = rComp.1 ∧ iabs (dotInt rOrig.2 prodTrue - dotInt rComp.2 prodTrue) ≤ resDown) :
    let yTrue := evalSwiGLUFFNIdeal20 spec origGateRows origUpRows origDownRows phiTrue hTrue
    let yHat := evalSwiGLUFFNRef20 spec hHat
    let lamFFN := swiGLUFFNGainLambda20 spec eCap
    let delFFN := swiGLUFFNLocalDelta20 spec eCap etaAct resGate resUp resDown
    0 ≤ lamFFN ∧
    0 ≤ delFFN ∧
    yTrue.length = spec.dOut ∧
    yHat.length = spec.dOut ∧
    (∀ i, i < spec.dOut →
      iabs (((yTrue[i]?).getD 0) - ((yHat[i]?).getD 0)) ≤ lamFFN * eIn + delFFN) := by
  obtain ⟨_, _, _, _, _, hGLen, hULen, hDLen, _, _, _⟩ := hValid
  dsimp only
  have hECapNonneg : 0 ≤ eCap := Int.le_trans hENonneg hECap
  let lamGate := Interval.up (maxAffineRowL120 spec.gateRows) (effScale19 spec.gateScaleDiv)
  let delGate := Interval.up resGate (effScale19 spec.gateScaleDiv)
  let lamAct := Interval.up (Cell18.variation spec.actKnots * lamGate) (effScale19 spec.actScaleDiv)
  let delAct := Interval.up (Cell18.variation spec.actKnots * delGate) (effScale19 spec.actScaleDiv) + etaAct
  let lamUp := Interval.up (maxAffineRowL120 spec.upRows) (effScale19 spec.upScaleDiv)
  let delUp := Interval.up resUp (effScale19 spec.upScaleDiv)
  let magG := spec.actOutBox.mag
  let magU := spec.upOutBox.mag
  let numMulGain := magG * lamUp + magU * lamAct + (lamAct * lamUp) * eCap
  let lamMul := Interval.up numMulGain (effScale19 spec.mulScaleDiv)
  let crossConst :=
    magG * delUp + magU * delAct +
      (lamAct * delUp + delAct * lamUp) * eCap + delAct * delUp
  let delMul := Interval.up crossConst (effScale19 spec.mulScaleDiv)
  let lamFFN := Interval.up (maxAffineRowL120 spec.downRows * lamMul) (effScale19 spec.downScaleDiv)
  let delFFN := Interval.up (maxAffineRowL120 spec.downRows * delMul + resDown) (effScale19 spec.downScaleDiv)
  have hVarNonneg : 0 ≤ Cell18.variation spec.actKnots := cell18_variation_nonneg20 spec.actKnots
  have hLamGatePos : 0 ≤ lamGate :=
    interval_up_nonneg20 _ _ (maxAffineRowL120_nonneg spec.gateRows) (effScale19_pos spec.gateScaleDiv)
  have hDelGatePos : 0 ≤ delGate :=
    interval_up_nonneg20 _ _ hRgNonneg (effScale19_pos spec.gateScaleDiv)
  have hLamActPos : 0 ≤ lamAct :=
    interval_up_nonneg20 _ _ (Int.mul_nonneg hVarNonneg hLamGatePos) (effScale19_pos spec.actScaleDiv)
  have hDelActPos : 0 ≤ delAct := by
    have h1 := interval_up_nonneg20 _ _ (Int.mul_nonneg hVarNonneg hDelGatePos)
      (effScale19_pos spec.actScaleDiv)
    change 0 ≤ Interval.up (Cell18.variation spec.actKnots * delGate) (effScale19 spec.actScaleDiv) + etaAct
    omega
  have hLamUpPos : 0 ≤ lamUp :=
    interval_up_nonneg20 _ _ (maxAffineRowL120_nonneg spec.upRows) (effScale19_pos spec.upScaleDiv)
  have hDelUpPos : 0 ≤ delUp :=
    interval_up_nonneg20 _ _ hRuNonneg (effScale19_pos spec.upScaleDiv)
  have hNumMulPos : 0 ≤ numMulGain := by
    have h1 := Int.mul_nonneg hMagGNonneg hLamUpPos
    have h2 := Int.mul_nonneg hMagUNonneg hLamActPos
    have h3 := Int.mul_nonneg (Int.mul_nonneg hLamActPos hLamUpPos) hECapNonneg
    change 0 ≤ magG * lamUp + magU * lamAct + (lamAct * lamUp) * eCap
    exact Int.add_nonneg (Int.add_nonneg h1 h2) h3
  have hLamMulPos : 0 ≤ lamMul :=
    interval_up_nonneg20 _ _ hNumMulPos (effScale19_pos spec.mulScaleDiv)
  have hCrossPos : 0 ≤ crossConst := by
    have h1 := Int.mul_nonneg hMagGNonneg hDelUpPos
    have h2 := Int.mul_nonneg hMagUNonneg hDelActPos
    have h3 := Int.mul_nonneg
      (by
        have ha := Int.mul_nonneg hLamActPos hDelUpPos
        have hb := Int.mul_nonneg hDelActPos hLamUpPos
        omega : 0 ≤ lamAct * delUp + delAct * lamUp)
      hECapNonneg
    have h4 := Int.mul_nonneg hDelActPos hDelUpPos
    change 0 ≤ magG * delUp + magU * delAct +
      (lamAct * delUp + delAct * lamUp) * eCap + delAct * delUp
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg h1 h2) h3) h4
  have hDelMulPos : 0 ≤ delMul :=
    interval_up_nonneg20 _ _ hCrossPos (effScale19_pos spec.mulScaleDiv)
  have hLamFFNPos : 0 ≤ lamFFN :=
    interval_up_nonneg20 _ _
      (Int.mul_nonneg (maxAffineRowL120_nonneg spec.downRows) hLamMulPos)
      (effScale19_pos spec.downScaleDiv)
  have hDelFFNPos : 0 ≤ delFFN :=
    interval_up_nonneg20 _ _
      (by
        have h1 := Int.mul_nonneg (maxAffineRowL120_nonneg spec.downRows) hDelMulPos
        omega)
      (effScale19_pos spec.downScaleDiv)
  have hLamEq : swiGLUFFNGainLambda20 spec eCap = lamFFN := by
    unfold swiGLUFFNGainLambda20
    dsimp only
    rw [if_pos hECapNonneg, if_pos hMagGNonneg, if_pos hMagUNonneg]
  have hDelEq : swiGLUFFNLocalDelta20 spec eCap etaAct resGate resUp resDown = delFFN := by
    unfold swiGLUFFNLocalDelta20
    dsimp only
    rw [if_pos hECapNonneg, if_pos hEtaNonneg, if_pos hRgNonneg, if_pos hRuNonneg,
      if_pos hRdNonneg, if_pos hMagGNonneg, if_pos hMagUNonneg]
  rw [hLamEq, hDelEq]
  have hMemIdx : ∀ {α : Type} (xs : List α) (idx : Nat) (v : α), xs[idx]? = some v → v ∈ xs := by
    intro α xs
    induction xs with
    | nil => intro idx _ h; cases idx <;> contradiction
    | cons x tl ihx =>
      intro idx v h
      cases idx with
      | zero =>
        have heq : x = v := Option.some.inj h
        subst heq
        exact List.mem_cons_self
      | succ j => exact List.mem_cons_of_mem x (ihx j v h)
  -- Per-channel intermediate bounds for j < dFF
  let preGateTrue := origGateRows.map (fun r =>
    Delta.nearest (effScale19 spec.gateScaleDiv) (r.1 + dotInt r.2 hTrue))
  let preGateHat := spec.gateRows.map (fun r =>
    Delta.nearest (effScale19 spec.gateScaleDiv) (r.1 + dotInt r.2 hHat))
  let gateActTrue := preGateTrue.map phiTrue
  let gateActHat := preGateHat.map (fun z => evalPWL19 spec.actScaleDiv spec.actBias spec.actKnots z)
  let upTrue := origUpRows.map (fun r =>
    Delta.nearest (effScale19 spec.upScaleDiv) (r.1 + dotInt r.2 hTrue))
  let upHat := spec.upRows.map (fun r =>
    Delta.nearest (effScale19 spec.upScaleDiv) (r.1 + dotInt r.2 hHat))
  let prodTrue := (rangeFrom19 0 spec.dFF).map (fun j =>
    Delta.nearest (effScale19 spec.mulScaleDiv)
      (((gateActTrue[j]?).getD 0) * ((upTrue[j]?).getD 0)))
  let prodHat := (rangeFrom19 0 spec.dFF).map (fun j =>
    Delta.nearest (effScale19 spec.mulScaleDiv)
      (((gateActHat[j]?).getD 0) * ((upHat[j]?).getD 0)))
  have hProdCoordBound : ∀ j, j < spec.dFF →
      iabs (((prodTrue[j]?).getD 0) - ((prodHat[j]?).getD 0)) ≤ lamMul * eIn + delMul := by
    intro j hj
    obtain ⟨rGO, hrGO⟩ := getElem?_of_lt20 origGateRows (by omega : j < origGateRows.length)
    obtain ⟨rGC, hrGC⟩ := getElem?_of_lt20 spec.gateRows (by omega : j < spec.gateRows.length)
    obtain ⟨rUO, hrUO⟩ := getElem?_of_lt20 origUpRows (by omega : j < origUpRows.length)
    obtain ⟨rUC, hrUC⟩ := getElem?_of_lt20 spec.upRows (by omega : j < spec.upRows.length)
    obtain ⟨hGBiasEq, hGResJ⟩ := hGateRes j hj rGO rGC hrGO hrGC
    obtain ⟨hUBiasEq, hUResJ⟩ := hUpRes j hj rUO rUC hrUO hrUC
    -- 1. Gate pre-activation difference
    have hGDotClose := dotInt_perturbation_bound rGC.2 hENonneg hCloseIn
    have hGL1Le : l1AbsList rGC.2 ≤ maxAffineRowL120 spec.gateRows := by
      have hMem := hMemIdx spec.gateRows j rGC hrGC
      cases rGC with
      | mk b ws => exact mem_l1_le_maxAffineRowL120 hMem
    have hGDotMax : iabs (dotInt rGC.2 hTrue - dotInt rGC.2 hHat) ≤
        maxAffineRowL120 spec.gateRows * eIn :=
      Int.le_trans hGDotClose (Int.mul_le_mul_of_nonneg_right hGL1Le hENonneg)
    have hGArgDiff :
        iabs ((rGO.1 + dotInt rGO.2 hTrue) - (rGC.1 + dotInt rGC.2 hHat)) ≤
          maxAffineRowL120 spec.gateRows * eIn + resGate := by
      rw [hGBiasEq]
      have hSplit : (rGC.1 + dotInt rGO.2 hTrue) - (rGC.1 + dotInt rGC.2 hHat) =
          (dotInt rGO.2 hTrue - dotInt rGC.2 hTrue) +
          (dotInt rGC.2 hTrue - dotInt rGC.2 hHat) := by omega
      rw [hSplit]
      have hTri := iabs_add_le
        (dotInt rGO.2 hTrue - dotInt rGC.2 hTrue)
        (dotInt rGC.2 hTrue - dotInt rGC.2 hHat)
      omega
    let zTrueJ := Delta.nearest (effScale19 spec.gateScaleDiv) (rGO.1 + dotInt rGO.2 hTrue)
    let zHatJ := Delta.nearest (effScale19 spec.gateScaleDiv) (rGC.1 + dotInt rGC.2 hHat)
    have hZDiff : iabs (zTrueJ - zHatJ) ≤ lamGate * eIn + delGate :=
      nearest_affine_gain_bound20 (effScale19 spec.gateScaleDiv)
        (rGO.1 + dotInt rGO.2 hTrue) (rGC.1 + dotInt rGC.2 hHat)
        (maxAffineRowL120 spec.gateRows) eIn resGate
        (effScale19_pos spec.gateScaleDiv) hENonneg hGArgDiff
    -- 2. Gate PWL activation difference
    let gTrueJ := phiTrue zTrueJ
    let gPwlTrueJ := evalPWL19 spec.actScaleDiv spec.actBias spec.actKnots zTrueJ
    let gHatJ := evalPWL19 spec.actScaleDiv spec.actBias spec.actKnots zHatJ
    have hPwlHinge :
        iabs (gPwlTrueJ - gHatJ) ≤ lamAct * eIn +
          Interval.up (Cell18.variation spec.actKnots * delGate) (effScale19 spec.actScaleDiv) := by
      unfold evalPWL19 at gPwlTrueJ gHatJ
      have hHinge := Cell18.hinge zTrueJ zHatJ (lamGate * eIn + delGate) hZDiff spec.actKnots
      have hArgEq : (spec.actBias + Cell18.pieces zTrueJ spec.actKnots) -
          (spec.actBias + Cell18.pieces zHatJ spec.actKnots) =
          Cell18.pieces zTrueJ spec.actKnots - Cell18.pieces zHatJ spec.actKnots := by omega
      have hExpand :
          Cell18.variation spec.actKnots * (lamGate * eIn + delGate) =
            (Cell18.variation spec.actKnots * lamGate) * eIn +
            (Cell18.variation spec.actKnots * delGate) := by
        rw [Int.mul_add, Int.mul_assoc]
      rw [hExpand] at hHinge
      exact nearest_affine_gain_bound20 (effScale19 spec.actScaleDiv)
        (spec.actBias + Cell18.pieces zTrueJ spec.actKnots)
        (spec.actBias + Cell18.pieces zHatJ spec.actKnots)
        (Cell18.variation spec.actKnots * lamGate) eIn
        (Cell18.variation spec.actKnots * delGate)
        (effScale19_pos spec.actScaleDiv) hENonneg (by rw [hArgEq]; exact hHinge)
    have hActErrJ := hActApprox zTrueJ
    have hGDiff : iabs (gTrueJ - gHatJ) ≤ lamAct * eIn + delAct := by
      have hSplit : gTrueJ - gHatJ = (gTrueJ - gPwlTrueJ) + (gPwlTrueJ - gHatJ) := by omega
      rw [hSplit]
      have hTri := iabs_add_le (gTrueJ - gPwlTrueJ) (gPwlTrueJ - gHatJ)
      change iabs ((gTrueJ - gPwlTrueJ) + (gPwlTrueJ - gHatJ)) ≤
        lamAct * eIn +
        (Interval.up (Cell18.variation spec.actKnots * delGate) (effScale19 spec.actScaleDiv) + etaAct)
      change iabs (gTrueJ - gPwlTrueJ) ≤ etaAct at hActErrJ
      omega
    -- 3. Up-projection difference
    have hUDotClose := dotInt_perturbation_bound rUC.2 hENonneg hCloseIn
    have hUL1Le : l1AbsList rUC.2 ≤ maxAffineRowL120 spec.upRows := by
      have hMem := hMemIdx spec.upRows j rUC hrUC
      cases rUC with
      | mk b ws => exact mem_l1_le_maxAffineRowL120 hMem
    have hUDotMax : iabs (dotInt rUC.2 hTrue - dotInt rUC.2 hHat) ≤
        maxAffineRowL120 spec.upRows * eIn :=
      Int.le_trans hUDotClose (Int.mul_le_mul_of_nonneg_right hUL1Le hENonneg)
    have hUArgDiff :
        iabs ((rUO.1 + dotInt rUO.2 hTrue) - (rUC.1 + dotInt rUC.2 hHat)) ≤
          maxAffineRowL120 spec.upRows * eIn + resUp := by
      rw [hUBiasEq]
      have hSplit : (rUC.1 + dotInt rUO.2 hTrue) - (rUC.1 + dotInt rUC.2 hHat) =
          (dotInt rUO.2 hTrue - dotInt rUC.2 hTrue) +
          (dotInt rUC.2 hTrue - dotInt rUC.2 hHat) := by omega
      rw [hSplit]
      have hTri := iabs_add_le
        (dotInt rUO.2 hTrue - dotInt rUC.2 hTrue)
        (dotInt rUC.2 hTrue - dotInt rUC.2 hHat)
      omega
    let uTrueJ := Delta.nearest (effScale19 spec.upScaleDiv) (rUO.1 + dotInt rUO.2 hTrue)
    let uHatJ := Delta.nearest (effScale19 spec.upScaleDiv) (rUC.1 + dotInt rUC.2 hHat)
    have hUDiff : iabs (uTrueJ - uHatJ) ≤ lamUp * eIn + delUp :=
      nearest_affine_gain_bound20 (effScale19 spec.upScaleDiv)
        (rUO.1 + dotInt rUO.2 hTrue) (rUC.1 + dotInt rUC.2 hHat)
        (maxAffineRowL120 spec.upRows) eIn resUp
        (effScale19_pos spec.upScaleDiv) hENonneg hUArgDiff
    -- 4. Hadamard cross-Lipschitz product bound
    have hGHatAtJ : gateActHat[j]? = some gHatJ := by
      change (preGateHat.map _)[j]? = some gHatJ
      rw [getElem?_map20]
      have hPreAtJ : preGateHat[j]? = some zHatJ := by
        change (spec.gateRows.map _)[j]? = some zHatJ
        rw [getElem?_map20, hrGC]
      rw [hPreAtJ]
    have hUHatAtJ : upHat[j]? = some uHatJ := by
      change (spec.upRows.map _)[j]? = some uHatJ
      rw [getElem?_map20, hrUC]
    have hGTrueAtJ : gateActTrue[j]? = some gTrueJ := by
      change (preGateTrue.map _)[j]? = some gTrueJ
      rw [getElem?_map20]
      have hPreAtJ : preGateTrue[j]? = some zTrueJ := by
        change (origGateRows.map _)[j]? = some zTrueJ
        rw [getElem?_map20, hrGO]
      rw [hPreAtJ]
    have hUTrueAtJ : upTrue[j]? = some uTrueJ := by
      change (origUpRows.map _)[j]? = some uTrueJ
      rw [getElem?_map20, hrUO]
    have hGHatMag : iabs gHatJ ≤ magG := hActBoxHat gHatJ (hMemIdx gateActHat j gHatJ hGHatAtJ)
    have hUHatMag : iabs uHatJ ≤ magU := hUpBoxHat uHatJ (hMemIdx upHat j uHatJ hUHatAtJ)
    have hCross := swiGLUHadamardCrossLipschitzBound20 spec.mulScaleDiv
      gTrueJ uTrueJ gHatJ uHatJ (lamAct * eIn + delAct) (lamUp * eIn + delUp)
      magG magU hGDiff hUDiff hGHatMag hUHatMag
    have hProdRawBound : iabs (gTrueJ * uTrueJ - gHatJ * uHatJ) ≤
        magG * (lamUp * eIn + delUp) + magU * (lamAct * eIn + delAct) +
        (lamAct * eIn + delAct) * (lamUp * eIn + delUp) :=
      Int.le_trans hCross.2.1 hCross.2.2.1
    have hProdLinearize :
        magG * (lamUp * eIn + delUp) + magU * (lamAct * eIn + delAct) +
          (lamAct * eIn + delAct) * (lamUp * eIn + delUp) ≤
        numMulGain * eIn + crossConst := by
      have hEInSq : (lamAct * lamUp) * (eIn * eIn) ≤ ((lamAct * lamUp) * eCap) * eIn := by
        have h1 : eIn * eIn ≤ eCap * eIn := Int.mul_le_mul_of_nonneg_right hECap hENonneg
        have h2 := Int.mul_le_mul_of_nonneg_left h1 (Int.mul_nonneg hLamActPos hLamUpPos)
        rw [← Int.mul_assoc (lamAct * lamUp) eCap eIn] at h2
        exact h2
      have hCrossE : (lamAct * delUp + delAct * lamUp) * eIn ≤
          (lamAct * delUp + delAct * lamUp) * eCap :=
        Int.mul_le_mul_of_nonneg_left hECap
          (by
            have ha := Int.mul_nonneg hLamActPos hDelUpPos
            have hb := Int.mul_nonneg hDelActPos hLamUpPos
            omega)
      have hQuadExpand :
          (lamAct * eIn + delAct) * (lamUp * eIn + delUp) =
            (lamAct * lamUp) * (eIn * eIn) +
            (lamAct * delUp + delAct * lamUp) * eIn +
            delAct * delUp := by
        rw [Int.add_mul (lamAct * eIn) delAct, Int.mul_add (lamAct * eIn) (lamUp * eIn),
          Int.mul_add delAct (lamUp * eIn), Int.add_mul (lamAct * delUp) (delAct * lamUp)]
        have ha : (lamAct * eIn) * (lamUp * eIn) = (lamAct * lamUp) * (eIn * eIn) := by
          rw [Int.mul_assoc lamAct eIn (lamUp * eIn),
              ← Int.mul_assoc eIn lamUp eIn,
              Int.mul_comm eIn lamUp,
              Int.mul_assoc lamUp eIn eIn,
              ← Int.mul_assoc lamAct lamUp (eIn * eIn)]
        have hb : (lamAct * eIn) * delUp = (lamAct * delUp) * eIn := by
          rw [Int.mul_assoc, Int.mul_comm eIn delUp, ← Int.mul_assoc]
        have hc : delAct * (lamUp * eIn) = (delAct * lamUp) * eIn := by
          rw [← Int.mul_assoc]
        rw [ha, hb, hc]
        omega
      rw [hQuadExpand, Int.mul_add magG (lamUp * eIn) delUp,
        Int.mul_add magU (lamAct * eIn) delAct]
      have hm1 : magG * (lamUp * eIn) = (magG * lamUp) * eIn := (Int.mul_assoc _ _ _).symm
      have hm2 : magU * (lamAct * eIn) = (magU * lamAct) * eIn := (Int.mul_assoc _ _ _).symm
      rw [hm1, hm2]
      change (magG * lamUp) * eIn + magG * delUp + ((magU * lamAct) * eIn + magU * delAct) +
          ((lamAct * lamUp) * (eIn * eIn) + (lamAct * delUp + delAct * lamUp) * eIn + delAct * delUp) ≤
        (magG * lamUp + magU * lamAct + (lamAct * lamUp) * eCap) * eIn +
        (magG * delUp + magU * delAct + (lamAct * delUp + delAct * lamUp) * eCap + delAct * delUp)
      rw [Int.add_mul (magG * lamUp + magU * lamAct) (lamAct * lamUp * eCap),
        Int.add_mul (magG * lamUp) (magU * lamAct)]
      omega
    have hProdAtTrue : prodTrue[j]? =
        some (Delta.nearest (effScale19 spec.mulScaleDiv) (gTrueJ * uTrueJ)) := by
      change ((rangeFrom19 0 spec.dFF).map _)[j]? = _
      rw [getElem?_map20, rangeFrom19_getElem?20 spec.dFF 0 j hj]
      dsimp only
      have h0j : 0 + j = j := by omega
      rw [h0j, hGTrueAtJ, hUTrueAtJ]
      rfl
    have hProdAtHat : prodHat[j]? =
        some (Delta.nearest (effScale19 spec.mulScaleDiv) (gHatJ * uHatJ)) := by
      change ((rangeFrom19 0 spec.dFF).map _)[j]? = _
      rw [getElem?_map20, rangeFrom19_getElem?20 spec.dFF 0 j hj]
      dsimp only
      have h0j : 0 + j = j := by omega
      rw [h0j, hGHatAtJ, hUHatAtJ]
      rfl
    rw [hProdAtTrue, hProdAtHat]
    simp only [Option.getD_some]
    exact nearest_affine_gain_bound20 (effScale19 spec.mulScaleDiv)
      (gTrueJ * uTrueJ) (gHatJ * uHatJ) numMulGain eIn crossConst
      (effScale19_pos spec.mulScaleDiv) hENonneg
      (Int.le_trans hProdRawBound hProdLinearize)
  -- 5. Down-projection bound for all i < dOut
  have hProdLenT : prodTrue.length = spec.dFF := by
    change ((rangeFrom19 0 spec.dFF).map _).length = spec.dFF
    rw [List.length_map, rangeFrom19_length]
  have hProdLenH : prodHat.length = spec.dFF := by
    change ((rangeFrom19 0 spec.dFF).map _).length = spec.dFF
    rw [List.length_map, rangeFrom19_length]
  have hCloseProd : VecClose19 (lamMul * eIn + delMul) prodTrue prodHat :=
    vecClose_of_pointwise20 (lamMul * eIn + delMul) prodTrue prodHat
      (by omega) (fun j hj => hProdCoordBound j (by omega))
  have hEMulNonneg : 0 ≤ lamMul * eIn + delMul := by
    have h1 := Int.mul_nonneg hLamMulPos hENonneg
    omega
  have hYTrueLen :
      (evalSwiGLUFFNIdeal20 spec origGateRows origUpRows origDownRows phiTrue hTrue).length =
        spec.dOut := by
    unfold evalSwiGLUFFNIdeal20
    dsimp only
    rw [List.length_map, hOrigDownLen]
  have hYHatLen : (evalSwiGLUFFNRef20 spec hHat).length = spec.dOut := by
    unfold evalSwiGLUFFNRef20
    dsimp only
    rw [List.length_map, hDLen]
  refine ⟨hLamFFNPos, hDelFFNPos, hYTrueLen, hYHatLen, ?_⟩
  intro i hi
  obtain ⟨rDO, hrDO⟩ := getElem?_of_lt20 origDownRows (by omega : i < origDownRows.length)
  obtain ⟨rDC, hrDC⟩ := getElem?_of_lt20 spec.downRows (by omega : i < spec.downRows.length)
  obtain ⟨hDBiasEq, hDResI⟩ := hDownRes prodTrue i hi rDO rDC hrDO hrDC
  have hDDotClose := dotInt_perturbation_bound rDC.2 hEMulNonneg hCloseProd
  have hDL1Le : l1AbsList rDC.2 ≤ maxAffineRowL120 spec.downRows := by
    have hMem := hMemIdx spec.downRows i rDC hrDC
    cases rDC with
    | mk b ws => exact mem_l1_le_maxAffineRowL120 hMem
  have hDDotMax : iabs (dotInt rDC.2 prodTrue - dotInt rDC.2 prodHat) ≤
      maxAffineRowL120 spec.downRows * (lamMul * eIn + delMul) :=
    Int.le_trans hDDotClose (Int.mul_le_mul_of_nonneg_right hDL1Le hEMulNonneg)
  have hDArgDiff :
      iabs ((rDO.1 + dotInt rDO.2 prodTrue) - (rDC.1 + dotInt rDC.2 prodHat)) ≤
        (maxAffineRowL120 spec.downRows * lamMul) * eIn +
        (maxAffineRowL120 spec.downRows * delMul + resDown) := by
    rw [hDBiasEq]
    have hSplit : (rDC.1 + dotInt rDO.2 prodTrue) - (rDC.1 + dotInt rDC.2 prodHat) =
        (dotInt rDO.2 prodTrue - dotInt rDC.2 prodTrue) +
        (dotInt rDC.2 prodTrue - dotInt rDC.2 prodHat) := by omega
    rw [hSplit]
    have hTri := iabs_add_le
      (dotInt rDO.2 prodTrue - dotInt rDC.2 prodTrue)
      (dotInt rDC.2 prodTrue - dotInt rDC.2 prodHat)
    rw [Int.mul_add, ← Int.mul_assoc] at hDDotMax
    omega
  have hYTrueAtI :
      (evalSwiGLUFFNIdeal20 spec origGateRows origUpRows origDownRows phiTrue hTrue)[i]? =
        some (Delta.nearest (effScale19 spec.downScaleDiv) (rDO.1 + dotInt rDO.2 prodTrue)) := by
    unfold evalSwiGLUFFNIdeal20
    dsimp only
    rw [getElem?_map20, hrDO]
  have hYHatAtI :
      (evalSwiGLUFFNRef20 spec hHat)[i]? =
        some (Delta.nearest (effScale19 spec.downScaleDiv) (rDC.1 + dotInt rDC.2 prodHat)) := by
    unfold evalSwiGLUFFNRef20
    dsimp only
    rw [getElem?_map20, hrDC]
  rw [hYTrueAtI, hYHatAtI]
  simp only [Option.getD_some]
  exact nearest_affine_gain_bound20 (effScale19 spec.downScaleDiv)
    (rDO.1 + dotInt rDO.2 prodTrue) (rDC.1 + dotInt rDC.2 prodHat)
    (maxAffineRowL120 spec.downRows * lamMul) eIn
    (maxAffineRowL120 spec.downRows * delMul + resDown)
    (effScale19_pos spec.downScaleDiv) hENonneg hDArgDiff

/-! ## 3. Planar 2D RoPE, Shared-Once Fast Binary-Search LayerNorm & Modular Attention Subgraphs -/

private theorem length_drop20 {α : Type} :
    ∀ (off : Nat) (xs : List α), (xs.drop off).length = xs.length - off
  | 0, xs => by
    rw [drop_zero20]
    omega
  | off + 1, [] => by simp
  | off + 1, _ :: tl => by
    change (tl.drop off).length = (tl.length + 1) - (off + 1)
    rw [length_drop20 off tl]
    omega

private theorem length_take_of_le20 {α : Type} :
    ∀ (len : Nat) (xs : List α), len ≤ xs.length → (xs.take len).length = len
  | 0, _, _ => rfl
  | _ + 1, [], h => by simp at h
  | len + 1, _ :: tl, h => by
    simp only [List.length_cons] at h
    change ( _ :: tl.take len).length = len + 1
    simp only [List.length_cons]
    rw [length_take_of_le20 len tl (by omega)]

private theorem mem_drop20 {α : Type} :
    ∀ (off : Nat) (xs : List α) {y : α}, y ∈ xs.drop off → y ∈ xs
  | 0, xs, _, h => by
    rw [drop_zero20] at h
    exact h
  | _ + 1, [], _, h => by cases h
  | off + 1, x :: tl, _, h =>
    List.mem_cons_of_mem x (mem_drop20 off tl h)

private theorem mem_take20 {α : Type} :
    ∀ (len : Nat) (xs : List α) {y : α}, y ∈ xs.take len → y ∈ xs
  | 0, _, _, h => by
    rw [take_zero20] at h
    cases h
  | _ + 1, [], _, h => by cases h
  | len + 1, x :: tl, y, h => by
    change y ∈ x :: tl.take len at h
    rcases List.mem_cons.mp h with rfl | hTail
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (mem_take20 len tl hTail)

/-- Extracts token `tokIdx`'s `dModel`-channel slice from a flattened `seqLen * dModel` list. -/
def sliceTokenChunk20 {α : Type} (dModel tokIdx : Nat) (flat : List α) : List α :=
  (flat.drop (tokIdx * dModel)).take dModel

private theorem sliceTokenChunk20_length_and_mem {α : Type}
    (seqLen dModel tokIdx : Nat) (flat : List α)
    (hFlatLen : flat.length = seqLen * dModel)
    (hTokLt : tokIdx < seqLen) :
    (sliceTokenChunk20 dModel tokIdx flat).length = dModel ∧
    (∀ y ∈ sliceTokenChunk20 dModel tokIdx flat, y ∈ flat) := by
  unfold sliceTokenChunk20
  have hBound : tokIdx * dModel + dModel ≤ seqLen * dModel := by
    have h1 : (tokIdx + 1) * dModel ≤ seqLen * dModel :=
      Nat.mul_le_mul_right dModel (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    exact h1
  refine ⟨?_, ?_⟩
  · apply length_take_of_le20
    rw [length_drop20, hFlatLen]
    omega
  · intro y hy
    exact mem_drop20 (tokIdx * dModel) flat (mem_take20 dModel _ hy)

/-- Recursive 2D planar RoPE compiler over paired token parent indices `(p0, p1)` and scaled
    integer trigonometric pairs `(c, s)` (handling an odd trailing channel via unit pass-through). -/
def compileRoPEPairsAux20 (scaleDiv : Nat) (inBox : Cell18.Box) :
    List Nat → List (Int × Int) → MultiDAG19
  | p0 :: p1 :: pRest, (c, s) :: csRest =>
    { parents   := [p0, p1]
      op        := .affineDot scaleDiv 0 [c, -s]
      domainBox := [inBox, inBox]
      localDef  := 0
      jacobian  := [c, -s]
      hessian2  := 0 } ::
    { parents   := [p0, p1]
      op        := .affineDot scaleDiv 0 [s, c]
      domainBox := [inBox, inBox]
      localDef  := 0
      jacobian  := [s, c]
      hessian2  := 0 } ::
    compileRoPEPairsAux20 scaleDiv inBox pRest csRest
  | [pLast], [] =>
    [ { parents   := [pLast]
        op        := .affineDot 1 0 [1]
        domainBox := [inBox]
        localDef  := 0
        jacobian  := [1]
        hessian2  := 0 } ]
  | _, _ => []

/-- Per-layer 2D RoPE positional rotation specification across `seqLen` token positions. -/
structure RoPELayerSpec20 where
  ropeScaleDiv    : Nat
  inBox           : Cell18.Box
  /-- `seqLen` lists, each containing `dModel / 2` integer `(cos, sin)` pairs. -/
  tokenTrigTables : List (List (Int × Int))
  /-- Trigonometric quantization error bound `|cHat - cTrue| ≤ epsTrig`, `|sHat - sTrue| ≤ epsTrig`. -/
  epsTrig         : Int
  deriving DecidableEq

def ValidRoPELayerSpec20 (seqLen dModel : Nat) (rope : RoPELayerSpec20) : Prop :=
  0 < rope.ropeScaleDiv ∧
  0 ≤ rope.epsTrig ∧
  rope.tokenTrigTables.length = seqLen ∧
  ∀ tbl ∈ rope.tokenTrigTables, tbl.length = dModel / 2

private theorem compileRoPEPairsAux20_wf_len_edges
    (numInputs scaleDiv : Nat) (inBox : Cell18.Box) (hScale : 0 < scaleDiv) :
    ∀ (cs : List (Int × Int)) (ps : List Nat) (n base : Nat),
      ps.length = n →
      cs.length = n / 2 →
      (∀ p ∈ ps, p < base) →
      let g := compileRoPEPairsAux20 scaleDiv inBox ps cs
      wellFormedDAGFrom19 numInputs base g = true ∧
      g.length = n ∧
      GroupD19.totalParentEdges19 g = 4 * (n / 2) + n % 2 ∧
      GroupD19.totalKnots19 g = 0 := by
  intro cs
  induction cs with
  | nil =>
    intro ps n base hPsLen hCsLen hPsLt
    simp only [List.length_nil] at hCsLen
    have hn01 : n = 0 ∨ n = 1 := by omega
    rcases hn01 with rfl | rfl
    · cases ps with
      | nil =>
        dsimp only [compileRoPEPairsAux20]
        exact ⟨rfl, rfl, rfl, rfl⟩
      | cons _ _ => simp at hPsLen
    · cases ps with
      | nil => simp at hPsLen
      | cons pLast tl =>
        cases tl with
        | cons _ _ => simp at hPsLen
        | nil =>
          dsimp only [compileRoPEPairsAux20]
          have hpLt : pLast < base := hPsLt pLast List.mem_cons_self
          refine ⟨?_, rfl, rfl, rfl⟩
          simp only [wellFormedDAGFrom19, WellFormedNode19, WellFormedOpArity19,
            Bool.and_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
            List.length_cons, List.length_nil]
          refine ⟨⟨⟨?_, by trivial⟩, by trivial⟩, by decide⟩
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hNil
          · exact hpLt
          · cases hNil
  | cons pair csRest ih =>
    obtain ⟨c, s⟩ := pair
    intro ps n base hPsLen hCsLen hPsLt
    simp only [List.length_cons] at hCsLen
    cases ps with
    | nil =>
      simp only [List.length_nil] at hPsLen
      omega
    | cons p0 ps1 =>
      cases ps1 with
      | nil =>
        simp only [List.length_cons, List.length_nil] at hPsLen
        omega
      | cons p1 pRest =>
        simp only [List.length_cons] at hPsLen
        have hp0Lt : p0 < base := hPsLt p0 List.mem_cons_self
        have hp1Lt : p1 < base := hPsLt p1 (List.mem_cons_of_mem p0 List.mem_cons_self)
        have hSub := ih pRest (n - 2) (base + 2)
          (by omega) (by omega)
          (fun q hq => by
            have hqB := hPsLt q (List.mem_cons_of_mem p0 (List.mem_cons_of_mem p1 hq))
            omega)
        dsimp only at hSub ⊢
        simp only [compileRoPEPairsAux20, wellFormedDAGFrom19, List.length_cons, List.length_nil,
          GroupD19.totalParentEdges19, GroupD19.totalKnots19, List.map_cons,
          listSumNat_cons, GroupD19.nodeKnotCount19, Bool.and_eq_true]
        unfold GroupD19.totalParentEdges19 GroupD19.totalKnots19 at hSub
        obtain ⟨hWfTail, hLenTail, hEdgeTail, hKnotTail⟩ := hSub
        have hWfN0 : WellFormedNode19 numInputs base
            { parents := [p0, p1], op := .affineDot scaleDiv 0 [c, -s],
              domainBox := [inBox, inBox], localDef := 0,
              jacobian := [c, -s], hessian2 := 0 } = true := by
          simp only [WellFormedNode19, WellFormedOpArity19, Bool.and_eq_true,
            List.all_eq_true, decide_eq_true_eq, List.length_cons, List.length_nil]
          refine ⟨⟨⟨?_, by trivial⟩, by trivial⟩, ⟨hScale, by trivial⟩⟩
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hTl
          · omega
          · rcases List.mem_cons.mp hTl with rfl | hNil
            · omega
            · cases hNil
        have hWfN1 : WellFormedNode19 numInputs (base + 1)
            { parents := [p0, p1], op := .affineDot scaleDiv 0 [s, c],
              domainBox := [inBox, inBox], localDef := 0,
              jacobian := [s, c], hessian2 := 0 } = true := by
          simp only [WellFormedNode19, WellFormedOpArity19, Bool.and_eq_true,
            List.all_eq_true, decide_eq_true_eq, List.length_cons, List.length_nil]
          refine ⟨⟨⟨?_, by trivial⟩, by trivial⟩, ⟨hScale, by trivial⟩⟩
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hTl
          · omega
          · rcases List.mem_cons.mp hTl with rfl | hNil
            · omega
            · cases hNil
        have hBase2 : base + 1 + 1 = base + 2 := by omega
        rw [hBase2]
        refine ⟨⟨hWfN0, hWfN1, hWfTail⟩, ?_, ?_, ?_⟩
        · omega
        · rw [hEdgeTail]
          omega
        · rw [hKnotTail]

private def compileSeqRoPELoop20 (dModel : Nat) (rope : RoPELayerSpec20)
    (inTokenNodes : List Nat) : Nat → List (List (Int × Int)) → MultiDAG19
  | _, [] => []
  | tokIdx, tbl :: rest =>
    let tokParents := sliceTokenChunk20 dModel tokIdx inTokenNodes
    compileRoPEPairsAux20 rope.ropeScaleDiv rope.inBox tokParents tbl ++
      compileSeqRoPELoop20 dModel rope inTokenNodes (tokIdx + 1) rest

/-- Compiles sequence-wide 2D planar RoPE across all `seqLen` tokens (`seqLen * dModel` nodes). -/
def compileSeqRoPE20 (baseIdx seqLen dModel : Nat) (inTokenNodes : List Nat)
    (rope : RoPELayerSpec20) : MultiDAG19 × List Nat :=
  let nodes := compileSeqRoPELoop20 dModel rope inTokenNodes 0 rope.tokenTrigTables
  let outIds := rangeFrom19 baseIdx (seqLen * dModel)
  (nodes, outIds)

/-- **Sequence-Wide Planar 2D RoPE Subgraph Well-Formedness, Complexity & Drift Theorem**:
    1. `compileSeqRoPE20` emits a well-formed topological sub-DAG of `seqLen * dModel` nodes,
       `seqLen * (4 * (dModel / 2) + dModel % 2)` edges, and `0` LUT knots;
    2. Connects directly to `GroupC19.RoPE2D19` & `GroupC19.rope2D19_trig_quantization_drift`:
       on any 2D coordinate pair `(xTrue, yTrue)` vs `(xHat, yHat)` within `eIn` and quantized
       trig pair `(cHat, sHat)` within `epsTrig` of `(cRef, sRef)` inside `|xTrue|, |yTrue| ≤ boxMag`,
       both compiled rotated coordinates satisfy closed-form fixed-point error bounds! -/
theorem compileSeqRoPE20_wellFormed_and_perturbation
    (numInputs baseIdx seqLen dModel : Nat) (inTokenNodes : List Nat)
    (rope : RoPELayerSpec20)
    (hValid : ValidRoPELayerSpec20 seqLen dModel rope)
    (hInLen : inTokenNodes.length = seqLen * dModel)
    (hInLt : ∀ p ∈ inTokenNodes, p < baseIdx)
    (cRef sRef cHat sHat xTrue yTrue xHat yHat eIn : Int)
    (hENonneg : 0 ≤ eIn)
    (hXTrueBox : iabs xTrue ≤ rope.inBox.mag)
    (hYTrueBox : iabs yTrue ≤ rope.inBox.mag)
    (hCDrift : iabs (cHat - cRef) ≤ rope.epsTrig)
    (hSDrift : iabs (sHat - sRef) ≤ rope.epsTrig)
    (hXClose : iabs (xTrue - xHat) ≤ eIn)
    (hYClose : iabs (yTrue - yHat) ≤ eIn) :
    let res := compileSeqRoPE20 baseIdx seqLen dModel inTokenNodes rope
    let S := effScale19 rope.ropeScaleDiv
    let lamPair := Interval.up (iabs cHat + iabs sHat) S
    let delPair := Interval.up (2 * rope.epsTrig * rope.inBox.mag) S
    wellFormedDAGFrom19 numInputs baseIdx res.1 = true ∧
    res.1.length = seqLen * dModel ∧
    GroupD19.totalParentEdges19 res.1 = seqLen * (4 * (dModel / 2) + dModel % 2) ∧
    GroupD19.totalKnots19 res.1 = 0 ∧
    res.2.length = seqLen * dModel ∧
    (∀ q ∈ res.2, q < baseIdx + res.1.length) ∧
    iabs (Delta.nearest S (GroupC19.RoPE2D19 cRef sRef xTrue yTrue).1 -
          Delta.nearest S (cHat * xHat - sHat * yHat)) ≤ lamPair * eIn + delPair ∧
    iabs (Delta.nearest S (GroupC19.RoPE2D19 cRef sRef xTrue yTrue).2 -
          Delta.nearest S (sHat * xHat + cHat * yHat)) ≤ lamPair * eIn + delPair := by
  obtain ⟨hScale, hEpsNonneg, hTblsLen, hTblPairLen⟩ := hValid
  dsimp only
  have hLoop :
      ∀ (tbls : List (List (Int × Int))) (tokIdx curBase : Nat),
        tokIdx + tbls.length = seqLen →
        baseIdx ≤ curBase →
        (∀ tbl ∈ tbls, tbl.length = dModel / 2) →
        let g := compileSeqRoPELoop20 dModel rope inTokenNodes tokIdx tbls
        wellFormedDAGFrom19 numInputs curBase g = true ∧
        g.length = tbls.length * dModel ∧
        GroupD19.totalParentEdges19 g = tbls.length * (4 * (dModel / 2) + dModel % 2) ∧
        GroupD19.totalKnots19 g = 0 := by
    intro tbls
    induction tbls with
    | nil =>
      intro _ _ _ _ _
      simp [wellFormedDAGFrom19, compileSeqRoPELoop20, GroupD19.totalParentEdges19, GroupD19.totalKnots19]
    | cons tbl rest ih =>
      intro tokIdx curBase hSum hBaseLe hAllTbl
      simp only [List.length_cons] at hSum
      have hTokLt : tokIdx < seqLen := by omega
      obtain ⟨hChunkLen, hChunkMem⟩ :=
        sliceTokenChunk20_length_and_mem seqLen dModel tokIdx inTokenNodes hInLen hTokLt
      have hHead := compileRoPEPairsAux20_wf_len_edges numInputs rope.ropeScaleDiv
        rope.inBox hScale tbl (sliceTokenChunk20 dModel tokIdx inTokenNodes) dModel curBase
        hChunkLen (hAllTbl tbl List.mem_cons_self)
        (fun p hp => Nat.lt_of_lt_of_le (hInLt p (hChunkMem p hp)) hBaseLe)
      dsimp only at hHead
      have hTail := ih (tokIdx + 1) (curBase + dModel) (by omega) (by omega)
        (fun t ht => hAllTbl t (List.mem_cons_of_mem tbl ht))
      dsimp only at hTail ⊢
      simp only [compileSeqRoPELoop20, List.length_cons]
      rw [wellFormedDAGFrom19_append20, length_append20,
        totalParentEdges19_append20, totalKnots19_append20]
      rw [hHead.1, hHead.2.1, hHead.2.2.1, hHead.2.2.2,
          hTail.1, hTail.2.1, hTail.2.2.1, hTail.2.2.2]
      refine ⟨rfl, ?_, ?_, by omega⟩
      · rw [Nat.add_mul, Nat.one_mul]
        omega
      · rw [Nat.add_mul, Nat.one_mul]
        omega
  have hMain := hLoop rope.tokenTrigTables 0 baseIdx (by omega) (Nat.le_refl _) hTblPairLen
  dsimp only at hMain
  rw [hTblsLen] at hMain
  -- 2D RoPE quantization + input perturbation bounds
  have hDrift := GroupC19.rope2D19_trig_quantization_drift cRef sRef cHat sHat xTrue yTrue
  have hTrigTerm1 :
      iabs (cHat - cRef) * iabs xTrue + iabs (sHat - sRef) * iabs yTrue ≤
        2 * rope.epsTrig * rope.inBox.mag := by
    have ha1 := Int.mul_le_mul_of_nonneg_right hCDrift (iabs_nonneg xTrue)
    have ha2 := Int.mul_le_mul_of_nonneg_left hXTrueBox hEpsNonneg
    have hb1 := Int.mul_le_mul_of_nonneg_right hSDrift (iabs_nonneg yTrue)
    have hb2 := Int.mul_le_mul_of_nonneg_left hYTrueBox hEpsNonneg
    have hTwo : rope.epsTrig * rope.inBox.mag + rope.epsTrig * rope.inBox.mag =
        2 * rope.epsTrig * rope.inBox.mag := by
      have h2 : (2 : Int) * rope.epsTrig = rope.epsTrig + rope.epsTrig := by omega
      rw [h2, Int.add_mul]
    omega
  have hTrigTerm2 :
      iabs (sHat - sRef) * iabs xTrue + iabs (cHat - cRef) * iabs yTrue ≤
        2 * rope.epsTrig * rope.inBox.mag := by
    have ha1 := Int.mul_le_mul_of_nonneg_right hSDrift (iabs_nonneg xTrue)
    have ha2 := Int.mul_le_mul_of_nonneg_left hXTrueBox hEpsNonneg
    have hb1 := Int.mul_le_mul_of_nonneg_right hCDrift (iabs_nonneg yTrue)
    have hb2 := Int.mul_le_mul_of_nonneg_left hYTrueBox hEpsNonneg
    have hTwo : rope.epsTrig * rope.inBox.mag + rope.epsTrig * rope.inBox.mag =
        2 * rope.epsTrig * rope.inBox.mag := by
      have h2 : (2 : Int) * rope.epsTrig = rope.epsTrig + rope.epsTrig := by omega
      rw [h2, Int.add_mul]
    omega
  have hCoord1Raw :
      iabs ((GroupC19.RoPE2D19 cRef sRef xTrue yTrue).1 - (cHat * xHat - sHat * yHat)) ≤
        (iabs cHat + iabs sHat) * eIn + 2 * rope.epsTrig * rope.inBox.mag := by
    have hSplit :
        (GroupC19.RoPE2D19 cRef sRef xTrue yTrue).1 - (cHat * xHat - sHat * yHat) =
          ((GroupC19.RoPE2D19 cRef sRef xTrue yTrue).1 -
            (GroupC19.RoPE2D19 cHat sHat xTrue yTrue).1) +
          (cHat * (xTrue - xHat) - sHat * (yTrue - yHat)) := by
      unfold GroupC19.RoPE2D19
      dsimp only
      rw [Int.mul_sub, Int.mul_sub]
      omega
    rw [hSplit]
    have hTri1 := iabs_add_le
      ((GroupC19.RoPE2D19 cRef sRef xTrue yTrue).1 - (GroupC19.RoPE2D19 cHat sHat xTrue yTrue).1)
      (cHat * (xTrue - xHat) - sHat * (yTrue - yHat))
    rw [iabs_sub_comm (GroupC19.RoPE2D19 cRef sRef xTrue yTrue).1
          (GroupC19.RoPE2D19 cHat sHat xTrue yTrue).1] at hTri1
    have hSub2 := iabs_sub_le20 (cHat * (xTrue - xHat)) (sHat * (yTrue - yHat))
    rw [iabs_mul, iabs_mul] at hSub2
    have hm1 := Int.mul_le_mul_of_nonneg_left hXClose (iabs_nonneg cHat)
    have hm2 := Int.mul_le_mul_of_nonneg_left hYClose (iabs_nonneg sHat)
    rw [Int.add_mul (iabs cHat) (iabs sHat) eIn]
    have hD1 := Int.le_trans hDrift.2.1 hTrigTerm1
    omega
  have hCoord2Raw :
      iabs ((GroupC19.RoPE2D19 cRef sRef xTrue yTrue).2 - (sHat * xHat + cHat * yHat)) ≤
        (iabs cHat + iabs sHat) * eIn + 2 * rope.epsTrig * rope.inBox.mag := by
    have hSplit :
        (GroupC19.RoPE2D19 cRef sRef xTrue yTrue).2 - (sHat * xHat + cHat * yHat) =
          ((GroupC19.RoPE2D19 cRef sRef xTrue yTrue).2 -
            (GroupC19.RoPE2D19 cHat sHat xTrue yTrue).2) +
          (sHat * (xTrue - xHat) + cHat * (yTrue - yHat)) := by
      unfold GroupC19.RoPE2D19
      dsimp only
      rw [Int.mul_sub, Int.mul_sub]
      omega
    rw [hSplit]
    have hTri1 := iabs_add_le
      ((GroupC19.RoPE2D19 cRef sRef xTrue yTrue).2 - (GroupC19.RoPE2D19 cHat sHat xTrue yTrue).2)
      (sHat * (xTrue - xHat) + cHat * (yTrue - yHat))
    rw [iabs_sub_comm (GroupC19.RoPE2D19 cRef sRef xTrue yTrue).2
          (GroupC19.RoPE2D19 cHat sHat xTrue yTrue).2] at hTri1
    have hAdd2 := iabs_add_le (sHat * (xTrue - xHat)) (cHat * (yTrue - yHat))
    rw [iabs_mul, iabs_mul] at hAdd2
    have hm1 := Int.mul_le_mul_of_nonneg_left hXClose (iabs_nonneg sHat)
    have hm2 := Int.mul_le_mul_of_nonneg_left hYClose (iabs_nonneg cHat)
    rw [Int.add_mul (iabs cHat) (iabs sHat) eIn]
    have hD2 := Int.le_trans hDrift.2.2 hTrigTerm2
    omega
  have hS_pos : 0 < effScale19 rope.ropeScaleDiv := effScale19_pos rope.ropeScaleDiv
  have hB1 := nearest_affine_gain_bound20 (effScale19 rope.ropeScaleDiv)
    (GroupC19.RoPE2D19 cRef sRef xTrue yTrue).1 (cHat * xHat - sHat * yHat)
    (iabs cHat + iabs sHat) eIn (2 * rope.epsTrig * rope.inBox.mag)
    hS_pos hENonneg hCoord1Raw
  have hB2 := nearest_affine_gain_bound20 (effScale19 rope.ropeScaleDiv)
    (GroupC19.RoPE2D19 cRef sRef xTrue yTrue).2 (sHat * xHat + cHat * yHat)
    (iabs cHat + iabs sHat) eIn (2 * rope.epsTrig * rope.inBox.mag)
    hS_pos hENonneg hCoord2Raw
  unfold compileSeqRoPE20
  dsimp only
  refine ⟨hMain.1, hMain.2.1, hMain.2.2.1, hMain.2.2.2, rangeFrom19_length _ _, ?_, hB1, hB2⟩
  intro q hq
  have hb := mem_rangeFrom19_bounds20 (seqLen * dModel) baseIdx q hq
  rw [hMain.2.1]
  omega

/-- White-box specification for a `dModel`-vector LayerNorm subgraph block. -/
structure LayerNormBlockSpec20 where
  scaleDiv    : Nat
  epsFloor    : Nat
  gamma       : Int
  beta        : Int
  inBox       : Cell18.Box
  centeredBox : Cell18.Box
  sqBox       : Cell18.Box
  varBox      : Cell18.Box
  sigmaBox    : Cell18.Box
  sqrtKnots   : Cell18.Knots
  sqrtDef     : Nat
  normDef     : Nat
  gainLambda  : Int
  localDelta  : Int
  deriving DecidableEq

def ValidLayerNormBlockSpec20 (ln : LayerNormBlockSpec20) : Prop :=
  0 < ln.scaleDiv ∧
  0 < ln.epsFloor ∧
  0 ≤ ln.gainLambda ∧
  0 ≤ ln.localDelta

private theorem compileFullLayerNormNodes19_wf_edges_knots20
    (numInputs baseIdx : Nat) (inParents : List Nat) (ln : LayerNormBlockSpec20)
    (hValid : ValidLayerNormBlockSpec20 ln)
    (hInLt : ∀ p ∈ inParents, p < baseIdx) :
    let k := inParents.length
    let g := compileFullLayerNormNodes19 baseIdx inParents ln.inBox ln.centeredBox
      ln.sqBox ln.varBox ln.sigmaBox ln.scaleDiv ln.epsFloor ln.gamma ln.beta
      ln.sqrtKnots ln.sqrtDef ln.normDef
    let outIds := rangeFrom19 (baseIdx + 2 * k + 2) k
    wellFormedDAGFrom19 numInputs baseIdx g = true ∧
    g.length = 3 * k + 2 ∧
    GroupD19.totalParentEdges19 g = k * k + 5 * k + 1 ∧
    GroupD19.totalKnots19 g = ln.sqrtKnots.length ∧
    outIds.length = k ∧
    (∀ q ∈ outIds, q < baseIdx + g.length) := by
  obtain ⟨hScale, hEps, _, _⟩ := hValid
  dsimp only
  let k := inParents.length
  let centerNodes : MultiDAG19 :=
    (rangeFrom19 0 k).map (fun i =>
      let ws := centeringWeights19 k i
      { parents := inParents, op := .affineDot 1 0 ws,
        domainBox := List.replicate k ln.inBox, localDef := 0,
        jacobian := ws, hessian2 := 0 })
  let sqNodes : MultiDAG19 :=
    (rangeFrom19 0 k).map (fun i =>
      let cIdx := baseIdx + i
      { parents := [cIdx, cIdx], op := .elemMul 1,
        domainBox := [ln.centeredBox, ln.centeredBox], localDef := 0,
        jacobian := [ln.centeredBox.mag, ln.centeredBox.mag], hessian2 := 2 })
  let sqIndices : List Nat := (rangeFrom19 0 k).map (fun i => baseIdx + k + i)
  let varWeights : List Int := List.replicate k (k : Int)
  let varNode : MultiNode19 :=
    { parents := sqIndices, op := .affineDot 1 ((ln.epsFloor * ln.epsFloor : Nat) : Int) varWeights,
      domainBox := List.replicate k ln.sqBox, localDef := 0,
      jacobian := varWeights, hessian2 := 0 }
  let sqrtNode : MultiNode19 :=
    { parents := [baseIdx + 2 * k], op := .pwlUnary 1 0 ln.sqrtKnots,
      domainBox := [ln.varBox], localDef := ln.sqrtDef,
      jacobian := [Cell18.variation ln.sqrtKnots], hessian2 := 0 }
  let outNodes : MultiDAG19 :=
    (rangeFrom19 0 k).map (fun i =>
      let cIdx := baseIdx + i
      { parents := [cIdx, baseIdx + 2 * k + 1],
        op := .layerNorm ln.scaleDiv ln.epsFloor (ln.gamma * (k : Int)) ln.beta,
        domainBox := [ln.centeredBox, ln.sigmaBox], localDef := ln.normDef,
        jacobian := [iabs (ln.gamma * (k : Int)), ln.centeredBox.mag], hessian2 := 2 })
  have hLenC : centerNodes.length = k := by
    change ((rangeFrom19 0 k).map _).length = k
    rw [List.length_map, rangeFrom19_length]
  have hLenSq : sqNodes.length = k := by
    change ((rangeFrom19 0 k).map _).length = k
    rw [List.length_map, rangeFrom19_length]
  have hWfC : wellFormedDAGFrom19 numInputs baseIdx centerNodes = true := by
    apply wellFormedDAGFrom19_map_zero20 numInputs baseIdx k
    intro i _
    simp only [WellFormedNode19, WellFormedOpArity19, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq, List.length_replicate, centeringWeights19_length]
    refine ⟨⟨⟨?_, rfl⟩, rfl⟩, ⟨by omega, rfl⟩⟩
    intro p hp
    have hpLt := hInLt p hp
    omega
  have hWfSq : wellFormedDAGFrom19 numInputs (baseIdx + k) sqNodes = true := by
    apply wellFormedDAGFrom19_map_zero20 numInputs (baseIdx + k) k
    intro i hi
    simp only [WellFormedNode19, WellFormedOpArity19, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq, List.length_cons, List.length_nil]
    refine ⟨⟨⟨?_, by trivial⟩, by trivial⟩, ⟨by omega, by trivial⟩⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hTl
    · omega
    · rcases List.mem_cons.mp hTl with rfl | hNil
      · omega
      · cases hNil
  have hWfMid : wellFormedDAGFrom19 numInputs (baseIdx + 2 * k) [varNode, sqrtNode] = true := by
    simp only [varNode, sqrtNode, sqIndices, varWeights, wellFormedDAGFrom19, WellFormedNode19, WellFormedOpArity19,
      Bool.and_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      List.length_replicate, List.length_map, rangeFrom19_length,
      List.length_cons, List.length_nil]
    refine ⟨⟨⟨⟨?_, by trivial⟩, by trivial⟩, ⟨by omega, by trivial⟩⟩, ⟨⟨⟨?_, by trivial⟩, by trivial⟩, ⟨by omega, by trivial⟩⟩⟩
    · intro p hp
      obtain ⟨i, hiMem, hiEq⟩ := mem_map_inv20 (fun i => baseIdx + k + i) (rangeFrom19 0 k) hp
      have hb := mem_rangeFrom19_bounds20 k 0 i hiMem
      omega
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hNil
      · omega
      · cases hNil
  have hWfOut : wellFormedDAGFrom19 numInputs (baseIdx + 2 * k + 2) outNodes = true := by
    apply wellFormedDAGFrom19_map_zero20 numInputs (baseIdx + 2 * k + 2) k
    intro i _
    simp only [WellFormedNode19, WellFormedOpArity19, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq, List.length_cons, List.length_nil]
    refine ⟨⟨⟨?_, by trivial⟩, by trivial⟩, ⟨hScale, hEps, by trivial⟩⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hTl
    · omega
    · rcases List.mem_cons.mp hTl with rfl | hNil
      · omega
      · cases hNil
  have hAllWf : wellFormedDAGFrom19 numInputs baseIdx
      (compileFullLayerNormNodes19 baseIdx inParents ln.inBox ln.centeredBox
        ln.sqBox ln.varBox ln.sigmaBox ln.scaleDiv ln.epsFloor ln.gamma ln.beta
        ln.sqrtKnots ln.sqrtDef ln.normDef) = true := by
    unfold compileFullLayerNormNodes19
    dsimp only
    rw [wellFormedDAGFrom19_append20, wellFormedDAGFrom19_append20,
      wellFormedDAGFrom19_append20]
    simp only [length_append20]
    rw [hLenC, hLenSq]
    simp only [List.length_cons, List.length_nil]
    have hO2 : baseIdx + (k + k) = baseIdx + 2 * k := by omega
    have hO3 : baseIdx + (k + k + 2) = baseIdx + 2 * k + 2 := by omega
    rw [hO2, hO3, hWfC, hWfSq, hWfMid, hWfOut]
    rfl
  have hLenAll :
      (compileFullLayerNormNodes19 baseIdx inParents ln.inBox ln.centeredBox
        ln.sqBox ln.varBox ln.sigmaBox ln.scaleDiv ln.epsFloor ln.gamma ln.beta
        ln.sqrtKnots ln.sqrtDef ln.normDef).length = 3 * k + 2 :=
    compileFullLayerNormNodes19_length baseIdx inParents ln.inBox ln.centeredBox
      ln.sqBox ln.varBox ln.sigmaBox ln.scaleDiv ln.epsFloor ln.gamma ln.beta
      ln.sqrtKnots ln.sqrtDef ln.normDef
  have hEdgesAll := (GroupD19.full_layernorm_subgraph_edges_and_cost19
    baseIdx inParents ln.inBox ln.centeredBox ln.sqBox ln.varBox ln.sigmaBox
    ln.scaleDiv ln.epsFloor ln.gamma ln.beta ln.sqrtKnots ln.sqrtDef ln.normDef
    1 8 4 2 8).2.1
  have hKnotsAll : GroupD19.totalKnots19
      (compileFullLayerNormNodes19 baseIdx inParents ln.inBox ln.centeredBox
        ln.sqBox ln.varBox ln.sigmaBox ln.scaleDiv ln.epsFloor ln.gamma ln.beta
        ln.sqrtKnots ln.sqrtDef ln.normDef) = ln.sqrtKnots.length := by
    unfold compileFullLayerNormNodes19
    dsimp only
    rw [totalKnots19_append20, totalKnots19_append20, totalKnots19_append20]
    have hKC : GroupD19.totalKnots19 centerNodes = 0 := by
      unfold GroupD19.totalKnots19
      change listSumNat (((rangeFrom19 0 k).map _).map GroupD19.nodeKnotCount19) = 0
      rw [map_map20]
      change listSumNat ((rangeFrom19 0 k).map (fun _ => 0)) = 0
      rw [listSumNat_map_const20, Nat.mul_zero]
    have hKSq : GroupD19.totalKnots19 sqNodes = 0 := by
      unfold GroupD19.totalKnots19
      change listSumNat (((rangeFrom19 0 k).map _).map GroupD19.nodeKnotCount19) = 0
      rw [map_map20]
      change listSumNat ((rangeFrom19 0 k).map (fun _ => 0)) = 0
      rw [listSumNat_map_const20, Nat.mul_zero]
    have hKOut : GroupD19.totalKnots19 outNodes = 0 := by
      unfold GroupD19.totalKnots19
      change listSumNat (((rangeFrom19 0 k).map _).map GroupD19.nodeKnotCount19) = 0
      rw [map_map20]
      change listSumNat ((rangeFrom19 0 k).map (fun _ => 0)) = 0
      rw [listSumNat_map_const20, Nat.mul_zero]
    change GroupD19.totalKnots19 centerNodes + GroupD19.totalKnots19 sqNodes +
        GroupD19.totalKnots19 [varNode, sqrtNode] + GroupD19.totalKnots19 outNodes =
      ln.sqrtKnots.length
    rw [hKC, hKSq, hKOut]
    simp only [varNode, sqrtNode, GroupD19.totalKnots19, List.map_cons, List.map_nil,
      GroupD19.nodeKnotCount19, listSumNat_cons, listSumNat_nil]
    omega
  refine ⟨hAllWf, hLenAll, hEdgesAll, hKnotsAll, rangeFrom19_length _ _, ?_⟩
  intro q hq
  have hb := mem_rangeFrom19_bounds20 k (baseIdx + 2 * k + 2) q hq
  rw [hLenAll]
  omega

private def compileSeqLayerNormLoop20 (dModel : Nat) (ln : LayerNormBlockSpec20)
    (inTokenNodes : List Nat) : Nat → Nat → Nat → MultiDAG19 × List Nat
  | _, _, 0 => ([], [])
  | tokIdx, curBase, rem + 1 =>
    let tokParents := sliceTokenChunk20 dModel tokIdx inTokenNodes
    let g1 := compileFullLayerNormNodes19 curBase tokParents ln.inBox ln.centeredBox
      ln.sqBox ln.varBox ln.sigmaBox ln.scaleDiv ln.epsFloor ln.gamma ln.beta
      ln.sqrtKnots ln.sqrtDef ln.normDef
    let out1 := rangeFrom19 (curBase + 2 * dModel + 2) dModel
    let sub := compileSeqLayerNormLoop20 dModel ln inTokenNodes
      (tokIdx + 1) (curBase + (3 * dModel + 2)) rem
    (g1 ++ sub.1, out1 ++ sub.2)

/-- Compiles `seqLen` tokenwise `dModel`-vector LayerNorm subgraphs (`seqLen * (3 * dModel + 2)` nodes). -/
def compileSeqLayerNorm20 (baseIdx seqLen dModel : Nat) (inTokenNodes : List Nat)
    (ln : LayerNormBlockSpec20) : MultiDAG19 × List Nat :=
  compileSeqLayerNormLoop20 dModel ln inTokenNodes 0 baseIdx seqLen

/-- **Shared-Once Fast Binary-Search LayerNorm Bridge & Sequence LayerNorm Subgraph Theorem**:
    1. `compileSeqLayerNorm20` emits a well-formed topological sub-DAG of `seqLen * (3 * dModel + 2)`
       nodes, `seqLen * (dModel * dModel + 5 * dModel + 1)` edges, and `seqLen * sqrtKnots.length` knots;
    2. At widened multi-precision accumulator width `accBits = Spine19.layerNormAccBits19 bw kBits`,
       `Spine19.fullLayerNormVecFast19` (executing `accBits` binary-search halving steps once per
       token vector) agrees identically with `fullLayerNormVec19` and with the `.layerNorm` operator
       nodes of `compileFullLayerNormNodes19`! -/
theorem seqLayerNorm_fastBinarySqrt_bridge20
    (numInputs baseIdx seqLen dModel bw kBits : Nat) (inTokenNodes : List Nat)
    (ln : LayerNormBlockSpec20)
    (xs : List Int)
    (hValid : ValidLayerNormBlockSpec20 ln)
    (hInLen : inTokenNodes.length = seqLen * dModel)
    (hInLt : ∀ p ∈ inTokenNodes, p < baseIdx)
    (hXsLen : xs.length ≤ 2 ^ kBits)
    (hXsBox : ∀ x ∈ xs, iabs x ≤ ((2 ^ bw : Nat) : Int))
    (hEpsCap : ln.epsFloor ≤ 2 ^ (bw + kBits)) :
    let res := compileSeqLayerNorm20 baseIdx seqLen dModel inTokenNodes ln
    let accBits := layerNormAccBits19 bw kBits
    wellFormedDAGFrom19 numInputs baseIdx res.1 = true ∧
    res.1.length = seqLen * (3 * dModel + 2) ∧
    GroupD19.totalParentEdges19 res.1 = seqLen * (dModel * dModel + 5 * dModel + 1) ∧
    GroupD19.totalKnots19 res.1 = seqLen * ln.sqrtKnots.length ∧
    res.2.length = seqLen * dModel ∧
    (∀ q ∈ res.2, q < baseIdx + res.1.length) ∧
    fullLayerNormVecFast19 accBits ln.scaleDiv ln.epsFloor ln.gamma ln.beta xs =
      fullLayerNormVec19 ln.scaleDiv ln.epsFloor ln.gamma ln.beta xs ∧
    (∀ xi : Int,
      fullLayerNormCoord19 ln.scaleDiv ln.epsFloor ln.gamma ln.beta xs xi =
        evalMultiOp19 []
          (.layerNorm ln.scaleDiv ln.epsFloor (ln.gamma * (xs.length : Int)) ln.beta)
          [centerCoord19 xs.length (listSumInt xs) xi,
           (fullLayerNormSigma19 ln.epsFloor xs : Int)]) := by
  have hLoop :
      ∀ (rem tokIdx curBase : Nat),
        tokIdx + rem = seqLen →
        baseIdx ≤ curBase →
        let r := compileSeqLayerNormLoop20 dModel ln inTokenNodes tokIdx curBase rem
        wellFormedDAGFrom19 numInputs curBase r.1 = true ∧
        r.1.length = rem * (3 * dModel + 2) ∧
        GroupD19.totalParentEdges19 r.1 = rem * (dModel * dModel + 5 * dModel + 1) ∧
        GroupD19.totalKnots19 r.1 = rem * ln.sqrtKnots.length ∧
        r.2.length = rem * dModel ∧
        (∀ q ∈ r.2, q < curBase + r.1.length) := by
    intro rem
    induction rem with
    | zero =>
      intro _ _ _ _
      simp [wellFormedDAGFrom19, compileSeqLayerNormLoop20, GroupD19.totalParentEdges19, GroupD19.totalKnots19]
    | succ m ih =>
      intro tokIdx curBase hSum hBaseLe
      have hTokLt : tokIdx < seqLen := by omega
      obtain ⟨hChunkLen, hChunkMem⟩ :=
        sliceTokenChunk20_length_and_mem seqLen dModel tokIdx inTokenNodes hInLen hTokLt
      have hOne := compileFullLayerNormNodes19_wf_edges_knots20 numInputs curBase
        (sliceTokenChunk20 dModel tokIdx inTokenNodes) ln hValid
        (fun p hp => Nat.lt_of_lt_of_le (hInLt p (hChunkMem p hp)) hBaseLe)
      dsimp only at hOne
      rw [hChunkLen] at hOne
      have hSub := ih (tokIdx + 1) (curBase + (3 * dModel + 2)) (by omega) (by omega)
      dsimp only at hSub ⊢
      simp only [compileSeqLayerNormLoop20]
      rw [wellFormedDAGFrom19_append20, length_append20, length_append20,
        totalParentEdges19_append20, totalKnots19_append20]
      rw [hOne.1, hOne.2.1, hOne.2.2.1, hOne.2.2.2.1, hOne.2.2.2.2.1,
          hSub.1, hSub.2.1, hSub.2.2.1, hSub.2.2.2.1, hSub.2.2.2.2.1]
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Nat.add_mul, Nat.one_mul]
        omega
      · rw [Nat.add_mul, Nat.one_mul]
        omega
      · rw [Nat.add_mul, Nat.one_mul]
        omega
      · rw [Nat.add_mul, Nat.one_mul]
        omega
      · intro q hq
        rcases List.mem_append.mp hq with hq1 | hq2
        · have h1 := hOne.2.2.2.2.2 q hq1
          rw [hOne.2.1] at h1
          omega
        · have h2 := hSub.2.2.2.2.2 q hq2
          rw [hSub.2.1] at h2
          omega
  have hMain := hLoop seqLen 0 baseIdx (by omega) (Nat.le_refl _)
  dsimp only at hMain
  have hFast := fullLayerNormVecFast19_certified_on_bitBox19
    ln.scaleDiv ln.epsFloor bw kBits ln.gamma ln.beta xs hXsLen hXsBox hEpsCap
  refine ⟨hMain.1, hMain.2.1, hMain.2.2.1, hMain.2.2.2.1, hMain.2.2.2.2.1,
    hMain.2.2.2.2.2, hFast, ?_⟩
  intro xi
  exact fullLayerNormCoord19_eq_evalMultiOp19 [] ln.scaleDiv ln.epsFloor
    ln.gamma ln.beta xs xi hValid.2.1

/-- Modular attention subgraph builder & closed-form complexity/error contract (`AttnSubgraphCert20`),
    seamlessly accepting either a direct `(baseIdx, inParents)` attention compiler or any standalone
    `MultiDAG19` attention module via `mkSplicedAttnSubgraph20`. -/
structure AttnSubgraphBuilder20 where
  compileAt  : Nat → List Nat → MultiDAG19 × List Nat
  nodeCount  : Nat
  edgeCount  : Nat
  knotCount  : Nat
  gainLambda : Int
  localDelta : Int

def AttnSubgraphCert20 (numInputs seqLen dModel : Nat) (b : AttnSubgraphBuilder20) : Prop :=
  0 ≤ b.gainLambda ∧
  0 ≤ b.localDelta ∧
  ∀ (baseIdx : Nat) (inParents : List Nat),
    inParents.length = seqLen * dModel →
    (∀ p ∈ inParents, p < baseIdx) →
    let res := b.compileAt baseIdx inParents
    wellFormedDAGFrom19 numInputs baseIdx res.1 = true ∧
    res.1.length = b.nodeCount ∧
    GroupD19.totalParentEdges19 res.1 = b.edgeCount ∧
    GroupD19.totalKnots19 res.1 = b.knotCount ∧
    res.2.length = seqLen * dModel ∧
    (∀ q ∈ res.2, q < baseIdx + res.1.length)

/-- Edge count of `spliceSubDAGNodes20`: each `.inputSlot` node gets 1 parent edge and every
    other node preserves its exact parent list length. -/
def splicedEdgeCount20 (subDAG : MultiDAG19) : Nat :=
  listSumNat (subDAG.map (fun nd =>
    match nd.op with
    | .inputSlot _ => 1
    | _ => nd.parents.length))

/-- Wraps ANY standalone well-formed attention `MultiDAG19` (`WellFormedDAG19 (seqLen * dModel) subDAG = true`)
    with output indices `subOutIdxs` into a certified `AttnSubgraphBuilder20`. -/
def mkSplicedAttnSubgraph20 (wireBox : Cell18.Box) (subDAG : MultiDAG19)
    (subOutIdxs : List Nat) (gainLambda localDelta : Int) : AttnSubgraphBuilder20 where
  compileAt := fun baseIdx inParents =>
    (spliceSubDAGNodes20 wireBox baseIdx inParents subDAG,
     subOutIdxs.map (fun idx => baseIdx + idx))
  nodeCount  := subDAG.length
  edgeCount  := splicedEdgeCount20 subDAG
  knotCount  := GroupD19.totalKnots19 subDAG
  gainLambda := gainLambda
  localDelta := localDelta

/-- **Universal Attention Subgraph Splicing Certificate Theorem**:
    Any standalone attention `MultiDAG19` satisfying `WellFormedDAG19 (seqLen * dModel) subDAG = true`
    with `seqLen * dModel` valid output indices automatically satisfies `AttnSubgraphCert20`! -/
theorem mkSplicedAttnSubgraph20_cert
    (numInputs seqLen dModel : Nat) (wireBox : Cell18.Box)
    (subDAG : MultiDAG19) (subOutIdxs : List Nat)
    (gainLambda localDelta : Int)
    (hGain : 0 ≤ gainLambda)
    (hDelta : 0 ≤ localDelta)
    (hSubWf : WellFormedDAG19 (seqLen * dModel) subDAG = true)
    (hOutLen : subOutIdxs.length = seqLen * dModel)
    (hOutLt : ∀ idx ∈ subOutIdxs, idx < subDAG.length) :
    AttnSubgraphCert20 numInputs seqLen dModel
      (mkSplicedAttnSubgraph20 wireBox subDAG subOutIdxs gainLambda localDelta) := by
  refine ⟨hGain, hDelta, ?_⟩
  intro baseIdx inParents hInLen hInLt
  dsimp only [mkSplicedAttnSubgraph20]
  have hSpl := spliceSubDAGNodes20_wellFormed_and_eval_eq
    numInputs (seqLen * dModel) baseIdx wireBox [] (List.replicate baseIdx 0)
    inParents subDAG hInLen hInLt (by simp only [List.length_replicate]) hSubWf
  have hEdges :
      GroupD19.totalParentEdges19 (spliceSubDAGNodes20 wireBox baseIdx inParents subDAG) =
        splicedEdgeCount20 subDAG := by
    unfold GroupD19.totalParentEdges19 spliceSubDAGNodes20 splicedEdgeCount20
    rw [map_map20]
    have hPt : ∀ (g : MultiDAG19),
        g.map (fun nd => (spliceSingleNode20 wireBox baseIdx inParents nd).parents.length) =
        g.map (fun nd => match nd.op with | .inputSlot _ => 1 | _ => nd.parents.length) := by
      intro g
      induction g with
      | nil => rfl
      | cons nd tl ih =>
        simp only [List.map_cons, ih]
        apply congrArg (fun c => c :: _)
        unfold spliceSingleNode20
        cases nd.op with
        | inputSlot _ => rfl
        | constVal _ => exact List.length_map _
        | affineDot _ _ _ => exact List.length_map _
        | elemMul _ => exact List.length_map _
        | layerNorm _ _ _ _ => exact List.length_map _
        | pwlUnary _ _ _ => exact List.length_map _
        | residualAdd => exact List.length_map _
    rw [hPt subDAG]
  refine ⟨hSpl.2.2.1, hSpl.1, hEdges, hSpl.2.1, ?_, ?_⟩
  · rw [List.length_map, hOutLen]
  · intro q hq
    obtain ⟨idx, hIdxMem, hIdxEq⟩ := mem_map_inv20 (fun idx => baseIdx + idx) subOutIdxs hq
    have hLt := hOutLt idx hIdxMem
    rw [hSpl.1]
    omega

/-- Built-in concrete shifted-Softmax PWL attention subgraph builder over `seqLen` tokens and
    `dModel` channels:
    1. `seqLen` max-shifted non-positive score `.affineDot` nodes (`≤ 0`, hitting `0` at anchor),
    2. `seqLen` constructive PWL `exp` `.pwlUnary` nodes (`expZeroScale ≥ 1` at `0`),
    3. `1` shifted-exp denominator `.residualAdd` node `Z_hat ≥ expZeroScale ≥ 1` (zero `0/0` risk!),
    4. `seqLen * dModel` value-projection `.affineDot` nodes,
    5. `seqLen * dModel` attention-weighted value `.elemMul` nodes (`w_j * V_{j,d}`),
    6. `seqLen * dModel` guarded quotient `.layerNorm` nodes dividing by positive `Z_hat`. -/
def compileBuiltinShiftedAttnAt20 (seqLen dModel : Nat)
    (qkScaleDiv expZeroScale outScaleDiv : Nat)
    (inBox scoreBox expBox valBox numBox denBox : Cell18.Box)
    (expKnots : Cell18.Knots)
    (scoreRows valRows : List (Int × List Int))
    (baseIdx : Nat) (inParents : List Nat) : MultiDAG19 × List Nat :=
  let M := seqLen * dModel
  let sNodes : MultiDAG19 :=
    scoreRows.map (fun r =>
      { parents   := inParents
        op        := .affineDot qkScaleDiv r.1 r.2
        domainBox := List.replicate M inBox
        localDef  := 0
        jacobian  := r.2
        hessian2  := 0 })
  let expNodes : MultiDAG19 :=
    (rangeFrom19 0 seqLen).map (fun j =>
      { parents   := [baseIdx + j]
        op        := .pwlUnary 1 (expZeroScale : Int) expKnots
        domainBox := [scoreBox]
        localDef  := 0
        jacobian  := [Cell18.variation expKnots]
        hessian2  := 0 })
  let expIndices := rangeFrom19 (baseIdx + seqLen) seqLen
  let zDenNode : MultiNode19 :=
    { parents   := expIndices
      op        := .residualAdd
      domainBox := List.replicate seqLen expBox
      localDef  := 0
      jacobian  := List.replicate seqLen 1
      hessian2  := 0 }
  let zIdx := baseIdx + 2 * seqLen
  let vBase := baseIdx + 2 * seqLen + 1
  let vNodes : MultiDAG19 :=
    valRows.map (fun r =>
      { parents   := inParents
        op        := .affineDot 1 r.1 r.2
        domainBox := List.replicate M inBox
        localDef  := 0
        jacobian  := r.2
        hessian2  := 0 })
  let wvBase := vBase + M
  let wvNodes : MultiDAG19 :=
    (rangeFrom19 0 M).map (fun m =>
      let tokJ := m / dModel
      { parents   := [baseIdx + seqLen + tokJ, vBase + m]
        op        := .elemMul 1
        domainBox := [expBox, valBox]
        localDef  := 0
        jacobian  := [valBox.mag, expBox.mag]
        hessian2  := 2 })
  let qBase := wvBase + M
  let qNodes : MultiDAG19 :=
    (rangeFrom19 0 M).map (fun m =>
      { parents   := [wvBase + m, zIdx]
        op        := .layerNorm outScaleDiv expZeroScale (expZeroScale : Int) 0
        domainBox := [numBox, denBox]
        localDef  := 0
        jacobian  := [(expZeroScale : Int), numBox.mag]
        hessian2  := 2 })
  let allNodes := sNodes ++ expNodes ++ [zDenNode] ++ vNodes ++ wvNodes ++ qNodes
  let outIds := rangeFrom19 qBase M
  (allNodes, outIds)

def mkBuiltinShiftedSoftmaxAttnBuilder20 (seqLen dModel : Nat)
    (qkScaleDiv expZeroScale outScaleDiv : Nat)
    (inBox scoreBox expBox valBox numBox denBox : Cell18.Box)
    (expKnots : Cell18.Knots)
    (scoreRows valRows : List (Int × List Int))
    (gainLambda localDelta : Int) : AttnSubgraphBuilder20 where
  compileAt := compileBuiltinShiftedAttnAt20 seqLen dModel qkScaleDiv expZeroScale outScaleDiv
    inBox scoreBox expBox valBox numBox denBox expKnots scoreRows valRows
  nodeCount  := 2 * seqLen + 1 + 3 * (seqLen * dModel)
  edgeCount  := seqLen * (seqLen * dModel) + 2 * seqLen +
                (seqLen * dModel) * (seqLen * dModel) + 4 * (seqLen * dModel)
  knotCount  := seqLen * expKnots.length
  gainLambda := gainLambda
  localDelta := localDelta

/-- **Built-In Shifted-Softmax PWL Attention Subgraph Certificate Theorem**:
    `mkBuiltinShiftedSoftmaxAttnBuilder20` satisfies `AttnSubgraphCert20` across all `seqLen ≥ 1`,
    `dModel ≥ 1`, and positive `expZeroScale ≥ 1`. -/
theorem mkBuiltinShiftedSoftmaxAttnBuilder20_cert
    (numInputs seqLen dModel : Nat)
    (qkScaleDiv expZeroScale outScaleDiv : Nat)
    (inBox scoreBox expBox valBox numBox denBox : Cell18.Box)
    (expKnots : Cell18.Knots)
    (scoreRows valRows : List (Int × List Int))
    (gainLambda localDelta : Int)
    (hSeqPos : 0 < seqLen)
    (hDPos : 0 < dModel)
    (hQkPos : 0 < qkScaleDiv)
    (hExpPos : 0 < expZeroScale)
    (hOutPos : 0 < outScaleDiv)
    (hGain : 0 ≤ gainLambda)
    (hDelta : 0 ≤ localDelta)
    (hSLen : scoreRows.length = seqLen)
    (hVLen : valRows.length = seqLen * dModel)
    (hSRow : ∀ r ∈ scoreRows, r.2.length = seqLen * dModel)
    (hVRow : ∀ r ∈ valRows, r.2.length = seqLen * dModel) :
    AttnSubgraphCert20 numInputs seqLen dModel
      (mkBuiltinShiftedSoftmaxAttnBuilder20 seqLen dModel qkScaleDiv expZeroScale outScaleDiv
        inBox scoreBox expBox valBox numBox denBox expKnots scoreRows valRows
        gainLambda localDelta) := by
  refine ⟨hGain, hDelta, ?_⟩
  intro baseIdx inParents hInLen hInLt
  dsimp only [mkBuiltinShiftedSoftmaxAttnBuilder20]
  unfold compileBuiltinShiftedAttnAt20
  dsimp only
  let M := seqLen * dModel
  let sNodes : MultiDAG19 :=
    scoreRows.map (fun r =>
      { parents := inParents, op := .affineDot qkScaleDiv r.1 r.2,
        domainBox := List.replicate M inBox, localDef := 0,
        jacobian := r.2, hessian2 := 0 })
  let expNodes : MultiDAG19 :=
    (rangeFrom19 0 seqLen).map (fun j =>
      { parents := [baseIdx + j], op := .pwlUnary 1 (expZeroScale : Int) expKnots,
        domainBox := [scoreBox], localDef := 0,
        jacobian := [Cell18.variation expKnots], hessian2 := 0 })
  let zDenNode : MultiNode19 :=
    { parents := rangeFrom19 (baseIdx + seqLen) seqLen, op := .residualAdd,
      domainBox := List.replicate seqLen expBox, localDef := 0,
      jacobian := List.replicate seqLen 1, hessian2 := 0 }
  let vBase := baseIdx + 2 * seqLen + 1
  let vNodes : MultiDAG19 :=
    valRows.map (fun r =>
      { parents := inParents, op := .affineDot 1 r.1 r.2,
        domainBox := List.replicate M inBox, localDef := 0,
        jacobian := r.2, hessian2 := 0 })
  let wvBase := vBase + M
  let wvNodes : MultiDAG19 :=
    (rangeFrom19 0 M).map (fun m =>
      let tokJ := m / dModel
      { parents := [baseIdx + seqLen + tokJ, vBase + m], op := .elemMul 1,
        domainBox := [expBox, valBox], localDef := 0,
        jacobian := [valBox.mag, expBox.mag], hessian2 := 2 })
  let qBase := wvBase + M
  let qNodes : MultiDAG19 :=
    (rangeFrom19 0 M).map (fun m =>
      { parents := [wvBase + m, baseIdx + 2 * seqLen],
        op := .layerNorm outScaleDiv expZeroScale (expZeroScale : Int) 0,
        domainBox := [numBox, denBox], localDef := 0,
        jacobian := [(expZeroScale : Int), numBox.mag], hessian2 := 2 })
  have hLen1 : sNodes.length = seqLen := by
    change (scoreRows.map _).length = seqLen
    rw [List.length_map, hSLen]
  have hLen2 : expNodes.length = seqLen := by
    change ((rangeFrom19 0 seqLen).map _).length = seqLen
    rw [List.length_map, rangeFrom19_length]
  have hLen4 : vNodes.length = M := by
    change (valRows.map _).length = M
    rw [List.length_map, hVLen]
  have hLen5 : wvNodes.length = M := by
    change ((rangeFrom19 0 M).map _).length = M
    rw [List.length_map, rangeFrom19_length]
  have hLen6 : qNodes.length = M := by
    change ((rangeFrom19 0 M).map _).length = M
    rw [List.length_map, rangeFrom19_length]
  have hWf1 : wellFormedDAGFrom19 numInputs baseIdx sNodes = true := by
    apply wellFormedDAGFrom19_list_map20 numInputs _ scoreRows baseIdx
    intro r hr v hv
    have hrW := hSRow r hr
    simp only [WellFormedNode19, WellFormedOpArity19, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq, List.length_replicate]
    refine ⟨⟨⟨?_, hInLen.symm⟩, ?_⟩, ⟨hQkPos, ?_⟩⟩
    · intro p hp; have hpLt := hInLt p hp; omega
    · omega
    · omega
  have hWf2 : wellFormedDAGFrom19 numInputs (baseIdx + seqLen) expNodes = true := by
    apply wellFormedDAGFrom19_map_zero20 numInputs (baseIdx + seqLen) seqLen
    intro j _
    simp only [WellFormedNode19, WellFormedOpArity19, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq, List.length_cons, List.length_nil]
    refine ⟨⟨⟨?_, by trivial⟩, by trivial⟩, ⟨by omega, by trivial⟩⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hNil
    · omega
    · cases hNil
  have hWf3 : wellFormedDAGFrom19 numInputs (baseIdx + 2 * seqLen) [zDenNode] = true := by
    simp only [zDenNode, wellFormedDAGFrom19, WellFormedNode19, WellFormedOpArity19,
      Bool.and_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      List.length_replicate, rangeFrom19_length]
    refine ⟨⟨⟨?_, by trivial⟩, by trivial⟩, hSeqPos⟩
    intro p hp
    have hb := mem_rangeFrom19_bounds20 seqLen (baseIdx + seqLen) p hp
    omega
  have hWf4 : wellFormedDAGFrom19 numInputs vBase vNodes = true := by
    apply wellFormedDAGFrom19_list_map20 numInputs _ valRows vBase
    intro r hr v hv
    have hrW := hVRow r hr
    simp only [WellFormedNode19, WellFormedOpArity19, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq, List.length_replicate]
    refine ⟨⟨⟨?_, hInLen.symm⟩, ?_⟩, ⟨by omega, ?_⟩⟩
    · intro p hp; have hpLt := hInLt p hp; omega
    · omega
    · omega
  have hWf5 : wellFormedDAGFrom19 numInputs wvBase wvNodes = true := by
    apply wellFormedDAGFrom19_map_zero20 numInputs wvBase M
    intro m hm
    have hDivLt : m / dModel < seqLen := (Nat.div_lt_iff_lt_mul hDPos).mpr hm
    simp only [WellFormedNode19, WellFormedOpArity19, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq, List.length_cons, List.length_nil]
    refine ⟨⟨⟨?_, by trivial⟩, by trivial⟩, ⟨by omega, by trivial⟩⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hTl
    · change baseIdx + seqLen + m / dModel < baseIdx + 2 * seqLen + 1 + M + m
      omega
    · rcases List.mem_cons.mp hTl with rfl | hNil
      · change baseIdx + 2 * seqLen + 1 + m < baseIdx + 2 * seqLen + 1 + M + m
        omega
      · cases hNil
  have hWf6 : wellFormedDAGFrom19 numInputs qBase qNodes = true := by
    apply wellFormedDAGFrom19_map_zero20 numInputs qBase M
    intro m hm
    simp only [WellFormedNode19, WellFormedOpArity19, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq, List.length_cons, List.length_nil]
    refine ⟨⟨⟨?_, by trivial⟩, by trivial⟩, ⟨hOutPos, hExpPos, by trivial⟩⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hTl
    · change wvBase + m < wvBase + M + m
      omega
    · rcases List.mem_cons.mp hTl with rfl | hNil
      · change baseIdx + 2 * seqLen < baseIdx + 2 * seqLen + 1 + M + M + m
        omega
      · cases hNil
  have hTotalLen :
      (sNodes ++ expNodes ++ [zDenNode] ++ vNodes ++ wvNodes ++ qNodes).length =
        2 * seqLen + 1 + 3 * M := by
    rw [length_append20, length_append20, length_append20, length_append20, length_append20,
      hLen1, hLen2, hLen4, hLen5, hLen6]
    simp only [List.length_cons, List.length_nil]
    omega
  have hWfAll : wellFormedDAGFrom19 numInputs baseIdx
      (sNodes ++ expNodes ++ [zDenNode] ++ vNodes ++ wvNodes ++ qNodes) = true := by
    rw [wellFormedDAGFrom19_append20, wellFormedDAGFrom19_append20,
      wellFormedDAGFrom19_append20, wellFormedDAGFrom19_append20, wellFormedDAGFrom19_append20]
    simp only [length_append20, hLen1, hLen2, hLen4, hLen5]
    simp only [List.length_cons, List.length_nil]
    have hO2 : baseIdx + (seqLen + seqLen) = baseIdx + 2 * seqLen := by omega
    have hO3 : baseIdx + (seqLen + seqLen + 1) = vBase := by change _ = baseIdx + 2 * seqLen + 1; omega
    have hO4 : baseIdx + (seqLen + seqLen + 1 + M) = wvBase := by
      change _ = baseIdx + 2 * seqLen + 1 + M; omega
    have hO5 : baseIdx + (seqLen + seqLen + 1 + M + M) = qBase := by
      change _ = baseIdx + 2 * seqLen + 1 + M + M; omega
    rw [hO2, hO3, hO4, hO5, hWf1, hWf2, hWf3, hWf4, hWf5, hWf6]
    rfl
  have hEdgesAll : GroupD19.totalParentEdges19
      (sNodes ++ expNodes ++ [zDenNode] ++ vNodes ++ wvNodes ++ qNodes) =
      seqLen * M + 2 * seqLen + M * M + 4 * M := by
    rw [totalParentEdges19_append20, totalParentEdges19_append20,
      totalParentEdges19_append20, totalParentEdges19_append20, totalParentEdges19_append20]
    have hE1 : GroupD19.totalParentEdges19 sNodes = seqLen * M := by
      unfold GroupD19.totalParentEdges19
      change listSumNat ((scoreRows.map _).map (fun (nd : MultiNode19) => nd.parents.length)) = seqLen * M
      rw [map_map20]
      change listSumNat (scoreRows.map (fun _ => inParents.length)) = seqLen * M
      rw [hInLen, listSumNat_map_const20, hSLen]
    have hE2 : GroupD19.totalParentEdges19 expNodes = seqLen * 1 := by
      unfold GroupD19.totalParentEdges19
      change listSumNat (((rangeFrom19 0 seqLen).map _).map (fun (nd : MultiNode19) => nd.parents.length)) = seqLen * 1
      rw [map_map20]
      change listSumNat ((rangeFrom19 0 seqLen).map (fun _ => 1)) = seqLen * 1
      rw [listSumNat_map_const20, rangeFrom19_length]
    have hE3 : GroupD19.totalParentEdges19 [zDenNode] = seqLen := by
      simp [GroupD19.totalParentEdges19, zDenNode, rangeFrom19_length]
    have hE4 : GroupD19.totalParentEdges19 vNodes = M * M := by
      unfold GroupD19.totalParentEdges19
      change listSumNat ((valRows.map _).map (fun (nd : MultiNode19) => nd.parents.length)) = M * M
      rw [map_map20]
      change listSumNat (valRows.map (fun _ => inParents.length)) = M * M
      rw [hInLen, listSumNat_map_const20, hVLen]
    have hE5 : GroupD19.totalParentEdges19 wvNodes = M * 2 := by
      unfold GroupD19.totalParentEdges19
      change listSumNat (((rangeFrom19 0 M).map _).map (fun (nd : MultiNode19) => nd.parents.length)) = M * 2
      rw [map_map20]
      change listSumNat ((rangeFrom19 0 M).map (fun _ => 2)) = M * 2
      rw [listSumNat_map_const20, rangeFrom19_length]
    have hE6 : GroupD19.totalParentEdges19 qNodes = M * 2 := by
      unfold GroupD19.totalParentEdges19
      change listSumNat (((rangeFrom19 0 M).map _).map (fun (nd : MultiNode19) => nd.parents.length)) = M * 2
      rw [map_map20]
      change listSumNat ((rangeFrom19 0 M).map (fun _ => 2)) = M * 2
      rw [listSumNat_map_const20, rangeFrom19_length]
    rw [hE1, hE2, hE3, hE4, hE5, hE6]
    omega
  have hKnotsAll : GroupD19.totalKnots19
      (sNodes ++ expNodes ++ [zDenNode] ++ vNodes ++ wvNodes ++ qNodes) =
      seqLen * expKnots.length := by
    rw [totalKnots19_append20, totalKnots19_append20,
      totalKnots19_append20, totalKnots19_append20, totalKnots19_append20]
    have hK1 : GroupD19.totalKnots19 sNodes = 0 := by
      unfold GroupD19.totalKnots19
      change listSumNat ((scoreRows.map _).map GroupD19.nodeKnotCount19) = 0
      rw [map_map20]
      change listSumNat (scoreRows.map (fun _ => 0)) = 0
      rw [listSumNat_map_const20, Nat.mul_zero]
    have hK2 : GroupD19.totalKnots19 expNodes = seqLen * expKnots.length := by
      unfold GroupD19.totalKnots19
      change listSumNat (((rangeFrom19 0 seqLen).map _).map GroupD19.nodeKnotCount19) =
        seqLen * expKnots.length
      rw [map_map20]
      change listSumNat ((rangeFrom19 0 seqLen).map (fun _ => expKnots.length)) =
        seqLen * expKnots.length
      rw [listSumNat_map_const20, rangeFrom19_length]
    have hK3 : GroupD19.totalKnots19 [zDenNode] = 0 := by
      simp [GroupD19.totalKnots19, GroupD19.nodeKnotCount19, zDenNode]
    have hK4 : GroupD19.totalKnots19 vNodes = 0 := by
      unfold GroupD19.totalKnots19
      change listSumNat ((valRows.map _).map GroupD19.nodeKnotCount19) = 0
      rw [map_map20]
      change listSumNat (valRows.map (fun _ => 0)) = 0
      rw [listSumNat_map_const20, Nat.mul_zero]
    have hK5 : GroupD19.totalKnots19 wvNodes = 0 := by
      unfold GroupD19.totalKnots19
      change listSumNat (((rangeFrom19 0 M).map _).map GroupD19.nodeKnotCount19) = 0
      rw [map_map20]
      change listSumNat ((rangeFrom19 0 M).map (fun _ => 0)) = 0
      rw [listSumNat_map_const20, rangeFrom19_length, Nat.mul_zero]
    have hK6 : GroupD19.totalKnots19 qNodes = 0 := by
      unfold GroupD19.totalKnots19
      change listSumNat (((rangeFrom19 0 M).map _).map GroupD19.nodeKnotCount19) = 0
      rw [map_map20]
      change listSumNat ((rangeFrom19 0 M).map (fun _ => 0)) = 0
      rw [listSumNat_map_const20, rangeFrom19_length, Nat.mul_zero]
    rw [hK1, hK2, hK3, hK4, hK5, hK6]
    omega
  refine ⟨hWfAll, hTotalLen, hEdgesAll, hKnotsAll, rangeFrom19_length _ _, ?_⟩
  intro q hq
  have hb := mem_rangeFrom19_bounds20 M qBase q hq
  rw [hTotalLen]
  change q < baseIdx + (2 * seqLen + 1 + 3 * M)
  change qBase ≤ q ∧ q < qBase + M at hb
  change baseIdx + 2 * seqLen + 1 + M + M ≤ q ∧ q < baseIdx + 2 * seqLen + 1 + M + M + M at hb
  omega

/-- Compiles a vector of 2-parent `.residualAdd` skip-connection nodes (`skipNodes[m] + branchNodes[m]`). -/
def compileResidualAddVec20 (baseIdx : Nat) (skipBox branchBox : Cell18.Box)
    (skipNodes branchNodes : List Nat) : MultiDAG19 × List Nat :=
  let M := skipNodes.length
  let nodes : MultiDAG19 :=
    (rangeFrom19 0 M).map (fun m =>
      { parents   := [(skipNodes[m]?).getD 0, (branchNodes[m]?).getD 0]
        op        := .residualAdd
        domainBox := [skipBox, branchBox]
        localDef  := 0
        jacobian  := [1, 1]
        hessian2  := 0 })
  (nodes, rangeFrom19 baseIdx M)

private theorem compileResidualAddVec20_wf_edges_knots
    (numInputs baseIdx M : Nat) (skipBox branchBox : Cell18.Box)
    (skipNodes branchNodes : List Nat)
    (hSLen : skipNodes.length = M)
    (hBLen : branchNodes.length = M)
    (hSLt : ∀ p ∈ skipNodes, p < baseIdx)
    (hBLt : ∀ p ∈ branchNodes, p < baseIdx) :
    let res := compileResidualAddVec20 baseIdx skipBox branchBox skipNodes branchNodes
    wellFormedDAGFrom19 numInputs baseIdx res.1 = true ∧
    res.1.length = M ∧
    GroupD19.totalParentEdges19 res.1 = 2 * M ∧
    GroupD19.totalKnots19 res.1 = 0 ∧
    res.2.length = M ∧
    (∀ q ∈ res.2, q < baseIdx + res.1.length) := by
  dsimp only
  unfold compileResidualAddVec20
  dsimp only
  rw [hSLen]
  have hMemIdx : ∀ (xs : List Nat) (i : Nat) (v : Nat), xs[i]? = some v → v ∈ xs := by
    intro xs
    induction xs with
    | nil => intro i _ h; cases i <;> contradiction
    | cons x tl ihx =>
      intro i v h
      cases i with
      | zero =>
        have heq : x = v := Option.some.inj h
        subst heq
        exact List.mem_cons_self
      | succ j => exact List.mem_cons_of_mem x (ihx j v h)
  have hWf : wellFormedDAGFrom19 numInputs baseIdx
      ((rangeFrom19 0 M).map (fun m =>
        { parents := [(skipNodes[m]?).getD 0, (branchNodes[m]?).getD 0],
          op := .residualAdd, domainBox := [skipBox, branchBox],
          localDef := 0, jacobian := [1, 1], hessian2 := 0 })) = true := by
    apply wellFormedDAGFrom19_map_zero20 numInputs baseIdx M
    intro m hm
    obtain ⟨pS, hpS⟩ := getElem?_of_lt20 skipNodes (by omega : m < skipNodes.length)
    obtain ⟨pB, hpB⟩ := getElem?_of_lt20 branchNodes (by omega : m < branchNodes.length)
    have hpSLt := hSLt pS (hMemIdx skipNodes m pS hpS)
    have hpBLt := hBLt pB (hMemIdx branchNodes m pB hpB)
    rw [hpS, hpB]
    simp only [Option.getD_some]
    simp only [WellFormedNode19, WellFormedOpArity19, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq, List.length_cons, List.length_nil]
    refine ⟨⟨⟨?_, by trivial⟩, by trivial⟩, by decide⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hTl
    · omega
    · rcases List.mem_cons.mp hTl with rfl | hNil
      · omega
      · cases hNil
  have hLen :
      ((rangeFrom19 0 M).map (fun m =>
        { parents := [(skipNodes[m]?).getD 0, (branchNodes[m]?).getD 0],
          op := MultiOp19.residualAdd, domainBox := [skipBox, branchBox],
          localDef := 0, jacobian := [1, 1], hessian2 := 0 }) : List MultiNode19).length = M := by
    rw [List.length_map, rangeFrom19_length]
  have hEdges :
      GroupD19.totalParentEdges19
        ((rangeFrom19 0 M).map (fun m =>
          { parents := [(skipNodes[m]?).getD 0, (branchNodes[m]?).getD 0],
            op := MultiOp19.residualAdd, domainBox := [skipBox, branchBox],
            localDef := 0, jacobian := [1, 1], hessian2 := 0 })) = 2 * M := by
    unfold GroupD19.totalParentEdges19
    rw [map_map20]
    change listSumNat ((rangeFrom19 0 M).map (fun _ => 2)) = 2 * M
    rw [listSumNat_map_const20, rangeFrom19_length]
    omega
  have hKnots :
      GroupD19.totalKnots19
        ((rangeFrom19 0 M).map (fun m =>
          { parents := [(skipNodes[m]?).getD 0, (branchNodes[m]?).getD 0],
            op := MultiOp19.residualAdd, domainBox := [skipBox, branchBox],
            localDef := 0, jacobian := [1, 1], hessian2 := 0 })) = 0 := by
    unfold GroupD19.totalKnots19
    rw [map_map20]
    change listSumNat ((rangeFrom19 0 M).map (fun _ => 0)) = 0
    rw [listSumNat_map_const20, Nat.mul_zero]
  refine ⟨hWf, hLen, hEdges, hKnots, rangeFrom19_length _ _, ?_⟩
  intro q hq
  have hb := mem_rangeFrom19_bounds20 M baseIdx q hq
  rw [hLen]
  omega

private def compileSeqSwiGLULoop20 (dModel : Nat) (ffn : SwiGLUFFNSpec20)
    (inTokenNodes : List Nat) : Nat → Nat → Nat → MultiDAG19 × List Nat
  | _, _, 0 => ([], [])
  | tokIdx, curBase, rem + 1 =>
    let tokParents := sliceTokenChunk20 dModel tokIdx inTokenNodes
    let r1 := compileSwiGLUFFNToDAG20 curBase tokParents ffn
    let rRest := compileSeqSwiGLULoop20 dModel ffn inTokenNodes
      (tokIdx + 1) (curBase + (4 * ffn.dFF + ffn.dOut)) rem
    (r1.1 ++ rRest.1, r1.2 ++ rRest.2)

/-- Compiles `seqLen` tokenwise SwiGLU / GeLU gated FFN subgraphs (`seqLen * (4 * dFF + dModel)` nodes). -/
def compileSeqSwiGLUFFN20 (baseIdx seqLen dModel : Nat) (inTokenNodes : List Nat)
    (ffn : SwiGLUFFNSpec20) : MultiDAG19 × List Nat :=
  compileSeqSwiGLULoop20 dModel ffn inTokenNodes 0 baseIdx seqLen

private theorem compileSeqSwiGLUFFN20_wf_edges_knots
    (numInputs baseIdx seqLen dModel : Nat) (inTokenNodes : List Nat)
    (ffn : SwiGLUFFNSpec20)
    (hValid : ValidSwiGLUFFNSpec20 ffn)
    (hDIn : ffn.dIn = dModel)
    (hDOut : ffn.dOut = dModel)
    (hInLen : inTokenNodes.length = seqLen * dModel)
    (hInLt : ∀ p ∈ inTokenNodes, p < baseIdx) :
    let res := compileSeqSwiGLUFFN20 baseIdx seqLen dModel inTokenNodes ffn
    wellFormedDAGFrom19 numInputs baseIdx res.1 = true ∧
    res.1.length = seqLen * (4 * ffn.dFF + dModel) ∧
    GroupD19.totalParentEdges19 res.1 = seqLen * ((3 * dModel + 3) * ffn.dFF) ∧
    GroupD19.totalKnots19 res.1 = seqLen * (ffn.dFF * ffn.actKnots.length) ∧
    res.2.length = seqLen * dModel ∧
    (∀ q ∈ res.2, q < baseIdx + res.1.length) := by
  have hLoop :
      ∀ (rem tokIdx curBase : Nat),
        tokIdx + rem = seqLen →
        baseIdx ≤ curBase →
        let r := compileSeqSwiGLULoop20 dModel ffn inTokenNodes tokIdx curBase rem
        wellFormedDAGFrom19 numInputs curBase r.1 = true ∧
        r.1.length = rem * (4 * ffn.dFF + dModel) ∧
        GroupD19.totalParentEdges19 r.1 = rem * ((3 * dModel + 3) * ffn.dFF) ∧
        GroupD19.totalKnots19 r.1 = rem * (ffn.dFF * ffn.actKnots.length) ∧
        r.2.length = rem * dModel ∧
        (∀ q ∈ r.2, q < curBase + r.1.length) := by
    intro rem
    induction rem with
    | zero =>
      intro _ _ _ _
      simp [wellFormedDAGFrom19, compileSeqSwiGLULoop20, GroupD19.totalParentEdges19, GroupD19.totalKnots19]
    | succ m ih =>
      intro tokIdx curBase hSum hBaseLe
      have hTokLt : tokIdx < seqLen := by omega
      obtain ⟨hChunkLen, hChunkMem⟩ :=
        sliceTokenChunk20_length_and_mem seqLen dModel tokIdx inTokenNodes hInLen hTokLt
      have hOne := compileSwiGLUFFNToDAG20_wellFormed_and_complexity numInputs curBase
        (sliceTokenChunk20 dModel tokIdx inTokenNodes) ffn hValid
        (by rw [hChunkLen, hDIn])
        (fun p hp => Nat.lt_of_lt_of_le (hInLt p (hChunkMem p hp)) hBaseLe)
      dsimp only at hOne
      rw [hDIn, hDOut] at hOne
      have hEdgeSimp : (2 * dModel + dModel + 3) * ffn.dFF = (3 * dModel + 3) * ffn.dFF := by
        have h21 : 2 * dModel + dModel + 3 = 3 * dModel + 3 := by omega
        rw [h21]
      rw [hEdgeSimp] at hOne
      have hSub := ih (tokIdx + 1) (curBase + (4 * ffn.dFF + ffn.dOut)) (by omega) (by omega)
      dsimp only at hSub ⊢
      simp only [compileSeqSwiGLULoop20]
      rw [hDOut] at hSub ⊢
      rw [wellFormedDAGFrom19_append20, length_append20, length_append20,
        totalParentEdges19_append20, totalKnots19_append20]
      rw [hOne.1, hOne.2.1, hOne.2.2.1, hOne.2.2.2.1, hOne.2.2.2.2.1,
          hSub.1, hSub.2.1, hSub.2.2.1, hSub.2.2.2.1, hSub.2.2.2.2.1]
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Nat.succ_mul m]; omega
      · rw [Nat.succ_mul m]; omega
      · rw [Nat.succ_mul m]; omega
      · rw [Nat.succ_mul m]; omega
      · intro q hq
        rcases List.mem_append.mp hq with hq1 | hq2
        · have h1 := hOne.2.2.2.2.2 q hq1
          rw [hOne.2.1] at h1
          omega
        · have h2 := hSub.2.2.2.2.2 q hq2
          rw [hSub.2.1] at h2
          omega
  exact hLoop seqLen 0 baseIdx (by omega) (Nat.le_refl _)

/-! ## 4. Full $L$-Layer $S$-Token White-Box Transformer Stack Compiler & Closed-Form Complexity -/

/-- Single Pre-LN Transformer layer specification:
    Pre-Attention LayerNorm -> 2D RoPE -> Modular Multi-Head / Window-Landmark Attention ->
    Post-Attention Residual -> Pre-FFN LayerNorm -> SwiGLU / GeLU Gated FFN -> Post-FFN Residual. -/
structure TransformerLayerSpec20 where
  ln1         : LayerNormBlockSpec20
  rope        : RoPELayerSpec20
  attnBuilder : AttnSubgraphBuilder20
  res1SkipBox : Cell18.Box
  res1AttnBox : Cell18.Box
  ln2         : LayerNormBlockSpec20
  ffn         : SwiGLUFFNSpec20
  ffnEtaAct   : Int
  res2SkipBox : Cell18.Box
  res2FFNBox  : Cell18.Box

/-- Legal task active readout slice head $W_{U_{\mathrm{law}}} \in \mathbb{Z}^{u_{\mathrm{act}} \times dModel}$
    retaining strictly the `u_act = |U_law|` legal task action rows. -/
structure LegalReadoutHeadSpec20 where
  headScaleDiv : Nat
  inBox        : Cell18.Box
  /-- Active legal action slice rows `(bias_a, weightRow_a)` (`rows.length = u_act`). -/
  rows         : List (Int × List Int)
  deriving DecidableEq

def ValidLegalReadoutHeadSpec20 (dModel : Nat) (head : LegalReadoutHeadSpec20) : Prop :=
  0 < head.headScaleDiv ∧
  0 < head.rows.length ∧
  ∀ r ∈ head.rows, r.2.length = dModel

/-- Complete white-box `L`-layer `S`-token text Transformer stack specification for controlled
    `MultiDAG19` compilation. -/
structure FullTransformerStackSpec20 where
  seqLen       : Nat
  dModel       : Nat
  dFF          : Nat
  poolTokenIdx : Nat
  embedding    : EmbeddingStageSpec20
  layers       : List TransformerLayerSpec20
  finalLN      : LayerNormBlockSpec20
  readout      : LegalReadoutHeadSpec20

def ValidTransformerLayerSpec20 (numInputs seqLen dModel dFF : Nat)
    (layer : TransformerLayerSpec20) : Prop :=
  ValidLayerNormBlockSpec20 layer.ln1 ∧
  ValidRoPELayerSpec20 seqLen dModel layer.rope ∧
  AttnSubgraphCert20 numInputs seqLen dModel layer.attnBuilder ∧
  ValidLayerNormBlockSpec20 layer.ln2 ∧
  ValidSwiGLUFFNSpec20 layer.ffn ∧
  layer.ffn.dIn = dModel ∧
  layer.ffn.dFF = dFF ∧
  layer.ffn.dOut = dModel ∧
  0 ≤ layer.ffnEtaAct ∧
  0 ≤ layer.ffn.actOutBox.mag ∧
  0 ≤ layer.ffn.upOutBox.mag ∧
  0 ≤ layer.rope.inBox.mag

def ValidFullTransformerStackSpec20 (spec : FullTransformerStackSpec20) : Prop :=
  0 < spec.seqLen ∧
  0 < spec.dModel ∧
  spec.poolTokenIdx < spec.seqLen ∧
  spec.embedding.seqLen = spec.seqLen ∧
  spec.embedding.dModel = spec.dModel ∧
  ValidEmbeddingStageSpec20 spec.embedding ∧
  (∀ layer ∈ spec.layers,
    ValidTransformerLayerSpec20 spec.embedding.numInputs spec.seqLen spec.dModel spec.dFF layer) ∧
  ValidLayerNormBlockSpec20 spec.finalLN ∧
  ValidLegalReadoutHeadSpec20 spec.dModel spec.readout

/-- Compiles a single Transformer layer at global offset `baseIdx` over `curTokNodes` (`S * D`). -/
def compileTransformerLayer20 (seqLen dModel baseIdx : Nat) (curTokNodes : List Nat)
    (layer : TransformerLayerSpec20) : MultiDAG19 × List Nat :=
  let rLn1 := compileSeqLayerNorm20 baseIdx seqLen dModel curTokNodes layer.ln1
  let b1 := baseIdx + rLn1.1.length
  let rRope := compileSeqRoPE20 b1 seqLen dModel rLn1.2 layer.rope
  let b2 := b1 + rRope.1.length
  let rAttn := layer.attnBuilder.compileAt b2 rRope.2
  let b3 := b2 + rAttn.1.length
  let rRes1 := compileResidualAddVec20 b3 layer.res1SkipBox layer.res1AttnBox curTokNodes rAttn.2
  let b4 := b3 + rRes1.1.length
  let rLn2 := compileSeqLayerNorm20 b4 seqLen dModel rRes1.2 layer.ln2
  let b5 := b4 + rLn2.1.length
  let rFFN := compileSeqSwiGLUFFN20 b5 seqLen dModel rLn2.2 layer.ffn
  let b6 := b5 + rFFN.1.length
  let rRes2 := compileResidualAddVec20 b6 layer.res2SkipBox layer.res2FFNBox rRes1.2 rFFN.2
  let layerNodes := rLn1.1 ++ rRope.1 ++ rAttn.1 ++ rRes1.1 ++ rLn2.1 ++ rFFN.1 ++ rRes2.1
  (layerNodes, rRes2.2)

private def compileTransformerLayersLoop20 (seqLen dModel : Nat) :
    Nat → List Nat → List TransformerLayerSpec20 → MultiDAG19 × List Nat
  | _, curTokNodes, [] => ([], curTokNodes)
  | curBase, curTokNodes, layer :: rest =>
    let rLayer := compileTransformerLayer20 seqLen dModel curBase curTokNodes layer
    let rTail := compileTransformerLayersLoop20 seqLen dModel
      (curBase + rLayer.1.length) rLayer.2 rest
    (rLayer.1 ++ rTail.1, rTail.2)

/-- Compiles the legal task active readout slice head $W_{U_{\mathrm{law}}}$. -/
def compileLegalReadoutHead20 (baseIdx dModel : Nat) (inParents : List Nat)
    (head : LegalReadoutHeadSpec20) : MultiDAG19 × List Nat :=
  let nodes : MultiDAG19 :=
    head.rows.map (fun r =>
      { parents   := inParents
        op        := .affineDot head.headScaleDiv r.1 r.2
        domainBox := List.replicate dModel head.inBox
        localDef  := 0
        jacobian  := r.2
        hessian2  := 0 })
  (nodes, rangeFrom19 baseIdx head.rows.length)

/-- **Full-Stack Executable White-Box Transformer Compiler (`compileFullTransformerStackToMultiDAG20`)**:
    Compiles Token Embedding slot projection + `L` Pre-LN Transformer layers (each with shared-once
    LayerNorm, planar 2D RoPE, modular Multi-Head / Window-Landmark Attention subgraph, Residual,
    Pre-FFN LayerNorm, SwiGLU/GeLU FFN, and Residual) + Readout-Token Final LayerNorm + Legal Task
    Active Readout Slice $W_{U_{\mathrm{law}}}$ into a single topological `Spine19.MultiDAG19`
    paired with the `u_act` legal action readout node indices. -/
def compileFullTransformerStackToMultiDAG20 (spec : FullTransformerStackSpec20) :
    MultiDAG19 × List Nat :=
  let rEmb := compileEmbeddingStage20 spec.embedding
  let bLayers := rEmb.1.length
  let rLayers := compileTransformerLayersLoop20 spec.seqLen spec.dModel bLayers rEmb.2 spec.layers
  let bFinalLN := bLayers + rLayers.1.length
  let poolParents := sliceTokenChunk20 spec.dModel spec.poolTokenIdx rLayers.2
  let finalLnNodes := compileFullLayerNormNodes19 bFinalLN poolParents
    spec.finalLN.inBox spec.finalLN.centeredBox spec.finalLN.sqBox
    spec.finalLN.varBox spec.finalLN.sigmaBox
    spec.finalLN.scaleDiv spec.finalLN.epsFloor spec.finalLN.gamma spec.finalLN.beta
    spec.finalLN.sqrtKnots spec.finalLN.sqrtDef spec.finalLN.normDef
  let finalLnOutIds := rangeFrom19 (bFinalLN + 2 * spec.dModel + 2) spec.dModel
  let bHead := bFinalLN + finalLnNodes.length
  let rHead := compileLegalReadoutHead20 bHead spec.dModel finalLnOutIds spec.readout
  (rEmb.1 ++ rLayers.1 ++ finalLnNodes ++ rHead.1, rHead.2)

/-- Closed-form node count of a single compiled Transformer layer. -/
def expectedLayerNodeCount20 (seqLen dModel dFF : Nat) (layer : TransformerLayerSpec20) : Nat :=
  seqLen * (10 * dModel + 4 * dFF + 4) + layer.attnBuilder.nodeCount

/-- Closed-form parent edge count of a single compiled Transformer layer. -/
def expectedLayerEdgeCount20 (seqLen dModel dFF : Nat) (layer : TransformerLayerSpec20) : Nat :=
  2 * (seqLen * (dModel * dModel + 5 * dModel + 1)) +
  seqLen * (4 * (dModel / 2) + dModel % 2) +
  4 * (seqLen * dModel) +
  seqLen * ((3 * dModel + 3) * dFF) +
  layer.attnBuilder.edgeCount

/-- Closed-form PWL LUT knot count of a single compiled Transformer layer. -/
def expectedLayerKnotCount20 (seqLen dFF : Nat) (layer : TransformerLayerSpec20) : Nat :=
  seqLen * (layer.ln1.sqrtKnots.length + layer.ln2.sqrtKnots.length +
            dFF * layer.ffn.actKnots.length) +
  layer.attnBuilder.knotCount

/-- Closed-form total node count `|V|` of `compileFullTransformerStackToMultiDAG20 spec`. -/
def expectedStackNodeCount20 (spec : FullTransformerStackSpec20) : Nat :=
  (spec.embedding.numInputs + spec.seqLen * spec.dModel) +
  listSumNat (spec.layers.map (expectedLayerNodeCount20 spec.seqLen spec.dModel spec.dFF)) +
  (3 * spec.dModel + 2) +
  spec.readout.rows.length

/-- Closed-form total parent edge count `|E|` of `compileFullTransformerStackToMultiDAG20 spec`. -/
def expectedStackEdgeCount20 (spec : FullTransformerStackSpec20) : Nat :=
  (spec.seqLen * spec.dModel) * spec.embedding.numInputs +
  listSumNat (spec.layers.map (expectedLayerEdgeCount20 spec.seqLen spec.dModel spec.dFF)) +
  (spec.dModel * spec.dModel + 5 * spec.dModel + 1) +
  spec.readout.rows.length * spec.dModel

/-- Closed-form total PWL LUT knot count `K_LUT` of `compileFullTransformerStackToMultiDAG20 spec`. -/
def expectedStackKnotCount20 (spec : FullTransformerStackSpec20) : Nat :=
  listSumNat (spec.layers.map (expectedLayerKnotCount20 spec.seqLen spec.dFF)) +
  spec.finalLN.sqrtKnots.length

/-- Closed-form LUT byte footprint charged by `Spine19.dagArrayExecCost19 accBits`. -/
def expectedStackLutBytes20 (accBits : Nat) (spec : FullTransformerStackSpec20) : Nat :=
  let bw := if accBits = 0 then 1 else accBits
  let wordBytes := bw / 8 + 1
  2 * expectedStackKnotCount20 spec * wordBytes

/-- Widened multi-precision accumulator bitwidth covering BOTH `affineDot`/`elemMul` products
    (`dotAccBits19 bw fanBits = 2*bw + fanBits + 1`) AND squared LayerNorm variance radicands
    (`layerNormAccBits19 bw kBits = bw + 2*kBits + 2`) across the entire compiled stack. -/
def stackAccBits20 (bw fanBits kBits : Nat) : Nat :=
  let dAcc := dotAccBits19 bw fanBits
  let lnAcc := layerNormAccBits19 bw kBits
  if dAcc ≤ lnAcc then lnAcc else dAcc

private theorem pow2_pos20 (n : Nat) : 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

private theorem nat_le_pow2_20 (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have hPos : 1 ≤ 2 ^ k := pow2_pos20 k
    rw [Nat.pow_succ]
    omega

private theorem natCast_le_of_le20 {a b : Nat} (h : a ≤ b) : (a : Int) ≤ (b : Int) := by
  omega

private theorem natCast_lt_of_lt20 {a b : Nat} (h : a < b) : (a : Int) < (b : Int) := by
  omega

private theorem natCast_add20 (a b : Nat) : ((a + b : Nat) : Int) = (a : Int) + (b : Int) := by
  omega

private theorem compileTransformerLayer20_wf_and_counts
    (numInputs seqLen dModel dFF baseIdx : Nat) (curTokNodes : List Nat)
    (layer : TransformerLayerSpec20)
    (hValid : ValidTransformerLayerSpec20 numInputs seqLen dModel dFF layer)
    (hCurLen : curTokNodes.length = seqLen * dModel)
    (hCurLt : ∀ p ∈ curTokNodes, p < baseIdx) :
    let res := compileTransformerLayer20 seqLen dModel baseIdx curTokNodes layer
    wellFormedDAGFrom19 numInputs baseIdx res.1 = true ∧
    res.1.length = expectedLayerNodeCount20 seqLen dModel dFF layer ∧
    GroupD19.totalParentEdges19 res.1 = expectedLayerEdgeCount20 seqLen dModel dFF layer ∧
    GroupD19.totalKnots19 res.1 = expectedLayerKnotCount20 seqLen dFF layer ∧
    res.2.length = seqLen * dModel ∧
    (∀ q ∈ res.2, q < baseIdx + res.1.length) := by
  obtain ⟨hLn1, hRope, hAttn, hLn2, hFFN, hDIn, hDFF, hDOut, _, _, _, hRopeBoxPos⟩ := hValid
  dsimp only
  have hEpsCap1 : layer.ln1.epsFloor ≤ 2 ^ (layer.ln1.epsFloor + 0) := by
    have h0 : layer.ln1.epsFloor + 0 = layer.ln1.epsFloor := by omega
    rw [h0]
    exact nat_le_pow2_20 layer.ln1.epsFloor
  have hEpsCap2 : layer.ln2.epsFloor ≤ 2 ^ (layer.ln2.epsFloor + 0) := by
    have h0 : layer.ln2.epsFloor + 0 = layer.ln2.epsFloor := by omega
    rw [h0]
    exact nat_le_pow2_20 layer.ln2.epsFloor
  let rLn1 := compileSeqLayerNorm20 baseIdx seqLen dModel curTokNodes layer.ln1
  have p1 := seqLayerNorm_fastBinarySqrt_bridge20 numInputs baseIdx seqLen dModel
    layer.ln1.epsFloor 0 curTokNodes layer.ln1 [] hLn1 hCurLen hCurLt
    (by simp) (fun _ h => by cases h) hEpsCap1
  dsimp only at p1
  let b1 := baseIdx + rLn1.1.length
  let rRope := compileSeqRoPE20 b1 seqLen dModel rLn1.2 layer.rope
  have p2 := compileSeqRoPE20_wellFormed_and_perturbation numInputs b1 seqLen dModel
    rLn1.2 layer.rope hRope p1.2.2.2.2.1 p1.2.2.2.2.2.1
    0 0 0 0 0 0 0 0 0 (Int.le_refl 0)
    (by simp; exact hRopeBoxPos) (by simp; exact hRopeBoxPos)
    (by simp; exact hRope.2.1) (by simp; exact hRope.2.1)
    (by simp) (by simp)
  dsimp only at p2
  let b2 := b1 + rRope.1.length
  let rAttn := layer.attnBuilder.compileAt b2 rRope.2
  have p3 := hAttn.2.2 b2 rRope.2 p2.2.2.2.2.1 p2.2.2.2.2.2.1
  dsimp only at p3
  let b3 := b2 + rAttn.1.length
  let rRes1 := compileResidualAddVec20 b3 layer.res1SkipBox layer.res1AttnBox curTokNodes rAttn.2
  have hCurLtB3 : ∀ p ∈ curTokNodes, p < b3 := by
    intro p hp
    have h0 := hCurLt p hp
    change p < baseIdx + rLn1.1.length + rRope.1.length + rAttn.1.length
    omega
  have p4 := compileResidualAddVec20_wf_edges_knots numInputs b3 (seqLen * dModel)
    layer.res1SkipBox layer.res1AttnBox curTokNodes rAttn.2
    hCurLen p3.2.2.2.2.1 hCurLtB3 p3.2.2.2.2.2
  dsimp only at p4
  let b4 := b3 + rRes1.1.length
  let rLn2 := compileSeqLayerNorm20 b4 seqLen dModel rRes1.2 layer.ln2
  have p5 := seqLayerNorm_fastBinarySqrt_bridge20 numInputs b4 seqLen dModel
    layer.ln2.epsFloor 0 rRes1.2 layer.ln2 [] hLn2 p4.2.2.2.2.1 p4.2.2.2.2.2
    (by simp) (fun _ h => by cases h) hEpsCap2
  dsimp only at p5
  let b5 := b4 + rLn2.1.length
  let rFFN := compileSeqSwiGLUFFN20 b5 seqLen dModel rLn2.2 layer.ffn
  have p6 := compileSeqSwiGLUFFN20_wf_edges_knots numInputs b5 seqLen dModel
    rLn2.2 layer.ffn hFFN hDIn hDOut p5.2.2.2.2.1 p5.2.2.2.2.2.1
  dsimp only at p6
  let b6 := b5 + rFFN.1.length
  let rRes2 := compileResidualAddVec20 b6 layer.res2SkipBox layer.res2FFNBox rRes1.2 rFFN.2
  have hRes1LtB6 : ∀ p ∈ rRes1.2, p < b6 := by
    intro p hp
    have h0 := p4.2.2.2.2.2 p hp
    change p < b3 + rRes1.1.length + rLn2.1.length + rFFN.1.length
    change p < b3 + rRes1.1.length at h0
    omega
  have p7 := compileResidualAddVec20_wf_edges_knots numInputs b6 (seqLen * dModel)
    layer.res2SkipBox layer.res2FFNBox rRes1.2 rFFN.2
    p4.2.2.2.2.1 p6.2.2.2.2.1 hRes1LtB6 p6.2.2.2.2.2
  dsimp only at p7
  unfold compileTransformerLayer20
  dsimp only
  rw [wellFormedDAGFrom19_append20, wellFormedDAGFrom19_append20,
      wellFormedDAGFrom19_append20, wellFormedDAGFrom19_append20,
      wellFormedDAGFrom19_append20, wellFormedDAGFrom19_append20]
  simp only [length_append20]
  have hOff2 : baseIdx + (rLn1.1.length + rRope.1.length) = b2 := by
    change _ = baseIdx + rLn1.1.length + rRope.1.length; omega
  have hOff3 : baseIdx + (rLn1.1.length + rRope.1.length + rAttn.1.length) = b3 := by
    change _ = baseIdx + rLn1.1.length + rRope.1.length + rAttn.1.length; omega
  have hOff4 : baseIdx + (rLn1.1.length + rRope.1.length + rAttn.1.length + rRes1.1.length) = b4 := by
    change _ = baseIdx + rLn1.1.length + rRope.1.length + rAttn.1.length + rRes1.1.length; omega
  have hOff5 : baseIdx + (rLn1.1.length + rRope.1.length + rAttn.1.length +
      rRes1.1.length + rLn2.1.length) = b5 := by
    change _ = baseIdx + rLn1.1.length + rRope.1.length + rAttn.1.length +
      rRes1.1.length + rLn2.1.length; omega
  have hOff6 : baseIdx + (rLn1.1.length + rRope.1.length + rAttn.1.length +
      rRes1.1.length + rLn2.1.length + rFFN.1.length) = b6 := by
    change _ = baseIdx + rLn1.1.length + rRope.1.length + rAttn.1.length +
      rRes1.1.length + rLn2.1.length + rFFN.1.length; omega
  have hWfAll :
      (wellFormedDAGFrom19 numInputs baseIdx rLn1.1 &&
       wellFormedDAGFrom19 numInputs b1 rRope.1 &&
       wellFormedDAGFrom19 numInputs b2 rAttn.1 &&
       wellFormedDAGFrom19 numInputs b3 rRes1.1 &&
       wellFormedDAGFrom19 numInputs b4 rLn2.1 &&
       wellFormedDAGFrom19 numInputs b5 rFFN.1 &&
       wellFormedDAGFrom19 numInputs b6 rRes2.1) = true := by
    rw [p1.1, p2.1, p3.1, p4.1, p5.1, p6.1, p7.1]
    rfl
  rw [hOff2, hOff3, hOff4, hOff5, hOff6]
  have hLenTotal :
      (rLn1.1 ++ rRope.1 ++ rAttn.1 ++ rRes1.1 ++ rLn2.1 ++ rFFN.1 ++ rRes2.1).length =
        expectedLayerNodeCount20 seqLen dModel dFF layer := by
    repeat rw [length_append20]
    rw [p1.2.1, p2.2.1, p3.2.1, p4.2.1, p5.2.1, p6.2.1, p7.2.1, hDFF]
    unfold expectedLayerNodeCount20
    have hSumD : seqLen * (10 * dModel + 4 * dFF + 4) =
        seqLen * (3 * dModel + 2) + seqLen * dModel + seqLen * dModel +
        seqLen * (3 * dModel + 2) + seqLen * (4 * dFF + dModel) + seqLen * dModel := by
      have hInner : 10 * dModel + 4 * dFF + 4 =
          (3 * dModel + 2) + dModel + dModel + (3 * dModel + 2) + (4 * dFF + dModel) + dModel := by
        omega
      rw [hInner]
      repeat rw [Nat.mul_add]
    omega
  have hEdgesTotal :
      GroupD19.totalParentEdges19
        (rLn1.1 ++ rRope.1 ++ rAttn.1 ++ rRes1.1 ++ rLn2.1 ++ rFFN.1 ++ rRes2.1) =
        expectedLayerEdgeCount20 seqLen dModel dFF layer := by
    repeat rw [totalParentEdges19_append20]
    rw [p1.2.2.1, p2.2.2.1, p3.2.2.1, p4.2.2.1, p5.2.2.1, p6.2.2.1, p7.2.2.1, hDFF]
    unfold expectedLayerEdgeCount20
    omega
  have hKnotsTotal :
      GroupD19.totalKnots19
        (rLn1.1 ++ rRope.1 ++ rAttn.1 ++ rRes1.1 ++ rLn2.1 ++ rFFN.1 ++ rRes2.1) =
        expectedLayerKnotCount20 seqLen dFF layer := by
    repeat rw [totalKnots19_append20]
    rw [p1.2.2.2.1, p2.2.2.2.1, p3.2.2.2.1, p4.2.2.2.1, p5.2.2.2.1, p6.2.2.2.1, p7.2.2.2.1, hDFF]
    unfold expectedLayerKnotCount20
    rw [Nat.mul_add, Nat.mul_add]
    omega
  simp only [length_append20] at hLenTotal
  refine ⟨hWfAll, hLenTotal, hEdgesTotal, hKnotsTotal, p7.2.2.2.2.1, ?_⟩
  intro q hq
  have h7 := p7.2.2.2.2.2 q hq
  change q < baseIdx + rLn1.1.length + rRope.1.length + rAttn.1.length +
    rRes1.1.length + rLn2.1.length + rFFN.1.length + rRes2.1.length at h7
  change q < baseIdx + (rLn1.1.length + rRope.1.length + rAttn.1.length +
    rRes1.1.length + rLn2.1.length + rFFN.1.length + rRes2.1.length)
  omega

private theorem compileTransformerLayersLoop20_wf_and_counts
    (numInputs seqLen dModel dFF : Nat) :
    ∀ (layers : List TransformerLayerSpec20) (curBase : Nat) (curTokNodes : List Nat),
      (∀ l ∈ layers, ValidTransformerLayerSpec20 numInputs seqLen dModel dFF l) →
      curTokNodes.length = seqLen * dModel →
      (∀ p ∈ curTokNodes, p < curBase) →
      let res := compileTransformerLayersLoop20 seqLen dModel curBase curTokNodes layers
      wellFormedDAGFrom19 numInputs curBase res.1 = true ∧
      res.1.length = listSumNat (layers.map (expectedLayerNodeCount20 seqLen dModel dFF)) ∧
      GroupD19.totalParentEdges19 res.1 =
        listSumNat (layers.map (expectedLayerEdgeCount20 seqLen dModel dFF)) ∧
      GroupD19.totalKnots19 res.1 =
        listSumNat (layers.map (expectedLayerKnotCount20 seqLen dFF)) ∧
      res.2.length = seqLen * dModel ∧
      (∀ q ∈ res.2, q < curBase + res.1.length) := by
  intro layers
  induction layers with
  | nil =>
    intro curBase curTokNodes _ hLen hLt
    dsimp only [compileTransformerLayersLoop20]
    refine ⟨rfl, rfl, rfl, rfl, hLen, ?_⟩
    intro q hq
    have hqLt := hLt q hq
    change q < curBase + 0
    omega
  | cons layer rest ih =>
    intro curBase curTokNodes hAllValid hLen hLt
    have hHead := compileTransformerLayer20_wf_and_counts numInputs seqLen dModel dFF
      curBase curTokNodes layer (hAllValid layer List.mem_cons_self) hLen hLt
    dsimp only at hHead
    let rLayer := compileTransformerLayer20 seqLen dModel curBase curTokNodes layer
    have hTail := ih (curBase + rLayer.1.length) rLayer.2
      (fun l hl => hAllValid l (List.mem_cons_of_mem layer hl))
      hHead.2.2.2.2.1 hHead.2.2.2.2.2
    dsimp only at hTail ⊢
    simp only [compileTransformerLayersLoop20, List.map_cons, listSumNat_cons]
    rw [wellFormedDAGFrom19_append20, length_append20,
      totalParentEdges19_append20, totalKnots19_append20]
    rw [hHead.1, hTail.1, hTail.2.1, hHead.2.2.1, hTail.2.2.1,
        hHead.2.2.2.1, hTail.2.2.2.1]
    refine ⟨rfl, ?_, rfl, rfl, hTail.2.2.2.2.1, ?_⟩
    · rw [hHead.2.1]
    intro q hq
    have hq2 := hTail.2.2.2.2.2 q hq
    rw [hTail.2.1, Nat.add_assoc] at hq2
    exact hq2

/-- **Full-Stack Compiled Transformer Well-Formedness, Topological Order & Closed-Form Complexity
    Theorem (`compiledStackIsWellFormedDAG20`)**:
    For every valid white-box `FullTransformerStackSpec20`, `compileFullTransformerStackToMultiDAG20`
    produces a `MultiDAG19` satisfying `WellFormedDAG19 = true`, `IsTopologicalDAG19 = true`,
    exact closed-form node/edge/knot/LUT-byte counts, and unified widened accumulator width
    `stackAccBits20 bw fanBits kBits` dominating both `dotAccBits19` and `layerNormAccBits19`. -/
theorem compiledStackIsWellFormedDAG20
    (spec : FullTransformerStackSpec20)
    (bw fanBits kBits : Nat)
    (hValid : ValidFullTransformerStackSpec20 spec) :
    let res := compileFullTransformerStackToMultiDAG20 spec
    let accBits := stackAccBits20 bw fanBits kBits
    WellFormedDAG19 spec.embedding.numInputs res.1 = true ∧
    IsTopologicalDAG19 res.1 = true ∧
    res.1.length = expectedStackNodeCount20 spec ∧
    GroupD19.totalParentEdges19 res.1 = expectedStackEdgeCount20 spec ∧
    GroupD19.totalKnots19 res.1 = expectedStackKnotCount20 spec ∧
    (dagArrayExecCost19 accBits res.1).lutBytes = expectedStackLutBytes20 accBits spec ∧
    bw < accBits ∧
    dotAccBits19 bw fanBits ≤ accBits ∧
    layerNormAccBits19 bw kBits ≤ accBits ∧
    res.2.length = spec.readout.rows.length ∧
    (∀ idx ∈ res.2, idx < res.1.length) := by
  obtain ⟨_, _, hPoolLt, hEmbSeq, hEmbD, hEmbValid,
    hLayersValid, hFinalLNValid, hReadoutValid⟩ := hValid
  dsimp only
  let numIn := spec.embedding.numInputs
  have pEmb := compileEmbeddingStage20_wellFormed_and_complexity spec.embedding hEmbValid
  dsimp only at pEmb
  rw [hEmbSeq, hEmbD] at pEmb
  let rEmb := compileEmbeddingStage20 spec.embedding
  let bLayers := rEmb.1.length
  have pLayers := compileTransformerLayersLoop20_wf_and_counts
    numIn spec.seqLen spec.dModel spec.dFF spec.layers bLayers rEmb.2
    hLayersValid pEmb.2.2.2.2.1 pEmb.2.2.2.2.2
  dsimp only at pLayers
  let rLayers := compileTransformerLayersLoop20 spec.seqLen spec.dModel bLayers rEmb.2 spec.layers
  let bFinalLN := bLayers + rLayers.1.length
  obtain ⟨hPoolLen, hPoolMem⟩ :=
    sliceTokenChunk20_length_and_mem spec.seqLen spec.dModel spec.poolTokenIdx
      rLayers.2 pLayers.2.2.2.2.1 hPoolLt
  let poolParents := sliceTokenChunk20 spec.dModel spec.poolTokenIdx rLayers.2
  have pFinalLN := compileFullLayerNormNodes19_wf_edges_knots20 numIn bFinalLN
    poolParents spec.finalLN hFinalLNValid
    (fun p hp => pLayers.2.2.2.2.2 p (hPoolMem p hp))
  dsimp only at pFinalLN
  rw [hPoolLen] at pFinalLN
  let finalLnNodes := compileFullLayerNormNodes19 bFinalLN poolParents
    spec.finalLN.inBox spec.finalLN.centeredBox spec.finalLN.sqBox
    spec.finalLN.varBox spec.finalLN.sigmaBox
    spec.finalLN.scaleDiv spec.finalLN.epsFloor spec.finalLN.gamma spec.finalLN.beta
    spec.finalLN.sqrtKnots spec.finalLN.sqrtDef spec.finalLN.normDef
  let finalLnOutIds := rangeFrom19 (bFinalLN + 2 * spec.dModel + 2) spec.dModel
  let bHead := bFinalLN + finalLnNodes.length
  let rHead := compileLegalReadoutHead20 bHead spec.dModel finalLnOutIds spec.readout
  obtain ⟨hHeadScale, _, hHeadRowW⟩ := hReadoutValid
  have hHeadWf : wellFormedDAGFrom19 numIn bHead rHead.1 = true := by
    apply wellFormedDAGFrom19_list_map20 numIn _ spec.readout.rows bHead
    intro r hr v hv
    have hrW := hHeadRowW r hr
    simp only [WellFormedNode19, WellFormedOpArity19, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq, List.length_replicate, finalLnOutIds, rangeFrom19_length]
    refine ⟨⟨⟨?_, by trivial⟩, hrW⟩, ⟨hHeadScale, hrW.symm⟩⟩
    intro p hp
    have hpLt := pFinalLN.2.2.2.2.2 p hp
    change p < bHead at hpLt
    omega
  have hHeadLen : rHead.1.length = spec.readout.rows.length := by
    unfold rHead compileLegalReadoutHead20
    dsimp only
    rw [List.length_map]
  have hHeadEdges : GroupD19.totalParentEdges19 rHead.1 =
      spec.readout.rows.length * spec.dModel := by
    unfold rHead compileLegalReadoutHead20 GroupD19.totalParentEdges19
    dsimp only
    rw [map_map20]
    change listSumNat (spec.readout.rows.map
      (fun _ => (rangeFrom19 (bFinalLN + 2 * spec.dModel + 2) spec.dModel).length)) =
      spec.readout.rows.length * spec.dModel
    simp only [rangeFrom19_length]
    rw [listSumNat_map_const20]
  have hHeadKnots : GroupD19.totalKnots19 rHead.1 = 0 := by
    unfold rHead compileLegalReadoutHead20 GroupD19.totalKnots19
    dsimp only
    rw [map_map20]
    change listSumNat (spec.readout.rows.map (fun _ => 0)) = 0
    rw [listSumNat_map_const20, Nat.mul_zero]
  have hFullWf :
      WellFormedDAG19 numIn (rEmb.1 ++ rLayers.1 ++ finalLnNodes ++ rHead.1) = true := by
    unfold WellFormedDAG19
    rw [wellFormedDAGFrom19_append20, wellFormedDAGFrom19_append20,
      wellFormedDAGFrom19_append20]
    simp only [length_append20]
    have hZ1 : 0 + rEmb.1.length = bLayers := by change _ = rEmb.1.length; omega
    have hZ2 : 0 + (rEmb.1.length + rLayers.1.length) = bFinalLN := by
      change _ = rEmb.1.length + rLayers.1.length; omega
    have hZ3 : 0 + (rEmb.1.length + rLayers.1.length + finalLnNodes.length) = bHead := by
      change _ = rEmb.1.length + rLayers.1.length + finalLnNodes.length; omega
    rw [hZ1, hZ2, hZ3]
    change (WellFormedDAG19 numIn rEmb.1 &&
      wellFormedDAGFrom19 numIn bLayers rLayers.1 &&
      wellFormedDAGFrom19 numIn bFinalLN finalLnNodes &&
      wellFormedDAGFrom19 numIn bHead rHead.1) = true
    rw [pEmb.1, pLayers.1, pFinalLN.1, hHeadWf]
    rfl
  have hTopo : IsTopologicalDAG19 (rEmb.1 ++ rLayers.1 ++ finalLnNodes ++ rHead.1) = true :=
    wellFormedDAG19_implies_topological numIn _ hFullWf
  have hFullLen :
      (rEmb.1 ++ rLayers.1 ++ finalLnNodes ++ rHead.1).length =
        expectedStackNodeCount20 spec := by
    repeat rw [length_append20]
    rw [pEmb.2.1, pLayers.2.1, pFinalLN.2.1, hHeadLen]
    rfl
  have hFullEdges :
      GroupD19.totalParentEdges19 (rEmb.1 ++ rLayers.1 ++ finalLnNodes ++ rHead.1) =
        expectedStackEdgeCount20 spec := by
    repeat rw [totalParentEdges19_append20]
    rw [pEmb.2.2.1, pLayers.2.2.1, pFinalLN.2.2.1, hHeadEdges]
    rfl
  have hFullKnots :
      GroupD19.totalKnots19 (rEmb.1 ++ rLayers.1 ++ finalLnNodes ++ rHead.1) =
        expectedStackKnotCount20 spec := by
    repeat rw [totalKnots19_append20]
    rw [pEmb.2.2.2.1, pLayers.2.2.2.1, pFinalLN.2.2.2.1, hHeadKnots]
    unfold expectedStackKnotCount20
    omega
  have hLut :
      (dagArrayExecCost19 (stackAccBits20 bw fanBits kBits)
        (rEmb.1 ++ rLayers.1 ++ finalLnNodes ++ rHead.1)).lutBytes =
        expectedStackLutBytes20 (stackAccBits20 bw fanBits kBits) spec := by
    rw [dagArrayExecCost19_lutBytes_eq20, hFullKnots]
    rfl
  have hAccBounds :
      bw < stackAccBits20 bw fanBits kBits ∧
      dotAccBits19 bw fanBits ≤ stackAccBits20 bw fanBits kBits ∧
      layerNormAccBits19 bw kBits ≤ stackAccBits20 bw fanBits kBits := by
    unfold stackAccBits20 dotAccBits19 layerNormAccBits19
    dsimp only
    split <;> omega
  unfold compileFullTransformerStackToMultiDAG20
  dsimp only
  refine ⟨hFullWf, hTopo, hFullLen, hFullEdges, hFullKnots, hLut,
    hAccBounds.1, hAccBounds.2.1, hAccBounds.2.2, rangeFrom19_length _ _, ?_⟩
  intro idx hIdx
  have hb := mem_rangeFrom19_bounds20 spec.readout.rows.length bHead idx hIdx
  have hLenSum :
      (rEmb.1 ++ rLayers.1 ++ finalLnNodes ++ rHead.1).length =
        bHead + spec.readout.rows.length := by
    repeat rw [length_append20]
    rw [hHeadLen]
  rw [hLenSum]
  omega

/-! ## 5. Cross-Layer & Cross-Token Coupled Error Propagation to Legal Task Margin -/

/-- Maximum `|c| + |s|` across a single token's RoPE trigonometric table. -/
def maxTrigListL120 : List (Int × Int) → Int
  | [] => 0
  | (c, s) :: rest =>
    let cur := iabs c + iabs s
    let tl := maxTrigListL120 rest
    if tl ≤ cur then cur else tl

/-- Maximum `|c| + |s|` across all `seqLen` tokens of a `RoPELayerSpec20`. -/
def maxRoPEPairL120 (rope : RoPELayerSpec20) : Int :=
  let rec loop : List (List (Int × Int)) → Int
    | [] => 0
    | tbl :: rest =>
      let cur := maxTrigListL120 tbl
      let tl := loop rest
      if tl ≤ cur then cur else tl
  loop rope.tokenTrigTables

/-- Closed-form white-box coupled `(Lambda_l, delta_l)` extractor for Transformer layer `l`
    (zero black-box `epsUnreal` parameter: derived strictly from layer `l`'s LayerNorm, RoPE,
    Attention, Residual, and SwiGLU/GeLU FFN parameters and box magnitudes). -/
def computeLayerGainAndDefect20 (layer : TransformerLayerSpec20) (eCap : Int) : Int × Int :=
  let ropeBoxMag := if 0 ≤ layer.rope.inBox.mag then layer.rope.inBox.mag else 0
  let epsTrigPos := if 0 ≤ layer.rope.epsTrig then layer.rope.epsTrig else 0
  let lamRope := Interval.up (maxRoPEPairL120 layer.rope) (effScale19 layer.rope.ropeScaleDiv)
  let delRope := Interval.up (2 * epsTrigPos * ropeBoxMag) (effScale19 layer.rope.ropeScaleDiv)
  let ln1Lam := if 0 ≤ layer.ln1.gainLambda then layer.ln1.gainLambda else 0
  let ln1Del := if 0 ≤ layer.ln1.localDelta then layer.ln1.localDelta else 0
  let attnLam := if 0 ≤ layer.attnBuilder.gainLambda then layer.attnBuilder.gainLambda else 0
  let attnDel := if 0 ≤ layer.attnBuilder.localDelta then layer.attnBuilder.localDelta else 0
  let lamSub1 := 1 + attnLam * (lamRope * ln1Lam)
  let delSub1 := attnLam * (lamRope * ln1Del + delRope) + attnDel
  let ln2Lam := if 0 ≤ layer.ln2.gainLambda then layer.ln2.gainLambda else 0
  let ln2Del := if 0 ≤ layer.ln2.localDelta then layer.ln2.localDelta else 0
  let ffnEta := if 0 ≤ layer.ffnEtaAct then layer.ffnEtaAct else 0
  let lamFFN := swiGLUFFNGainLambda20 layer.ffn eCap
  let delFFN := swiGLUFFNLocalDelta20 layer.ffn eCap ffnEta 0 0 0
  let lamSub2 := 1 + lamFFN * ln2Lam
  let delSub2 := lamFFN * ln2Del + delFFN
  (lamSub2 * lamSub1, lamSub2 * delSub1 + delSub2)

/-- Coupled `L`-layer error recurrence `E_{l+1} = Lambda_l * E_l + delta_l`. -/
def propagateCrossLayerErrors20 (eCur : Int) : List (Int × Int) → Int
  | [] => eCur
  | (lam, del) :: rest => propagateCrossLayerErrors20 (lam * eCur + del) rest

/-- **White-Box Computable End-to-End Stack Output Head Error Bound (`computeStackTotalError20`)**:
    Computes the closed-form maximum score deviation across all active legal task readout heads
    $a \in U_{\mathrm{law}}$ directly from front quantization bound `eFront`, Stage-A embedding,
    `L` coupled cross-token/cross-layer recurrences, final LayerNorm, and readout slice $W_{U_{\mathrm{law}}}$. -/
def computeStackTotalError20 (spec : FullTransformerStackSpec20) (eFront eCap : Int) : Int :=
  let eFrontPos := if 0 ≤ eFront then eFront else 0
  let e0 := Interval.up (maxAffineRowL120 spec.embedding.rows * eFrontPos)
    (effScale19 spec.embedding.embScaleDiv)
  let layerBounds := spec.layers.map (fun l => computeLayerGainAndDefect20 l eCap)
  let eHiddenL := propagateCrossLayerErrors20 e0 layerBounds
  let finLam := if 0 ≤ spec.finalLN.gainLambda then spec.finalLN.gainLambda else 0
  let finDel := if 0 ≤ spec.finalLN.localDelta then spec.finalLN.localDelta else 0
  let eFinalLN := finLam * eHiddenL + finDel
  Interval.up (maxAffineRowL120 spec.readout.rows * eFinalLN)
    (effScale19 spec.readout.headScaleDiv)

/-- Inductive cross-layer / cross-token error coupling trace `e_{l+1} ≤ Lambda_l * e_l + delta_l`. -/
inductive CrossLayerCoupledTrace20 : Int → List (Int × Int) → Int → Prop where
  | nil (e : Int) : CrossLayerCoupledTrace20 e [] e
  | step {eCur eNext eEnd lam del : Int} {rest : List (Int × Int)} :
      0 ≤ lam →
      0 ≤ del →
      eNext ≤ lam * eCur + del →
      CrossLayerCoupledTrace20 eNext rest eEnd →
      CrossLayerCoupledTrace20 eCur ((lam, del) :: rest) eEnd

private theorem propagateCrossLayerErrors20_mono
    (pairs : List (Int × Int))
    (hNonneg : ∀ p ∈ pairs, 0 ≤ p.1 ∧ 0 ≤ p.2) :
    ∀ {a b : Int}, a ≤ b →
      propagateCrossLayerErrors20 a pairs ≤ propagateCrossLayerErrors20 b pairs := by
  induction pairs with
  | nil =>
    intro a b hab
    exact hab
  | cons p rest ih =>
    obtain ⟨lam, del⟩ := p
    intro a b hab
    have hp := hNonneg (lam, del) List.mem_cons_self
    simp only [propagateCrossLayerErrors20]
    apply ih (fun q hq => hNonneg q (List.mem_cons_of_mem (lam, del) hq))
    have hm := Int.mul_le_mul_of_nonneg_left hab hp.1
    exact Int.add_le_add hm (Int.le_refl _)

private theorem crossLayerCoupledTrace20_sound
    {eInit eFinal : Int} {pairs : List (Int × Int)}
    (hTrace : CrossLayerCoupledTrace20 eInit pairs eFinal) :
    (∀ p ∈ pairs, 0 ≤ p.1 ∧ 0 ≤ p.2) ∧
    eFinal ≤ propagateCrossLayerErrors20 eInit pairs := by
  induction hTrace with
  | nil _ =>
    refine ⟨?_, Int.le_refl _⟩
    intro _ h
    cases h
  | @step eCur eNext eEnd lam del rest hLam hDel hStep _ ih =>
    refine ⟨?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hTl
      · exact ⟨hLam, hDel⟩
      · exact ih.1 q hTl
    · simp only [propagateCrossLayerErrors20]
      have hMono := propagateCrossLayerErrors20_mono rest ih.1 hStep
      exact Int.le_trans ih.2 hMono

private theorem argmaxMenu19_mem_and_max20 (score : Nat → Int) (best : Nat) (rest : List Nat) :
    Closure19.argmaxMenu19 score best rest ∈ best :: rest ∧
    ∀ v ∈ best :: rest, score v ≤ score (Closure19.argmaxMenu19 score best rest) := by
  induction rest generalizing best with
  | nil =>
    refine ⟨List.mem_cons_self, ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hNil
    · exact Int.le_refl _
    · cases hNil
  | cons a tl ih =>
    unfold Closure19.argmaxMenu19
    by_cases hLt : score best < score a
    · rw [if_pos hLt]
      obtain ⟨hMemA, hMaxA⟩ := ih a
      refine ⟨List.mem_cons_of_mem best hMemA, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hTail
      · have hAA := hMaxA a List.mem_cons_self
        omega
      · exact hMaxA v hTail
    · rw [if_neg hLt]
      obtain ⟨hMemB, hMaxB⟩ := ih best
      have hMemFull : Closure19.argmaxMenu19 score best tl ∈ best :: a :: tl := by
        rcases List.mem_cons.mp hMemB with hEq | hInTl
        · rw [hEq]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem best (List.mem_cons_of_mem a hInTl)
      refine ⟨hMemFull, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hTail
      · exact hMaxB v List.mem_cons_self
      · rcases List.mem_cons.mp hTail with rfl | hInTl
        · have hBB := hMaxB best List.mem_cons_self
          omega
        · exact hMaxB v (List.mem_cons_of_mem best hInTl)

/-- **Cross-Layer & Cross-Token Error Propagation to Legal Task Margin Theorem
    (`compiledStackCrossLayerErrorMeetsMargin20` — Zero Black-Box Residual Assumption!)**:
    When `(fullDAG, headNodeIds) := compileFullTransformerStackToMultiDAG20 spec` passes
    `evalMultiArrayChecked19 fullDAG inputs = some outArr`, the `L`-layer `S`-token hidden-state
    deviations follow the white-box recurrence `CrossLayerCoupledTrace20` produced by
    `computeLayerGainAndDefect20`, and the white-box computable total error bound
    `E_stack := computeStackTotalError20 spec eFront eCap` satisfies
    `2 * (E_stack + epsSrcToTask) < marginDelta`,
    then:
    1. Every active legal readout head `a < spec.readout.rows.length` deviates from the white-box
       teacher readout score by at most `E_stack` and from `muTrue` by at most `E_stack + epsSrcToTask`;
    2. `Closure19.argmaxMenu19` over `outArr`'s legal head scores is guaranteed to select an action
       in `viable` satisfying `GroupA19.SatisfiesTrueTask19 taskSpec initState (trOf chosen) = true`! -/
theorem compiledStackCrossLayerErrorMeetsMargin20
    {State Action Receipt : Type}
    (spec : FullTransformerStackSpec20)
    (inputs outArr : Array Int)
    (eFront eCap epsSrcToTask marginDelta : Int)
    (e0Actual eLActual : Int)
    (zFinalTrue : List Int)
    (muTrue : Nat → Int)
    (m0 : Nat) (mRest viable : List Nat)
    (taskSpec : GroupA19.TrueTaskSpec19 State Action Receipt)
    (initState : State) (trOf : Nat → List Action)
    (hValid : ValidFullTransformerStackSpec20 spec)
    (hChecked : evalMultiArrayChecked19
      (compileFullTransformerStackToMultiDAG20 spec).1 inputs = some outArr)
    (hEFrontPos : 0 ≤ eFront)
    (hELActualPos : 0 ≤ eLActual)
    (hE0Bound : e0Actual ≤
      Interval.up (maxAffineRowL120 spec.embedding.rows * eFront)
        (effScale19 spec.embedding.embScaleDiv))
    (hTrace : CrossLayerCoupledTrace20 e0Actual
      (spec.layers.map (fun l => computeLayerGainAndDefect20 l eCap)) eLActual)
    (hFinalLNClose :
      let rEmb := compileEmbeddingStage20 spec.embedding
      let rLayers := compileTransformerLayersLoop20 spec.seqLen spec.dModel
        rEmb.1.length rEmb.2 spec.layers
      let bFinalLN := rEmb.1.length + rLayers.1.length
      let finalLnOutIds := rangeFrom19 (bFinalLN + 2 * spec.dModel + 2) spec.dModel
      let zFinalHat := finalLnOutIds.map (fun q => (outArr.toList[q]?).getD 0)
      VecClose19 (spec.finalLN.gainLambda * eLActual + spec.finalLN.localDelta)
        zFinalTrue zFinalHat)
    (hMenuValid : ∀ a ∈ m0 :: mRest, a < spec.readout.rows.length)
    (hViableSub : ∀ a ∈ viable, a ∈ m0 :: mRest)
    (hSrcCalib : ∀ a ∈ m0 :: mRest,
      let r := (spec.readout.rows[a]?).getD (0, [])
      let muTeacherA := Delta.nearest (effScale19 spec.readout.headScaleDiv)
        (r.1 + dotInt r.2 zFinalTrue)
      iabs (muTeacherA - muTrue a) ≤ epsSrcToTask)
    (hTaskMargin : ∀ b ∈ m0 :: mRest, b ∉ viable →
      ∃ a ∈ viable, marginDelta ≤ muTrue a - muTrue b)
    (hMarginCert : 2 * (computeStackTotalError20 spec eFront eCap + epsSrcToTask) < marginDelta)
    (hViableSound : ∀ a ∈ viable,
      GroupA19.SatisfiesTrueTask19 taskSpec initState (trOf a) = true) :
    let comp := compileFullTransformerStackToMultiDAG20 spec
    let eStack := computeStackTotalError20 spec eFront eCap
    let hatScore : Nat → Int := fun a =>
      let nodeIdx := (comp.2[a]?).getD 0
      (outArr.toList[nodeIdx]?).getD 0
    let muTeacher : Nat → Int := fun a =>
      let r := (spec.readout.rows[a]?).getD (0, [])
      Delta.nearest (effScale19 spec.readout.headScaleDiv) (r.1 + dotInt r.2 zFinalTrue)
    let chosen := Closure19.argmaxMenu19 hatScore m0 mRest
    (∀ a, a < spec.readout.rows.length → iabs (hatScore a - muTeacher a) ≤ eStack) ∧
    (∀ a ∈ m0 :: mRest, iabs (hatScore a - muTrue a) ≤ eStack + epsSrcToTask) ∧
    chosen ∈ viable ∧
    GroupA19.SatisfiesTrueTask19 taskSpec initState (trOf chosen) = true := by
  dsimp only at hFinalLNClose ⊢
  obtain ⟨_, _, hOutEqArr⟩ := evalMultiArrayChecked19_sound hChecked
  rw [evalMultiArray19_toList_eq] at hOutEqArr
  let rEmb := compileEmbeddingStage20 spec.embedding
  let rLayers := compileTransformerLayersLoop20 spec.seqLen spec.dModel
    rEmb.1.length rEmb.2 spec.layers
  let bFinalLN := rEmb.1.length + rLayers.1.length
  let poolParents := sliceTokenChunk20 spec.dModel spec.poolTokenIdx rLayers.2
  let finalLnNodes := compileFullLayerNormNodes19 bFinalLN poolParents
    spec.finalLN.inBox spec.finalLN.centeredBox spec.finalLN.sqBox
    spec.finalLN.varBox spec.finalLN.sigmaBox
    spec.finalLN.scaleDiv spec.finalLN.epsFloor spec.finalLN.gamma spec.finalLN.beta
    spec.finalLN.sqrtKnots spec.finalLN.sqrtDef spec.finalLN.normDef
  let finalLnOutIds := rangeFrom19 (bFinalLN + 2 * spec.dModel + 2) spec.dModel
  let bHead := bFinalLN + finalLnNodes.length
  let rHead := compileLegalReadoutHead20 bHead spec.dModel finalLnOutIds spec.readout
  let preHeadDAG := rEmb.1 ++ rLayers.1 ++ finalLnNodes
  have hPreHeadLen : preHeadDAG.length = bHead := by
    change (rEmb.1 ++ rLayers.1 ++ finalLnNodes).length =
      rEmb.1.length + rLayers.1.length + finalLnNodes.length
    rw [length_append20, length_append20]
  let accPre := evalMultiLoop19 inputs.toList preHeadDAG []
  have hAccPreLen : accPre.length = bHead := by
    change (evalMultiLoop19 inputs.toList preHeadDAG []).length = bHead
    rw [evalMultiLoop19_length20, List.length_nil, Nat.zero_add, hPreHeadLen]
  have hFinalIdsLt : ∀ p ∈ finalLnOutIds, p < bHead := by
    intro p hp
    have hb := mem_rangeFrom19_bounds20 spec.dModel (bFinalLN + 2 * spec.dModel + 2) p hp
    have hFnLen : finalLnNodes.length = 3 * spec.dModel + 2 := by
      have hPl := (sliceTokenChunk20_length_and_mem spec.seqLen spec.dModel spec.poolTokenIdx
        rLayers.2
        (compileTransformerLayersLoop20_wf_and_counts spec.embedding.numInputs
          spec.seqLen spec.dModel spec.dFF spec.layers rEmb.1.length rEmb.2 hValid.2.2.2.2.2.2.1
          (by
            have pe := compileEmbeddingStage20_wellFormed_and_complexity spec.embedding
              hValid.2.2.2.2.2.1
            dsimp only at pe
            rw [hValid.2.2.2.1, hValid.2.2.2.2.1] at pe
            exact pe.2.2.2.2.1)
          (compileEmbeddingStage20_wellFormed_and_complexity spec.embedding
            hValid.2.2.2.2.2.1).2.2.2.2.2).2.2.2.2.1
        hValid.2.2.1).1
      have hL := compileFullLayerNormNodes19_length bFinalLN poolParents
        spec.finalLN.inBox spec.finalLN.centeredBox spec.finalLN.sqBox
        spec.finalLN.varBox spec.finalLN.sigmaBox
        spec.finalLN.scaleDiv spec.finalLN.epsFloor spec.finalLN.gamma spec.finalLN.beta
        spec.finalLN.sqrtKnots spec.finalLN.sqrtDef spec.finalLN.normDef
      rw [hPl] at hL
      exact hL
    change p < bFinalLN + finalLnNodes.length
    omega
  -- Evaluate readout head nodes on top of `accPre`
  have hHeadEval :
      evalMulti19 (compileFullTransformerStackToMultiDAG20 spec).1 inputs.toList =
        accPre ++ spec.readout.rows.map (fun r =>
          Delta.nearest (effScale19 spec.readout.headScaleDiv)
            (r.1 + dotInt r.2 (finalLnOutIds.map (fun p => (accPre[p]?).getD 0)))) := by
    unfold evalMulti19 compileFullTransformerStackToMultiDAG20
    dsimp only
    change evalMultiLoop19 inputs.toList (preHeadDAG ++ rHead.1) [] = _
    rw [evalMultiLoop19_append20]
    have hBank :
        ∀ (rows : List (Int × List Int)) (acc : List Int),
          bHead ≤ acc.length →
          (finalLnOutIds.map (fun p => (acc[p]?).getD 0)) =
            (finalLnOutIds.map (fun p => (accPre[p]?).getD 0)) →
          evalMultiLoop19 inputs.toList
            (rows.map (fun r =>
              { parents := finalLnOutIds, op := .affineDot spec.readout.headScaleDiv r.1 r.2,
                domainBox := List.replicate spec.dModel spec.readout.inBox,
                localDef := 0, jacobian := r.2, hessian2 := 0 })) acc =
          acc ++ rows.map (fun r =>
            Delta.nearest (effScale19 spec.readout.headScaleDiv)
              (r.1 + dotInt r.2 (finalLnOutIds.map (fun p => (accPre[p]?).getD 0)))) := by
      intro rows
      induction rows with
      | nil =>
        intro acc _ _
        exact (List.append_nil acc).symm
      | cons r rest ih =>
        intro acc hBLe hEqMap
        simp only [List.map_cons, evalMultiLoop19_cons]
        let vCur := Delta.nearest (effScale19 spec.readout.headScaleDiv)
          (r.1 + dotInt r.2 (finalLnOutIds.map (fun p => (accPre[p]?).getD 0)))
        have hStep :
            evalMultiStep19 inputs.toList acc
              { parents := finalLnOutIds, op := .affineDot spec.readout.headScaleDiv r.1 r.2,
                domainBox := List.replicate spec.dModel spec.readout.inBox,
                localDef := 0, jacobian := r.2, hessian2 := 0 } = acc ++ [vCur] := by
          unfold evalMultiStep19 evalMultiOp19
          rw [hEqMap]
        rw [hStep]
        have hNextLe : bHead ≤ (acc ++ [vCur]).length := by
          rw [length_append20]; simp only [List.length_cons, List.length_nil]; omega
        have hNextMap :
            finalLnOutIds.map (fun p => ((acc ++ [vCur])[p]?).getD 0) =
              finalLnOutIds.map (fun p => (accPre[p]?).getD 0) := by
          rw [← hEqMap]
          have hPt : ∀ (ps : List Nat),
              (∀ p ∈ ps, p < acc.length) →
              ps.map (fun p => ((acc ++ [vCur])[p]?).getD 0) =
              ps.map (fun p => (acc[p]?).getD 0) := by
            intro ps
            induction ps with
            | nil => intro _; rfl
            | cons p tl ihp =>
              intro hpAll
              simp only [List.map_cons,
                getElem?_append_left20 acc [vCur] (hpAll p List.mem_cons_self)]
              rw [ihp (fun q hq => hpAll q (List.mem_cons_of_mem p hq))]
          exact hPt finalLnOutIds (fun p hp => Nat.lt_of_lt_of_le (hFinalIdsLt p hp) hBLe)
        rw [ih (acc ++ [vCur]) hNextLe hNextMap, List.append_assoc]
        rfl
    exact hBank spec.readout.rows accPre (by omega) rfl
  have hZFinalHatEq :
      finalLnOutIds.map (fun q => (outArr.toList[q]?).getD 0) =
        finalLnOutIds.map (fun q => (accPre[q]?).getD 0) := by
    rw [hOutEqArr, hHeadEval]
    have hPt : ∀ (ps : List Nat),
        (∀ p ∈ ps, p < accPre.length) →
        ps.map (fun p => ((accPre ++ spec.readout.rows.map (fun r =>
          Delta.nearest (effScale19 spec.readout.headScaleDiv)
            (r.1 + dotInt r.2 (finalLnOutIds.map (fun q => (accPre[q]?).getD 0)))))[p]?).getD 0) =
        ps.map (fun p => (accPre[p]?).getD 0) := by
      intro ps
      induction ps with
      | nil => intro _; rfl
      | cons p tl ihp =>
        intro hpAll
        simp only [List.map_cons,
          getElem?_append_left20 accPre _ (hpAll p List.mem_cons_self)]
        rw [ihp (fun q hq => hpAll q (List.mem_cons_of_mem p hq))]
    exact hPt finalLnOutIds (fun p hp => by rw [hAccPreLen]; exact hFinalIdsLt p hp)
  -- Error bound rollup from e0Actual -> eLActual -> eStack
  obtain ⟨hPairsNonneg, hTraceLe⟩ := crossLayerCoupledTrace20_sound hTrace
  have hMonoE0 := propagateCrossLayerErrors20_mono
    (spec.layers.map (fun l => computeLayerGainAndDefect20 l eCap)) hPairsNonneg hE0Bound
  have hEL_le :
      eLActual ≤ propagateCrossLayerErrors20
        (Interval.up (maxAffineRowL120 spec.embedding.rows * eFront)
          (effScale19 spec.embedding.embScaleDiv))
        (spec.layers.map (fun l => computeLayerGainAndDefect20 l eCap)) :=
    Int.le_trans hTraceLe hMonoE0
  have hFinLamPos : 0 ≤ spec.finalLN.gainLambda := hValid.2.2.2.2.2.2.2.1.2.2.1
  have hFinDelPos : 0 ≤ spec.finalLN.localDelta := hValid.2.2.2.2.2.2.2.1.2.2.2
  let eFinalActual := spec.finalLN.gainLambda * eLActual + spec.finalLN.localDelta
  have hEFinalActualPos : 0 ≤ eFinalActual := by
    have hm := Int.mul_nonneg hFinLamPos hELActualPos
    change 0 ≤ spec.finalLN.gainLambda * eLActual + spec.finalLN.localDelta
    omega
  let eFinalBound :=
    spec.finalLN.gainLambda *
      propagateCrossLayerErrors20
        (Interval.up (maxAffineRowL120 spec.embedding.rows * eFront)
          (effScale19 spec.embedding.embScaleDiv))
        (spec.layers.map (fun l => computeLayerGainAndDefect20 l eCap)) +
    spec.finalLN.localDelta
  have hEFinalLe : eFinalActual ≤ eFinalBound := by
    have hm := Int.mul_le_mul_of_nonneg_left hEL_le hFinLamPos
    change spec.finalLN.gainLambda * eLActual + spec.finalLN.localDelta ≤ eFinalBound
    omega
  have hEStackEq :
      computeStackTotalError20 spec eFront eCap =
        Interval.up (maxAffineRowL120 spec.readout.rows * eFinalBound)
          (effScale19 spec.readout.headScaleDiv) := by
    unfold computeStackTotalError20
    dsimp only
    rw [if_pos hEFrontPos, if_pos hFinLamPos, if_pos hFinDelPos]
  have hPerHead :
      ∀ a, a < spec.readout.rows.length →
        iabs (((outArr.toList[((compileFullTransformerStackToMultiDAG20 spec).2[a]?).getD 0]?).getD 0) -
          (let r := (spec.readout.rows[a]?).getD (0, [])
           Delta.nearest (effScale19 spec.readout.headScaleDiv) (r.1 + dotInt r.2 zFinalTrue))) ≤
        computeStackTotalError20 spec eFront eCap := by
    intro a haLt
    obtain ⟨rowA, hRowA⟩ := getElem?_of_lt20 spec.readout.rows haLt
    have hNodeIdx :
        (compileFullTransformerStackToMultiDAG20 spec).2[a]? = some (bHead + a) := by
      unfold compileFullTransformerStackToMultiDAG20 compileLegalReadoutHead20
      dsimp only
      exact rangeFrom19_getElem?20 spec.readout.rows.length bHead a haLt
    rw [hNodeIdx, hRowA]
    simp only [Option.getD_some]
    have hOutAtA :
        outArr.toList[bHead + a]? =
          some (Delta.nearest (effScale19 spec.readout.headScaleDiv)
            (rowA.1 + dotInt rowA.2 (finalLnOutIds.map (fun p => (accPre[p]?).getD 0)))) := by
      rw [hOutEqArr, hHeadEval, ← hAccPreLen, getElem?_append_right20 accPre _ a,
        getElem?_map20, hRowA]
    rw [hOutAtA]
    simp only [Option.getD_some]
    rw [hZFinalHatEq] at hFinalLNClose
    have hDot1 := dotInt_perturbation_bound rowA.2 hEFinalActualPos hFinalLNClose
    have hRowMem : rowA ∈ spec.readout.rows := by
      have hMemAux : ∀ (xs : List (Int × List Int)) (i : Nat) (v : Int × List Int),
          xs[i]? = some v → v ∈ xs := by
        intro xs
        induction xs with
        | nil => intro i _ h; cases i <;> contradiction
        | cons x tl ihx =>
          intro i v h
          cases i with
          | zero =>
            have heq : x = v := Option.some.inj h
            subst heq
            exact List.mem_cons_self
          | succ j => exact List.mem_cons_of_mem x (ihx j v h)
      exact hMemAux spec.readout.rows a rowA hRowA
    have hL1Le : l1AbsList rowA.2 ≤ maxAffineRowL120 spec.readout.rows := by
      cases rowA with
      | mk b ws => exact mem_l1_le_maxAffineRowL120 hRowMem
    have hDot2 :
        l1AbsList rowA.2 * eFinalActual ≤ maxAffineRowL120 spec.readout.rows * eFinalBound := by
      have hm1 := Int.mul_le_mul_of_nonneg_right hL1Le hEFinalActualPos
      have hm2 := Int.mul_le_mul_of_nonneg_left hEFinalLe
        (maxAffineRowL120_nonneg spec.readout.rows)
      exact Int.le_trans hm1 hm2
    have hArgDiff :
        iabs ((rowA.1 + dotInt rowA.2 (finalLnOutIds.map (fun p => (accPre[p]?).getD 0))) -
              (rowA.1 + dotInt rowA.2 zFinalTrue)) ≤
          maxAffineRowL120 spec.readout.rows * eFinalBound := by
      rw [iabs_sub_comm]
      have hCancel :
          (rowA.1 + dotInt rowA.2 zFinalTrue) -
            (rowA.1 + dotInt rowA.2 (finalLnOutIds.map (fun p => (accPre[p]?).getD 0))) =
          dotInt rowA.2 zFinalTrue -
            dotInt rowA.2 (finalLnOutIds.map (fun p => (accPre[p]?).getD 0)) := by omega
      rw [hCancel]
      exact Int.le_trans hDot1 hDot2
    rw [hEStackEq]
    exact nearest_diff_le_up20 (effScale19 spec.readout.headScaleDiv) _ _
      (maxAffineRowL120 spec.readout.rows * eFinalBound)
      (effScale19_pos spec.readout.headScaleDiv) hArgDiff
  let hatScore : Nat → Int := fun a =>
    (outArr.toList[((compileFullTransformerStackToMultiDAG20 spec).2[a]?).getD 0]?).getD 0
  have hPerTrue :
      ∀ a ∈ m0 :: mRest,
        iabs (hatScore a - muTrue a) ≤
          computeStackTotalError20 spec eFront eCap + epsSrcToTask := by
    intro a haMem
    have h1 := hPerHead a (hMenuValid a haMem)
    have h2 := hSrcCalib a haMem
    dsimp only at h2
    let muTeachA :=
      let r := (spec.readout.rows[a]?).getD (0, [])
      Delta.nearest (effScale19 spec.readout.headScaleDiv) (r.1 + dotInt r.2 zFinalTrue)
    have hSplit : hatScore a - muTrue a = (hatScore a - muTeachA) + (muTeachA - muTrue a) := by
      omega
    rw [hSplit]
    have hTri := iabs_add_le (hatScore a - muTeachA) (muTeachA - muTrue a)
    exact Int.le_trans hTri (Int.add_le_add h1 h2)
  obtain ⟨hChosenMem, hChosenMax⟩ := argmaxMenu19_mem_and_max20 hatScore m0 mRest
  let chosen := Closure19.argmaxMenu19 hatScore m0 mRest
  have hChosenViable : chosen ∈ viable := by
    apply Classical.byContradiction
    intro hNotV
    obtain ⟨aStar, haStarV, hGap⟩ := hTaskMargin chosen hChosenMem hNotV
    have haStarMenu : aStar ∈ m0 :: mRest := hViableSub aStar haStarV
    have hB1 := (iabs_le_iff _ _).mp (hPerTrue aStar haStarMenu)
    have hB2 := (iabs_le_iff _ _).mp (hPerTrue chosen hChosenMem)
    have hTop := hChosenMax aStar haStarMenu
    change hatScore aStar ≤ hatScore chosen at hTop
    omega
  exact ⟨hPerHead, hPerTrue, hChosenViable, hViableSound chosen hChosenViable⟩

/-! ## 6. Uncontrolled Depth-Gain Exponential Blowup Counterexample (`2^L - 1`) -/

/-- Builds an `L`-layer uncontrolled residual gain-2 `MultiDAG19` where every single layer has
    tiny unit local approximation/rounding defect `delta_l = 1` (`node 0 = 1`, `node 1 = 0`,
    and layer `l` at `node (2 + l)` computes `2 * x_l + 1` via `.residualAdd [1+l, 1+l, 0]`). -/
def compileGain2BlowupLayersAux20 (box : Cell18.Box) : Nat → Nat → MultiDAG19
  | _, 0 => []
  | prevIdx, rem + 1 =>
    { parents   := [prevIdx, prevIdx, 0]
      op        := .residualAdd
      domainBox := [box, box, box]
      localDef  := 1
      jacobian  := [1, 1, 1]
      hessian2  := 0 } ::
    compileGain2BlowupLayersAux20 box (prevIdx + 1) rem

def compileGain2BlowupDAG20 (L : Nat) : MultiDAG19 :=
  let cap : Int := ((2 ^ (L + 1) : Nat) : Int)
  let box : Cell18.Box := ⟨0, cap⟩
  [ { parents := [], op := .constVal 1, domainBox := [], localDef := 0, jacobian := [], hessian2 := 0 },
    { parents := [], op := .constVal 0, domainBox := [], localDef := 0, jacobian := [], hessian2 := 0 } ] ++
  compileGain2BlowupLayersAux20 box 1 L

private theorem gain2_layers_wf_box_eval20 (L : Nat) :
    let cap : Int := ((2 ^ (L + 1) : Nat) : Int)
    let box : Cell18.Box := ⟨0, cap⟩
    ∀ (rem k : Nat) (acc : List Int),
      k + rem = L →
      acc.length = k + 2 →
      acc[0]? = some 1 →
      acc[k + 1]? = some (((2 ^ k - 1 : Nat) : Int)) →
      let gRem := compileGain2BlowupLayersAux20 box (k + 1) rem
      wellFormedDAGFrom19 0 (k + 2) gRem = true ∧
      allStepsInBoxLoop19 [] gRem acc = true ∧
      (evalMultiLoop19 [] gRem acc)[L + 1]? = some (((2 ^ L - 1 : Nat) : Int)) := by
  dsimp only
  let cap : Int := ((2 ^ (L + 1) : Nat) : Int)
  let box : Cell18.Box := ⟨0, cap⟩
  intro rem
  induction rem with
  | zero =>
    intro k acc hSum _ _ hLast
    have hkL : k = L := by omega
    subst hkL
    dsimp only [compileGain2BlowupLayersAux20]
    exact ⟨rfl, rfl, hLast⟩
  | succ m ih =>
    intro k acc hSum hAccLen hAt0 hAtLast
    have hPowLe : 2 ^ k ≤ 2 ^ (L + 1) := by
      have hMono : ∀ (a d : Nat), 2 ^ a ≤ 2 ^ (a + d) := by
        intro a d
        induction d with
        | zero =>
          have h0 : a + 0 = a := by omega
          rw [h0]; exact Nat.le_refl _
        | succ d' ihd =>
          have hs : a + (d' + 1) = (a + d') + 1 := by omega
          rw [hs, Nat.pow_succ]
          omega
      have hSplit : L + 1 = k + (L + 1 - k) := by omega
      rw [hSplit]
      exact hMono k (L + 1 - k)
    have h1LeCap : (1 : Int) ≤ cap :=
      natCast_le_of_le20 (pow2_pos20 (L + 1))
    have hValLeCap : (((2 ^ k - 1 : Nat) : Int)) ≤ cap :=
      natCast_le_of_le20 (by omega : 2 ^ k - 1 ≤ 2 ^ (L + 1))
    simp only [compileGain2BlowupLayersAux20, wellFormedDAGFrom19,
      allStepsInBoxLoop19, evalMultiLoop19_cons, Bool.and_eq_true]
    have hNodeWf : WellFormedNode19 0 (k + 2)
        { parents := [k + 1, k + 1, 0], op := .residualAdd,
          domainBox := [box, box, box], localDef := 1,
          jacobian := [1, 1, 1], hessian2 := 0 } = true := by
      simp only [WellFormedNode19, WellFormedOpArity19, Bool.and_eq_true,
        List.all_eq_true, decide_eq_true_eq, List.length_cons, List.length_nil]
      refine ⟨⟨⟨?_, by trivial⟩, by trivial⟩, by decide⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | h1
      · omega
      · rcases List.mem_cons.mp h1 with rfl | h2
        · omega
        · rcases List.mem_cons.mp h2 with rfl | hNil
          · omega
          · cases hNil
    have hValNonneg : (0 : Int) ≤ (((2 ^ k - 1 : Nat) : Int)) :=
      natCast_le_of_le20 (Nat.zero_le _)
    have hNodeBox :
        checkDomainBoxes19 [box, box, box]
          ([k + 1, k + 1, 0].map (fun p => (acc[p]?).getD 0)) = true := by
      simp only [List.map_cons, List.map_nil, hAtLast, hAt0, Option.getD_some,
        checkDomainBoxes19, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hValNonneg, hValLeCap⟩, ⟨hValNonneg, hValLeCap⟩, ⟨by change (0 : Int) ≤ 1; decide, h1LeCap⟩⟩
    have hNextValEq :
        (((2 ^ k - 1 : Nat) : Int)) + ((((2 ^ k - 1 : Nat) : Int)) + (1 + 0)) =
          (((2 ^ (k + 1) - 1 : Nat) : Int)) := by
      have hNatEq : (2 ^ k - 1) + ((2 ^ k - 1) + 1) = 2 ^ (k + 1) - 1 := by
        have hPosK : 1 ≤ 2 ^ k := pow2_pos20 k
        rw [Nat.pow_succ]
        omega
      have h10 : ((1 : Int) + 0) = ((1 : Nat) : Int) := rfl
      rw [h10, ← natCast_add20 (2 ^ k - 1) 1,
          ← natCast_add20 (2 ^ k - 1) ((2 ^ k - 1) + 1), hNatEq]
    let vNext : Int := ((2 ^ (k + 1) - 1 : Nat) : Int)
    have hStepEq :
        evalMultiStep19 [] acc
          { parents := [k + 1, k + 1, 0], op := .residualAdd,
            domainBox := [box, box, box], localDef := 1,
            jacobian := [1, 1, 1], hessian2 := 0 } = acc ++ [vNext] := by
      unfold evalMultiStep19
      simp only [List.map_cons, List.map_nil, hAtLast, hAt0, Option.getD_some,
        evalMultiOp19, listSumInt_cons, listSumInt_nil]
      rw [hNextValEq]
    rw [hStepEq]
    have hNextAccLen : (acc ++ [vNext]).length = (k + 1) + 2 := by
      rw [length_append20]; simp only [List.length_cons, List.length_nil]; omega
    have hNextAt0 : (acc ++ [vNext])[0]? = some 1 := by
      rw [getElem?_append_left20 acc [vNext] (by omega)]
      exact hAt0
    have hNextAtLast : (acc ++ [vNext])[(k + 1) + 1]? = some vNext := by
      have hIdx : (k + 1) + 1 = acc.length := by omega
      rw [hIdx]
      exact getElem?_append_at20 acc vNext []
    have hShift2 : k + 2 + 1 = (k + 1) + 2 := by omega
    rw [hShift2]
    have hRec := ih (k + 1) (acc ++ [vNext]) (by omega) hNextAccLen hNextAt0 hNextAtLast
    exact ⟨⟨hNodeWf, hRec.1⟩, ⟨hNodeBox, hRec.2.1⟩, hRec.2.2⟩

/-- **Uncontrolled Depth-Gain Exponential Blowup Counterexample
    (`uncontrolledDepthGainBlowsUpMarginCounterexample20`)**:
    1. For EVERY depth `L : Nat`, `compileGain2BlowupDAG20 L` has tiny unit per-layer local
       operator defect `delta_l = 1` (`∀ l < L, localDef = 1`) and cross-layer residual gain `Lambda = 2`,
       passes `WellFormedDAG19 0 = true` and zero-default `evalMultiArrayChecked19 = some outArr`,
       and evaluates to terminal error `sum_{l=0}^{L-1} 2^l = 2^L - 1` (strictly exceeding linear
       sum `L` for all `2 ≤ L`; e.g. at `L = 4`, `2^4 - 1 = 15 > 10 > 4`);
    2. For EVERY arbitrarily large fixed positive legal task margin `marginDelta > 0`, at depth
       `L := marginDelta + 1` the accumulated terminal error `2^L - 1 > marginDelta` flips
       `Closure19.argmaxMenu19` from lawful action `0` to unlawful action `1` and violates
       `GroupA19.SatisfiesTrueTask19 Closure19.twoActionCouplingSpec19 true [chosen] = false`! -/
theorem uncontrolledDepthGainBlowsUpMarginCounterexample20
    (L marginDelta : Nat) (hMarginPos : 0 < marginDelta) :
    let dagL := compileGain2BlowupDAG20 L
    (WellFormedDAG19 0 dagL = true ∧
     (∃ outArr : Array Int,
       evalMultiArrayChecked19 dagL #[] = some outArr ∧
       outArr.toList[L + 1]? = some (((2 ^ L - 1 : Nat) : Int))) ∧
     (2 ≤ L → (L : Int) < (((2 ^ L - 1 : Nat) : Int)))) ∧
    (let depthFlip := marginDelta + 1
     let dagFlip := compileGain2BlowupDAG20 depthFlip
     ∃ outFlip : Array Int,
       evalMultiArrayChecked19 dagFlip #[] = some outFlip ∧
       let errTerminal := (outFlip.toList[depthFlip + 1]?).getD 0
       let muStar : Nat → Int := fun a => if a = 0 then (marginDelta : Int) else 0
       let muHat : Nat → Int := fun a => if a = 0 then (marginDelta : Int) else errTerminal
       let chosenTrue := Closure19.argmaxMenu19 muStar 0 [1]
       let chosenCand := Closure19.argmaxMenu19 muHat 0 [1]
       (marginDelta : Int) < errTerminal ∧
       chosenTrue = 0 ∧
       GroupA19.SatisfiesTrueTask19 Closure19.twoActionCouplingSpec19 true [chosenTrue] = true ∧
       chosenCand = 1 ∧
       GroupA19.SatisfiesTrueTask19 Closure19.twoActionCouplingSpec19 true [chosenCand] = false) := by
  have hForAnyDepth :
      ∀ (D : Nat),
        WellFormedDAG19 0 (compileGain2BlowupDAG20 D) = true ∧
        ∃ outArr : Array Int,
          evalMultiArrayChecked19 (compileGain2BlowupDAG20 D) #[] = some outArr ∧
          outArr.toList[D + 1]? = some (((2 ^ D - 1 : Nat) : Int)) := by
    intro D
    have hCore := gain2_layers_wf_box_eval20 D D 0 [1, 0] (by omega) rfl rfl (by simp)
    dsimp only at hCore
    have hWfD : WellFormedDAG19 0 (compileGain2BlowupDAG20 D) = true := by
      unfold WellFormedDAG19 compileGain2BlowupDAG20
      dsimp only
      simp only [List.cons_append, List.nil_append, wellFormedDAGFrom19,
        WellFormedNode19, WellFormedOpArity19, Bool.and_eq_true,
        List.all, List.length_nil, decide_eq_true_eq]
      exact ⟨⟨⟨⟨by trivial, by trivial⟩, by trivial⟩, by trivial⟩,
             ⟨⟨⟨⟨by trivial, by trivial⟩, by trivial⟩, by trivial⟩, hCore.1⟩⟩
    have hBoxD : AllNodesInDomainBox19 (compileGain2BlowupDAG20 D) [] = true := by
      unfold AllNodesInDomainBox19 compileGain2BlowupDAG20
      dsimp only
      simp only [List.cons_append, List.nil_append, allStepsInBoxLoop19,
        List.map_nil, checkDomainBoxes19, Bool.true_and, evalMultiStep19,
        evalMultiOp19]
      exact hCore.2.1
    have hCheckedList :
        evalMultiChecked19 (compileGain2BlowupDAG20 D) (#[] : Array Int).toList =
          some (evalMulti19 (compileGain2BlowupDAG20 D) []) :=
      wellFormedDAG_evalChecked_eq_some (compileGain2BlowupDAG20 D) [] hWfD hBoxD
    have hArrMap := evalMultiArrayChecked19_toList_eq (compileGain2BlowupDAG20 D) #[]
    rw [hCheckedList] at hArrMap
    cases hArrOpt : evalMultiArrayChecked19 (compileGain2BlowupDAG20 D) #[] with
    | none =>
      rw [hArrOpt] at hArrMap
      contradiction
    | some outArr =>
      rw [hArrOpt] at hArrMap
      dsimp only [Option.map] at hArrMap
      have hListEq : outArr.toList = evalMulti19 (compileGain2BlowupDAG20 D) [] :=
        Option.some.inj hArrMap
      refine ⟨hWfD, outArr, rfl, ?_⟩
      rw [hListEq]
      unfold evalMulti19 compileGain2BlowupDAG20
      dsimp only
      simp only [List.cons_append, List.nil_append, evalMultiLoop19_cons,
        evalMultiStep19, evalMultiOp19]
      exact hCore.2.2
  have hExpStrict : ∀ (k : Nat), 2 ≤ k → k + 2 ≤ 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm2 : 2 ≤ m
      · have hPrev := ih hm2
        rw [Nat.pow_succ]
        omega
      · have hm1 : m = 1 := by omega
        subst hm1
        decide
  obtain ⟨hWfL, hOutL⟩ := hForAnyDepth L
  obtain ⟨_, outFlip, hEvalFlip, hValFlip⟩ := hForAnyDepth (marginDelta + 1)
  refine ⟨⟨hWfL, hOutL, ?_⟩, ⟨outFlip, hEvalFlip, ?_⟩⟩
  · intro hL2
    have hGe := hExpStrict L hL2
    exact natCast_lt_of_lt20 (by omega : L < 2 ^ L - 1)
  · dsimp only
    rw [hValFlip]
    simp only [Option.getD_some]
    have hMarginGe2 : 2 ≤ marginDelta + 1 := by omega
    have hPowGe := hExpStrict (marginDelta + 1) hMarginGe2
    have hErrGt : (marginDelta : Int) < (((2 ^ (marginDelta + 1) - 1 : Nat) : Int)) :=
      natCast_lt_of_lt20 (by omega : marginDelta < 2 ^ (marginDelta + 1) - 1)
    have hChosenTrue :
        Closure19.argmaxMenu19
          (fun a => if a = 0 then (marginDelta : Int) else 0) 0 [1] = 0 := by
      unfold Closure19.argmaxMenu19
      change (if (marginDelta : Int) < 0 then (1 : Nat) else 0) = 0
      have hNotLt : ¬ ((marginDelta : Int) < 0) := by omega
      rw [if_neg hNotLt]
    have hChosenCand :
        Closure19.argmaxMenu19
          (fun a => if a = 0 then (marginDelta : Int)
            else (((2 ^ (marginDelta + 1) - 1 : Nat) : Int))) 0 [1] = 1 := by
      unfold Closure19.argmaxMenu19
      change (if (marginDelta : Int) < (((2 ^ (marginDelta + 1) - 1 : Nat) : Int)) then (1 : Nat) else 0) = 1
      rw [if_pos hErrGt]
    refine ⟨hErrGt, hChosenTrue, ?_, hChosenCand, ?_⟩
    · rw [hChosenTrue]
      rfl
    · rw [hChosenCand]
      rfl

end TransformerStackDAG20
