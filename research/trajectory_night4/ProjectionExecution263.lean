import ProjectionMeter263
namespace ProjectionExecution263
open ProjectionRebuildBill ProjectionGuard263 ProjectionMeter263

def keySearch (k : Key) : List Key → Nat
  | [] => 0
  | x::xs => 1 + if k=x then 0 else keySearch k xs

def uniqComparisons : List Key → Nat
  | [] => 0
  | x::xs => uniqComparisons xs + keySearch x (uniq xs)

theorem keySearch_bound (k : Key) (ks : List Key) : keySearch k ks ≤ ks.length := by
  induction ks with
  | nil => simp [keySearch]
  | cons x xs ih => by_cases h : k=x <;> simp [keySearch,h] <;> omega

theorem uniq_length_bound (ks : List Key) : (uniq ks).length ≤ ks.length := by
  induction ks with
  | nil => simp [uniq]
  | cons k ks ih =>
    unfold uniq
    by_cases h : k ∈ uniq ks <;> simp [h] <;> omega

theorem group_comparison_bound (ks : List Key) : uniqComparisons ks ≤ tri ks.length := by
  induction ks with
  | nil => simp [uniqComparisons,tri]
  | cons k ks ih =>
    have h := Nat.le_trans (keySearch_bound k (uniq ks)) (uniq_length_bound ks)
    simp [uniqComparisons,tri]; omega

def wordCells : List Nat → Nat
  | [] => 0
  | x::xs => 1 + Nat.log2 (x+1) + wordCells xs

-- Exact bill for grouping comparison: source-ID bit width + projection-ID
-- bit widths per examined key; this is explicit charge, not machine elapsed time.
def keyCompareWidth (a b : Key) := 2 + Nat.log2 (a.2+1)+Nat.log2 (b.2+1) +
  wordCells a.1+wordCells b.1

def keySearchWidth (k : Key) : List Key → Nat
  | [] => 0
  | x::xs => keyCompareWidth k x + if k=x then 0 else keySearchWidth k xs

def uniqWidths : List Key → Nat
  | [] => 0
  | x::xs => uniqWidths xs + keySearchWidth x (uniq xs)

def groupBill (qs : List Query) : Nat × Nat :=
  let ks := qs.map keyOf
  let us := uniq ks
  (uniqComparisons ks + us.length*ks.length,
    uniqWidths ks + (us.map fun k => (ks.map (keyCompareWidth k)).sum).sum)

theorem group_bill_upper (qs : List Query) :
    (groupBill qs).1 ≤ tri qs.length + qs.length*qs.length := by
  have h := group_comparison_bound (qs.map keyOf)
  have l := uniq_length_bound (qs.map keyOf)
  have m := Nat.mul_le_mul_right qs.length l
  simp [groupBill] at *
  omega

structure QueryBill where
  bucketComparisons : Nat
  keyBitTests : Nat
  maskCells : Nat
  pricedComparisons : Nat
  outputIds : Nat
  outputIdBits : Nat
deriving DecidableEq

def idBits (ids : List Nat) := (ids.map fun i => 1+Nat.log2 (i+1)).sum

def queryStep (idx : List Bucket) (q : Query) : (Nat × List Nat) × QueryBill :=
  let rows := lookupBuckets q.key idx
  let out := keepRemaining q rows
  ((q.qid,out),
   ⟨lookupComparisons q.key idx,lookupBits q.key idx,
    (rows.map fun c => maskVisits c.bits c.allow q.want q.cost).sum,
    (rows.map fun c => comparisonCharges c.bits c.allow q.want q.cost).sum,
    out.length,idBits out⟩)

structure GroupResult where
  group : QueryGroup
  answer : List (Nat × List Nat)
  rebuild : BuildBill
  queries : List QueryBill

def runGroup (tbl : List Candidate) (g : QueryGroup) : GroupResult :=
  let index := buildIndex tbl g.proj g.src
  let steps := g.queries.map (queryStep index)
  ⟨g,steps.map Prod.fst,billBuild g.proj g.src tbl [],steps.map Prod.snd⟩

theorem actual_group_output (tbl : List Candidate) (g : QueryGroup) :
    (runGroup tbl g).answer = evalGroupOptimized tbl g := by
  simp [runGroup,queryStep,evalGroupOptimized,answerIndex,List.map_map,Function.comp_def]

theorem actual_group_rows (tbl : List Candidate) (g : QueryGroup) :
    (runGroup tbl g).queries.length = g.queries.length ∧
    (runGroup tbl g).rebuild.rowWrites = (sameSource g.src tbl).length := by
  simp [runGroup,(build_exact_rows g.proj g.src tbl []).2.1]

theorem group_one_index (tbl : List Candidate) (g : QueryGroup) :
    let b := (runGroup tbl g).rebuild
    let n := (sameSource g.src tbl).length
    b.bucketComparisons ≤ tri n ∧ b.keyBits ≤ tri n*g.proj.length ∧ b.appendCells ≤ tri n :=
  one_build_bound g.proj g.src tbl

-- Measured upstream candidate graph arithmetic and bit charges are explicit
-- inputs; the projection routine does not execute or claim cheaper graphs.
structure GraphBill where
  arithOps : Nat
  bitOps : Nat
  emittedBits : Nat

structure RunBill where
  outputs : List GroupResult
  grouping : Nat × Nat
  graphArith : Nat
  graphBits : Nat
  graphMaterialize : Nat

def runMetered (version : Nat) (tbl : List ScopedRow) (qs : List ScopedQuery)
    (graph : List GraphBill) : Option RunBill :=
  if inputValid version tbl qs then
    let rows := tbl.map ScopedRow.row
    let asks := qs.map ScopedQuery.query
    some ⟨(groups asks).map (runGroup rows),groupBill asks,
      (graph.map GraphBill.arithOps).sum,(graph.map GraphBill.bitOps).sum,
      (graph.map GraphBill.emittedBits).sum⟩ else none

theorem metered_same_execution (v : Nat) (tbl : List ScopedRow) (qs : List ScopedQuery)
    (graph : List GraphBill) :
    (runMetered v tbl qs graph).map (fun b => b.outputs.map (fun g => (g.group,g.answer))) =
      execute v tbl qs := by
  unfold runMetered execute
  split <;> simp [actual_group_output,runGroup,evalGroupOptimized,answerIndex,queryStep,
    List.map_map,Function.comp_def]

theorem independent_graph_bill (v : Nat) (tbl : List ScopedRow) (qs : List ScopedQuery)
    (graph : List GraphBill) (out : RunBill) (h : runMetered v tbl qs graph = some out) :
    out.graphArith = (graph.map GraphBill.arithOps).sum ∧
    out.graphBits = (graph.map GraphBill.bitOps).sum ∧
    out.graphMaterialize = (graph.map GraphBill.emittedBits).sum := by
  unfold runMetered at h
  split at h
  · simp only [Option.some.injEq] at h; subst out; exact ⟨rfl,rfl,rfl⟩
  · contradiction

def groupOutputCount (g : GroupResult) : Nat :=
  (g.answer.map fun r => r.2.length).sum

theorem emitted_count_actual (tbl : List Candidate) (g : QueryGroup) :
    ((runGroup tbl g).queries.map QueryBill.outputIds).sum = groupOutputCount (runGroup tbl g) := by
  simp [runGroup,queryStep,groupOutputCount,List.map_map,Function.comp_def]

theorem multi_projection_actual_example :
    let tbl : List Candidate := [⟨1,1,[true,false],[false,false]⟩,
       ⟨2,1,[true,true],[false,false]⟩,⟨3,1,[false,true],[false,false]⟩]
    let q1 : Query := ⟨10,1,[0],[true],[false,false],[1,1]⟩
    let q2 : Query := ⟨11,1,[1],[true],[false,false],[1,1]⟩
    let g1 := groupOne [q1,q2] (keyOf q1)
    let g2 := groupOne [q1,q2] (keyOf q2)
    (runGroup tbl g1).answer = [(10,[1,2])] ∧
    (runGroup tbl g2).answer = [(11,[2,3])] ∧
    ((groups [q1,q2]).map groupKey).length = 2 := by decide
end ProjectionExecution263
