import Std

-- Frozen definitions. No imported theorem bodies.
namespace LegalAnonymizer.Spec.DistillationBound
def iabs (x : Int) : Int :=
  if 0 ≤ x then x else -x

end LegalAnonymizer.Spec.DistillationBound

namespace Controlled
def relu (v : Int) : Int := if v < 0 then 0 else v

end Controlled

namespace Program
open Controlled
def act (r : Bool) (z : Int) := if r then relu z else z

end Program

namespace Delta
def nearest (den z : Int) := (z + den/2) / den

end Delta

namespace Cell18
open LegalAnonymizer.Spec.DistillationBound
abbrev Knots := List (Int × Int)

def pieces (x : Int) : Knots → Int
  | [] => 0
  | (k,w)::l => w * Program.act true (x-k) + pieces x l

def variation : Knots → Int
  | [] => 0
  | (_,w)::l => iabs w + variation l

inductive Code where
  | add | sub | copy | rect
  | constant (z : Int)
  | product (scalePred : Nat)
  | line (scalePred : Nat) (bias : Int) (terms : Knots)

def den (n : Nat) : Int := n + 1

def run (x y : Int) : Code → Int
  | .add => x+y
  | .sub => x-y
  | .copy => x
  | .rect => Program.act true x
  | .constant c => c
  | .product n => Delta.nearest (den n) (x*y)
  | .line n b l => Delta.nearest (den n) (b + pieces x l)

structure Box where
  lo : Int
  hi : Int

def Box.mag (b : Box) := iabs b.lo + iabs b.hi

inductive Atom where
  | add | sub | mul | copy | rect | exp | sigmoid | silu | softplus
  | rsqrt | inv | sin | cos | gelu | tanh | root | log
  | weight (i : Nat)

structure Rule where
  src : Atom
  code : Code
  left : Box
  right : Box
  defect : Nat

end Cell18

namespace Graph18
open Cell18
structure Node (A : Type) where
  lhs : Nat
  rhs : Nat
  op : A

def mapOp {A B : Type} (f : A → B) (n : Node A) : Node B :=
  ⟨n.lhs,n.rhs,f n.op⟩

abbrev Graph := List (Node Rule)

def source (g : Graph) := g.map (mapOp Rule.src)
def lower (g : Graph) := g.map (mapOp Rule.code)

def eval {A V : Type} (f : A → V → V → V) :
    List (Node A) → List V → Option (List V)
  | [], s => some s
  | n::l,s =>
    match s[n.lhs]?, s[n.rhs]? with
    | some a, some b => eval f l (f n.op a b :: s)
    | _,_ => none

def play := eval (fun (op : Code) x y => run x y op)

end Graph18

namespace Spine19
open LegalAnonymizer.Spec.DistillationBound
def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotInt xs ys

def dotIntChecked : List Int → List Int → Option Int
  | [], [] => some 0
  | w :: ws, x :: xs =>
    match dotIntChecked ws xs with
    | some rest => some (w * x + rest)
    | none => none
  | _, _ => none

def listSumInt : List Int → Int
  | [] => 0
  | x :: xs => x + listSumInt xs

def effScale19 (scaleDiv : Nat) : Int :=
  if scaleDiv = 0 then 1 else (scaleDiv : Int)

def evalPWL19 (scaleDiv : Nat) (bias : Int) (knots : Cell18.Knots) (x : Int) : Int :=
  Delta.nearest (effScale19 scaleDiv) (bias + Cell18.pieces x knots)

instance : DecidableEq Cell18.Box := fun a b =>
  match a, b with
  | ⟨lo1, hi1⟩, ⟨lo2, hi2⟩ =>
    if h : lo1 = lo2 ∧ hi1 = hi2 then
      isTrue (by rcases h with ⟨h1, h2⟩; subst h1; subst h2; rfl)
    else
      isFalse (by intro heq; cases heq; exact h ⟨rfl, rfl⟩)

inductive MultiOp19 where
  | inputSlot (idx : Nat)
  | constVal (w : Int)
  | affineDot (scaleDiv : Nat) (bias : Int) (weights : List Int)
  | elemMul (scaleDiv : Nat)
  | layerNorm (scaleDiv : Nat) (epsFloor : Nat) (gamma beta : Int)
  | pwlUnary (scaleDiv : Nat) (bias : Int) (knots : Cell18.Knots)
  | residualAdd
  deriving DecidableEq

structure MultiNode19 where
  parents   : List Nat
  op        : MultiOp19
  domainBox : List Cell18.Box
  localDef  : Nat
  jacobian  : List Int
  hessian2  : Nat
  deriving DecidableEq

abbrev MultiDAG19 := List MultiNode19

def layerNormRawMag19 (pVals : List Int) : Int :=
  match pVals with
  | _ :: d :: _ => iabs d
  | [u] => iabs u
  | [] => 0

def layerNormDenom19 (scaleDiv epsFloor : Nat) (pVals : List Int) : Int :=
  let floorPos := effScale19 epsFloor
  let rawDen := layerNormRawMag19 pVals
  (if rawDen < floorPos then floorPos else rawDen) * effScale19 scaleDiv

def evalMultiOp19 (inputs : List Int) (op : MultiOp19) (pVals : List Int) : Int :=
  match op with
  | .inputSlot idx => (inputs[idx]?).getD 0
  | .constVal w => w
  | .affineDot scaleDiv bias weights =>
    Delta.nearest (effScale19 scaleDiv) (bias + dotInt weights pVals)
  | .elemMul scaleDiv =>
    match pVals with
    | x :: y :: _ => Delta.nearest (effScale19 scaleDiv) (x * y)
    | [x] => Delta.nearest (effScale19 scaleDiv) x
    | [] => 0
  | .layerNorm scaleDiv epsFloor gamma beta =>
    let u0 := (pVals[0]?).getD 0
    beta + Delta.nearest (layerNormDenom19 scaleDiv epsFloor pVals) (gamma * u0)
  | .pwlUnary scaleDiv bias knots =>
    evalPWL19 scaleDiv bias knots ((pVals[0]?).getD 0)
  | .residualAdd =>
    listSumInt pVals

def evalMultiStep19 (inputs : List Int) (acc : List Int) (node : MultiNode19) : List Int :=
  let pVals := node.parents.map (fun p => (acc[p]?).getD 0)
  acc ++ [evalMultiOp19 inputs node.op pVals]

def evalMultiLoop19 (inputs : List Int) : MultiDAG19 → List Int → List Int
  | [], acc => acc
  | node :: rest, acc => evalMultiLoop19 inputs rest (evalMultiStep19 inputs acc node)

def evalMulti19 (g : MultiDAG19) (inputs : List Int) : List Int :=
  evalMultiLoop19 inputs g []

def embedCode18 : Cell18.Code → MultiOp19
  | .add => .residualAdd
  | .sub => .affineDot 1 0 [1, -1]
  | .copy => .affineDot 1 0 [1, 0]
  | .rect => .pwlUnary 1 0 [(0, 1)]
  | .constant c => .constVal c
  | .product n => .elemMul (n + 1)
  | .line n bias terms => .pwlUnary (n + 1) bias terms

def stackOffsetToIdx19 (m k d : Nat) : Option Nat :=
  if d < k then
    some (m + (k - 1 - d))
  else if d < m + k then
    some (d - k)
  else
    none

def embedParents18 (m k lhs rhs : Nat) : List Nat :=
  match stackOffsetToIdx19 m k lhs, stackOffsetToIdx19 m k rhs with
  | some pL, some pR => [pL, pR]
  | some pL, none => [pL]
  | none, some pR => [pR]
  | none, none => []

def ruleJacobian18 (r : Cell18.Rule) : List Int :=
  match r.code with
  | .add => [1, 1]
  | .sub => [1, -1]
  | .copy | .rect => [1, 0]
  | .constant _ => []
  | .product _ => [r.right.mag, r.left.mag]
  | .line _ _ terms => [Cell18.variation terms, 0]

def embedNode18 (m k : Nat) (n : Graph18.Node Cell18.Rule) : MultiNode19 :=
  { parents   := embedParents18 m k n.lhs n.rhs
    op        := embedCode18 n.op.code
    domainBox := [n.op.left, n.op.right]
    localDef  := n.op.defect
    jacobian  := ruleJacobian18 n.op
    hessian2  := match n.op.code with | .product _ => 2 | _ => 0 }

def embedGraph18Nodes (m : Nat) : Nat → Graph18.Graph → MultiDAG19
  | _, [] => []
  | k, n :: rest => embedNode18 m k n :: embedGraph18Nodes m (k + 1) rest

def mkInputNodes19 : Nat → Nat → MultiDAG19
  | 0, _ => []
  | k + 1, idx =>
    { parents   := []
      op        := .inputSlot idx
      domainBox := []
      localDef  := 0
      jacobian  := []
      hessian2  := 0 } :: mkInputNodes19 k (idx + 1)

def inputNodes19 (numInputs : Nat) : MultiDAG19 :=
  mkInputNodes19 numInputs 0

def embedGraph18WithInputs (numInputs : Nat) (g : Graph18.Graph) : MultiDAG19 :=
  inputNodes19 numInputs ++ embedGraph18Nodes numInputs 0 g

def WellFormedOpArity19 (numInputs numParents : Nat) : MultiOp19 → Bool
  | .inputSlot idx => decide (numParents = 0 ∧ idx < numInputs)
  | .constVal _ => decide (numParents = 0)
  | .affineDot scaleDiv _ weights => decide (0 < scaleDiv ∧ numParents = weights.length)
  | .elemMul scaleDiv => decide (0 < scaleDiv ∧ numParents = 2)
  | .layerNorm scaleDiv epsFloor _ _ => decide (0 < scaleDiv ∧ 0 < epsFloor ∧ numParents = 2)
  | .pwlUnary scaleDiv _ _ => decide (0 < scaleDiv ∧ numParents = 1)
  | .residualAdd => decide (0 < numParents)

def WellFormedNode19 (numInputs v : Nat) (node : MultiNode19) : Bool :=
  node.parents.all (fun p => decide (p < v)) &&
  decide (node.domainBox.length = node.parents.length) &&
  decide (node.jacobian.length = node.parents.length) &&
  WellFormedOpArity19 numInputs node.parents.length node.op

def wellFormedDAGFrom19 (numInputs : Nat) : Nat → MultiDAG19 → Bool
  | _, [] => true
  | v, node :: rest =>
    WellFormedNode19 numInputs v node && wellFormedDAGFrom19 numInputs (v + 1) rest

def WellFormedDAG19 (numInputs : Nat) (g : MultiDAG19) : Bool :=
  wellFormedDAGFrom19 numInputs 0 g

def gatherParentsArrayChecked19 (acc : Array Int) : List Nat → Option (List Int)
  | [] => some []
  | p :: ps =>
    match acc[p]?, gatherParentsArrayChecked19 acc ps with
    | some v, some vs => some (v :: vs)
    | _, _ => none

def checkDomainBoxes19 : List Cell18.Box → List Int → Bool
  | [], [] => true
  | b :: bs, x :: xs => decide (b.lo ≤ x ∧ x ≤ b.hi) && checkDomainBoxes19 bs xs
  | _, _ => false

def evalMultiOpArrayChecked19 (inputs : Array Int) (op : MultiOp19) (pVals : List Int) :
    Option Int :=
  match op with
  | .inputSlot idx =>
    match pVals with
    | [] => inputs[idx]?
    | _ :: _ => none
  | .constVal w =>
    match pVals with
    | [] => some w
    | _ :: _ => none
  | .affineDot scaleDiv bias weights =>
    if scaleDiv = 0 then none
    else
      match dotIntChecked weights pVals with
      | some prod => some (Delta.nearest (scaleDiv : Int) (bias + prod))
      | none => none
  | .elemMul scaleDiv =>
    if scaleDiv = 0 then none
    else
      match pVals with
      | [x, y] => some (Delta.nearest (scaleDiv : Int) (x * y))
      | _ => none
  | .layerNorm scaleDiv epsFloor gamma beta =>
    if scaleDiv = 0 || epsFloor = 0 then none
    else
      match pVals with
      | [u0, d] =>
        some (beta + Delta.nearest (layerNormDenom19 scaleDiv epsFloor [u0, d]) (gamma * u0))
      | _ => none
  | .pwlUnary scaleDiv bias knots =>
    if scaleDiv = 0 then none
    else
      match pVals with
      | [x] => some (evalPWL19 scaleDiv bias knots x)
      | _ => none
  | .residualAdd =>
    match pVals with
    | [] => none
    | _ :: _ => some (listSumInt pVals)

def evalMultiStepArrayChecked19 (inputs : Array Int) (acc : Array Int) (node : MultiNode19) :
    Option (Array Int) :=
  if node.jacobian.length = node.parents.length then
    match gatherParentsArrayChecked19 acc node.parents with
    | none => none
    | some pVals =>
      if checkDomainBoxes19 node.domainBox pVals then
        match evalMultiOpArrayChecked19 inputs node.op pVals with
        | some val => some (acc.push val)
        | none => none
      else none
  else none

def evalMultiLoopArrayChecked19 (inputs : Array Int) :
    MultiDAG19 → Array Int → Option (Array Int)
  | [], acc => some acc
  | node :: rest, acc =>
    match evalMultiStepArrayChecked19 inputs acc node with
    | some accNext => evalMultiLoopArrayChecked19 inputs rest accNext
    | none => none

def evalMultiArrayChecked19 (g : MultiDAG19) (inputs : Array Int) : Option (Array Int) :=
  if WellFormedDAG19 inputs.size g then
    evalMultiLoopArrayChecked19 inputs g #[]
  else
    none

def allStepsInBoxLoop19 (inputs : List Int) : MultiDAG19 → List Int → Bool
  | [], _ => true
  | node :: rest, acc =>
    let pVals := node.parents.map (fun p => (acc[p]?).getD 0)
    checkDomainBoxes19 node.domainBox pVals &&
      allStepsInBoxLoop19 inputs rest (evalMultiStep19 inputs acc node)

def AllNodesInDomainBox19 (g : MultiDAG19) (inputs : List Int) : Bool :=
  allStepsInBoxLoop19 inputs g []

end Spine19

namespace StrictStack29
open Spine19 Graph18 Cell18

-- Check both loads before discarding any dependency.
def readable (m : Nat) : Nat → Graph → Bool
  | _, [] => true
  | k, n :: g => decide (n.lhs < m+k ∧ n.rhs < m+k) && readable m (k+1) g

private theorem bad {s : List Int} {i : Nat} (h : s[i]? = none) : ¬ i < s.length := by
  intro hi
  have e : s[i]? = some s[i] := List.getElem?_eq_some_iff.mpr ⟨hi,rfl⟩
  rw [h] at e
  contradiction

theorem loads (m k : Nat) (g : Graph) (s : List Int) (len : s.length = m+k) :
    (∃ t, play (lower g) s = some t) ↔ readable m k g = true := by
  induction g generalizing k s with
  | nil => exact ⟨fun _ => rfl,fun _ => ⟨s,rfl⟩⟩
  | cons n g ih =>
    change (∃ t, play (mapOp Rule.code n :: lower g) s = some t) ↔ _
    rw [readable,Bool.and_eq_true,decide_eq_true_eq]
    cases hx : s[n.lhs]? with
    | none =>
      have ha := bad hx
      rw [len] at ha
      simp [play,eval,mapOp,hx,ha]
    | some x =>
      cases hy : s[n.rhs]? with
      | none =>
        have hb := bad hy
        rw [len] at hb
        simp [play,eval,mapOp,hx,hy,hb]
      | some y =>
        obtain ⟨a,_⟩ := List.getElem?_eq_some_iff.mp hx
        obtain ⟨b,_⟩ := List.getElem?_eq_some_iff.mp hy
        have hp : n.lhs < m+k ∧ n.rhs < m+k := by omega
        have e := ih (k+1) (run x y n.op.code :: s) (by simp [len,Nat.add_assoc])
        simp only [play,eval,mapOp,hx,hy]
        exact ⟨fun z => ⟨hp,e.mp z⟩,fun z => e.mpr z.2⟩

def keep {α : Type} (op : MultiOp19) (xs : List α) : List α :=
  match op with
  | .constVal _ => []
  | .pwlUnary _ _ _ => xs.take 1
  | _ => xs

def cut {α : Type} (op : MultiOp19) (xs : List α) : List α :=
  match op with
  | .constVal _ => xs
  | .pwlUnary _ _ _ => xs.drop 1
  | _ => []

def trim (n : MultiNode19) : MultiNode19 :=
  { n with parents := keep n.op n.parents, domainBox := keep n.op n.domainBox,
           jacobian := keep n.op n.jacobian }

def graph (m : Nat) (g : Graph) : MultiDAG19 :=
  (embedGraph18WithInputs m g).map trim

private theorem resolve (m k d : Nat) (h : d < m+k) :
    ∃ i, stackOffsetToIdx19 m k d = some i ∧ i < m+k := by
  by_cases a : d < k
  · exact ⟨m+(k-1-d),by simp [stackOffsetToIdx19,a],by omega⟩
  · exact ⟨d-k,by simp [stackOffsetToIdx19,a,h],by omega⟩

theorem row (m k : Nat) (n : Node Rule) (a : n.lhs < m+k) (b : n.rhs < m+k) :
    WellFormedNode19 m (m+k) (trim (embedNode18 m k n)) = true := by
  obtain ⟨i,hi,li⟩ := resolve _ _ _ a
  obtain ⟨j,hj,lj⟩ := resolve _ _ _ b
  have hp : embedParents18 m k n.lhs n.rhs = [i,j] := by
    simp only [embedParents18,hi,hj]
  simp only [WellFormedNode19,trim,embedNode18,hp]
  rcases n with ⟨l,r,⟨s,c,x,y,d⟩⟩
  cases c <;> simp [keep,ruleJacobian18,embedCode18,WellFormedOpArity19,li,lj]

private theorem tailRows (m k : Nat) (g : Graph) (h : readable m k g = true) :
    wellFormedDAGFrom19 m (m+k) ((embedGraph18Nodes m k g).map trim) = true := by
  induction g generalizing k with
  | nil => rfl
  | cons n g ih =>
    simp only [readable,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [embedGraph18Nodes,List.map_cons,wellFormedDAGFrom19,row m k n h.1.1 h.1.2,
      Nat.add_assoc,ih (k+1) h.2,Bool.true_and]

private theorem inputs (m r j : Nat) (y : MultiDAG19) (h : j+r = m) :
    wellFormedDAGFrom19 m j ((mkInputNodes19 r j).map trim ++ y) =
      wellFormedDAGFrom19 m m y := by
  induction r generalizing j with
  | zero => simp [mkInputNodes19,show j = m by omega]
  | succ r ih =>
    have a : j < m := by omega
    have b := ih (j+1) (by omega)
    rw [mkInputNodes19,List.map_cons,List.cons_append,wellFormedDAGFrom19,b]
    simp [WellFormedNode19,WellFormedOpArity19,trim,keep,a]

theorem structureOK (m : Nat) (g : Graph) (h : readable m 0 g = true) :
    WellFormedDAG19 m (graph m g) = true := by
  rw [WellFormedDAG19,graph,embedGraph18WithInputs,inputNodes19,List.map_append,
    inputs m m 0 _ (Nat.zero_add m)]
  exact tailRows m 0 g h

-- Preserve every write, not just the last read.
theorem step (x acc : List Int) (n : MultiNode19) :
    evalMultiStep19 x acc (trim n) = evalMultiStep19 x acc n := by
  rcases n with ⟨p,o,b,d,j,h⟩
  cases o <;> cases p <;> rfl

theorem writes (x : List Int) (a : MultiDAG19) (acc : List Int) :
    evalMultiLoop19 x (a.map trim) acc = evalMultiLoop19 x a acc := by
  induction a generalizing acc with
  | nil => rfl
  | cons n a ih =>
    simp only [List.map_cons,evalMultiLoop19,step,ih]

theorem values (m : Nat) (g : Graph) (x : List Int) :
    evalMulti19 (graph m g) x = evalMulti19 (embedGraph18WithInputs m g) x :=
  writes x (embedGraph18WithInputs m g) []

-- This compares the stored linear forms, not their analytic accuracy.
theorem linear (m k : Nat) (n : Node Rule) (u : List Int) :
    let z := embedNode18 m k n
    dotInt (trim z).jacobian (keep z.op u) = dotInt z.jacobian u := by
  rcases n with ⟨l,r,⟨s,c,x,y,d⟩⟩
  cases u with
  | nil => cases c <;> rfl
  | cons v u =>
    cases c <;> cases u <;>
      simp [trim,keep,embedNode18,ruleJacobian18,embedCode18,dotInt]

-- An exact factorization of the old box obligation.
private theorem splitBox (o : MultiOp19) (bs : List Box) (ps : List Nat) (f : Nat → Int) :
    checkDomainBoxes19 bs (ps.map f) =
    (checkDomainBoxes19 (keep o bs) ((keep o ps).map f) &&
     checkDomainBoxes19 (cut o bs) ((cut o ps).map f)) := by
  cases o <;> cases bs <;> cases ps <;> simp [keep,cut,checkDomainBoxes19]

def side (x : List Int) : MultiDAG19 → List Int → Bool
  | [], _ => true
  | n :: a, acc =>
    checkDomainBoxes19 (cut n.op n.domainBox)
      ((cut n.op n.parents).map (fun p => (acc[p]?).getD 0)) &&
      side x a (evalMultiStep19 x acc n)

theorem splitLoop (x : List Int) (a : MultiDAG19) (acc : List Int) :
    allStepsInBoxLoop19 x a acc = true ↔
      allStepsInBoxLoop19 x (a.map trim) acc = true ∧ side x a acc = true := by
  induction a generalizing acc with
  | nil => exact ⟨fun _ => ⟨rfl,rfl⟩,fun _ => rfl⟩
  | cons n a ih =>
    simp only [List.map_cons,allStepsInBoxLoop19,side,Bool.and_eq_true,step,ih]
    rw [splitBox n.op n.domainBox n.parents,Bool.and_eq_true]
    simp only [trim]
    exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩,
           fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩

theorem boxes (a : MultiDAG19) (x : List Int) :
    AllNodesInDomainBox19 a x = true ↔
      AllNodesInDomainBox19 (a.map trim) x = true ∧ side x a [] = true :=
  splitLoop x a []

-- The original two-box check is run before the strict array engine.
def issue (g : Graph) (x : Array Int) : Option (Array Int) :=
  if readable x.size 0 g then
    let a := embedGraph18WithInputs x.size g
    if AllNodesInDomainBox19 a x.toList then evalMultiArrayChecked19 (a.map trim) x
    else none
  else none

-- The historical array theorem, kept explicit in the standalone text.
def ArrayLaw : Prop :=
  ∀ (a : MultiDAG19) (x y : Array Int), evalMultiArrayChecked19 a x = some y ↔
    WellFormedDAG19 x.size a = true ∧ AllNodesInDomainBox19 a x.toList = true ∧
    y.toList = evalMulti19 a x.toList

theorem result (old : ArrayLaw) (g : Graph) (x y : Array Int) :
    issue g x = some y ↔
    (∃ t, play (lower g) x.toList = some t) ∧
    AllNodesInDomainBox19 (embedGraph18WithInputs x.size g) x.toList = true ∧
    y.toList = evalMulti19 (embedGraph18WithInputs x.size g) x.toList := by
  rw [loads x.size 0 g x.toList (by simp)]
  cases h : readable x.size 0 g with
  | false => simp [issue,h]
  | true =>
    cases b : AllNodesInDomainBox19 (embedGraph18WithInputs x.size g) x.toList with
    | false => simp [issue,h,b]
    | true =>
      have w := structureOK x.size g h
      have q := ((boxes _ _).mp b).1
      have e := values x.size g x.toList
      unfold graph at w e
      have law := old ((embedGraph18WithInputs x.size g).map trim) x y
      simp only [w,q,e,true_and] at law
      simpa [issue,h,b] using law

-- The same trimmed representation can come from incompatible source conditions.
def testRow (r : Nat) (right : Box) : Graph :=
  [⟨0,r,⟨.weight 0,.constant 7,⟨1,1⟩,right,0⟩⟩]

theorem lostAddress :
    graph 1 (testRow 0 ⟨1,1⟩) = graph 1 (testRow 1 ⟨1,1⟩) ∧
    readable 1 0 (testRow 0 ⟨1,1⟩) = true ∧
    play (lower (testRow 1 ⟨1,1⟩)) [1] = none ∧
    issue (testRow 1 ⟨1,1⟩) #[1] = none := ⟨rfl,rfl,rfl,rfl⟩

theorem lostBox :
    graph 1 (testRow 0 ⟨1,1⟩) = graph 1 (testRow 0 ⟨0,0⟩) ∧
    play (lower (testRow 0 ⟨0,0⟩)) [1] = some [7,1] ∧
    issue (testRow 0 ⟨1,1⟩) #[1] = some #[1,7] ∧
    issue (testRow 0 ⟨0,0⟩) #[1] = none ∧
    side [1] (embedGraph18WithInputs 1 (testRow 0 ⟨0,0⟩)) [] = false :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem noBoxRecovery :
    ¬ ∃ gate : MultiDAG19 → Array Int → Option (Array Int),
      ∀ (g : Graph) (x : Array Int), gate (graph x.size g) x = issue g x := by
  rintro ⟨gate,eq⟩
  have a := eq (testRow 0 ⟨1,1⟩) #[1]
  have b := eq (testRow 0 ⟨0,0⟩) #[1]
  have z : (some (#[1,7] : Array Int) : Option (Array Int)) = none :=
    lostBox.2.2.1.symm.trans (a.symm.trans (b.trans lostBox.2.2.2.1))
  contradiction

end StrictStack29
