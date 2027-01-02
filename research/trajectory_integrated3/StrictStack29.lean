import StrictArray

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

namespace StrictStack29
open Spine19 Graph18 Cell18

theorem issueIff (g : Graph) (x y : Array Int) :
    issue g x = some y ↔
    (∃ t, play (lower g) x.toList = some t) ∧
    AllNodesInDomainBox19 (embedGraph18WithInputs x.size g) x.toList = true ∧
    y.toList = evalMulti19 (embedGraph18WithInputs x.size g) x.toList :=
  result StrictArray.full g x y

theorem aligned (g : Graph) (x : Array Int) (t : List Int)
    (hp : play (lower g) x.toList = some t) :
    (∃ y, issue g x = some y ∧ StackAligned19 x.size g.length t y.toList) ↔
    AllNodesInDomainBox19 (embedGraph18WithInputs x.size g) x.toList = true := by
  constructor
  · rintro ⟨y,h,_⟩
    exact ((issueIff _ _ _).mp h).2.1
  · intro hb
    refine ⟨(evalMulti19 (embedGraph18WithInputs x.size g) x.toList).toArray,
      (issueIff _ _ _).mpr ⟨⟨t,hp⟩,hb,List.toList_toArray⟩,?_⟩
    rw [List.toList_toArray]
    simpa only [Array.length_toList] using evalMulti19_embedGraph18WithInputs g x.toList t hp

end StrictStack29
