import CramerMeter73
import Mathlib.Data.List.Sublists

namespace CandidateLoop73
open CramerMeter73 IntegerCramer73 CramerWidth73 RationalVertices73
open scoped BigOperators Matrix

abbrev Bank (s d : Nat) := Vector (Vector Measured (d+1)) s
def prepare {s d : Nat} (a : Fin s→Fin d→ℚ) (b : Fin s→ℚ) : Bank s d :=
  Vector.ofFn fun i=>Vector.ofFn fun j=>clearRun (augRow (a i) (b i)) j
def entry {s d : Nat} (t : Bank s d) (i : Fin s) (j : Fin (d+1)) : Int := t[i][j].value
def coef {s d : Nat} (t : Bank s d) (i : Fin s) (j : Fin d) : Int := entry t i j.castSucc
def rhs {s d : Nat} (t : Bank s d) (i : Fin s) : Int := entry t i (Fin.last d)

theorem prepare_coef {s d : Nat} (a : Fin s→Fin d→ℚ) (b : Fin s→ℚ) (i : Fin s) (j : Fin d) :
    coef (prepare a b) i j=intRow (a i) (b i) j := by
  simp [coef,entry,prepare,intRow,(clearRun_exact _ _).1]
  rfl
theorem prepare_rhs {s d : Nat} (a : Fin s→Fin d→ℚ) (b : Fin s→ℚ) (i : Fin s) :
    rhs (prepare a b) i=intRhs (a i) (b i) := by
  simp [rhs,entry,prepare,intRhs,(clearRun_exact _ _).1]
  rfl

def prepWork {s d : Nat} (t : Bank s d) : Work :=
  combineWork (fun x : Fin s×Fin (d+1)=>t[x.1][x.2].work)
    ((List.finRange s).flatMap fun i=>(List.finRange (d+1)).map fun j=>(i,j)) Work.zero

theorem prepare_visits {s d : Nat} (a : Fin s→Fin d→ℚ) (b : Fin s→ℚ) :
    (prepWork (prepare a b)).visits=s*(d+1)*d := by
  rw [prepWork,combineWork_visits]
  simp only [Work.zero,zero_add]
  have eq:(fun x : Fin s×Fin (d+1)=>(prepare a b)[x.1][x.2].work.visits)=fun _=>d := by
    funext x
    simp [prepare,(clearRun_exact _ _).2]
  rw [eq,List.map_const',List.sum_replicate_nat]
  simp [List.length_flatMap,List.length_finRange,List.map_const',Nat.mul_assoc]

def selectedA {s d : Nat} (t : Bank s d) (pick : Fin d→Fin s) : Matrix (Fin d) (Fin d) Int :=
  fun i j=>coef t (pick i) j
def selectedB {s d : Nat} (t : Bank s d) (pick : Fin d→Fin s) : Fin d→Int :=
  fun i=>rhs t (pick i)

theorem selected_clearA {s d : Nat} (a : Fin s→Fin d→ℚ) (b : Fin s→ℚ) (p : Fin d→Fin s) :
    selectedA (prepare a b) p=clearA (matrix a p) (fun i=>b (p i)) := by
  ext i j
  rw [selectedA,prepare_coef]
  rfl
theorem selected_clearB {s d : Nat} (a : Fin s→Fin d→ℚ) (b : Fin s→ℚ) (p : Fin d→Fin s) :
    selectedB (prepare a b) p=clearB (matrix a p) (fun i=>b (p i)) := by
  funext i
  rw [selectedB,prepare_rhs]
  rfl

-- The vector of d measured numerators is actually materialized once, not
-- a function that recomputes a determinant on every access.
def numerators {d : Nat} (A : Matrix (Fin d) (Fin d) Int) (b : Fin d→Int) : Vector Measured d :=
  Vector.ofFn fun j=>detRun d 0 (A.updateCol j b)

def retainedBits {d : Nat} (ns : Vector Measured d) (D : Int) : Nat :=
  (ns.toList.map fun n=>width n.value+1).sum+width D+1

def solveRun {s d : Nat} (t : Bank s d) (pick : Fin d→Fin s) : Option (RawPoint d)×Work :=
  let A:=selectedA t pick
  let b:=selectedB t pick
  let delta:=detRun d 0 A
  if delta.value=0 then (none,delta.work)
  else
    let nums:=numerators A b
    let w:=combineWork (fun j : Fin d=>nums[j].work.hold (retainedBits nums delta.value))
      (List.finRange d) delta.work
    let fee:=retainedBits nums delta.value+2
    (fromDet delta.value (fun j=>nums[j].value),w.seq (Work.one fee fee fee 0))

theorem solveRun_same {s d : Nat} (a : Fin s→Fin d→ℚ) (b : Fin s→ℚ) (p : Fin d→Fin s) :
    (solveRun (prepare a b) p).1=solveInt (matrix a p) (fun i=>b (p i)) := by
  unfold solveRun solveInt
  rw [selected_clearA,selected_clearB]
  simp only [detRun_exact]
  split
  · rename_i z
    simp [fromDet,z]
  · have e:(fun j : Fin d=>(numerators (clearA (matrix a p) (fun i=>b (p i)))
        (clearB (matrix a p) (fun i=>b (p i))))[j].value)=
        (clearA (matrix a p) (fun i=>b (p i))).cramer (clearB (matrix a p) (fun i=>b (p i))) := by
      funext j; simp [numerators,detRun_exact,Matrix.cramer_apply]
    rw [e]

def checkPrepared {s d : Nat} (t : Bank s d) (i : Fin s) (p : RawPoint d) : Bool×Work :=
  let left:=dotRun (coef t i) p.num
  let right:=mulM (rhs t i) p.den
  let fee:=pairWidth left.value right.value+1
  (left.value≤right.value,(left.work.seq right.work).seq (Work.one fee fee (4*fee) 0))

theorem checkPrepared_exact {s d : Nat} (a : Fin s→Fin d→ℚ) (b : Fin s→ℚ) (i : Fin s) (p : RawPoint d) :
    (checkPrepared (prepare a b) i p).1=true ↔ rowValid (a i) (b i) p := by
  simp [checkPrepared,rowValid,(dotRun_exact _ _).1,(mulM_exact _ _).1,prepare_coef,prepare_rhs]

def checks {s d : Nat} (t : Bank s d) (p : RawPoint d) :
    List (Fin s)→Bool→Work→Bool×Work
  | [],ok,w=>(ok,w)
  | i::is,ok,w=>
    let c:=checkPrepared t i p
    checks t p is (ok&&c.1) (w.seq c.2)

theorem checks_exact {s d : Nat} (t : Bank s d) (p : RawPoint d) (is : List (Fin s)) (ok : Bool) (w : Work) :
    (checks t p is ok w).1=true ↔ ok=true ∧ ∀ i∈is,(checkPrepared t i p).1=true := by
  induction is generalizing ok w with
  | nil=>simp [checks]
  | cons i is ih=>rw [checks,ih];simp [Bool.and_eq_true,and_assoc]

theorem checks_visits {s d : Nat} (t : Bank s d) (p : RawPoint d) (is : List (Fin s)) (ok : Bool) (w : Work) :
    (checks t p is ok w).2.visits=w.visits+is.length*(2*d+2) := by
  induction is generalizing ok w with
  | nil=>simp [checks]
  | cons i is ih=>
    rw [checks,ih]
    simp [checkPrepared,Work.seq,Work.one,(dotRun_exact _ _).2,(mulM_exact _ _).2.1,Nat.add_mul]
    omega

def candidateRun {s d : Nat} (t : Bank s d) (pick : Fin d→Fin s) : Option (RawPoint d)×Work :=
  let m:=solveRun t pick
  match m.1 with
  | none=>(none,m.2)
  | some p=>
    let check:=checks t p (List.finRange s) true m.2
    (if check.1 then some p else none,check.2)

theorem candidateRun_same {s d : Nat} (a : Fin s→Fin d→ℚ) (b : Fin s→ℚ) (pick : Fin d→Fin s) :
    (candidateRun (prepare a b) pick).1=candidateInt a b pick := by
  unfold candidateRun candidateInt
  dsimp only
  rw [solveRun_same]
  cases e:solveInt (matrix a pick) (fun i=>b (pick i)) with
  | none=>rfl
  | some p=>
    have h:(checks (prepare a b) p (List.finRange s) true (solveRun (prepare a b) pick).2).1=
        validInt a b p := by
      apply Bool.eq_iff_iff.mpr
      rw [checks_exact]
      simp [List.mem_finRange,checkPrepared_exact,validInt,rowValid]
    simp [h]

-- Same actual sorted d-row subsets as ComboVertices73. Lists of subsets are
-- real finite traversal structures, not free candidate oracle calls.
def picks (s d : Nat) : List (List (Fin s)) :=
  (List.finRange s).sublistsLen d

theorem picks_exact_count (s d : Nat) : (picks s d).length=s.choose d := by
  simp [picks,List.length_sublistsLen]

def pickRun {s d : Nat} (t : Bank s d) (xs : List (Fin s)) : Option (RawPoint d)×Work :=
  if h:xs.length=d then candidateRun t (fun i=>xs.get (Fin.cast h.symm i)) else (none,Work.zero)

structure Objective (d : Nat) where
  coefs : Vector Measured d
  denom : Measured

def prepareGoal {d : Nat} (a : Fin d→ℚ) : Objective d :=
  ⟨Vector.ofFn fun i=>clearRun a i,
    prodRun (fun i : Fin d=>pureInt (a i).den) (List.finRange d) (pureInt 1)⟩

def evalGoal {d : Nat} (obj : Objective d) (p : RawPoint d) : Measured×Measured :=
  (dotRun (fun i=>obj.coefs[i].value) p.num,mulM obj.denom.value p.den)

theorem evalGoal_exact {d : Nat} (a : Fin d→ℚ) (p : RawPoint d) :
    (evalGoal (prepareGoal a) p).1.value=goalNum a p ∧
    (evalGoal (prepareGoal a) p).2.value=goalDen a p := by
  have h:(prepareGoal a).denom.value=(rowDen a:Int):=by
    simp only [prepareGoal,(prodRun_exact _ _ _).1,pureInt,one_mul,rowDen]
    rw [←List.ofFn_eq_map,Fin.prod_ofFn]
    push_cast
    rfl
  exact ⟨by simp [evalGoal,prepareGoal,(dotRun_exact _ _).1,(clearRun_exact _ _).1,goalNum],
    by simp [evalGoal,(mulM_exact _ _).1,h,goalDen]⟩

abbrev Score := Int×Int
def greaterRun (new old : Score) : Bool×Work :=
  let a:=mulM old.1 new.2
  let b:=mulM new.1 old.2
  let fee:=pairWidth a.value b.value+1
  (a.value<b.value,(a.work.seq b.work).seq (Work.one fee fee (4*fee) 0))

theorem greaterRun_exact (n o : Score) :
    (greaterRun n o).1=true ↔ o.1*n.2<n.1*o.2 := by
  simp [greaterRun,(mulM_exact _ _).1]

-- Actual batch loop retaining one best candidate (each goal can have its
-- own parallel lane). Every attempt, including singular, is counted.
structure Scan (d : Nat) where
  best : Option (RawPoint d×Score)
  attempts : Nat
  work : Work

def updateBest {d : Nat} (obj : Objective d) (p : RawPoint d) (s : Scan d) : Scan d :=
  let q:=evalGoal obj p
  let score:Score:=(q.1.value,q.2.value)
  let w:=(s.work.seq q.1.work).seq q.2.work
  match s.best with
  | none=>⟨some (p,score),s.attempts,w⟩
  | some old=>
    let e:=greaterRun score old.2
    ⟨if e.1 then some (p,score) else some old,s.attempts,w.seq e.2⟩

def scan {s d : Nat} (t : Bank s d) (obj : Objective d) : List (List (Fin s))→Scan d→Scan d
  | [],a=>a
  | p::ps,a=>
    let r:=pickRun t p
    let z:Scan d:={a with attempts:=a.attempts+1,work:=a.work.seq r.2}
    let z:=match r.1 with | none=>z | some v=>updateBest obj v z
    scan t obj ps z

theorem update_attempts {d : Nat} (obj : Objective d) (p : RawPoint d) (a : Scan d) :
    (updateBest obj p a).attempts=a.attempts := by
  unfold updateBest
  split <;> rfl

theorem scan_attempts {s d : Nat} (t : Bank s d) (obj : Objective d) (xs : List (List (Fin s))) (a : Scan d) :
    (scan t obj xs a).attempts=a.attempts+xs.length := by
  induction xs generalizing a with
  | nil=>simp [scan]
  | cons x xs ih=>
    rw [scan,ih]
    cases h:(pickRun t x).1 <;> simp [update_attempts] <;> omega

def runFlag {s d : Nat} (a : Fin s→Fin d→ℚ) (b : Fin s→ℚ) (obj : Objective d) (z : Scan d) : Scan d :=
  let t:=prepare a b
  scan t obj (picks s d) {z with work:=z.work.seq (prepWork t)}

theorem flag_attempts {s d : Nat} (a : Fin s→Fin d→ℚ) (b : Fin s→ℚ) (obj : Objective d) (z : Scan d) :
    (runFlag a b obj z).attempts=z.attempts+s.choose d := by
  rw [runFlag,scan_attempts,picks_exact_count]

-- Iterate every actual legal-cone index and actual qCover flag in the
-- frozen case; keep one candidate at a time. n·2^k·C(s,d) counts actual
-- attempted candidate loops, not merely an external expected count.
open QCone73 JetBound28
def runFlags {s d : Nat} (a : QPiece→Fin s→Fin d→ℚ) (b : QPiece→Fin s→ℚ)
    (obj : QPiece→Objective d) : List QPiece→Scan d→Scan d
  | [],z=>z
  | f::fs,z=>runFlags a b obj fs (runFlag (a f) (b f) (obj f) z)

theorem runFlags_attempts {s d : Nat} (a : QPiece→Fin s→Fin d→ℚ) (b : QPiece→Fin s→ℚ)
    (obj : QPiece→Objective d) (fs : List QPiece) (z : Scan d) :
    (runFlags a b obj fs z).attempts=z.attempts+fs.length*s.choose d := by
  induction fs generalizing z with
  | nil=>simp [runFlags]
  | cons f fs ih=>rw [runFlags,ih,flag_attempts];simp [Nat.add_mul];omega

def runCones {n s d : Nat} (u : JetBound28.Vec ℚ) (ops : List (Op ℚ))
    (a : Fin n→QPiece→Fin s→Fin d→ℚ) (b : Fin n→QPiece→Fin s→ℚ)
    (obj : Fin n→QPiece→Objective d) : List (Fin n)→Scan d→Scan d
  | [],z=>z
  | i::is,z=>runCones u ops a b obj is (runFlags (a i) (b i) (obj i) (qCover u ops) z)

theorem runCones_attempts {n s d : Nat} (u : JetBound28.Vec ℚ) (ops : List (Op ℚ))
    (a : Fin n→QPiece→Fin s→Fin d→ℚ) (b : Fin n→QPiece→Fin s→ℚ)
    (obj : Fin n→QPiece→Objective d) (is : List (Fin n)) (z : Scan d) :
    (runCones u ops a b obj is z).attempts=
      z.attempts+is.length*2^FlagCount73.zeroGates ops u*s.choose d := by
  induction is generalizing z with
  | nil=>simp [runCones]
  | cons i is ih=>
    rw [runCones,ih,runFlags_attempts,FlagCount73.actual_flags]
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem actual_cones_flags_combinations {n q d : Nat} (u : JetBound28.Vec ℚ) (ops : List (Op ℚ))
    (a : Fin n→QPiece→Fin (FlagCount73.zeroGates ops u+q+2*d)→Fin d→ℚ)
    (b : Fin n→QPiece→Fin (FlagCount73.zeroGates ops u+q+2*d)→ℚ)
    (obj : Fin n→QPiece→Objective d) :
    (runCones u ops a b obj (List.finRange n) ⟨none,0,Work.zero⟩).attempts=
      n*2^FlagCount73.zeroGates ops u*(FlagCount73.zeroGates ops u+q+2*d).choose d := by
  rw [runCones_attempts,List.length_finRange]
  exact Nat.zero_add _

end CandidateLoop73
