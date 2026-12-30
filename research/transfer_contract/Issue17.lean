import Kernel17

namespace Issue17
open Clocked Bridge Kernel17

variable {f : Origin.Image} {J : Type}

def triangle : Nat → Nat
  | 0 => 0
  | n+1 => n+1 + triangle n

theorem triangular (n : Nat) : 2*triangle n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [triangle,Nat.mul_add,ih]
    grind

-- A strict validator checks every suffix of the dot, even on rejection.
def dots (x : Ports f) (w : Nat) : List (Reg f × Reg f) → Bool × Nat
  | [] => (true,0)
  | (q,k)::l =>
    let h := dots x w l
    (span w (x q) && span w (x k) && span w (x q*x k) &&
      span w (dot x ((q,k)::l)) && h.1, 4 + 2*(l.length+1) + h.2)

theorem dotBill (x : Ports f) (w : Nat) (l : List (Reg f × Reg f)) :
    dots x w l = (dotOK x w l,4*l.length+2*triangle l.length) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨q,k⟩ := e
    simp only [dots,ih,dotOK,List.length_cons,triangle,Prod.mk.injEq]
    exact ⟨trivial,by omega⟩

def probe (t : Int) : List (Int × Int) → Option Int × Nat
  | [] => (none,0)
  | (i,v)::l =>
    if t = i then (some v,1) else
      let s := probe t l
      (s.1,1+s.2)

theorem scan (t : Int) (l : List (Int × Int)) :
    (probe t l).1 = lookup t l ∧ (probe t l).2 ≤ l.length := by
  induction l with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons e l ih =>
    obtain ⟨i,v⟩ := e
    by_cases h : t = i
    · simp [probe,lookup,h]
    · simp only [probe,lookup,if_neg h,List.length_cons]
      exact ⟨ih.1,by have t0 := ih.2; omega⟩

-- Port reads plus table-key probes. Three dot addresses, two lookups,
-- three V loads and one suffix validation per visited prefix column.
def prefixRun (r : Row f) (x : Ports f) :
    List (Column f) → Int → Int → Bool × Nat
  | [], _, _ => (true,0)
  | c::l,u,z =>
    let a := mass r x c
    let t := u + a*x c.value
    let b := z + a
    let q := probe (address r x c) r.table
    let d := dots x r.width c.keys
    let good := q.1.isSome && decide (0 ≤ a) && d.1 &&
      span r.width (address r x c) && span r.width a &&
      span r.width (x c.value) && span r.width (a*x c.value) &&
      span r.width t && span r.width b
    let here := 6*c.keys.length + 2*q.2 + 3 + d.2
    if good then
      let v := prefixRun r x l t b
      (v.1,here + v.2)
    else (false,here)

def prefixMax (r : Row f) : List (Column f) → Nat
  | [] => 0
  | c::l => (10*c.keys.length + 2*triangle c.keys.length +
             2*r.table.length + 3) + prefixMax r l

theorem prefixBill (r : Row f) (x : Ports f) (l : List (Column f)) (u z : Int) :
    (prefixRun r x l u z).1 = prefixes r x l u z ∧
    (prefixRun r x l u z).2 ≤ prefixMax r l := by
  induction l generalizing u z with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons c l ih =>
    have t := scan (address r x c) r.table
    have b := ih (u+mass r x c*x c.value) (z+mass r x c)
    simp only [prefixRun,prefixes,prefixMax,dotBill,t.1]
    split
    · rename_i ok
      rw [ok,Bool.true_and]
      exact ⟨b.1,by have h := b.2; have h' := t.2; omega⟩
    · rename_i no
      have off := Bool.eq_false_iff.mpr no
      rw [off,Bool.false_and]
      exact ⟨rfl,by have h := t.2; omega⟩

def probes (r : Row f) (x : Ports f) : List (Column f) → Nat
  | [] => 0
  | c::l => (probe (address r x c) r.table).2 + probes r x l

theorem scans (r : Row f) (x : Ports f) (l : List (Column f)) :
    probes r x l ≤ l.length*r.table.length := by
  induction l with
  | nil => simp [probes]
  | cons c l ih =>
    rw [probes,List.length_cons,Nat.succ_mul]
    have h := (scan (address r x c) r.table).2
    omega

-- One mass pass touches the Q/K addresses and the searched table keys.
def lane (r : Row f) (x : Ports f) :=
  let l := seen r.cols
  pull l + probes r x l

def upper (r : Row f) := pull (seen r.cols) + (seen r.cols).length*r.table.length

theorem laneBound (r : Row f) (x : Ports f) : lane r x ≤ upper r :=
  Nat.add_le_add_left (scans r x (seen r.cols)) _

-- The two explicit sums and the sums inside out are counted separately.
-- We allow one extra V per denominator pass.
def assess (r : Row f) (x : Ports f) :=
  let l := seen r.cols
  let q := prefixRun r x l 0 0
  let a := den r x l
  let u := num r x l
  (q.1 && span r.width (x r.residual) && span r.width (out r x) &&
    decide (0 < r.floorVal ∧ r.floorVal ≤ a ∧ a < (2^r.width:Int) ∧
      -(2^r.width:Int) < u ∧ u < (2^r.width:Int)), q.2+4*lane r x+2)

def pre (r : Row f) := prefixMax r (seen r.cols) + 4*upper r + 2

theorem readiness (r : Row f) (x : Ports f) :
    (assess r x).1 = ready r x ∧ (assess r x).2 ≤ pre r := by
  have p := prefixBill r x (seen r.cols) 0 0
  simp only [assess,ready,pre,p.1]
  exact ⟨trivial,by have i := p.2; have j := laneBound r x; omega⟩

def meter (r : Row f) (x : Ports f) :=
  let a := assess r x
  if a.1 then (some (emit r x),a.2 + lane r x + 1)
  else (none,a.2)

def cap (r : Row f) := pre r + upper r + 1

theorem metered (r : Row f) (x : Ports f) :
    (meter r x).1 = issue r x ∧
    (meter r x).2 ≤ cap r ∧
    (issue r x = none → (meter r x).2 ≤ pre r) ∧
    (∀ v n, issue r x = some (v,n) →
      (meter r x).2 = (assess r x).2 + n + probes r x (seen r.cols)) := by
  have p := readiness r x
  have j := laneBound r x
  have i := p.2
  cases h : ready r x with
  | false =>
    simp [meter,p.1,issue,h,cap]
    all_goals omega
  | true =>
    have exactCall := issued r x h
    simp only [issue,h,if_true] at exactCall
    simp only [meter,p.1,h,if_true,issue,cap]
    refine ⟨trivial,by omega,?_,?_⟩
    · intro no; contradiction
    · intro v n eq
      have pair := Option.some.inj (exactCall.symm.trans eq)
      have en : calls r = n := congrArg Prod.snd pair
      unfold calls at en
      simp only [lane]
      omega

-- Test both formats. Five additional mass passes per side cover
-- the two denominators, budget, numerator and reference output.
def testCost (r : Row f) (x y : Ports f) :=
  (assess r x).2 + (assess r y).2 + 5*(lane r x + lane r y) + 2

def testCap (r : Row f) := 2*pre r + 10*upper r + 2

def construction (d : Rig f J) (r : Row f) : List (Input f) → Nat
  | [] => 0
  | z::l => testCost r (score d z) (ideal d z) + construction d r l

theorem built (d : Rig f J) (r : Row f) (l : List (Input f)) :
    construction d r l ≤ l.length*testCap r := by
  induction l with
  | nil => simp [construction]
  | cons z l ih =>
    have a := (readiness r (score d z)).2
    have b := (readiness r (ideal d z)).2
    have u := laneBound r (score d z)
    have v := laneBound r (ideal d z)
    rw [construction,List.length_cons,Nat.succ_mul]
    unfold testCost
    unfold testCap at *
    omega

-- In a sequential table, each fresh key is checked against its tail.
def duplicateProbes : List (Int × Int) → Nat
  | [] => 0
  | a::t => (probe a.1 t).2 + duplicateProbes t

theorem tableWork (t : List (Int × Int)) :
    duplicateProbes t ≤ triangle t.length := by
  induction t with
  | nil => exact Nat.le_refl _
  | cons a t ih =>
    rw [duplicateProbes,List.length_cons,triangle]
    have h := (scan a.1 t).2
    omega

def setup (r : Row f) := assets r + 2*r.table.length + r.cols.length + triangle r.table.length
def buildCap (r : Row f) (n : Nat) := setup r + n*testCap r

theorem buildBound (d : Rig f J) (r : Row f) (l : List (Input f)) :
    assets r + 2*r.table.length + r.cols.length + duplicateProbes r.table +
      construction d r l ≤ buildCap r l.length := by
  exact Nat.add_le_add (Nat.add_le_add_left (tableWork r.table) _) (built d r l)

private def fixture : Origin.Image :=
  let n : Origin.Node := ⟨⟨0,0,0,0,0⟩,.add,.material 0,.material 0⟩
  ⟨3,0,[],[n,n,n]⟩

private def values : Ports fixture := fun i => if i.val = 0 then 1 else if i.val = 1 then 7 else -7
private def i0 : Reg fixture := ⟨0,by decide⟩
private def i1 : Reg fixture := ⟨1,by decide⟩
private def i2 : Reg fixture := ⟨2,by decide⟩
private def line : List (Reg fixture × Reg fixture) := [(i0,i1),(i0,i1),(i0,i2)]

theorem reversal :
    dot values line = 7 ∧ dot values line.reverse = 7 ∧
    dotOK values 3 line = true ∧ dotOK values 3 line.reverse = false := by decide

private def leftOK : List (Reg fixture × Reg fixture) → Int → Bool
  | [],_ => true
  | (q,k)::l,t =>
    let z := t + values q * values k
    span 3 z && leftOK l z

def OrderTest : Prop :=
    dot values line = 7 ∧ dot values line.reverse = 7 ∧
    dotOK values 3 line = true ∧ dotOK values 3 line.reverse = false ∧
    leftOK line 0 = false ∧ leftOK line.reverse 0 = true

theorem bothOrders : OrderTest := by
  obtain ⟨a,b,c,d⟩ := reversal
  exact ⟨a,b,c,d,by decide,by decide⟩

-- Int on the checking side is wider than the streamed accumulator.
private def testRow : Row fixture :=
  ⟨i0,i0,1,[(0,1)],[⟨true,[],0,i2⟩,⟨true,[],0,i1⟩,⟨true,[],0,i1⟩],1,3⟩

private def sample : Ports fixture := fun i => if i.val = 0 then 0 else values i

theorem wideValidator :
    ready testRow sample = true ∧
    num testRow sample testRow.cols = 7 ∧
    num testRow sample testRow.cols.tail = 14 ∧
    span testRow.width (num testRow sample testRow.cols.tail) = false := by decide

structure Accounted (d : Rig f J) (chart : Window.Chart f) (r : Row f) (F : Int) (p : Limit) : Prop where
  suffix : ∀ n, 2*triangle n = n*(n+1)
  orders : OrderTest
  fitsEmit : fits r p
  allInputs : ∀ x : Ports f, (meter r x).1 = issue r x ∧ (meter r x).2 ≤ cap r ∧
    (issue r x = none → (meter r x).2 ≤ pre r) ∧
    (∀ v n, issue r x = some (v,n) →
      (meter r x).2 = (assess r x).2 + n + probes r x (seen r.cols))
  checked : construction d r chart.rows ≤ chart.rows.length*testCap r
  cold : assets r + 2*r.table.length + r.cols.length + duplicateProbes r.table +
    construction d r chart.rows ≤ buildCap r chart.rows.length
  accepted : ∀ z ∈ chart.rows, test r (score d z) (ideal d z) F p = true

theorem certificate (d : Rig f J) (chart : Window.Chart f) (r : Row f) (F : Int) (p : Limit)
    (attention : check d chart r F p = true) : Accounted d chart r F p := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at attention
  exact ⟨triangular,bothOrders,attention.1.1.1.1,metered r,built d r chart.rows,buildBound d r chart.rows,attention.2⟩

end Issue17
