import GroupD19
import Graph18

namespace Envelope34
open GroupD19 Cell18

/- A fresh bit separate from the n assignment slots is the second parent of
   the new AND gate. The previous gates are the existing 3-CNF evaluator. -/
def gated (f : Formula3CNF19) (xs : List Bool) (fresh : Bool) : Bool :=
  evalFormula3CNF19 xs f && fresh

def Constant (n : Nat) (f : Formula3CNF19) : Prop :=
  ∃ value : Bool, ∀ xs : List Bool, xs.length = n → ∀ b, gated f xs b = value

theorem constantIff (n : Nat) (f : Formula3CNF19) :
    Constant n f ↔ ¬ ∃ xs : List Bool, xs.length = n ∧ cnfCheckLoss19 f xs = 0 := by
  rw [zero_loss_input_search_iff_3sat19]
  constructor
  · rintro ⟨value,h⟩ ⟨xs,w,ok⟩
    have e := (h xs w false).trans (h xs w true).symm
    simp [gated,ok] at e
  · intro no
    refine ⟨false, ?_⟩
    intro xs w b
    cases e : evalFormula3CNF19 xs f with
    | false => simp [gated,e]
    | true => exact False.elim (no ⟨xs,w,e⟩)

theorem twoWitnesses (n : Nat) (f : Formula3CNF19) :
    ¬ Constant n f ↔
      ∃ xs : List Bool, xs.length = n ∧ gated f xs false ≠ gated f xs true := by
  constructor
  · intro bad
    have ex : ∃ xs : List Bool, xs.length = n ∧ cnfCheckLoss19 f xs = 0 :=
      Classical.byContradiction (fun h => bad ((constantIff n f).mpr h))
    obtain ⟨xs,w,ok⟩ := (zero_loss_input_search_iff_3sat19 n f).mp ex
    exact ⟨xs,w,by simp [gated,ok]⟩
  · rintro ⟨xs,w,diff⟩ ⟨_,h⟩
    exact diff ((h xs w false).trans (h xs w true).symm)

/- Integer fragment with exact point semantics and a separate abstract
   interpreter. The two evaluators share Graph18's checked immutable slots. -/
inductive Gate where
  | plus | minus | lower | upper
  | scale (k : Int)

def evalGate : Gate → Int → Int → Int
  | .plus, x, y => x + y
  | .minus, x, y => x - y
  | .lower, x, y => min x y
  | .upper, x, y => max x y
  | .scale k, x, _ => k * x

def hull : Gate → Box → Box → Box
  | .plus, a, b => ⟨a.lo + b.lo, a.hi + b.hi⟩
  | .minus, a, b => ⟨a.lo - b.hi, a.hi - b.lo⟩
  | .lower, a, b => ⟨min a.lo b.lo, min a.hi b.hi⟩
  | .upper, a, b => ⟨max a.lo b.lo, max a.hi b.hi⟩
  | .scale k, a, _ =>
    if 0 ≤ k then ⟨k * a.lo, k * a.hi⟩ else ⟨k * a.hi, k * a.lo⟩

theorem localSound (op : Gate) (a b : Box) (x y : Int)
    (hx : a.covers x) (hy : b.covers y) :
    (hull op a b).covers (evalGate op x y) := by
  unfold Box.covers at *
  cases op with
  | scale k =>
    simp only [hull, evalGate]
    split
    · rename_i hk
      exact ⟨Int.mul_le_mul_of_nonneg_left hx.1 hk, Int.mul_le_mul_of_nonneg_left hx.2 hk⟩
    · rename_i hk
      have hn : 0 ≤ -k := by omega
      have l := Int.mul_le_mul_of_nonneg_left hx.1 hn
      have r := Int.mul_le_mul_of_nonneg_left hx.2 hn
      simp only [Int.neg_mul] at l r
      change k * a.hi ≤ k * x ∧ k * x ≤ k * a.lo
      omega
  | _ => simp only [hull,evalGate]; omega

abbrev Net := List (Graph18.Node Gate)
def run := Graph18.eval evalGate
def bound := Graph18.eval hull

def Covers (bs : List Box) (xs : List Int) : Prop :=
  bs.length = xs.length ∧ ∀ i : Nat, ∀ a, bs[i]? = some a →
    ∃ x, xs[i]? = some x ∧ Box.covers a x

private theorem push {bs : List Box} {xs : List Int} (h : Covers bs xs)
    {a : Box} {x : Int} (hax : a.covers x) : Covers (a :: bs) (x :: xs) := by
  refine ⟨congrArg Nat.succ h.1, ?_⟩
  intro i b read
  cases i with
  | zero =>
    have eq : a = b := Option.some.inj read
    exact ⟨x, rfl, eq ▸ hax⟩
  | succ i => exact h.2 i b read

theorem sound (g : Net) (bs out : List Box) (xs : List Int)
    (initial : Covers bs xs) (verified : bound g bs = some out) :
    out.length = g.length + bs.length ∧
    ∃ ys, run g xs = some ys ∧ Covers out ys := by
  unfold bound at verified
  unfold run
  induction g generalizing xs bs with
  | nil =>
    have eq : bs = out := Option.some.inj verified
    subst out
    exact ⟨by simp, xs, rfl, initial⟩
  | cons n ns ih =>
    cases l : bs[n.lhs]? with
    | none => simp [Graph18.eval,l] at verified
    | some a =>
      cases r : bs[n.rhs]? with
      | none => simp [Graph18.eval,l,r] at verified
      | some b =>
        simp only [Graph18.eval,l,r] at verified
        obtain ⟨x,ex,hx⟩ := initial.2 _ _ l
        obtain ⟨y,ey,hy⟩ := initial.2 _ _ r
        obtain ⟨len,ys,ok,inside⟩ :=
          ih _ _ (push initial (localSound n.op a b x y hx hy)) verified
        refine ⟨?_,ys,?_,inside⟩
        · simp only [List.length_cons] at len ⊢
          omega
        · simp only [Graph18.eval,ex,ey]
          exact ok

def certify (g : Net) (boxes : List Box) (port : Nat) : Option Int := do
  let out ← bound g boxes
  let a ← out[port]?
  if a.lo = a.hi then some a.lo else none

theorem constantAt (g : Net) (bs : List Box) (port : Nat) (v : Int)
    (signed : certify g bs port = some v) :
    ∀ xs, Covers bs xs → ∃ ys, run g xs = some ys ∧ ys[port]? = some v := by
  intro xs hx
  cases h : bound g bs with
  | none => simp [certify,h] at signed
  | some out =>
    cases t : out[port]? with
    | none => simp [certify,h,t] at signed
    | some a =>
      by_cases eq : a.lo = a.hi
      · have val : a.lo = v := by simpa [certify,h,t,eq] using signed
        obtain ⟨_,ys,ok,co⟩ := sound g bs out xs hx h
        obtain ⟨z,read,hz⟩ := co.2 _ _ t
        unfold Box.covers at hz
        have zv : z = v := by omega
        exact ⟨ys,ok,zv ▸ read⟩
      · simp [certify,h,t,eq] at signed

/- Once a parent is dominated, the output cannot change with its value
   in the given range. This says nothing about separate evidence duties. -/
theorem deadParent (a b : Box) (ordered : a.hi ≤ b.lo) (x y : Int)
    (hx : a.covers x) (hy : b.covers y) :
    evalGate .lower x y = x ∧ evalGate .upper x y = y ∧
    (∀ y', b.covers y' → evalGate .lower x y' = evalGate .lower x y) ∧
    (∀ x', a.covers x' → evalGate .upper x' y = evalGate .upper x y) := by
  unfold Box.covers at *
  simp only [evalGate]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro y' h
    omega
  · intro x' h
    omega

/- Every node has fan-in two. A lookup of relative age i inspects at
   most i+1 list cells. Count both parent reads even when they alias. -/
def visits : Net → Nat
  | [] => 0
  | n::ns => n.lhs + 1 + (n.rhs + 1) + visits ns

theorem readBound (g : Net) (bs out : List Box) (ok : bound g bs = some out) :
    visits g ≤ g.length * (2 * (bs.length + g.length)) := by
  unfold bound at ok
  induction g generalizing bs with
  | nil => simp [visits]
  | cons n ns ih =>
    cases l : bs[n.lhs]? with
    | none => simp [Graph18.eval,l] at ok
    | some a =>
      cases r : bs[n.rhs]? with
      | none => simp [Graph18.eval,l,r] at ok
      | some b =>
        simp only [Graph18.eval,l,r] at ok
        have hh := ih _ ok
        have hl := (List.getElem?_eq_some_iff.mp l).choose
        have hr := (List.getElem?_eq_some_iff.mp r).choose
        simp only [List.length_cons] at hh
        rw [show bs.length + 1 + ns.length = bs.length + (ns.length+1) by omega] at hh
        rw [visits,List.length_cons,Nat.succ_mul ns.length]
        omega

/- A single immutable value is read twice. Independent endpoint
   arithmetic is sound but can lose exactness. -/
theorem aliasGap :
    let g : Net := [⟨0,0,.minus⟩]
    (∀ x : Int, run g [x] = some [0,x]) ∧
    certify g [⟨0,1⟩] 0 = none ∧ certify g [⟨0,1⟩] 2 = none ∧
    bound [⟨1,0,.plus⟩] [⟨0,1⟩] = none := by
  refine ⟨?_,rfl,rfl,rfl⟩
  intro x
  simp [run,Graph18.eval,evalGate]

section Corners
variable {I : Type}

def Member (boxes : I → Box) (x : I → Int) : Prop :=
  ∀ i, (boxes i).covers (x i)

def Before (inc : I → Bool) (x y : I → Int) : Prop :=
  ∀ i, if inc i then x i ≤ y i else y i ≤ x i

def first (boxes : I → Box) (inc : I → Bool) : I → Int :=
  fun i => if inc i then (boxes i).lo else (boxes i).hi

def last (boxes : I → Box) (inc : I → Bool) : I → Int :=
  fun i => if inc i then (boxes i).hi else (boxes i).lo

def Polar (boxes : I → Box) (inc : I → Bool) (f : (I → Int) → Int) : Prop :=
  ∀ x y, Member boxes x → Member boxes y → Before inc x y → f x ≤ f y

theorem extrema (boxes : I → Box) (inc : I → Bool) (f : (I → Int) → Int)
    (valid : ∀ i, (boxes i).lo ≤ (boxes i).hi) (mono : Polar boxes inc f) :
    Member boxes (first boxes inc) ∧ Member boxes (last boxes inc) ∧
    ∀ x, Member boxes x → f (first boxes inc) ≤ f x ∧ f x ≤ f (last boxes inc) := by
  have hL : Member boxes (first boxes inc) := by
    intro i
    have := valid i
    unfold Box.covers first
    split <;> omega
  have hH : Member boxes (last boxes inc) := by
    intro i
    have := valid i
    unfold Box.covers last
    split <;> omega
  refine ⟨hL,hH,?_⟩
  intro x hx
  constructor
  · apply mono _ _ hL hx
    intro i
    have h := hx i
    cases hi : inc i <;> simp [first,hi,h.1,h.2]
  · apply mono _ _ hx hH
    intro i
    have h := hx i
    cases hi : inc i <;> simp [last,hi,h.1,h.2]

theorem cornersIff (boxes : I → Box) (inc : I → Bool) (f : (I → Int) → Int)
    (valid : ∀ i, (boxes i).lo ≤ (boxes i).hi) (mono : Polar boxes inc f) :
    f (first boxes inc) = f (last boxes inc) ↔
    ∃ v, ∀ x, Member boxes x → f x = v := by
  obtain ⟨hl,hh,rng⟩ := extrema boxes inc f valid mono
  constructor
  · intro eq
    refine ⟨f (first boxes inc), ?_⟩
    intro x hx
    have h := rng x hx
    omega
  · rintro ⟨v,hv⟩
    exact (hv _ hl).trans (hv _ hh).symm

end Corners

private def unitBox : Bool → Box := fun _ => ⟨0,1⟩
private def diff (x : Bool → Int) := x true - x false

theorem linkedSlots :
    Polar unitBox id diff ∧
    (∀ x, Member unitBox x → x true = x false → diff x = 0) ∧
    diff (first unitBox id) = -1 ∧ diff (last unitBox id) = 1 ∧
    (∀ (x : Bool → Int) (b : Int),
      (fun i : Bool => if i then x true else b) true = x true) ∧
    (∀ x y : Bool → Int, x true = x false → y true = y false →
      x false = y false → x true = y true) ∧
    (∃ x y, Member unitBox x ∧ Member unitBox y ∧
      x true = x false ∧ y true = y false ∧ x true ≠ y true) := by
  refine ⟨?_,?_,rfl,rfl,fun _ _ => rfl,?_,?_⟩
  · intro x y _ _ h
    have a : x true ≤ y true := h true
    have b : y false ≤ x false := h false
    unfold diff
    omega
  · intro x _ h
    unfold diff
    omega
  · intro x y a b c
    omega
  · refine ⟨fun _ => 0,fun _ => 1,?_,?_,rfl,rfl,by decide⟩
    · intro i
      change (0:Int) ≤ 0 ∧ (0:Int) ≤ 1
      decide
    · intro i
      change (0:Int) ≤ 1 ∧ (1:Int) ≤ 1
      decide

/- Compositional exactness for separated physical input supports.
   An endpoint witness is a full assignment, not a witness per wire. -/
section Separated
variable {I : Type}

def endAt (b : Box) (top : Bool) : Int := if top then b.hi else b.lo

structure Tight (boxes : I → Box) (deps : I → Bool) (f : (I → Int) → Int)
    (range : Box) : Prop where
  depends : ∀ x y, (∀ i, deps i = true → x i = y i) → f x = f y
  inside : ∀ x, Member boxes x → range.covers (f x)
  reached : ∀ top, ∃ x, Member boxes x ∧ f x = endAt range top

theorem inputTight [DecidableEq I] (boxes : I → Box) (i : I)
    (valid : ∀ j, (boxes j).lo ≤ (boxes j).hi) :
    Tight boxes (fun j => decide (i = j)) (fun x => x i) (boxes i) := by
  refine ⟨fun _ _ h => h i (by simp),fun _ h => h i,?_⟩
  intro top
  refine ⟨fun j => endAt (boxes j) top,?_,rfl⟩
  intro j
  have := valid j
  change (boxes j).covers (endAt (boxes j) top)
  unfold Box.covers endAt
  split <;> omega

private theorem witnesses (op : Gate) (a b : Box) (top : Bool) :
    ∃ l r, evalGate op (endAt a l) (endAt b r) = endAt (hull op a b) top := by
  cases op with
  | plus | lower | upper => exact ⟨top,top,by cases top <;> rfl⟩
  | minus => exact ⟨top,!top,by cases top <;> rfl⟩
  | scale k =>
    by_cases h : 0 ≤ k
    · exact ⟨top,top,by cases top <;> simp [evalGate,hull,endAt,h]⟩
    · exact ⟨!top,top,by cases top <;> simp [evalGate,hull,endAt,h]⟩

theorem joinTight (op : Gate) {boxes : I → Box} {u v : I → Bool}
    {f g : (I → Int) → Int} {a b : Box} (hf : Tight boxes u f a)
    (hg : Tight boxes v g b) (sep : ∀ i, u i = true → v i = false) :
    Tight boxes (fun i => u i || v i)
      (fun x => evalGate op (f x) (g x)) (hull op a b) := by
  constructor
  · intro x y h
    have xf := hf.depends x y (fun i hu => h i (by simp [hu]))
    have xg := hg.depends x y (fun i hv => h i (by simp [hv]))
    rw [xf,xg]
  · intro x hx
    exact localSound _ _ _ _ _ (hf.inside x hx) (hg.inside x hx)
  · intro top
    obtain ⟨l,r,eq⟩ := witnesses op a b top
    obtain ⟨x,hx,fx⟩ := hf.reached l
    obtain ⟨y,hy,gy⟩ := hg.reached r
    let z : I → Int := fun i => if u i then x i else y i
    have ok : Member boxes z := by
      intro i
      dsimp [z]
      split
      · exact hx i
      · exact hy i
    have fz := hf.depends z x (fun i hu => by simp [z,hu])
    have gz := hg.depends z y (fun i hv => by
      have hu : u i ≠ true := fun e => by simp [sep i e] at hv
      simp [z,hu])
    refine ⟨z,ok,?_⟩
    rw [fz,gz,fx,gy,eq]

end Separated

end Envelope34
