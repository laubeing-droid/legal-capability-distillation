import Closure17

namespace Compare18
open EndToEnd

-- A unit is a bit operation, a transferred bit, or a stated external unit.
-- Each class has one common tariff on both sides of the comparison.
inductive Kind where
  | arithmetic | cache | memory | store | verify | tool | recover | labor
  deriving DecidableEq

def keys : List Kind :=
  [.arithmetic,.cache,.memory,.store,.verify,.tool,.recover,.labor]

abbrev Usage := Kind → Nat
abbrev Rate := Kind → Nat

structure Event where
  kind : Kind
  count : Nat
  width : Nat

def volume (l : List Event) : Usage := fun k =>
  (l.map fun e => if e.kind = k then e.count * e.width else 0).sum

def times (n : Nat) (a : Usage) : Usage := fun k => n * a k
def add (a b : Usage) : Usage := fun k => a k + b k

-- One nonempty accounting record even for a failed attempt. Recovery
-- contains the additional calls and all re-execution actually performed.
structure Failure where
  attempted : List Event
  recovery : List Event

def replay (f : Failure) :=
  (Event.mk .recover 1 1 :: f.attempted) ++ f.recovery

-- graph is the bit work of one complete scheduled graph invocation.
-- Costs depending on the particular case are logged separately.
structure Plan where
  graph : Nat
  assets : Nat
  build : List Event
  certify : List Event
  refresh : List Event
  execute : List Event
  evidence : List Event
  failures : List Failure
  buildPeak : Nat
  runPeak : Nat
  fastPeak : Nat

def resident (a : Plan) := a.assets + max a.buildPeak a.runPeak

def within (a : Plan) (ram fast : Nat) :=
  decide (resident a ≤ ram ∧ a.fastPeak ≤ fast)

def fixed (a : Plan) : Usage :=
  volume (⟨.store,1,a.assets⟩ :: (a.build ++ a.certify))

variable {X Z I O K : Type}
variable (q : Flow.Job X Z I O K) (x : X) (t : History I O X)

-- Same history, including the failed tool calls in that history.
-- One model evaluation per request. Terminal checks are charged separately.
def once (p : Plan) : Usage :=
  volume (⟨.arithmetic,t.length,p.graph⟩ :: ⟨.tool,1,Regression.fees q x t⟩ ::
    ⟨.verify,1,1⟩ :: (p.refresh ++ p.execute ++ p.evidence ++ p.failures.flatMap replay))

def batch (p : Plan) (n : Nat) := add (fixed p) (times n (once q x t p))

def sum (r : Rate) (a : Usage) (l : List Kind) :=
  (l.map fun k => a k * (r k + 1)).sum

def cost (r : Rate) (a : Usage) := sum r a keys

private theorem consCost (r : Rate) (a : Usage) (k : Kind) (l : List Kind) :
    sum r a (k :: l) = a k * (r k + 1) + sum r a l := by
  simp only [sum,List.map_cons,List.sum_cons]

private theorem linear (r : Rate) (a b : Usage) (n : Nat) (l : List Kind) :
    sum r (add a (times n b)) l = sum r a l + n * sum r b l := by
  induction l with
  | nil => simp [sum]
  | cons k l ih =>
    rw [consCost,consCost,consCost]
    change (a k + n * b k) * (r k + 1) + sum r (add a (times n b)) l =
      a k * (r k + 1) + sum r a l + n * (b k * (r k + 1) + sum r b l)
    rw [ih,Nat.add_mul,Nat.mul_assoc,Nat.mul_add n (_ * (r k + 1))]
    omega

theorem lifecycle (p : Plan) (n : Nat) (r : Rate) :
    cost r (batch q x t p n) = cost r (fixed p) + n * cost r (once q x t p) :=
  linear r _ _ _ keys

private theorem scaleSum (r : Rate) (a : Usage) (n : Nat) (l : List Kind) :
    sum r (times n a) l = n * sum r a l := by
  induction l with
  | nil => simp [sum]
  | cons k l ih =>
    rw [consCost,consCost]
    change n * a k * (r k + 1) + sum r (times n a) l =
      n * (a k * (r k + 1) + sum r a l)
    rw [ih,Nat.mul_assoc,Nat.mul_add n (_ * (r k + 1))]

theorem scaled (r : Rate) (a : Usage) (n : Nat) :
    cost r (times n a) = n * cost r a := scaleSum r a n keys

structure Band where
  floor : Rate
  spread : Rate

def high (b : Band) : Rate := fun k => b.floor k + b.spread k
def InBand (b : Band) (r : Rate) : Prop :=
  ∀ k, b.floor k ≤ r k ∧ r k ≤ high b k

-- Minimize the old-minus-new margin, using the SAME rate at each class.
def corner (b : Band) (a c : Usage) : Rate :=
  fun k => if c k ≤ a k then b.floor k else high b k

theorem allowed (b : Band) (a c : Usage) : InBand b (corner b a c) := by
  intro k
  unfold corner high
  split <;> omega

private theorem rearrange (a c r s : Nat) (h : c ≤ a) (le : r ≤ s) :
    a*r + c*s ≤ a*s + c*r := by
  have w := Nat.mul_le_mul_left (a-c) le
  rw [Nat.sub_mul,Nat.sub_mul] at w
  have i := Nat.mul_le_mul_right r h
  have j := Nat.mul_le_mul_right s h
  omega

private theorem atom (b : Band) (a c : Usage) (r : Rate) (hr : InBand b r) (k : Kind) :
    a k * (corner b a c k + 1) + c k * (r k + 1) ≤
    a k * (r k + 1) + c k * (corner b a c k + 1) := by
  unfold corner
  split
  · rename_i h
    exact rearrange _ _ _ _ h (Nat.succ_le_succ (hr k).1)
  · rename_i h
    rw [Nat.add_comm (a k * (high b k + 1)),Nat.add_comm (a k * (r k + 1))]
    exact rearrange _ _ _ _ (Nat.le_of_lt (Nat.lt_of_not_ge h))
      (Nat.succ_le_succ (hr k).2)

private theorem margin (b : Band) (a c : Usage) (r : Rate) (hr : InBand b r)
    (l : List Kind) :
    sum (corner b a c) a l + sum r c l ≤ sum r a l + sum (corner b a c) c l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons k l ih =>
    have i := atom b a c r hr k
    simp only [sum,List.map_cons,List.sum_cons] at ih ⊢
    omega

def test (b : Band) (a c : Usage) : Option Bool :=
  if cost (corner b a c) c < cost (corner b a c) a then some true
  else if cost (corner b c a) a ≤ cost (corner b c a) c then some false
  else none

def Sound (b : Band) (a c : Usage) : Prop :=
  (test b a c = some true ↔ ∀ r, InBand b r → cost r c < cost r a) ∧
  (test b a c = some false ↔ ∀ r, InBand b r → cost r a ≤ cost r c) ∧
  (test b a c = none →
    ∃ r s, InBand b r ∧ InBand b s ∧ cost r a ≤ cost r c ∧ cost s c < cost s a)

theorem corners (b : Band) (a c : Usage) : Sound b a c := by
  have m (r) (h : InBand b r) :
      cost (corner b a c) a + cost r c ≤ cost r a + cost (corner b a c) c :=
    margin b a c r h keys
  have u (r) (h : InBand b r) :
      cost (corner b c a) c + cost r a ≤ cost r c + cost (corner b c a) a :=
    margin b c a r h keys
  unfold Sound test
  split
  · rename_i pos
    refine ⟨⟨fun _ r hr => ?_,fun _ => rfl⟩,⟨fun h => by contradiction,?_⟩,fun h => by contradiction⟩
    · have i := m r hr
      omega
    · intro all
      exact False.elim ((Nat.not_le_of_lt pos) (all _ (allowed b a c)))
  · rename_i neg
    split
    · rename_i loss
      refine ⟨⟨fun h => by contradiction,?_⟩,⟨fun _ r hr => ?_,fun _ => rfl⟩,fun h => by contradiction⟩
      · intro all
        exact False.elim (neg (all _ (allowed b a c)))
      · have i := u r hr
        omega
    · rename_i amb
      refine ⟨⟨fun h => by contradiction,?_⟩,⟨fun h => by contradiction,?_⟩,?_⟩
      · intro all
        exact False.elim (neg (all _ (allowed b a c)))
      · intro all
        exact False.elim (amb (all _ (allowed b c a)))
      · exact fun _ => ⟨_,_,allowed b a c,allowed b c a,Nat.le_of_not_lt neg,
          Nat.lt_of_not_ge amb⟩

-- A certified baseline floor and a certified candidate ceiling suffice.
-- Only one implication survives replacing exact exposure by an enclosure.
private theorem monotone (a c : Usage) (r : Rate) (h : ∀ k, a k ≤ c k)
    (l : List Kind) : sum r a l ≤ sum r c l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons k l ih =>
    rw [consCost,consCost]
    exact Nat.add_le_add (Nat.mul_le_mul_right (r k + 1) (h k)) ih

theorem bracket (a c base candidate : Usage) (b : Band)
    (lo : ∀ k, a k ≤ base k) (hi : ∀ k, candidate k ≤ c k)
    (win : test b a c = some true) (r : Rate) (hr : InBand b r) :
    cost r candidate < cost r base :=
  Nat.lt_of_le_of_lt (monotone candidate c r hi keys)
    (Nat.lt_of_lt_of_le ((corners b a c).1.mp win r hr) (monotone a base r lo keys))

variable (old new : Plan) (prices : Band)

def grade (n num den : Nat) :=
  test prices (times den (batch q x t old n)) (times num (batch q x t new n))

def Verdict : Prop :=
  (∀ p n r, cost r (batch q x t p n) =
    cost r (fixed p) + n * cost r (once q x t p)) ∧
  ∀ n num den,
    (grade q x t old new prices n num den = some true ↔
      ∀ r, InBand prices r →
        num * cost r (batch q x t new n) < den * cost r (batch q x t old n)) ∧
    (grade q x t old new prices n num den = some false ↔
      ∀ r, InBand prices r →
        den * cost r (batch q x t old n) ≤ num * cost r (batch q x t new n)) ∧
    (grade q x t old new prices n num den = none →
      ∃ r s, InBand prices r ∧ InBand prices s ∧
        den * cost r (batch q x t old n) ≤ num * cost r (batch q x t new n) ∧
        num * cost s (batch q x t new n) < den * cost s (batch q x t old n))

theorem threshold : Verdict q x t old new prices := by
  refine ⟨lifecycle q x t,?_⟩
  intro n num den
  have h := corners prices (times den (batch q x t old n)) (times num (batch q x t new n))
  unfold Sound at h
  simp only [grade,scaled] at *
  exact h

-- Resource gate only. The legal, provenance and equivalence checks remain separate.
def release (n num den ram fast : Nat) :=
  decide (0 < n ∧ 0 < den ∧ den ≤ num) &&
    within old ram fast && within new ram fast &&
    decide (grade q x t old new prices n num den = some true)

theorem inspected (n num den ram fast : Nat) :
    release q x t old new prices n num den ram fast = true ↔
    (((0 < n ∧ 0 < den ∧ den ≤ num) ∧ (resident old ≤ ram ∧ old.fastPeak ≤ fast)) ∧
      (resident new ≤ ram ∧ new.fastPeak ≤ fast)) ∧
    ∀ r, InBand prices r →
      num * cost r (batch q x t new n) < den * cost r (batch q x t old n) := by
  simp only [release,within,Bool.and_eq_true,decide_eq_true_eq]
  rw [((threshold q x t old new prices).2 n num den).1]

-- Critical number of identical sessions, with strict break-even.
theorem breakeven (build run extra gain n : Nat) (positive : 0 < gain) :
    build + extra + n*run < build + n*(run+gain) ↔ extra / gain < n := by
  rw [Nat.div_lt_iff_lt_mul positive,Nat.mul_add]
  omega

theorem notTwoCeilings :
    (2:Nat) ≤ 12 ∧ (7:Nat) ≤ 8 ∧ (8:Nat) < 12 ∧ ¬ (7:Nat) < 2 := by decide

end Compare18
