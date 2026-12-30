import Closure17

namespace Cell18
open LegalAnonymizer.Spec.DistillationBound

-- Threshold, change of slope. No function-valued run-time fields.
abbrev Knots := List (Int × Int)

def pieces (x : Int) : Knots → Int
  | [] => 0
  | (k,w)::l => w * Program.act true (x-k) + pieces x l

def variation : Knots → Int
  | [] => 0
  | (_,w)::l => iabs w + variation l

theorem hinge (x y e : Int) (h : iabs (x-y) ≤ e) (l : Knots) :
    iabs (pieces x l - pieces y l) ≤ variation l * e := by
  induction l with
  | nil => simp [pieces,variation,iabs]
  | cons p l ih =>
    obtain ⟨k,w⟩ := p
    simp only [pieces,variation,Int.add_mul]
    refine Int.le_trans (Program.sumError _ _ _ _) (Int.add_le_add ?_ ih)
    rw [← Int.mul_sub,iabs_mul]
    apply Int.mul_le_mul_of_nonneg_left _ (iabs_nonneg w)
    refine Int.le_trans (Program.nonexpansive _ _ _) ?_
    rw [show x-k-(y-k) = x-y by omega]
    exact h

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

def move (a b r s : Int) : Code → Int
  | .add | .sub => r+s
  | .copy | .rect => r
  | .constant _ => 0
  | .product n => Interval.up (a*s+r*b) (den n)
  | .line n _ l => Interval.up (variation l*r) (den n)

theorem changeBound (op : Code) (x y u v a b r s : Int)
    (hx : iabs (x-u) ≤ r) (hy : iabs (y-v) ≤ s)
    (ha : iabs x ≤ a) (hb : iabs v ≤ b) :
    iabs (run x y op - run u v op) ≤ move a b r s op := by
  cases op with
  | add => exact Int.le_trans (Program.sumError _ _ _ _) (Int.add_le_add hx hy)
  | sub =>
    simp only [run,move]
    have z := (iabs_le_iff _ _).mp hx
    have w := (iabs_le_iff _ _).mp hy
    apply (iabs_le_iff _ _).mpr
    omega
  | copy => exact hx
  | rect => exact Int.le_trans (Program.nonexpansive _ _ _) hx
  | constant c => simp [run,iabs,move]
  | product n =>
    have pos : 0 < den n := by unfold den; omega
    simp only [run,move]
    refine Lattice.cast _ _ _ _ _ pos ?_ (Interval.enough _ _ pos)
    refine Int.le_trans (Program.productError x u y v s hy) (Int.add_le_add ?_ ?_)
    · exact Int.mul_le_mul_of_nonneg_right ha (Int.le_trans (iabs_nonneg _) hy)
    · exact Int.le_trans (Int.mul_le_mul_of_nonneg_right hx (iabs_nonneg _))
        (Int.mul_le_mul_of_nonneg_left hb (Int.le_trans (iabs_nonneg _) hx))
  | line n t l =>
    have pos : 0 < den n := by unfold den; omega
    simp only [run,move]
    refine Lattice.cast _ _ _ _ _ pos ?_ (Interval.enough _ _ pos)
    rw [show t+pieces x l-(t+pieces u l) = pieces x l-pieces u l by omega]
    exact hinge x u r hx l

structure Box where
  lo : Int
  hi : Int

def Box.covers (b : Box) (x : Int) := b.lo ≤ x ∧ x ≤ b.hi
def Box.mag (b : Box) := iabs b.lo + iabs b.hi

theorem magnitude (b : Box) (x : Int) (h : b.covers x) : iabs x ≤ b.mag := by
  unfold Box.covers at h
  unfold Box.mag iabs
  split <;> split <;> split <;> omega

structure Band where
  center : Int
  rad : Int

def fits (b : Box) (p : Band) := decide (0 ≤ p.rad ∧
  b.lo ≤ p.center-p.rad ∧ p.center+p.rad ≤ b.hi)

theorem inside (b : Box) (p : Band) (h : fits b p = true)
    (x : Int) (n : iabs (x-p.center) ≤ p.rad) : b.covers x ∧ b.covers p.center := by
  have hit := (iabs_le_iff _ _).mp n
  simp only [fits,decide_eq_true_eq] at h
  unfold Box.covers
  omega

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

-- X need not be enumerable. The teacher and its projection are shared
-- across all nodes, positions, evidence cells and both graph schedules.
structure Sem (X : Type) where
  project : X → Int
  atom : Atom → X → X → X

variable {X : Type} (m : Sem X) (g : Rule)

def Local : Prop :=
  ∀ x y, g.left.covers (m.project x) → g.right.covers (m.project y) →
    iabs (m.project (m.atom g.src x y) - run (m.project x) (m.project y) g.code) ≤ g.defect

def propagate (p q : Band) := Band.mk (run p.center q.center g.code)
  ((g.defect : Int) + move g.left.mag g.right.mag p.rad q.rad g.code)

def close (x : X) (p : Band) := iabs (m.project x-p.center) ≤ p.rad

theorem propagateOne (atom : Local m g) (p q : Band) (x y : X)
    (hx : close m x p) (hy : close m y q) (a : fits g.left p = true)
    (b : fits g.right q = true) : close m (m.atom g.src x y) (propagate g p q) := by
  obtain ⟨l,_⟩ := inside _ _ a _ hx
  obtain ⟨r,t⟩ := inside _ _ b _ hy
  exact distillation_pointwise_triangle _ _ _ _ _ (atom _ _ l r)
    (changeBound _ _ _ _ _ _ _ _ _ hx hy (magnitude _ _ l) (magnitude _ _ t))

end Cell18
