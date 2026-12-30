import Compiler

/- Offline operator certificates. The first weight is the frozen teacher's,
   the second is the probe instrument's. Neither is a student coefficient.
   X can be infinite. Algebraic expressions may unfold a DAG for proof. -/
namespace Teacher
open LegalAnonymizer.Spec.DistillationBound
variable {J X I : Type}

def clamp (m : Nat) (x : Int) : Int :=
  if x < -(m : Int) then -(m : Int) else if (m : Int) < x then m else x

private theorem bounded (m : Nat) (x : Int) : iabs (clamp m x) ≤ (m : Int) := by
  apply (iabs_le_iff _ _).mpr
  unfold clamp
  split <;> (try split) <;> omega

private theorem clipped (m : Nat) (x y : Int) :
    iabs (clamp m x - clamp m y) ≤ iabs (x-y) := by
  have h := (iabs_le_iff _ _).mp (Int.le_refl (iabs (x-y)))
  apply (iabs_le_iff _ _).mpr
  unfold clamp
  split <;> split <;> (try split) <;> (try split) <;> omega

/-- Includes a bilinear gate with independently bounded operands. -/
theorem gateBound (a b : Nat) (u v s t r q : Int)
    (h : iabs (u-s) ≤ r) (k : iabs (v-t) ≤ q) :
    iabs (clamp a u * clamp b v - clamp a s * clamp b t) ≤
      (a : Int) * q + (b : Int) * r := by
  have e := Int.le_trans (clipped a u s) h
  have f := Int.le_trans (clipped b v t) k
  have nn := Int.le_trans (iabs_nonneg _) f
  have x := Int.mul_le_mul_of_nonneg_right (bounded a u) nn
  have y := Int.mul_le_mul_of_nonneg_right e (iabs_nonneg (clamp b t))
  have z := Int.mul_le_mul_of_nonneg_left (bounded b t) (Int.le_trans (iabs_nonneg _) e)
  rw [Int.mul_comm r (b : Int)] at z
  exact Int.le_trans (Program.productError (clamp a u) (clamp a s) _ _ _ f)
    (Int.add_le_add x (Int.le_trans y z))

def zero : Inverse.Cost X := ⟨fun _ _ => 0, fun _ => rfl,
  fun _ _ => rfl, fun _ _ _ => by simp⟩

def delta (f : X → Int) : Inverse.Cost X where
  d x y := iabs (f x - f y)
  diag x := by simp [iabs]
  sym x y := iabs_sub_comm _ _
  tri x y z := iabs_triangle _ _ _

def plus (c d : Inverse.Cost X) : Inverse.Cost X where
  d x y := c.d x y + d.d x y
  diag x := by rw [c.diag, d.diag, Int.add_zero]
  sym x y := by rw [c.sym x y, d.sym x y]
  tri x y z := by
    have h := c.tri x y z
    have g := d.tri x y z
    omega

def times (w : Int) (hw : 0 ≤ w) (c : Inverse.Cost X) : Inverse.Cost X where
  d x y := w * c.d x y
  diag x := by rw [c.diag, Int.mul_zero]
  sym x y := by rw [c.sym x y]
  tri x y z := by
    rw [← Int.mul_add]
    exact Int.mul_le_mul_of_nonneg_left (c.tri x y z) hw

inductive Expr (J : Type) where
  | input (j : J)
  | bias (w : Bool → Int)
  | scale (w : Bool → Int) (u : Expr J)
  | sum (u v : Expr J)
  | act (u : Expr J)
  | product (a b : Nat) (u v : Expr J)

-- true = exact teacher, false = instrument
def eval (side : Bool) (x : J → Int) : Expr J → Int
  | .input j => x j
  | .bias w => w side
  | .scale w u => w side * eval side x u
  | .sum u v => eval side x u + eval side x v
  | .act u => Program.act true (eval side x u)
  | .product a b u v => clamp a (eval side x u) * clamp b (eval side x v)

-- Only teacher coefficients and input features occur here. No output query.
def cost (front : X → J → Int) : Expr J → Inverse.Cost X
  | .input j => delta (fun x => front x j)
  | .bias _ => zero
  | .scale w u => times (iabs (w true)) (iabs_nonneg _) (cost front u)
  | .sum u v => plus (cost front u) (cost front v)
  | .act u => cost front u
  | .product a b u v => plus (times a (by omega) (cost front v))
      (times b (by omega) (cost front u))

theorem sensitivity (front : X → J → Int) (e : Expr J) (x y : X) :
    iabs (eval true (front x) e - eval true (front y) e) ≤ (cost front e).d x y := by
  induction e with
  | input j => exact Int.le_refl _
  | bias w => simp [eval, cost, zero, iabs]
  | scale w u ih =>
    simp only [eval, ← Int.mul_sub, iabs_mul]
    exact Int.mul_le_mul_of_nonneg_left ih (iabs_nonneg (w true))
  | sum u v ih ik =>
    simp only [eval]
    exact Int.le_trans (Program.sumError _ _ _ _) (Int.add_le_add ih ik)
  | act u ih => exact Int.le_trans (Program.nonexpansive true _ _) ih
  | product a b u v ih ik => exact gateBound a b _ _ _ _ _ _ ih ik

-- The instrument reading and the change of each tensor are sufficient.
-- In particular no inaccessible teacher activation occurs on the RHS.
def spread (x y : J → Int) : Expr J → Int
  | .input j => iabs (x j - y j)
  | .bias w => iabs (w true - w false)
  | .scale w u => iabs (w true) * spread x y u +
      iabs (w true - w false) * iabs (eval false y u)
  | .sum u v => spread x y u + spread x y v
  | .act u => spread x y u
  | .product a b u v => (a : Int) * spread x y v + (b : Int) * spread x y u

theorem reliable (e : Expr J) (x y : J → Int) :
    iabs (eval true x e - eval false y e) ≤ spread x y e := by
  induction e with
  | input j => exact Int.le_refl _
  | bias w => exact Int.le_refl _
  | scale w u ih => exact Program.productError (w true) (w false) _ _ _ ih
  | sum u v ih ik =>
    simp only [eval]
    exact Int.le_trans (Program.sumError _ _ _ _) (Int.add_le_add ih ik)
  | act u ih => exact Int.le_trans (Program.nonexpansive true _ _) ih
  | product a b u v ih ik => exact gateBound a b _ _ _ _ _ _ ih ik

structure Source (X I J : Type) where
  front : X → J → Int
  head : I → Expr J
  first : I → Nat
  rest : I → List Nat
  site : I → Nat → X
  measured : I → Nat → J → Int

variable (s : Source X I J)

def readings (i : I) : Inverse.Probes X Nat where
  first := s.first i
  rest := s.rest i
  site := s.site i
  lo n := eval false (s.measured i n) (s.head i) -
    spread (s.front (s.site i n)) (s.measured i n) (s.head i)
  hi n := eval false (s.measured i n) (s.head i) +
    spread (s.front (s.site i n)) (s.measured i n) (s.head i)

def truth (x : X) (i : I) := eval true (s.front x) (s.head i)

theorem model (i : I) : Inverse.model (readings s i) (cost s.front (s.head i))
    (fun x => truth s x i) := by
  constructor
  · intro x y
    have h := (iabs_le_iff _ _).mp (sensitivity s.front (s.head i) x y)
    simp only [truth]
    omega
  · intro n _
    have h := (iabs_le_iff _ _).mp (reliable (s.head i) (s.front (s.site i n)) (s.measured i n))
    simp only [readings, truth]
    omega

-- Freeze this separately. The full storage contract is in Assets.
structure Design (X I : Type) where
  center : X → I → Int
  decode : Nat → List (Program.Op I)
  bits : Nat
  first : X × I
  rest : List (X × I)

def fit (d : Design X I) : Compiler.Fit X I where
  center := d.center
  decode := d.decode
  bits := d.bits
  first := d.first
  rest := d.rest
  probes := readings s
  cost i := cost s.front (s.head i)
  teacher := truth s
  sound := model s

theorem transfer [DecidableEq I] (d : Design X I) (x : X) (i : I) :
    iabs (eval true (s.front x) (s.head i) - (fit s d).mid x i) ≤
      (fit s d).error x i := Compiler.precision (fit s d) x i

end Teacher
