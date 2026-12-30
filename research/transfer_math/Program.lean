import Contracts
import Capacity

/- Arbitrary finite straight-line programs. False denotes candidate;
   true denotes reference. Absent edges have zero weight. -/
namespace Program
open LegalAnonymizer.Spec.DistillationBound
open Controlled
variable {I : Type} [DecidableEq I]

structure Edge (I : Type) where
  src : I
  weight : Bool → Int

structure Op (I : Type) where
  dest : I
  fan : List (Edge I)
  bias : Bool → Int
  rect : Bool

structure Entry where
  rect : Bool
  parts : List Int

def act (r : Bool) (z : Int) := if r then relu z else z
def read (v : Entry) := act v.rect v.parts.sum
abbrev Bank (I : Type) := I → Entry
def seed (x : I → Int) : Bank I := fun i => ⟨false, [x i]⟩
def put {V : Type} (s : I → V) (i : I) (v : V) := fun j => if j = i then v else s j

def terms (side : Bool) (s : Bank I) : List (Edge I) → List Int
  | [] => []
  | e :: es => e.weight side * read (s e.src) :: terms side s es

def record (side : Bool) (s : Bank I) (o : Op I) : Entry :=
  ⟨o.rect, o.bias side :: terms side s o.fan⟩

def step (side : Bool) (s : Bank I) (o : Op I) := put s o.dest (record side s o)

def run (side : Bool) : List (Op I) → Bank I → Bank I
  | [], s => s
  | o :: p, s => run side p (step side s o)

theorem compose (side : Bool) (p q : List (Op I)) (s : Bank I) :
    run side (p ++ q) s = run side q (run side p s) := by
  induction p generalizing s with
  | nil => rfl
  | cons o p ih => exact ih (step side s o)

def touch (d : I → Bool) : List (Edge I) → Bool
  | [] => false
  | e :: es => d e.src || touch d es

def advance (d : I → Bool) (o : Op I) := put d o.dest (touch d o.fan)
def marks : List (Op I) → (I → Bool) → I → Bool
  | [], d => d
  | o :: p, d => marks p (advance d o)

def tape : List (Op I) → Bank I → List Entry
  | [], _ => []
  | o :: p, s => record false s o :: tape p (step false s o)

def patch : List (Op I) → List Entry → (I → Bool) → Bank I → Option (Bank I)
  | [], [], _, s => some s
  | o :: p, v :: vs, d, s =>
    let next := if touch d o.fan then record false s o else v
    patch p vs (advance d o) (put s o.dest next)
  | _, _, _, _ => none

-- The same writes as patch, retained in chronological order.
def splice : List (Op I) → List Entry → (I → Bool) → Bank I → List Entry
  | o :: p, v :: vs, d, s =>
    let next := if touch d o.fan then record false s o else v
    next :: splice p vs (advance d o) (put s o.dest next)
  | _, _, _, _ => []

def Clean (d : I → Bool) (s t : Bank I) := ∀ i, d i = false → s i = t i

omit [DecidableEq I] in
theorem cleanTerms (d : I → Bool) (s t : Bank I) (ok : Clean d s t)
    (edges : List (Edge I)) (off : touch d edges = false) :
    terms false s edges = terms false t edges := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    simp only [touch, Bool.or_eq_false_iff] at off
    rw [terms, terms, ok _ off.1, ih off.2]

theorem update (p : List (Op I)) (s t : Bank I) (d : I → Bool) (ok : Clean d s t) :
    patch p (tape p s) d t = some (run false p t) ∧
      Clean (marks p d) (run false p s) (run false p t) ∧
      splice p (tape p s) d t = tape p t := by
  induction p generalizing s t d with
  | nil => exact ⟨rfl,ok,rfl⟩
  | cons o p ih =>
    have equal (off : touch d o.fan = false) : record false s o = record false t o := by
      unfold record
      rw [cleanTerms d s t ok _ off]
    have keep : Clean (advance d o) (step false s o) (step false t o) := by
      intro i hi
      by_cases h : i = o.dest
      · subst i
        simp only [advance, put, if_true] at hi
        simp [step, put, equal hi]
      · simp [advance, put, h] at hi
        simp [step, put, h, ok _ hi]
    have choose : (if touch d o.fan then record false t o else record false s o) =
        record false t o := by
      cases h : touch d o.fan with
      | false => exact equal h
      | true => rfl
    obtain ⟨a,b,c⟩ := ih _ _ _ keep
    refine ⟨?_,b,?_⟩
    · rw [tape, patch]
      simp only [choose]
      exact a
    · rw [tape, splice, tape]
      simp only [choose]
      exact congrArg (List.cons (record false t o)) c

def replay : List (Op I) → List Entry → Bank I → Option (Bank I)
  | [], [], s => some s
  | o :: p, v :: vs, s => replay p vs (put s o.dest v)
  | _, _, _ => none

theorem restore (p : List (Op I)) (s : Bank I) :
    replay p (tape p s) s = some (run false p s) := by
  induction p generalizing s with
  | nil => rfl
  | cons o p ih => exact ih (step false s o)

def errorTerms (side : Bool) (z : Bank I) (b : I → Int) : List (Edge I) → Int
  | [] => 0
  | e :: es => iabs (e.weight side) * b e.src +
      iabs (e.weight side - e.weight true) * iabs (read (z e.src)) +
      errorTerms side z b es

def rowBound (side : Bool) (z : Bank I) (b : I → Int) (o : Op I) :=
  iabs (o.bias side - o.bias true) + errorTerms side z b o.fan

def radii (side : Bool) : List (Op I) → Bank I → (I → Int) → (I → Int)
  | [], _, b => b
  | o :: p, z, b =>
      radii side p (step true z o) (put b o.dest (rowBound side z b o))

def Near (x z : Bank I) (b : I → Int) := ∀ i, iabs (read (x i) - read (z i)) ≤ b i

theorem sumError (x y z w : Int) :
    iabs (x + y - (z + w)) ≤ iabs (x-z) + iabs (y-w) := by
  unfold iabs
  split <;> split <;> split <;> omega

theorem productError (v w x z r : Int) (bound : iabs (x-z) ≤ r) :
    iabs (v*x-w*z) ≤ iabs v * r + iabs (v-w) * iabs z := by
  have a := iabs_triangle (v*x) (v*z) (w*z)
  rw [← Int.mul_sub, ← Int.sub_mul, iabs_mul, iabs_mul] at a
  have h := Int.mul_le_mul_of_nonneg_left bound (iabs_nonneg v)
  omega

omit [DecidableEq I] in
theorem dotError (side : Bool) (x z : Bank I) (b : I → Int)
    (inside : Near x z b) (edges : List (Edge I)) :
    iabs ((terms side x edges).sum - (terms true z edges).sum) ≤ errorTerms side z b edges := by
  induction edges with
  | nil => simp [terms, errorTerms, iabs]
  | cons e es ih =>
    simp only [terms, List.sum_cons, errorTerms]
    exact Int.le_trans (sumError _ _ _ _)
      (Int.add_le_add (productError _ _ _ _ _ (inside e.src)) ih)

theorem nonexpansive (flag : Bool) (x z : Int) :
    iabs (act flag x - act flag z) ≤ iabs (x-z) := by
  cases flag with
  | false => exact Int.le_refl _
  | true =>
    simp only [act, if_true, relu]
    split <;> split <;> unfold iabs <;> split <;> (try split) <;> omega

omit [DecidableEq I] in
theorem oneError (side : Bool) (x z : Bank I) (b : I → Int)
    (inside : Near x z b) (o : Op I) :
    iabs (read (record side x o) - read (record true z o)) ≤ rowBound side z b o := by
  unfold read record
  refine Int.le_trans (nonexpansive o.rect _ _) ?_
  simp only [List.sum_cons, rowBound]
  exact Int.le_trans (sumError _ _ _ _) (Int.add_le_add (Int.le_refl _) (dotError side x z b inside _))

theorem enclose (side : Bool) (p : List (Op I)) (x z : Bank I) (b : I → Int)
    (inside : Near x z b) :
    Near (run side p x) (run true p z) (radii side p z b) := by
  induction p generalizing x z b with
  | nil => exact inside
  | cons o p ih =>
    simp only [run, radii]
    apply ih
    intro i
    by_cases h : i = o.dest
    · subst i
      simp only [step, put, if_true]
      exact oneError side x z b inside o
    · simp only [step, put, if_neg h]
      exact inside i

end Program
