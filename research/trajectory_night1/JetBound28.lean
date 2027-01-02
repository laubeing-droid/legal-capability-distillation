import Std

namespace JetBound28
open Lean.Grind

abbrev Vec (K : Type) := Nat → K

-- A wire is an input or an earlier output, newest first.
inductive Op (K : Type) where
  | lit (x : K)
  | plus (i j : Nat)
  | times (i j : Nat)
  | gate (i : Nat)

variable {K A : Type}

def push (a : A) (s : Vec A) : Vec A
  | 0 => a
  | i+1 => s i

def run (step : Vec A → Op K → A) : List (Op K) → Vec A → Vec A
  | [], s => s
  | op::ops, s => run step ops (push (step s op) s)

structure Jet (K : Type) where
  base : K
  lin : Vec K → K
  amp : K
  kink : K
  quad : K

variable [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
  [OrderedRing K] [DecidableLE K]

def Band (x a : K) := -a ≤ x ∧ x ≤ a

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
private theorem transport {x a y b : K} (h : Band x a) (v : x = y) (w : a = b) :
    Band y b := by rw [← v, ← w]; exact h

omit [DecidableLE K] in
private theorem together {x a y b : K} (h : Band x a) (k : Band y b) :
    Band (x + y) (a + b) := by
  unfold Band at *
  grind

omit [DecidableLE K] in
private theorem wider {x a b : K} (h : Band x a) (k : a ≤ b) : Band x b := by
  unfold Band at *
  grind

omit [DecidableLE K] in
private theorem product {x a y b : K} (h : Band x a) (k : Band y b) :
    Band (x*y) (a*b) := by
  obtain ⟨l,u⟩ := h
  obtain ⟨p,q⟩ := k
  have s : 0 ≤ a := by grind
  have lo := OrderedRing.mul_le_mul_of_nonneg_left p s
  have hi := OrderedRing.mul_le_mul_of_nonneg_left q s
  unfold Band
  by_cases e : 0 ≤ y
  · have t := OrderedRing.mul_le_mul_of_nonneg_right l e
    have v := OrderedRing.mul_le_mul_of_nonneg_right u e
    grind
  · have f : 0 ≤ -y := by grind
    have t := OrderedRing.mul_le_mul_of_nonneg_right l f
    have v := OrderedRing.mul_le_mul_of_nonneg_right u f
    grind

def mag (x : K) := if 0 ≤ x then x else -x
def pos (x : K) := if 0 ≤ x then x else 0

private theorem own (x : K) : Band x (mag x) := by
  unfold Band mag
  split <;> grind

private theorem magnitude (x : K) : 0 ≤ mag x := by
  unfold mag
  split <;> grind

def plain (s : Vec K) : Op K → K
  | .lit x => x
  | .plus i j => s i + s j
  | .times i j => s i * s j
  | .gate i => pos (s i)

def fixed (x : K) : Jet K := ⟨x,fun _ => 0,0,0,0⟩

def plus (p q : Jet K) : Jet K :=
  ⟨p.base + q.base, fun h => p.lin h + q.lin h,
   p.amp + q.amp, p.kink + q.kink, p.quad + q.quad⟩

def times (R : K) (p q : Jet K) : Jet K :=
  ⟨p.base*q.base, fun h => p.lin h*q.base + p.base*q.lin h,
   p.amp*mag q.base + mag p.base*q.amp + R*(p.amp*q.amp),
   p.kink*mag q.base + mag p.base*q.kink,
   p.quad*mag q.base + mag p.base*q.quad + p.amp*q.amp⟩

-- An unresolved switch pays a linear charge, independent of the endpoint.
def cut (R : K) (p : Jet K) : Jet K :=
  if R*p.amp ≤ p.base then p
  else if p.base ≤ -(R*p.amp) then fixed 0
  else ⟨pos p.base,fun _ => 0,p.amp,p.amp,0⟩

def assemble (R : K) (s : Vec (Jet K)) : Op K → Jet K
  | .lit x => fixed x
  | .plus i j => plus (s i) (s j)
  | .times i j => times R (s i) (s j)
  | .gate i => cut R (s i)

def initial (x : Vec K) (i : Nat) : Jet K := ⟨x i,fun h => h i,1,0,0⟩
def certify (R : K) (x : Vec K) (ops : List (Op K)) := run (assemble R) ops (initial x)

structure Bound (r : K) (h : Vec K) (x y : K) (p : Jet K) : Prop where
  center : p.base = x
  linear : ∀ (a : K) (u v : Vec K), p.lin (fun i => a*u i + v i) = a*p.lin u + p.lin v
  size : 0 ≤ p.amp
  first : 0 ≤ p.kink
  second : 0 ≤ p.quad
  moved : Band (y - p.base) (r*p.amp)
  rest : Band (y - p.base - p.lin h) (r*p.kink + r*r*p.quad)

variable {r R x y z w : K} {h : Vec K} {p q : Jet K}

omit [DecidableLE K] in
private theorem literal (c : K) : Bound r h c c (fixed c) := by
  constructor <;> simp only [fixed,Band] <;> grind

omit [DecidableLE K] in
private theorem added (a : Bound r h x y p) (b : Bound r h z w q) :
    Bound r h (x+z) (y+w) (plus p q) := by
  constructor
  · simp only [plus,a.center,b.center]
  · intro t u v
    simp only [plus,a.linear t u v,b.linear t u v]
    grind
  · have l := a.size; have m := b.size
    simp only [plus]; grind
  · have l := a.first; have m := b.first
    simp only [plus]; grind
  · have l := a.second; have m := b.second
    simp only [plus]; grind
  · refine transport (together a.moved b.moved) ?_ ?_ <;> simp only [plus] <;> grind
  · refine transport (together a.rest b.rest) ?_ ?_ <;> simp only [plus] <;> grind

private theorem multiplied (hr : 0 ≤ r) (up : r ≤ R)
    (a : Bound r h x y p) (b : Bound r h z w q) :
    Bound r h (x*z) (y*w) (times R p q) := by
  have amp := OrderedRing.mul_nonneg a.size b.size
  constructor
  · simp only [times,a.center,b.center]
  · intro t u v
    simp only [times,a.linear t u v,b.linear t u v]
    grind
  · have l := OrderedRing.mul_nonneg a.size (magnitude q.base)
    have m := OrderedRing.mul_nonneg (magnitude p.base) b.size
    have n := OrderedRing.mul_nonneg (Std.le_trans hr up) amp
    simp only [times]; grind
  · have l := OrderedRing.mul_nonneg a.first (magnitude q.base)
    have m := OrderedRing.mul_nonneg (magnitude p.base) b.first
    simp only [times]; grind
  · have l := OrderedRing.mul_nonneg a.second (magnitude q.base)
    have m := OrderedRing.mul_nonneg (magnitude p.base) b.second
    simp only [times]; grind
  · have t : r*p.amp*(r*q.amp) ≤ r*R*(p.amp*q.amp) := by
      rw [show r*p.amp*(r*q.amp) = r*r*(p.amp*q.amp) by grind]
      exact OrderedRing.mul_le_mul_of_nonneg_right
        (OrderedRing.mul_le_mul_of_nonneg_left up hr) amp
    have l := product a.moved (own q.base)
    have m := product (own p.base) b.moved
    have n := wider (product a.moved b.moved) t
    refine transport (together (together l m) n) ?_ ?_ <;> simp only [times] <;> grind
  · have l := product a.rest (own q.base)
    have m := product (own p.base) b.rest
    have n := product a.moved b.moved
    refine transport (together (together l m) n) ?_ ?_ <;> simp only [times] <;> grind

private theorem switched (hr : 0 ≤ r) (up : r ≤ R) (a : Bound r h x y p) :
    Bound r h (pos x) (pos y) (cut R p) := by
  have b := wider a.moved (OrderedRing.mul_le_mul_of_nonneg_right up a.size)
  have c := a.center
  have d := OrderedRing.mul_nonneg (Std.le_trans hr up) a.size
  unfold Band at b
  unfold cut
  split
  · have tx : pos x = x := by unfold pos; split <;> grind
    have ty : pos y = y := by unfold pos; split <;> grind
    rw [tx,ty]
    exact a
  · split
    · have tx : pos x = 0 := by unfold pos; split <;> grind
      have ty : pos y = 0 := by unfold pos; split <;> grind
      rw [tx,ty]
      exact literal 0
    · have step : Band (pos y - pos p.base) (r*p.amp) := by
        have u := a.moved
        unfold Band at u ⊢
        unfold pos
        split <;> split <;> grind
      constructor
      · exact congrArg pos c
      · intro t u v; change (0 : K) = t*0 + 0; grind
      · exact a.size
      · exact a.size
      · exact Std.le_refl _
      · exact step
      · exact transport step (by change pos y - pos p.base = pos y - pos p.base - 0; grind)
          (by change r*p.amp = r*p.amp + r*r*0; grind)

private theorem allNodes (hr : 0 ≤ r) (up : r ≤ R) (ops : List (Op K))
    (u v : Vec K) (s : Vec (Jet K)) (a : ∀ i, Bound r h (u i) (v i) (s i)) :
    ∀ i, Bound r h (run plain ops u i) (run plain ops v i) (run (assemble R) ops s i) := by
  induction ops generalizing u v s with
  | nil => exact a
  | cons op ops ih =>
    have thisNode : Bound r h (plain u op) (plain v op) (assemble R s op) := by
      cases op with
      | lit c => exact literal c
      | plus i j => exact added (a i) (a j)
      | times i j => exact multiplied hr up (a i) (a j)
      | gate i => exact switched hr up (a i)
    refine ih (push (plain u op) u) (push (plain v op) v) (push (assemble R s op) s) ?_
    intro i
    cases i with
    | zero => exact thisNode
    | succ i => exact a i

theorem uniform (ops : List (Op K)) (u : Vec K)
    (hr : 0 ≤ r) (up : r ≤ R) (box : ∀ i, Band (h i) r) :
    ∀ i, Bound r h (run plain ops u i) (run plain ops (fun j => u j + h j) i)
      (certify R u ops i) := by
  refine allNodes hr up ops u (fun j => u j + h j) (initial u) ?_
  intro i
  constructor
  · rfl
  · intro t v s; rfl
  · change (0 : K) ≤ 1; grind
  · exact Std.le_refl _
  · exact Std.le_refl _
  · exact transport (box i) (by change h i = u i + h i - u i; grind)
      (by change r = r*1; grind)
  · change Band (u i + h i - u i - h i) (r*0 + r*r*0)
    unfold Band
    grind

theorem quadratic (ops : List (Op K)) (u : Vec K) (i : Nat)
    (free : (certify R u ops i).kink = 0)
    (hr : 0 ≤ r) (up : r ≤ R) (box : ∀ j, Band (h j) r) :
    Band (run plain ops (fun j => u j + h j) i - run plain ops u i -
        (certify R u ops i).lin h) (r*r*(certify R u ops i).quad) := by
  have a := uniform ops u hr up box i
  have b := a.rest
  rw [free,a.center] at b
  exact transport b rfl (by grind)

-- A shared switch can lose its first-order charge at a product.
theorem sharedSquare (large : 0 < R) (v : Vec K) :
    let p := certify R (fun _ => 0) [.gate 0,.times 0 0] 0
    p.kink = 0 ∧ p.quad = 1 ∧ p.lin v = 0 := by
  have k : ¬ R*1 ≤ 0 := by grind
  have j : ¬ (0 : K) ≤ -(R*1) := by grind
  have z : pos (0 : K) = 0 := by unfold pos; split <;> grind
  have m : mag (0 : K) = 0 := by unfold mag; split <;> grind
  simp only [certify,run,assemble,push,initial,cut,if_neg k,if_neg j,times,z,m] <;> grind

-- No fixed scalar slope works on both sides of zero.
theorem unavoidable (L C : K) (hp : 0 < R) (hc : 0 ≤ C) :
    ¬ ∀ t : K, 0 < t → t ≤ R →
      Band (pos t - L*t) (t*t*C) ∧ Band (pos (-t) - L*(-t)) (t*t*C) := by
  intro ok
  let s := 1 + 2*C*R
  have u := OrderedRing.mul_nonneg hc (Preorder.le_of_lt hp)
  have one : 1 ≤ s := by unfold s; grind
  let t := R / s
  have id : t*s = R := Field.div_mul_cancel (x := R) (show s ≠ 0 by grind)
  have pt : 0 < t := by
    by_cases f : t ≤ 0
    · have e := OrderedRing.mul_le_mul_of_nonneg_right f (show 0 ≤ s by grind)
      grind
    · grind
  have le := OrderedRing.mul_le_mul_of_nonneg_left one (Preorder.le_of_lt pt)
  obtain ⟨p,q⟩ := ok t pt (by grind)
  have l := p.2
  have m := q.2
  rw [show pos t = t by unfold pos; split <;> grind] at l
  rw [show pos (-t) = 0 by unfold pos; split <;> grind] at m
  have pair : t ≤ 2*t*t*C := by grind
  have high := OrderedRing.mul_le_mul_of_nonneg_right pair (Preorder.le_of_lt hp)
  have eq : t*R = t*t + 2*t*t*C*R := by
    calc
      t*R = t*(t*s) := by rw [id]
      _ = t*t + 2*t*t*C*R := by unfold s; grind
  have square := OrderedRing.mul_pos pt pt
  grind

end JetBound28
