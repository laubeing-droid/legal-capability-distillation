import Mat8Calc

namespace GateSlice
open Mat8Calc
variable {n : Nat}

-- A shared intermediate channel carries two input rows and one output column.
structure Cell (n : Nat) where
  g : Vec n
  u : Vec n
  d : Vec n
  keep : Bool

def size (a : Vec n) := total (fun i => (a i).abs) (List.finRange n)
def read (a x : Vec n) := mv (fun _ : Fin 1 => a) x 0
def radius (a : Vec n) (M : Rat) := size a * M

private theorem pos (a : Vec n) : 0 ≤ size a := by
  unfold size
  generalize List.finRange n = xs
  induction xs with
  | nil => exact Rat.le_refl
  | cons _ _ ih => exact Rat.add_nonneg Rat.abs_nonneg ih

private theorem mul {a b r s : Rat} (h : a ≤ b) (g : r ≤ s) (p : 0 ≤ r) (q : 0 ≤ b) :
    a*r ≤ b*s :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h p) (Rat.mul_le_mul_of_nonneg_left g q)

private theorem row (a x : Vec n) (b : Rat) (h : box x b) (p : 0 ≤ b) :
    (read a x).abs ≤ radius a b :=
  action (fun _ : Fin 1 => a) x (k := size a) (fun _ => Rat.le_refl) h p 0

private theorem diff (a x y : Vec n) (b : Rat) (h : box (minus x y) b) (p : 0 ≤ b) :
    (read a x - read a y).abs ≤ radius a b := by
  have t := row a (minus x y) b h p
  rw [read,move] at t
  exact t

structure Activation where
  full : Rat → Rat
  lite : Rat → Rat
  lip : Rat
  err : Rat
  lipPos : 0 ≤ lip
  errPos : 0 ≤ err
  shrink : ∀ t, (full t).abs ≤ t.abs
  slope : ∀ s t, (full s - full t).abs ≤ lip * (s-t).abs
  round : ∀ t, (full t - lite t).abs ≤ err

def value (a : Rat → Rat) (c : Cell n) (x : Vec n) :=
  a (read c.g x) * read c.u x

-- Parameters M and N bound the original and retained input respectively.
def lost (c : Cell n) (M : Rat) := radius c.g M * radius c.u M
def live (a : Activation) (c : Cell n) (M N e : Rat) :=
  (a.lip * radius c.g e + a.err) * radius c.u M +
    (radius c.g N + a.err) * radius c.u e

theorem removed (a : Activation) (c : Cell n) (x : Vec n) (M : Rat)
    (h : box x M) (p : 0 ≤ M) : (value a.full c x).abs ≤ lost c M := by
  unfold value lost
  rw [absTimes]
  exact mul (Rat.le_trans (a.shrink _) (row c.g x M h p))
    (row c.u x M h p) Rat.abs_nonneg (Rat.mul_nonneg (pos _) p)

theorem retained (a : Activation) (c : Cell n) (x y : Vec n) (M N e : Rat)
    (hx : box x M) (hy : box y N) (h : box (minus x y) e)
    (pm : 0 ≤ M) (pn : 0 ≤ N) (pe : 0 ≤ e) :
    (value a.full c x - value a.lite c y).abs ≤ live a c M N e := by
  let s := read c.g x
  let t := read c.g y
  let u := read c.u x
  let v := read c.u y
  have da : (a.full s - a.lite t).abs ≤ a.lip * radius c.g e + a.err := by
    have b := absPlus (a.full s - a.full t) (a.full t - a.lite t)
    have q := Rat.le_trans (a.slope s t)
      (Rat.mul_le_mul_of_nonneg_left (diff c.g x y e h pe) a.lipPos)
    have z := a.round t
    rw [show a.full s - a.lite t = (a.full s-a.full t)+(a.full t-a.lite t) by grind]
    exact Rat.le_trans b (by grind)
  have yy : (a.lite t).abs ≤ radius c.g N + a.err := by
    have q := Rat.le_trans (a.shrink t) (row c.g y N hy pn)
    have z := a.round t
    have b := absPlus (a.full t) (-(a.full t-a.lite t))
    rw [Rat.abs_neg, show a.full t + -(a.full t-a.lite t) = a.lite t by grind] at b
    grind
  have i := mul da (row c.u x M hx pm) Rat.abs_nonneg
    (Rat.le_trans Rat.abs_nonneg da)
  have j := mul yy (diff c.u x y e h pe) Rat.abs_nonneg
    (Rat.le_trans Rat.abs_nonneg yy)
  change (a.full s*u - a.lite t*v).abs ≤ _
  rw [show a.full s*u - a.lite t*v = (a.full s-a.lite t)*u+a.lite t*(u-v) by grind]
  apply Rat.le_trans (absPlus _ _)
  rw [absTimes,absTimes]
  unfold live
  change _ * u.abs ≤ _ at i
  change _ * (u-v).abs ≤ _ at j
  grind

def fire (a : Rat → Rat) (cs : List (Cell n)) (x : Vec n) : Vec n :=
  fun i => total (fun c => c.d i * value a c x) cs

def cut (cs : List (Cell n)) := cs.filter (·.keep)

def bill (a : Activation) (M N e : Rat) (i : Fin n) (cs : List (Cell n)) :=
  total (fun c => (c.d i).abs * if c.keep then live a c M N e else lost c M) cs

-- Bound an actual filtered computation, not a dense evaluation times a zero mask.
theorem filtered (a : Activation) (cs : List (Cell n)) (x y : Vec n) (M N e : Rat)
    (hx : box x M) (hy : box y N) (h : box (minus x y) e)
    (pm : 0 ≤ M) (pn : 0 ≤ N) (pe : 0 ≤ e) (i : Fin n) :
    (fire a.full cs x i - fire a.lite (cut cs) y i).abs ≤ bill a M N e i cs := by
  induction cs with
  | nil => simp only [fire,cut,bill,total,List.filter_nil]; decide +kernel
  | cons c cs ih =>
    let tail := fire a.full cs x i - fire a.lite (cut cs) y i
    change tail.abs ≤ _ at ih
    by_cases kc : c.keep = true
    · have k := retained a c x y M N e hx hy h pm pn pe
      have step := Rat.mul_le_mul_of_nonneg_left k (Rat.abs_nonneg (x := c.d i))
      rw [show fire a.full (c::cs) x i - fire a.lite (cut (c::cs)) y i =
        c.d i * (value a.full c x - value a.lite c y) + tail by
          simp [tail,fire,cut,kc,total]; grind]
      apply Rat.le_trans (absPlus _ _)
      rw [absTimes]

      simp only [bill,total,kc,if_true] at ih ⊢
      grind
    · have k := removed a c x M hx pm
      have step := Rat.mul_le_mul_of_nonneg_left k (Rat.abs_nonneg (x := c.d i))
      rw [show fire a.full (c::cs) x i - fire a.lite (cut (c::cs)) y i =
        c.d i * value a.full c x + tail by
          simp [tail,fire,cut,kc,total]; grind]
      apply Rat.le_trans (absPlus _ _)
      rw [absTimes]
      simp only [bill,total,kc] at ih ⊢
      grind

-- Two row projections and one output column per channel, shared across outputs.
def denseSlots (width rows : Nat) := 3*width*rows
theorem breakEven (cs : List (Cell n)) (setup checks fullCost fallback : Nat)
    (exactCost : fullCost = denseSlots n cs.length) :
    setup + checks + denseSlots n (cut cs).length + fallback < fullCost ↔
    setup + checks + fallback < 3*n*(cs.length-(cut cs).length) := by
  unfold denseSlots at *
  rw [Nat.mul_sub]
  omega

end GateSlice
