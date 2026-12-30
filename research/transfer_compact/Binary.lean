import Delta
import Heads

namespace Binary
open LegalAnonymizer.Spec.DistillationBound

/- Both scans read one low bit, recurse on an arithmetic right shift
   and combine on the way back. No variable divisor in the kernels.
   Calls include the sign-extension base case. -/
structure Product where
  value : Int
  calls : Nat

def times (a : Int) : Nat → Int → Product
  | 0, b => ⟨if b < 0 then -a else 0,1⟩
  | k+1, b =>
    let p := times a k (b/2)
    ⟨p.value + p.value + (if b%2 = 0 then 0 else a),p.calls+1⟩

def mul (w : Nat) (a b : Int) : Int := (times a w b).value

def span (k : Nat) (x : Int) := -(2^k:Int) ≤ x ∧ x < (2^k:Int)

private theorem half (k : Nat) (x : Int) (h : span (k+1) x) : span k (x/2) := by
  unfold span at *
  rw [Int.pow_succ] at h
  omega

theorem product_scan (a : Int) (w : Nat) (b : Int) (h : span w b) :
    (times a w b).value = a*b ∧ (times a w b).calls = w+1 := by
  induction w generalizing b with
  | zero =>
    have u : -1 ≤ b ∧ b < 1 := h
    by_cases neg : b < 0
    · rw [show b = -1 by omega]
      simp [times]
    · rw [show b = 0 by omega]
      simp [times]
  | succ k ih =>
    obtain ⟨eq,count⟩ := ih (b/2) (half k b h)
    simp only [times,eq,count]
    refine ⟨?_,by trivial⟩
    have splitBit : b = b/2 + b/2 + b%2 := by omega
    have expand := congrArg (fun t => a*t) splitBit
    change a*b = a*(b/2 + b/2 + b%2) at expand
    rw [Int.mul_add,Int.mul_add] at expand
    by_cases hz : b%2 = 0
    · rw [if_pos hz]
      rw [hz,Int.mul_zero] at expand
      exact expand.symm
    · rw [if_neg hz]
      rw [show b%2 = 1 by omega,Int.mul_one] at expand
      exact expand.symm

theorem mul_eq (w : Nat) (a b : Int) (ha : -(2^w:Int) < a ∧ a < (2^w:Int))
    (hb : -(2^w:Int) < b ∧ b < (2^w:Int)) : mul w a b = a*b := by
  obtain ⟨_,_⟩ := ha
  have bounded : span w b := by unfold span; omega
  exact (product_scan a w b bounded).1

structure Division where
  q : Int
  r : Int
  calls : Nat

def divide (d : Int) : Nat → Int → Division
  | 0, x => if x < 0 then ⟨-1,d-1,1⟩ else ⟨0,0,1⟩
  | k+1, x =>
    let p := divide d k (x/2)
    let r := p.r + p.r + x%2
    let q := p.q + p.q
    if r < d then ⟨q,r,p.calls+1⟩ else ⟨q+1,r-d,p.calls+1⟩

theorem division_scan (d : Int) (w : Nat) (x : Int) (hd : 0 < d) (h : span w x) :
    x = d*(divide d w x).q + (divide d w x).r ∧
    0 ≤ (divide d w x).r ∧ (divide d w x).r < d ∧ (divide d w x).calls = w+1 := by
  induction w generalizing x with
  | zero =>
    have u : -1 ≤ x ∧ x < 1 := h
    by_cases neg : x < 0
    · simp [divide,neg] <;> omega
    · simp [divide,neg] <;> omega
  | succ k ih =>
    obtain ⟨eq,lo,hi,count⟩ := ih (x/2) (half k x h)
    by_cases small : (divide d k (x/2)).r + (divide d k (x/2)).r + x%2 < d
    · simp only [divide,if_pos small,Int.mul_add]
      omega
    · simp only [divide,if_neg small,Int.mul_add,Int.mul_one]
      omega

private theorem recover (d x q r : Int) (hd : 0 < d) (eq : x = d*q + r)
    (lo : 0 ≤ r) (hi : r < d) : q = x/d := by
  have a := Int.emod_nonneg x (show d ≠ 0 by omega)
  have b := Int.emod_lt_of_pos x hd
  have c := Int.emod_add_mul_ediv x d
  by_cases h : q < x/d
  · have m := Int.mul_le_mul_of_nonneg_left (show q+1 ≤ x/d by omega) (show 0 ≤ d by omega)
    rw [Int.mul_add,Int.mul_one] at m
    omega
  by_cases t : x/d < q
  · have m := Int.mul_le_mul_of_nonneg_left (show x/d+1 ≤ q by omega) (show 0 ≤ d by omega)
    rw [Int.mul_add,Int.mul_one] at m
    omega
  omega

theorem quotient (d : Int) (w : Nat) (x : Int) (hd : 0 < d) (h : span w x) :
    (divide d w x).q = x/d := by
  obtain ⟨e,l,u,_⟩ := division_scan d w x hd h
  exact recover d x _ _ hd e l u

def nearest (w : Nat) (d a : Int) : Int := (divide d (w+1) (a + d/2)).q

theorem nearest_eq (w : Nat) (d a : Int) (hd : 0 < d ∧ d < (2^w:Int))
    (ha : -(2^w:Int) < a ∧ a < (2^w:Int)) :
    nearest w d a = Delta.nearest d a := by
  apply quotient d (w+1) (a+d/2) hd.1
  unfold span
  rw [Int.pow_succ]
  omega

-- A negative denominator reverses both signs before the rounding offset.
-- Zero has no result. This normalization is separate from the old
-- positive-denominator specification.
def signed (w : Nat) (d a : Int) : Option Int :=
  if d = 0 then none
  else if d < 0 then some (nearest w (-d) (-a)) else some (nearest w d a)

theorem negative (w : Nat) (d a : Int) (hd : -(2^w:Int) < d ∧ d < 0)
    (ha : -(2^w:Int) < a ∧ a < (2^w:Int)) :
    signed w d a = some (Delta.nearest (-d) (-a)) := by
  unfold signed
  rw [if_neg (by omega),if_pos hd.2,nearest_eq w (-d) (-a) (by omega) (by omega)]

theorem centered (w : Nat) (d a : Int) (hd : 0 < d ∧ d < (2^w:Int))
    (ha : -(2^w:Int) < a ∧ a < (2^w:Int)) :
    -d ≤ 2*(a - d*nearest w d a) ∧ 2*(a - d*nearest w d a) < d := by
  have bounds : span (w+1) (a+d/2) := by unfold span; rw [Int.pow_succ]; omega
  obtain ⟨eq,lo,hi,_⟩ := division_scan d (w+1) (a+d/2) hd.1 bounds
  unfold nearest
  omega

theorem roundedWidth (w : Nat) (d a : Int) (hd : 0 < d ∧ d < (2^w:Int))
    (ha : -(2^w:Int) < a ∧ a < (2^w:Int)) :
    -(2^w:Int) < nearest w d a ∧ nearest w d a < (2^w:Int) := by
  have cen := centered w d a hd ha
  have big := Int.mul_le_mul_of_nonneg_right (show 1 ≤ d by omega)
    (show (0:Int) ≤ 2^w - 1 by omega)
  rw [Int.one_mul,Int.mul_sub,Int.mul_one] at big
  by_cases high : (2^w:Int) ≤ nearest w d a
  · have m := Int.mul_le_mul_of_nonneg_left high (show 0 ≤ d by omega)
    omega
  by_cases low : nearest w d a ≤ -(2^w:Int)
  · have m := Int.mul_le_mul_of_nonneg_left low (show 0 ≤ d by omega)
    rw [Int.mul_neg] at m
    omega
  omega

def quantize (w : Nat) (d a : Int) := mul w d (nearest w d a)

theorem quantize_eq (w : Nat) (d a : Int) (hd : 0 < d ∧ d < (2^w:Int))
    (ha : -(2^w:Int) < a ∧ a < (2^w:Int)) :
    quantize w d a = d * Delta.nearest d a := by
  unfold quantize
  rw [mul_eq w d _ (by omega) (roundedWidth w d a hd ha),nearest_eq w d a hd ha]

def narrow (w : Nat) (x : Int) : Option Int :=
  if -(2^w:Int) < x ∧ x < (2^w:Int) then some x else none

theorem noWrap (w : Nat) (x y : Int) :
    narrow w x = some y ↔ x = y ∧ -(2^w:Int) < x ∧ x < (2^w:Int) := by
  unfold narrow
  split
  · rename_i h
    simp [h]
  · rename_i h
    simp [h]

def clip (m : Nat) (x : Int) := if x < -(m:Int) then -(m:Int) else if (m:Int) < x then (m:Int) else x

theorem clip_eq (m : Nat) (x : Int) : clip m x = Teacher.clamp m x := rfl

-- Work units are single-bit visits. Round once and rescale once.
def frameBits (w : Nat) : Nat := 2*w+6
def scanFee (w calls : Nat) : Nat := (calls+2)*(128 * frameBits w)
def fee (w : Nat) : Nat := scanFee w ((w+2)+(w+1))

theorem charged (w : Nat) (d a : Int) (hd : 0 < d ∧ d < (2^w:Int))
    (ha : -(2^w:Int) < a ∧ a < (2^w:Int)) :
    scanFee w ((divide d (w+1) (a+d/2)).calls + (times d w (nearest w d a)).calls) =
      fee w := by
  have endBox := roundedWidth w d a hd ha
  have full : span (w+1) (a+d/2) := by unfold span; rw [Int.pow_succ]; omega
  have t := (division_scan d (w+1) (a+d/2) hd.1 full).2.2.2
  have u := (product_scan d w (nearest w d a) (by unfold span; omega)).2
  rw [t,u]
  rfl


/- Predicates over every frame of the actual scans. They are proved
   offline, not recursively evaluated again by either kernel. -/
def box (b x : Int) := -b ≤ x ∧ x ≤ b

def timesRoom (m a : Int) : Nat → Int → Prop
  | 0, b => box m a ∧ box m b ∧ box m (times a 0 b).value
  | k+1, b =>
    timesRoom m a k (b/2) ∧ box m b ∧ box m (b%2) ∧
    box m ((times a k (b/2)).value + (times a k (b/2)).value) ∧
    box m (times a (k+1) b).value

def divRoom (m d : Int) : Nat → Int → Prop
  | 0, x => box m x ∧ box m d ∧ box m (d-1) ∧ box m (divide d 0 x).q
  | k+1, x =>
    let p := divide d k (x/2)
    let z := divide d (k+1) x
    divRoom m d k (x/2) ∧ box m x ∧ box m (x%2) ∧ box m (p.q+p.q) ∧
      box m (p.r+p.r) ∧ box m (p.r+p.r+x%2) ∧ box m z.q ∧ box m z.r

private theorem productBox (L a b : Int) (u : box L a) (v : box L b) :
    box (L*L) (a*b) := by
  unfold box at *
  have x : iabs a ≤ L := (iabs_le_iff _ _).mpr (by omega)
  have y : iabs b ≤ L := (iabs_le_iff _ _).mpr (by omega)
  have p := Int.le_trans (Int.mul_le_mul_of_nonneg_right x (iabs_nonneg b))
    (Int.mul_le_mul_of_nonneg_left y (Int.le_trans (iabs_nonneg _) x))
  rw [← iabs_mul] at p
  have q := (iabs_le_iff _ _).mp p
  omega

theorem product_space (L a : Int) (k : Nat) (b : Int)
    (one : 1 ≤ L) (u : box L a) (v : box L b) (h : span k b) :
    timesRoom (2*(L*L)) a k b := by
  have grow := Int.mul_le_mul_of_nonneg_right one (show 0 ≤ L by omega)
  rw [Int.one_mul] at grow
  induction k generalizing b with
  | zero =>
    rw [timesRoom,(product_scan a 0 b h).1]
    have out := productBox L a b u v
    unfold box at *
    omega
  | succ k ih =>
    have shifted := half k b h
    have smaller : box L (b/2) := by unfold box at *; omega
    have prev := ih (b/2) smaller shifted
    rw [timesRoom,(product_scan a k (b/2) shifted).1,(product_scan a (k+1) b h).1]
    refine ⟨prev,?_⟩
    have x := productBox L a (b/2) u smaller
    have y := productBox L a b u v
    unfold box at *
    omega

private theorem divisionBox (L d : Int) (k : Nat) (x : Int)
    (u : box L x) (hd : 0 < d) (h : span k x) :
    box L (divide d k x).q ∧ 0 ≤ (divide d k x).r ∧ (divide d k x).r < d := by
  obtain ⟨eq,lo,hi,_⟩ := division_scan d k x hd h
  refine ⟨?_,lo,hi⟩
  unfold box at *
  have grow := Int.mul_le_mul_of_nonneg_right (show 1 ≤ d by omega) (show 0 ≤ L by omega)
  rw [Int.one_mul] at grow
  by_cases high : L < (divide d k x).q
  · have step := Int.mul_le_mul_of_nonneg_left
      (show L+1 ≤ (divide d k x).q by omega) (show 0 ≤ d by omega)
    rw [Int.mul_add,Int.mul_one] at step
    omega
  by_cases low : (divide d k x).q < -L
  · have step := Int.mul_le_mul_of_nonneg_left
      (show (divide d k x).q + 1 ≤ -L by omega) (show 0 ≤ d by omega)
    rw [Int.mul_add,Int.mul_one,Int.mul_neg] at step
    omega
  omega

theorem division_space (L d : Int) (k : Nat) (x : Int)
    (u : box L x) (hd : 0 < d ∧ d ≤ L) (h : span k x) :
    divRoom (2*L) d k x := by
  induction k generalizing x with
  | zero =>
    have z := divisionBox L d 0 x u hd.1 h
    rw [divRoom]
    unfold box at *
    omega
  | succ k ih =>
    have shifted := half k x h
    have smaller : box L (x/2) := by unfold box at *; omega
    have prev := ih (x/2) smaller shifted
    have start := divisionBox L d k (x/2) smaller hd.1 shifted
    have stop := divisionBox L d (k+1) x u hd.1 h
    rw [divRoom]
    refine ⟨prev,?_⟩
    unfold box at *
    omega

theorem peak (w : Nat) (d a : Int) (hd : 0 < d ∧ d < (2^w:Int))
    (ha : -(2^w:Int) < a ∧ a < (2^w:Int)) :
    divRoom (2*(2*2^w)) d (w+1) (a+d/2) ∧
    timesRoom (2*((2^w:Int)*2^w)) d w (nearest w d a) := by
  have endBox := roundedWidth w d a hd ha
  refine ⟨division_space (2*2^w) d (w+1) _ ?_ ?_ ?_,
    product_space (2^w) d w _ ?_ ?_ ?_ ?_⟩
  · unfold box; omega
  · omega
  · unfold span; rw [Int.pow_succ]; omega
  · omega
  · unfold box; omega
  · unfold box; omega
  · unfold span; omega

theorem mul_fee (w : Nat) (a b : Int) (h : span w b) :
    scanFee w (times a w b).calls ≤ fee w := by
  rw [(product_scan a w b h).2]
  unfold fee scanFee
  exact Nat.mul_le_mul_right _ (by omega)

theorem nearest_fee (w : Nat) (d a : Int) (hd : 0 < d ∧ d < (2^w:Int))
    (ha : -(2^w:Int) < a ∧ a < (2^w:Int)) :
    scanFee w (divide d (w+1) (a+d/2)).calls ≤ fee w := by
  have h : span (w+1) (a+d/2) := by unfold span; rw [Int.pow_succ]; omega
  rw [(division_scan d (w+1) _ hd.1 h).2.2.2]
  unfold fee scanFee
  exact Nat.mul_le_mul_right _ (by omega)

/- Neither old staircase needs to be evaluated by the scan. -/
theorem stair_eq {I : Type} (i : I) (lo hi : Int) (w : Nat) (d a : Int)
    (hd : 0 < d ∧ d < (2^w:Int)) (ha : -(2^w:Int) < a ∧ a < (2^w:Int))
    (x : lo ≤ a) (y : a ≤ hi) :
    nearest w d a = Teacher.eval true (fun _ => a)
      (Stair.lower i (Delta.nearest d) lo (hi-lo).toNat) :=
  (nearest_eq w d a hd ha).trans (Stair.primitive i _ lo hi a x y)

theorem pin_eq {I : Type} (p : Heads.Pin I) (w m : Nat) (x : I → Int)
    (h : Heads.envelope m x) (hm : (m:Int) < 2^w)
    (hd : (p.stride:Int)+1 < 2^w) :
    quantize w ((p.stride:Int)+1) (x p.addr) =
      Teacher.eval true x (Heads.port m false p) := by
  have e := h p.addr
  rw [quantize_eq w _ _ (by omega) (by omega)]
  exact (Heads.pinValue p m x h).2.symm

end Binary
