import Binary
import BitKernelMeter481

namespace PrimitiveWidth
open Spine19

-- Width is obtained from actual operand magnitudes; not a supplied node bound.
def width (a b : Int) : Nat := Nat.log2 (a.natAbs+b.natAbs)+1

def fits (w : Nat) (x : Int) : Prop := -(2^w:Int) < x ∧ x < (2^w:Int)

theorem mag_width (a b : Nat) : a < 2^(Nat.log2 (a+b)+1) ∧ b < 2^(Nat.log2 (a+b)+1) := by
  by_cases h : a+b=0
  · have ha : a=0 := by omega
    have hb : b=0 := by omega
    subst a; subst b; decide
  · have hsum := (Nat.log2_lt h).mp (Nat.lt_succ_self _)
    omega

theorem natabs_strict_fit (w : Nat) (x : Int) (h : x.natAbs < 2^w) : fits w x := by
  have hc : (x.natAbs : Int) < (2^w:Int) := by
    have hh := Int.ofNat_lt.mpr h
    rw [Int.natCast_pow] at hh
    exact hh
  unfold fits
  by_cases hp : 0 ≤ x
  · rw [Int.natAbs_of_nonneg hp] at hc
    omega
  · have hn : ((-x).natAbs : Int) = -x := Int.natAbs_of_nonneg (by omega)
    simp at hn
    omega

theorem operands_fit (a b : Int) : fits (width a b) a ∧ fits (width a b) b :=
  ⟨natabs_strict_fit _ _ (mag_width a.natAbs b.natAbs).1,
    natabs_strict_fit _ _ (mag_width a.natAbs b.natAbs).2⟩

theorem fit_box (w : Nat) (x : Int) (h : fits w x) : Binary.box (2^w:Int) x := by
  unfold fits at h
  unfold Binary.box
  omega

theorem fit_span (w : Nat) (x : Int) (h : fits w x) : Binary.span w x := by
  unfold fits at h
  unfold Binary.span
  omega

inductive Primitive where
  | add (a b : Int)
  | sub (a b : Int)
  | abs (a : Int)
  | chooseMax (a b : Int)
  | half (a : Int)
  | leTest (a b : Int)
  | mul (a b : Int) (result : Binary.Product)
  | round (d a : Int) (result : Binary.Division)

-- Each record retains its real operands, including divisors, coefficients
-- and intermediate results. The result fields are the actual executed scans.
def bitWidth : Primitive → Nat
  | .add a b | .sub a b | .mul a b _ | .round a b _ | .chooseMax a b | .leTest a b => width a b
  | .abs a | .half a => width a 0

def fee : Primitive → Nat
  | .mul a b t => Binary.scanFee (width a b) t.calls
  | .round d a t => Binary.scanFee (width d a) t.calls
  | p => 128 * Binary.frameBits (bitWidth p+1)

def scans : Primitive → Nat
  | .mul _ _ t => t.calls
  | .round _ _ t => t.calls
  | _ => 0

def value : Primitive → Int
  | .add a b => a+b
  | .sub a b => a-b
  | .abs a => iabs a
  | .chooseMax a b => if a < b then b else a
  | .half a => a/2
  | .leTest a b => if a ≤ b then 1 else 0
  | .mul _ _ t => t.value
  | .round _ _ t => t.q

def Sound : Primitive → Prop
  | .add a b => fits (width a b) a ∧ fits (width a b) b ∧ fits (width a b+1) (a+b)
  | .sub a b => fits (width a b) a ∧ fits (width a b) b ∧ fits (width a b+1) (a-b)
  | .abs a => fits (width a 0) a ∧ fits (width a 0) (iabs a)
  | .chooseMax a b => fits (width a b) a ∧ fits (width a b) b ∧
      fits (width a b) (if a < b then b else a)
  | .half a => fits (width a 0) a ∧ fits (width a 0) (a/2)
  | .leTest a b => fits (width a b) a ∧ fits (width a b) b
  | .mul a b t =>
      let w := width a b
      t = Binary.times a w b ∧ t.value = a*b ∧ t.calls = w+1 ∧
      fits w a ∧ fits w b ∧ Binary.timesRoom (2*((2^w:Int)*2^w)) a w b ∧
      Binary.scanFee w t.calls ≤ Binary.fee w
  | .round d a t =>
      let w := width d a
      0 < d ∧ fits w d ∧ fits w a ∧
      t = Binary.divide d (w+1) (a+d/2) ∧ t.q = Delta.nearest d a ∧
      0 ≤ t.r ∧ t.r < d ∧ t.calls = w+2 ∧ fits w t.q ∧
      (-d ≤ 2*(a-d*t.q) ∧ 2*(a-d*t.q) < d) ∧
      Binary.divRoom (2*(2*2^w)) d (w+1) (a+d/2) ∧
      Binary.scanFee w t.calls ≤ Binary.fee w

structure Trace where
  out : Int
  events : List Primitive

def pure (x : Int) : Trace := ⟨x,[]⟩
def combine (x : Trace) (f : Int → Trace) : Trace :=
  let r := f x.out
  ⟨r.out,x.events++r.events⟩

def allSound (x : Trace) : Prop := ∀ e ∈ x.events, Sound e

theorem pure_sound (x : Int) : allSound (pure x) := by simp [allSound,pure]
theorem combined_sound (x : Trace) (f : Int → Trace) (hx : allSound x)
    (hf : allSound (f x.out)) : allSound (combine x f) := by
  intro e he
  rcases List.mem_append.mp he with h|h
  · exact hx _ h
  · exact hf _ h

def issue (p : Primitive) : Trace := ⟨value p,[p]⟩

def add (a b : Int) : Trace := issue (.add a b)
def sub (a b : Int) : Trace := issue (.sub a b)
def abs (a : Int) : Trace := issue (.abs a)
def chooseMax (a b : Int) : Trace := issue (.chooseMax a b)
def half (a : Int) : Trace := issue (.half a)
def leTest (a b : Int) : Trace := issue (.leTest a b)
def mul (a b : Int) : Trace :=
  let w := width a b
  let t := Binary.times a w b
  issue (.mul a b t)
def round (d a : Int) : Trace :=
  let w := width d a
  let t := Binary.divide d (w+1) (a+d/2)
  issue (.round d a t)

theorem add_sound (a b : Int) : allSound (add a b) := by
  have h := operands_fit a b
  have h' : fits (width a b+1) (a+b) := by
    unfold fits at *
    rw [Int.pow_succ]
    omega
  simp [allSound,add,issue,Sound,h,h']

theorem sub_sound (a b : Int) : allSound (sub a b) := by
  have h := operands_fit a b
  have h' : fits (width a b+1) (a-b) := by
    unfold fits at *
    rw [Int.pow_succ]
    omega
  simp [allSound,sub,issue,Sound,h,h']

theorem abs_sound (a : Int) : allSound (abs a) := by
  have h := (operands_fit a 0).1
  have h' : fits (width a 0) (iabs a) := by
    unfold fits at *
    unfold iabs
    split <;> omega
  simp [allSound,abs,issue,Sound,h,h']

theorem max_sound (a b : Int) : allSound (chooseMax a b) := by
  have h := operands_fit a b
  have h' : fits (width a b) (if a < b then b else a) := by
    split
    · exact h.2
    · exact h.1
  simp [allSound,chooseMax,issue,Sound,h,h']

theorem half_sound (a : Int) : allSound (half a) := by
  have h := (operands_fit a 0).1
  have h' : fits (width a 0) (a/2) := by
    unfold fits at *
    omega
  simp [allSound,half,issue,Sound,h,h']

theorem le_test_sound (a b : Int) : allSound (leTest a b) := by
  simp [allSound,leTest,issue,Sound,operands_fit]

theorem mul_value (a b : Int) : (mul a b).out = a*b :=
  (Binary.product_scan a (width a b) b (fit_span _ _ (operands_fit a b).2)).1

theorem mul_sound (a b : Int) : allSound (mul a b) := by
  let w := width a b
  have h := operands_fit a b
  have hp := Binary.product_scan a w b (fit_span _ _ h.2)
  have hspace := Binary.product_space (2^w:Int) a w b (by
    have hh : fits w a := h.1
    unfold fits at hh; omega)
    (fit_box _ _ h.1) (fit_box _ _ h.2) (fit_span _ _ h.2)
  have hfee := Binary.mul_fee w a b (fit_span _ _ h.2)
  intro e he
  have heq : e = .mul a b (Binary.times a w b) := by simpa [mul,issue,w] using he
  subst e
  exact ⟨rfl,hp.1,hp.2,h.1,h.2,hspace,hfee⟩

theorem round_value (d a : Int) (hd : 0 < d) : (round d a).out = Delta.nearest d a := by
  have hf := operands_fit d a
  exact Binary.nearest_eq (width d a) d a ⟨hd,hf.1.2⟩ hf.2

theorem round_sound (d a : Int) (hd : 0 < d) : allSound (round d a) := by
  let w := width d a
  have hf := operands_fit d a
  have hD : 0 < d ∧ d < (2^w:Int) := ⟨hd,hf.1.2⟩
  have hs : Binary.span (w+1) (a+d/2) := by
    unfold Binary.span
    rw [Int.pow_succ]
    have ha : fits w a := hf.2
    unfold fits at ha
    omega
  have hscan := Binary.division_scan d (w+1) (a+d/2) hd hs
  have heq := Binary.nearest_eq w d a hD hf.2
  have hout := Binary.roundedWidth w d a hD hf.2
  have hcen := Binary.centered w d a hD hf.2
  have hroom := (Binary.peak w d a hD hf.2).1
  have hfee := Binary.nearest_fee w d a hD hf.2
  intro e he
  have heq' : e = .round d a (Binary.divide d (w+1) (a+d/2)) := by simpa [round,issue,w] using he
  subst e
  exact ⟨hd,hf.1,hf.2,rfl,heq,hscan.2.1,hscan.2.2.1,hscan.2.2.2,hout,hcen,hroom,hfee⟩

theorem mul_fee_by_actual_scan (a b : Int) (result : Binary.Product) (h : Sound (.mul a b result)) :
    fee (.mul a b result) ≤ Binary.fee (bitWidth (.mul a b result)) :=
  h.2.2.2.2.2.2

theorem round_fee_by_actual_scan (d a : Int) (result : Binary.Division) (h : Sound (.round d a result)) :
    fee (.round d a result) ≤ Binary.fee (bitWidth (.round d a result)) :=
  h.2.2.2.2.2.2.2.2.2.2.2

end PrimitiveWidth
