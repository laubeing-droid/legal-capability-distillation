import Requests
import Hinges

namespace Capacity16
open LegalAnonymizer.Spec.DistillationBound

structure Pair where
  lo : Nat
  hi : Nat
  gain : Int

def build : Nat → Int → List (Nat × Int) → List Pair
  | _, _, [] => []
  | a, x, (b,y)::l => ⟨a,b,y-x⟩ :: build b y l

def pulse (a b t : Nat) : Int :=
  Hinges.bank [((a:Int),1),((b:Int),-1)] t

def term (u : Pair) (t : Nat) :=
  Delta.nearest ((u.hi:Int)-u.lo) (pulse u.lo u.hi t * u.gain)

def channel : List Pair → Nat → Int
  | [], _ => 0
  | u::l, t => term u t + channel l t

def run (m : Surface.Model) (t : Nat) := m.origin + channel (build 0 m.origin m.sent) t

def valid (w : Nat) : Nat → Int → List (Nat × Int) → Bool
  | _, _, [] => true
  | a, x, (b,y)::l =>
    decide (a < b ∧ (b:Int) < 2^w ∧ -(2^w:Int) < x ∧ x < 2^w ∧
      -(2^w:Int) < y ∧ y < 2^w ∧
      ((b:Int)-a)*max (iabs x) (iabs y) < 2^w) && valid w b y l

def check (m : Surface.Model) :=
  decide (-(2^m.width:Int) < m.origin ∧ m.origin < 2^m.width) &&
    valid m.width 0 m.origin m.sent

def bits (m : Surface.Model) :=
  Tariff.natBits m.width + Tariff.sint m.origin +
  Tariff.listBits (fun e : Pair => Tariff.natBits e.lo + Tariff.natBits e.hi +
    Tariff.sint e.gain) (build 0 m.origin m.sent)

def fee (m : Surface.Model) :=
  3*bits m + (m.sent.length+1)*(32*Binary.fee (2*m.width+8))

theorem cells (a : Nat) (x : Int) (l : List (Nat × Int)) :
    (build a x l).length = l.length := by
  induction l generalizing a x with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨b,y⟩ := p
    rw [build,List.length_cons,List.length_cons,ih]

theorem capacity {I : Type} (c : Surface.Setup I) (i : I) :
    (build 0 (Surface.extract c i).origin (Surface.extract c i).sent).length ≤ c.fuel := by
  rw [cells]
  simp only [Surface.extract,Surface.store,List.length_map]
  exact (Surface.traceBound c c.fuel 0).1

private theorem shift (d x u : Int) (hd : 0 < d) :
    x + Delta.nearest d u = Delta.nearest d (d*x + u) := by
  unfold Delta.nearest
  apply Binary.recover _ _ _ ((u+d/2)%d) hd
  · have eq := Int.emod_add_mul_ediv (u+d/2) d
    rw [Int.mul_add]
    omega
  · exact Int.emod_nonneg _ (by omega)
  · exact Int.emod_lt_of_pos _ hd

private theorem quiet (a b t : Nat) (h : t ≤ a) (u : a < b) :
    pulse a b t = 0 := by
  simp only [pulse,Hinges.bank,Controlled.relu,Int.one_mul,Int.neg_mul,Int.add_zero]
  split <;> split <;> omega

private theorem active (a b t : Nat) (h : a ≤ t) (u : t ≤ b) :
    pulse a b t = (t:Int)-a := by
  simp only [pulse,Hinges.bank,Controlled.relu,Int.one_mul,Int.neg_mul,Int.add_zero]
  split <;> split <;> omega

private theorem full (a b t : Nat) (h : a < b) (u : b < t) :
    pulse a b t = (b:Int)-a := by
  simp only [pulse,Hinges.bank,Controlled.relu,Int.one_mul,Int.neg_mul,Int.add_zero]
  split <;> split <;> omega

private theorem off (w a t : Nat) (x : Int) (l : List (Nat × Int))
    (h : valid w a x l = true) (early : t ≤ a) :
    channel (build a x l) t = 0 := by
  induction l generalizing a x with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨b,y⟩ := p
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
    have lt := h.1.1
    have z := Interval.exactScale ((b:Int)-a) 0 (by omega)
    rw [Int.mul_zero] at z
    simp only [build,channel,term,quiet a b t early lt,Int.zero_mul,z,
      ih b y h.2 (by omega),Int.add_zero]

private theorem within (l r x y peak : Int)
    (ln : 0 ≤ l) (rn : 0 ≤ r)
    (u : iabs x ≤ peak) (v : iabs y ≤ peak) :
    -((l+r)*peak) ≤ l*x+r*y ∧ l*x+r*y ≤ (l+r)*peak := by
  have b := (iabs_le_iff _ _).mp u
  have e := (iabs_le_iff _ _).mp v
  have p := Int.mul_le_mul_of_nonneg_left (show -peak ≤ x by omega) ln
  have q := Int.mul_le_mul_of_nonneg_left (show x ≤ peak by omega) ln
  have s := Int.mul_le_mul_of_nonneg_left (show -peak ≤ y by omega) rn
  have z := Int.mul_le_mul_of_nonneg_left (show y ≤ peak by omega) rn
  rw [Int.mul_neg] at p s
  rw [Int.add_mul]
  omega

private theorem chord (w a b t : Nat) (x y : Int) (h : a < b)
    (maxX : (b:Int) < 2^w)
    (xl : -(2^w:Int) < x) (xh : x < 2^w)
    (yl : -(2^w:Int) < y) (yh : y < 2^w)
    (amp : ((b:Int)-a)*max (iabs x) (iabs y) < 2^w)
    (lt : a ≤ t) (rt : t ≤ b) :
    x + term ⟨a,b,y-x⟩ t = Surface.chord w a b x y t := by
  have bound := within ((b:Int)-t) ((t:Int)-a) x y (max (iabs x) (iabs y))
    (by omega) (by omega) (by omega) (by omega)
  rw [show (b:Int)-t+((t:Int)-a) = (b:Int)-a by omega] at bound
  change x + Delta.nearest ((b:Int)-a) (pulse a b t * (y-x)) = _
  rw [active a b t lt rt,shift _ x _ (by omega),Surface.chord,
    Binary.mul_eq w _ x (by omega) ⟨xl,xh⟩,Binary.mul_eq w _ y (by omega) ⟨yl,yh⟩,
    Binary.nearest_eq w _ _ (by omega) (by omega)]
  congr 1
  simp only [Int.sub_mul,Int.mul_sub]
  omega

theorem matchAt (w a t : Nat) (x : Int) (l : List (Nat × Int))
    (ok : valid w a x l = true) (later : a ≤ t) :
    x + channel (build a x l) t = Surface.curve w a x l t := by
  induction l generalizing a x with
  | nil => simp [build,channel,Surface.curve]
  | cons p l ih =>
    obtain ⟨b,y⟩ := p
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨lt,bh,xl,xh,yl,yh,amp⟩,tail⟩ := ok
    rw [build,channel,Surface.curve]
    by_cases cmp : t ≤ b
    · rw [if_pos cmp,off w b t y l tail cmp,Int.add_zero]
      exact chord w a b t x y lt bh xl xh yl yh amp later cmp
    · rw [if_neg cmp,← ih b y tail (by omega)]
      simp only [term,full a b t lt (by omega),Interval.exactScale _ _ (show 0 < (b:Int)-a by omega)]
      omega

theorem exactCurve (m : Surface.Model) (good : check m = true) (t : Nat) :
    run m t = Surface.eval m t :=
  matchAt _ 0 t _ _ (Bool.and_eq_true.mp good).2 (Nat.zero_le t)

theorem sameError (m : Surface.Model) (good : check m = true) (t : Nat) (u : Int) :
    iabs (run m t-u) = iabs (Surface.eval m t-u) := by rw [exactCurve m good]

end Capacity16
