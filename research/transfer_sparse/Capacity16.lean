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
    run m t = Surface.eval m t := by
  simp only [check,Bool.and_eq_true] at good
  exact matchAt _ 0 t _ _ good.2 (Nat.zero_le t)

theorem sameError (m : Surface.Model) (good : check m = true) (t : Nat) (u : Int) :
    iabs (run m t-u) = iabs (Surface.eval m t-u) := by rw [exactCurve m good]

-- A nonconstant slope is allowed. The premise is local to adjacent
-- measurements; it does not supply the value of any predicted chord.
def band (f : Nat → Int) (a b : Nat) (s v : Int) :=
  ∀ i, a ≤ i → i < b → s ≤ f (i+1)-f i ∧ f (i+1)-f i ≤ s+v

private theorem slopes (f : Nat → Int) (a b : Nat) (s v : Int)
    (order : a ≤ b) (h : band f a b s v) :
    ((b:Int)-a)*s ≤ f b-f a ∧ f b-f a ≤ ((b:Int)-a)*(s+v) := by
  induction b with
  | zero =>
    have e : a = 0 := by omega
    subst a
    simp
  | succ b ih =>
    by_cases eq : a = b+1
    · subst a
      simp
    · have row := h b (by omega) (by omega)
      have prev := ih (by omega) (fun i l r => h i l (by omega))
      rw [show ((b+1:Nat):Int)-a = ((b:Int)-a)+1 by omega,Int.add_mul,
          Int.add_mul,Int.one_mul,Int.one_mul]
      omega

private theorem errorBox (d n y r : Int) (pos : 0 < d)
    (box : d*(y-r) ≤ n ∧ n ≤ d*(y+r)) :
    iabs (Delta.nearest d n-y) ≤ r := by
  have h := (iabs_le_iff _ _).mp (Interval.halfUnit d n pos)
  apply (iabs_le_iff _ _).mpr
  by_cases hi : y+r < Delta.nearest d n
  · have a := Int.mul_le_mul_of_nonneg_left (show y+r+1 ≤ Delta.nearest d n by omega)
      (show 0 ≤ d by omega)
    rw [Int.mul_add,Int.mul_one] at a
    omega
  by_cases lo : Delta.nearest d n < y-r
  · have a := Int.mul_le_mul_of_nonneg_left (show Delta.nearest d n+1 ≤ y-r by omega)
      (show 0 ≤ d by omega)
    rw [Int.mul_add,Int.mul_one] at a
    omega
  omega

private theorem cone (l r x y z u w s v e b : Int)
    (l0 : 0 ≤ l) (r0 : 0 ≤ r) (u0 : iabs (x-u) ≤ e) (w0 : iabs (y-w) ≤ e)
    (low : l*s ≤ z-u ∧ z-u ≤ l*(s+v))
    (high : r*s ≤ w-z ∧ w-z ≤ r*(s+v))
    (room : l*r*v + (l+r)*e ≤ (l+r)*b) :
    (l+r)*(z-b) ≤ r*x+l*y ∧ r*x+l*y ≤ (l+r)*(z+b) := by
  have hx := (iabs_le_iff _ _).mp u0
  have hy := (iabs_le_iff _ _).mp w0
  have a := Int.mul_le_mul_of_nonneg_left (show z-l*(s+v)-e ≤ x by omega) r0
  have c := Int.mul_le_mul_of_nonneg_left (show x ≤ z-l*s+e by omega) r0
  have h := Int.mul_le_mul_of_nonneg_left (show z+r*s-e ≤ y by omega) l0
  have j := Int.mul_le_mul_of_nonneg_left (show y ≤ z+r*(s+v)+e by omega) l0
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.mul_left_comm r l,
    Int.mul_assoc] at a c h j room ⊢
  omega

theorem approximation (f : Nat → Int) (a b t : Nat) (x y s v e r : Int)
    (ab : a < b) (left : a ≤ t) (right : t ≤ b)
    (smooth : band f a b s v) (hx : iabs (x-f a) ≤ e) (hy : iabs (y-f b) ≤ e)
    (room : ((t:Int)-a)*((b:Int)-t)*v + ((b:Int)-a)*e ≤ ((b:Int)-a)*r) :
    iabs (x + term ⟨a,b,y-x⟩ t - f t) ≤ r := by
  have low := slopes f a t s v left (fun i l u => smooth i l (by omega))
  have high := slopes f t b s v right (fun i l u => smooth i (by omega) u)
  have eq : (t:Int)-a+((b:Int)-t) = (b:Int)-a := by omega
  have p := cone _ _ _ _ _ _ _ _ _ _ r
    (show 0 ≤ (t:Int)-a by omega) (show 0 ≤ (b:Int)-t by omega)
    hx hy low high (by rw [eq]; exact room)
  rw [eq] at p
  change iabs (x + Delta.nearest ((b:Int)-a) (pulse a b t * (y-x)) - f t) ≤ r
  rw [active a b t left right,shift _ x _ (by omega)]
  apply errorBox _ _ _ _ (by omega)
  rw [show ((b:Int)-a)*x + ((t:Int)-a)*(y-x) =
    ((b:Int)-t)*x + ((t:Int)-a)*y by grind]
  exact p

def frame (w : Nat) (q : Pair) :=
  (q.lo:Int) < 2^w ∧ (q.hi:Int) < 2^w ∧ q.lo < q.hi ∧
    -(2^(w+1):Int) < q.gain ∧ q.gain < 2^(w+1)

theorem representable (w a : Nat) (x : Int) (l : List (Nat × Int))
    (ok : valid w a x l = true) :
    ∀ q ∈ build a x l, frame w q := by
  induction l generalizing a x with
  | nil => simp [build]
  | cons p l ih =>
    obtain ⟨b,y⟩ := p
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    intro q h
    rw [build,List.mem_cons] at h
    rcases h with h | h
    · subst q
      simp only [frame,Int.pow_succ]
      omega
    · exact ih b y ok.2 q h

def fixedBits (w : Nat) (qs : List Pair) := (w+1)+qs.length*(3*w+2)

theorem fields {I : Type} (c : Surface.Setup I) (i : I) :
    let m := Surface.extract c i
    fixedBits m.width (build 0 m.origin m.sent) ≤
      (c.width+1)+c.fuel*(3*c.width+2) := by
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (capacity c i)) _

private theorem noMass (xs : List (Int × Int)) (t : Int)
    (missing : t ∉ xs.map Prod.fst) : Hinges.mass xs t = 0 := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨a,v⟩ := p
    have miss : t ≠ a ∧ t ∉ xs.map Prod.fst := by simpa using missing
    rw [Hinges.mass,if_neg miss.1,Int.mul_zero,ih miss.2,Int.zero_add]

theorem forced (xs : List (Int × Int)) (a b t e : Int) (f : Int → Int)
    (near : ∀ y, t-1 ≤ y → y ≤ t+1 →
      f y-e ≤ a*y+b+Hinges.bank xs y ∧ a*y+b+Hinges.bank xs y ≤ f y+e)
    (turn : 4*e < iabs (f (t+1)-f t-(f t-f (t-1)))) :
    t ∈ xs.map Prod.fst := by
  by_cases h : t ∈ xs.map Prod.fst
  · exact h
  · have cert := Hinges.noisyMass xs a b t e f near
    simp only [noMass xs t h] at cert
    unfold iabs at turn
    split at turn <;> omega

end Capacity16
