import Std

namespace NormDiff28
open Lean.Grind Std

variable {R I : Type} [Field R] [LE R] [LT R]
  [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

abbrev Vec (I R : Type) := I → R
def shift (x h : Vec I R) := fun i => x i + h i
def box (h : Vec I R) (p : R) := ∀ i, -p ≤ h i ∧ h i ≤ p
def near (P : Vec I R → R → Prop) :=
  ∃ d : R, 0 < d ∧ ∀ h p, 0 < p → p < d → box h p → P h p

private theorem join {P Q : Vec I R → R → Prop} (a : near P) (b : near Q) :
    near (fun h p => P h p ∧ Q h p) := by
  obtain ⟨u,hu,A⟩ := a
  obtain ⟨v,hv,B⟩ := b
  rcases le_total (a := u) (b := v) with h | h
  · exact ⟨u,hu,fun x p hp e t => ⟨A x p hp e t,B x p hp (by grind) t⟩⟩
  · exact ⟨v,hv,fun x p hp e t => ⟨A x p hp (by grind) t,B x p hp e t⟩⟩

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem liftNear {P Q : Vec I R → R → Prop} (a : near P)
    (b : ∀ h p, P h p → 0 < p → Q h p) : near Q := by
  obtain ⟨d,hd,A⟩ := a
  exact ⟨d,hd,fun h p hp e t => b h p (A h p hp e t) hp⟩

def band (x r : R) := -r < x ∧ x < r

private theorem times {x y a b : R} (hx : band x a) (hy : band y b) :
    band (x*y) (a*b) := by
  unfold band at *
  have pp := OrderedRing.mul_pos (show 0 < a+x by grind) (show 0 < b+y by grind)
  have pm := OrderedRing.mul_pos (show 0 < a+x by grind) (show 0 < b-y by grind)
  have mp := OrderedRing.mul_pos (show 0 < a-x by grind) (show 0 < b+y by grind)
  have mm := OrderedRing.mul_pos (show 0 < a-x by grind) (show 0 < b-y by grind)
  grind

private theorem radius {a b : R} (ha : 0 < a) (hb : 0 < b) :
    ∃ c : R, 0 < c ∧ a*c = b := by
  refine ⟨a⁻¹*b,OrderedRing.mul_pos (Field.IsOrdered.inv_pos_iff.mpr ha) hb,?_⟩
  rw [← Semiring.mul_assoc,Field.mul_inv_cancel (Preorder.ne_of_gt ha),Semiring.one_mul]

def B (f : Vec I R → R) (k : Nat) :=
  ∃ c : R, 0 < c ∧ near (fun h p => band (f h) (c * p^k))

variable {F G L M : Vec I R → R} {k j : Nat} {x : Vec I R}

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem B.change (a : B F k) (e : ∀ h, F h = G h) : B G k := by
  rw [← funext e]
  exact a

theorem B.plus (a : B F k) (b : B G k) : B (fun h => F h + G h) k := by
  obtain ⟨u,hu,A⟩ := a
  obtain ⟨v,hv,C⟩ := b
  refine ⟨u+v,by grind,liftNear (join A C) ?_⟩
  intro h p t _
  simp only [band] at t ⊢
  grind

theorem B.prod (a : B F k) (b : B G j) : B (fun h => F h * G h) (k+j) := by
  obtain ⟨u,hu,A⟩ := a
  obtain ⟨v,hv,C⟩ := b
  refine ⟨u*v,OrderedRing.mul_pos hu hv,liftNear (join A C) ?_⟩
  intro h p t _
  rw [Semiring.pow_add,show u*v*(p^k*p^j)=u*p^k*(v*p^j) by grind]
  exact times t.1 t.2

theorem B.scale (a : B F k) (z : R) : B (fun h => z * F h) k := by
  have c : B (fun _ : Vec I R => z) 0 := by
    have h : 0 ≤ (z-1)^2 := OrderedRing.sq_nonneg
    have g : 0 ≤ (z+1)^2 := OrderedRing.sq_nonneg
    refine ⟨z*z+2,by grind,1,by grind,?_⟩
    intro _ p _ _ _
    simp only [band,Semiring.pow_zero]
    grind
  simpa only [Nat.zero_add] using c.prod a

theorem B.lower (a : B F 2) : B F 1 := by
  obtain ⟨c,hc,A⟩ := a
  have small : near (fun (_ : Vec I R) p => p < 1) := ⟨1,by grind,fun _ _ _ e _ => e⟩
  refine ⟨c,hc,liftNear (join A small) ?_⟩
  intro h p t hp
  have u := OrderedRing.mul_pos (OrderedRing.mul_pos hc hp) (show 0 < 1-p by grind)
  simp only [band,Semiring.pow_one,Semiring.pow_two] at t ⊢
  grind

private theorem positivePow {a : R} (ha : 0 < a) (t : Nat) : 0 < a^t := by
  induction t with
  | zero => rw [Semiring.pow_zero]; grind
  | succ j ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_pos ih ha

theorem B.cancel (u : Vec I R → R) (a : B (fun h => u h * F h) k)
    (b : ∃ m : R, 0 < m ∧ near (fun h _ => m ≤ u h)) : B F k := by
  obtain ⟨m,hm,A⟩ := b
  obtain ⟨v,hv,C⟩ := a
  obtain ⟨c,hc,e⟩ := radius hm hv
  refine ⟨c,hc,liftNear (join A C) ?_⟩
  intro h p t hp
  obtain ⟨lo,bd⟩ := t
  have pos : 0 < u h := by grind
  have r := OrderedRing.mul_pos hc (positivePow hp k)
  have le := OrderedRing.mul_le_mul_of_nonneg_right lo (show 0 ≤ c*p^k by grind)
  rw [← Semiring.mul_assoc,e] at le
  unfold band at bd ⊢
  exact ⟨(Field.IsOrdered.mul_lt_mul_iff_of_pos_left pos).mp (by grind),
    (Field.IsOrdered.mul_lt_mul_iff_of_pos_left pos).mp (by grind)⟩

def inc (F : Vec I R → R) (x h : Vec I R) := F (shift x h) - F x
def linear (L : Vec I R → R) := ∀ (v w : Vec I R) (t : R), L (fun i => v i + t*w i) = L v + t*L w

-- A quadratic remainder with a common radius for all perturbations in the box.
structure D (F : Vec I R → R) (x : Vec I R) (L : Vec I R → R) : Prop where
  lin : linear L
  bounded : B L 1
  rem : B (fun h => inc F x h - L h) 2

theorem D.frechet (a : D F x L) (e : R) (he : 0 < e) :
    near (fun h p => band (inc F x h - L h) (e*p)) := by
  obtain ⟨c,hc,A⟩ := a.rem
  obtain ⟨r,hr,t⟩ := radius hc he
  have small : near (fun (_ : Vec I R) p => p < r) := ⟨r,hr,fun _ _ _ h _ => h⟩
  apply liftNear (join A small)
  intro h p w hp
  have u := OrderedRing.mul_pos (OrderedRing.mul_pos hc hp) (show 0 < r-p by grind)
  have eq : c*r*p = e*p := by rw [t]
  simp only [band,Semiring.pow_two] at w ⊢
  grind

theorem D.incBound (a : D F x L) : B (inc F x) 1 := by
  apply (a.rem.lower.plus a.bounded).change
  intro h
  grind

private theorem zeroBound : B (fun _ : Vec I R => (0:R)) 2 := by
  refine ⟨1,by grind,1,by grind,?_⟩
  intro _ p hp _ _
  have := OrderedRing.mul_pos hp hp
  simp only [band,Semiring.pow_two]
  grind

theorem constant (x : Vec I R) (c : R) : D (fun _ => c) x (fun _ => 0) := by
  refine ⟨by intro v w t; grind,zeroBound.lower,zeroBound.change ?_⟩
  intro h
  unfold inc
  grind

theorem variableAt (x : Vec I R) (i : I) : D (fun y => y i) x (fun h => h i) := by
  refine ⟨by intro v w t; rfl,⟨2,by grind,1,by grind,?_⟩,zeroBound.change ?_⟩
  · intro h p hp _ hb
    have := hb i
    simp only [band,Semiring.pow_one]
    grind
  · intro h
    unfold inc shift
    grind

theorem D.plus (a : D F x L) (b : D G x M) :
    D (fun y => F y + G y) x (fun h => L h + M h) := by
  refine ⟨?_,a.bounded.plus b.bounded,(a.rem.plus b.rem).change ?_⟩
  · intro v w t
    dsimp only
    rw [a.lin v w t,b.lin v w t]
    grind
  · intro h
    unfold inc
    grind

theorem D.prod (a : D F x L) (b : D G x M) :
    D (fun y => F y * G y) x (fun h => G x * L h + F x * M h) := by
  refine ⟨?_,(a.bounded.scale (G x)).plus (b.bounded.scale (F x)),?_⟩
  · intro v w t
    dsimp only
    rw [a.lin v w t,b.lin v w t]
    grind
  · apply (((a.rem.scale (G x)).plus (b.rem.scale (F x))).plus
      (a.incBound.prod b.incBound)).change
    intro h
    unfold inc
    grind

theorem D.scale (a : D F x L) (c : R) :
    D (fun y => c * F y) x (fun h => c * L h) := by
  have b := (constant x c).prod a
  simpa only [Semiring.mul_zero,AddCommMonoid.zero_add] using b

theorem stays (a : D F x L) (pos : 0 < F x) :
    ∃ m : R, 0 < m ∧ near (fun h _ => m ≤ F (shift x h)) := by
  obtain ⟨m,hm,eq⟩ := radius (show (0:R)<2 by grind) pos
  obtain ⟨c,hc,A⟩ := a.incBound
  obtain ⟨d,hd,t⟩ := radius hc hm
  have small : near (fun (_ : Vec I R) p => p < d) := ⟨d,hd,fun _ _ _ h _ => h⟩
  refine ⟨m,hm,liftNear (join A small) ?_⟩
  intro h p w _
  have u := OrderedRing.mul_pos hc (show 0 < d-p by grind)
  simp only [band,Semiring.pow_one,inc] at w
  grind

theorem D.inv (a : D F x L) (pos : 0 < F x) :
    D (fun y => (F y)⁻¹) x (fun h => -((F x)⁻¹ * (F x)⁻¹) * L h) := by
  let r := (F x)⁻¹
  have lo := stays a pos
  have id0 : F x * r = 1 := Field.mul_inv_cancel (Preorder.ne_of_gt pos)
  have est := ((a.rem.scale (-r)).plus ((a.incBound.prod a.bounded).scale (r*r)))
  refine ⟨?_,a.bounded.scale _,?_⟩
  · intro v w t
    dsimp only
    rw [a.lin v w t]
    grind
  · refine B.cancel (fun h => F (shift x h)) ?_ lo
    obtain ⟨c,hc,A⟩ := est
    obtain ⟨m,hm,C⟩ := lo
    refine ⟨c,hc,liftNear (join A C) ?_⟩
    intro h p w _
    have nz : F (shift x h) ≠ 0 := by grind
    have id1 := Field.mul_inv_cancel nz
    have eq : F (shift x h) * ((F (shift x h))⁻¹ - r - -(r*r) * L h) =
        -r * (inc F x h - L h) + r*r * (inc F x h * L h) := by
      unfold inc
      grind
    change band (F (shift x h) * ((F (shift x h))⁻¹ - r - -(r*r) * L h)) _
    rw [eq]
    exact w.1

-- Root is determined by its nonnegative value and square. No smoothness assumed.
theorem squareRoot (r : Vec I R → R) (nn : ∀ y, 0 ≤ r y) (pos : 0 < r x)
    (a : D (fun y => r y*r y) x (fun h => 2 * L h))
    (lin : linear L) (bd : B L 1) :
    D r x (fun h => (r x)⁻¹ * L h) := by
  have lo : ∃ m : R, 0 < m ∧ near (fun h _ => m ≤ r (shift x h) + r x) := by
    refine ⟨r x,pos,1,by grind,?_⟩
    intro h _ _ _ _
    have := nn (shift x h)
    grind
  have ir : B (inc r x) 1 := by
    refine B.cancel (fun h => r (shift x h) + r x) ?_ lo
    apply a.incBound.change
    intro h
    unfold inc
    grind
  refine ⟨?_,bd.scale _,?_⟩
  · intro v w t
    dsimp only
    rw [lin v w t]
    grind
  · refine B.cancel (fun h => r (shift x h) + r x) ?_ lo
    apply (a.rem.plus ((ir.prod bd).scale (-(r x)⁻¹))).change
    intro h
    have := Field.mul_inv_cancel (Preorder.ne_of_gt pos)
    unfold inc
    grind

def dot (coords : List I) (u v : Vec I R) : R :=
  match coords with
  | [] => 0
  | i::js => u i * v i + dot js u v

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem dotSwap (u v : Vec I R) (js : List I) : dot js u v = dot js v u := by
  induction js with
  | nil => rfl
  | cons i js ih => rw [dot,dot,ih,CommSemiring.mul_comm (u i) (v i)]

theorem dotD (x k : Vec I R) (coords : List I) :
    D (fun y => dot coords y k) x (fun h => dot coords h k) := by
  induction coords with
  | nil => exact constant x 0
  | cons i js ih =>
    have a := ((variableAt x i).prod (constant x (k i))).plus ih
    have e : (fun h : Vec I R => k i*h i + x i*0 + dot js h k) =
        (fun h => dot (i::js) h k) := by funext h; rw [dot]; grind
    rw [e] at a
    exact a

theorem energyD (x : Vec I R) (coords : List I) :
    D (fun y => dot coords y y) x (fun h => 2 * dot coords x h) := by
  induction coords with
  | nil => simpa only [dot,Semiring.mul_zero] using constant x (0:R)
  | cons i js ih =>
    have a := ((variableAt x i).prod (variableAt x i)).plus ih
    have e : (fun h : Vec I R => x i*h i+x i*h i+2*dot js x h) =
        (fun h => 2 * dot (i::js) x h) := by funext h; rw [dot]; grind
    rw [e] at a
    exact a

-- Work in the projected coordinates. w=1/d, eps fixed.
structure Radius (coords : List I) (w eps : R) where
  val : Vec I R → R
  nonneg : ∀ y, 0 ≤ val y
  square : ∀ y, val y * val y = eps + w * dot coords y y

variable {coords : List I} {w eps : R} (s : Radius coords w eps)

def gain (y : Vec I R) := (s.val y)⁻¹
def dg (y h : Vec I R) := -((gain s y * gain s y) * gain s y) * (w * dot coords y h)
def norm (i : I) (y : Vec I R) := y i * gain s y
def jac (i : I) (y k : Vec I R) := gain s y * k i + y i * dg s y k

theorem radiusD (pos : 0 < s.val x) :
    D s.val x (fun h => gain s x * (w * dot coords x h)) := by
  have t := (dotD x x coords).scale w
  have u : (fun h => w * dot coords h x) = (fun h => w * dot coords x h) :=
    funext fun h => congrArg (w * ·) (dotSwap h x coords)
  rw [u] at t
  refine squareRoot s.val s.nonneg pos ?_ t.lin t.bounded
  have a := (constant x eps).plus ((energyD x coords).scale w)
  rw [show (fun y => s.val y * s.val y) = (fun y => eps+w*dot coords y y) from funext s.square]
  have e : (fun h : Vec I R => 0 + w * (2 * dot coords x h)) =
      (fun h => 2 * (w * dot coords x h)) := by funext h; grind
  rw [e] at a
  exact a

theorem gainD (pos : 0 < s.val x) : D (gain s) x (dg s x) := by
  have a := (radiusD s pos).inv pos
  have e : (fun h : Vec I R => -((s.val x)⁻¹ * (s.val x)⁻¹) *
      (gain s x * (w * dot coords x h))) = dg s x := by
    funext h
    unfold dg gain
    grind
  rw [e] at a
  exact a

theorem first (pos : 0 < s.val x) (i : I) : D (norm s i) x (jac s i x) :=
  (variableAt x i).prod (gainD s pos)

-- The entire Jacobian applied to a fixed k is differentiated as a function of y.
def mixed (i : I) (x k h : Vec I R) :=
  let a := gain s x
  dg s x h * k i + dg s x k * h i +
    x i * (3 * a*a*a*a*a * (w*dot coords x h) * (w*dot coords x k) -
      a*a*a * (w*dot coords h k))

theorem second (pos : 0 < s.val x) (i : I) (k : Vec I R) :
    D (fun y => jac s i y k) x (mixed s i x k) := by
  have a := gainD s pos
  have cube := ((a.prod a).prod a).scale (-1)
  have slope := cube.prod ((dotD x k coords).scale w)
  have r := (a.prod (constant x (k i))).plus ((variableAt x i).prod slope)
  have f : (fun y => gain s y * k i + y i *
      (-1 * (gain s y * gain s y * gain s y) * (w * dot coords y k))) =
      (fun y => jac s i y k) := by
    funext y
    unfold jac dg
    grind
  rw [f] at r
  refine (show ∀ L, D (fun y => jac s i y k) x L → L = mixed s i x k →
    D (fun y => jac s i y k) x (mixed s i x k) from
    fun _ hd eq => eq ▸ hd) _ r ?_
  funext h
  unfold mixed dg
  grind


-- A fixed input map: uniform coordinate bound, not a differentiability premise.
structure Projection (I R : Type) [Field R] [LE R] [LT R] where
  run : Vec I R → Vec I R
  row : ∀ i, linear (fun y => run y i)
  cost : R
  positive : 0 < cost
  size : ∀ h p, 0 < p → box h p → box (run h) (cost*p)

variable (P : Projection I R)

theorem pullB (a : B F k) : B (fun h => F (P.run h)) k := by
  obtain ⟨c,hc,d,hd,A⟩ := a
  have pos := P.positive
  obtain ⟨r,hr,e⟩ := radius pos hd
  have pk := positivePow pos k
  refine ⟨c*P.cost^k,OrderedRing.mul_pos hc pk,r,hr,?_⟩
  intro h p hp lp bh
  have b := A (P.run h) (P.cost*p) (OrderedRing.mul_pos pos hp)
    (by rw [← e]; exact OrderedRing.mul_lt_mul_of_pos_left lp pos) (P.size h p hp bh)
  dsimp only at b
  rw [CommSemiring.mul_pow,← Semiring.mul_assoc] at b
  exact b

theorem pullD (a : D F (P.run x) L) :
    D (fun y => F (P.run y)) x (fun h => L (P.run h)) := by
  refine ⟨?_,pullB P a.bounded,(pullB P a.rem).change ?_⟩
  · intro v v' t
    have e : P.run (fun i => v i + t*v' i) =
        (fun i => P.run v i + t*P.run v' i) := funext fun i => P.row i v v' t
    dsimp only
    rw [e,a.lin]
  · intro h
    have e : P.run (shift x h) = shift (P.run x) (P.run h) := by
      funext i
      simpa only [Semiring.one_mul] using P.row i x h 1
    unfold inc
    dsimp only
    rw [e]

theorem normalized (pos : 0 < s.val (P.run x)) (i : I) (g b : R) (k : Vec I R) :
    D (fun y => g * norm s i (P.run y) + b) x
      (fun h => g * jac s i (P.run x) (P.run h)) ∧
    D (fun y => g * jac s i (P.run y) (P.run k)) x
      (fun h => g * mixed s i (P.run x) (P.run k) (P.run h)) := by
  constructor
  · have d := ((pullD P (first s pos i)).scale g).plus (constant x b)
    simpa only [Semiring.add_zero] using d
  · exact (pullD P (second s pos i (P.run k))).scale g

end NormDiff28
