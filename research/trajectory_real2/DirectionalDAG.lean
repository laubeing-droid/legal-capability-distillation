import JetBound28
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace DirectionalDAG
open JetBound28 (Op Vec run push)
noncomputable section
abbrev V := Vec ℝ

def pos (x : ℝ) := max x 0

def step (s : V) : Op ℝ → ℝ
 | .lit x => x
 | .plus i j => s i+s j
 | .times i j => s i*s j
 | .gate i => pos (s i)

structure Dir where
  center : ℝ
  tangent : V → ℝ
  amp : ℝ
  quad : ℝ

def lit (c : ℝ) : Dir := ⟨c,fun _=>0,0,0⟩
def add (p q : Dir) : Dir := ⟨p.center+q.center,fun h=>p.tangent h+q.tangent h,p.amp+q.amp,p.quad+q.quad⟩
def mul (R : ℝ) (p q : Dir) : Dir :=
 ⟨p.center*q.center,fun h=>q.center*p.tangent h+p.center*q.tangent h,
  |q.center| *p.amp+|p.center| *q.amp+R*(p.amp*q.amp),
  |q.center| *p.quad+|p.center| *q.quad+p.amp*q.amp⟩

def gate (p : Dir) : Dir :=
 ⟨pos p.center,fun h=>if 0<p.center then p.tangent h else if p.center<0 then 0 else pos (p.tangent h),p.amp,
 if p.center=0 then p.quad else (if 0<p.center then p.quad else 0)+p.amp^2/(4*|p.center|)⟩

def evalDir (R : ℝ) (s : Vec Dir) : Op ℝ → Dir
 | .lit c=>lit c
 | .plus i j=>add (s i) (s j)
 | .times i j=>mul R (s i) (s j)
 | .gate i=>gate (s i)

def initial (u : V) (i : ℕ) : Dir := ⟨u i,fun h=>h i,1,0⟩
def certificate (R : ℝ) (u : V) (ops : List (Op ℝ)) : Vec Dir := run (evalDir R) ops (initial u)

def scale (t : ℝ) (h : V) : V := fun i=>t*h i
def homogeneous (T : V→ℝ) : Prop := ∀ t h, 0≤t → T (scale t h)=t*T h

structure Good (r : ℝ) (h : V) (x y : ℝ) (p : Dir) : Prop where
 center : p.center=x
 amp_nonneg : 0≤p.amp
 quad_nonneg : 0≤p.quad
 hom : homogeneous p.tangent
 move : |y-p.center|≤r*p.amp
 remainder : |y-p.center-p.tangent h|≤r^2*p.quad

private theorem pos_lip (x y : ℝ) : |pos x-pos y|≤|x-y| := abs_max_sub_max_le_abs _ _ _
private theorem pos_hom {t : ℝ} (ht : 0≤t) (x : ℝ) : pos (t*x)=t*pos x := by
 unfold pos
 by_cases hx : 0≤x
 · rw [max_eq_left (mul_nonneg ht hx),max_eq_left hx]
 · have hx' : x≤0:=le_of_not_ge hx
   rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos ht hx'),max_eq_right hx',mul_zero]

-- True noncentral crossing defect, not a guessed gate branch.
theorem nonzero_positive_defect (a z : ℝ) (ha : 0<a) :
 |pos (a+z)-pos a-z| ≤ z^2/(4*|a|) := by
 rw [abs_of_pos ha,le_div_iff₀ (by positivity : 0<4*a)]
 unfold pos
 rw [max_eq_left ha.le]
 by_cases hz : 0≤a+z
 · rw [max_eq_left hz,show a+z-a-z=0 by ring,abs_zero,zero_mul]; positivity
 · rw [max_eq_right (le_of_not_ge hz),abs_of_nonneg (by linarith : 0≤0-a-z)]
   nlinarith [sq_nonneg (z+2*a)]

theorem nonzero_negative_defect (a z : ℝ) (ha : a<0) :
 |pos (a+z)-pos a| ≤ z^2/(4*|a|) := by
 rw [abs_of_neg ha,le_div_iff₀ (by linarith : 0<4*(-a))]
 unfold pos
 rw [max_eq_right ha.le,sub_zero]
 by_cases hz : 0≤a+z
 · rw [max_eq_left hz,abs_of_nonneg hz]
   nlinarith [sq_nonneg (z+2*a)]
 · rw [max_eq_right (le_of_not_ge hz),abs_zero,zero_mul]; positivity

private theorem abs_sum3 (a b c : ℝ) : |a+b+c|≤|a|+|b|+|c| :=
 (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

private theorem certified_lit (r : ℝ) (h : V) (x : ℝ) : Good r h x x (lit x) := by
 constructor <;> simp [lit,homogeneous]

private theorem certified_add {r : ℝ} {h : V} {x y z w : ℝ} {p q : Dir}
 (a : Good r h x y p) (b : Good r h z w q) : Good r h (x+z) (y+w) (add p q) := by
 constructor
 · simp [add,a.center,b.center]
 · exact add_nonneg a.amp_nonneg b.amp_nonneg
 · exact add_nonneg a.quad_nonneg b.quad_nonneg
 · intro t g ht; simp only [add,a.hom t g ht,b.hom t g ht]; ring
 · change |y+w-(p.center+q.center)| ≤ r*(p.amp+q.amp)
   rw [show y+w-(p.center+q.center)=(y-p.center)+(w-q.center) by ring,mul_add]
   exact (abs_add_le _ _).trans (add_le_add a.move b.move)
 · change |y+w-(p.center+q.center)-(p.tangent h+q.tangent h)|≤r^2*(p.quad+q.quad)
   rw [show y+w-(p.center+q.center)-(p.tangent h+q.tangent h)=(y-p.center-p.tangent h)+(w-q.center-q.tangent h) by ring,mul_add]
   exact (abs_add_le _ _).trans (add_le_add a.remainder b.remainder)

private theorem certified_mul {R r : ℝ} {h : V} {x y z w : ℝ} {p q : Dir}
 (hr : 0≤r) (hR : r≤R) (a : Good r h x y p) (b : Good r h z w q) :
 Good r h (x*z) (y*w) (mul R p q) := by
 have hR0 : 0≤R:=hr.trans hR
 have pp := a.amp_nonneg; have qq := b.amp_nonneg
 have pq := a.quad_nonneg; have qq' := b.quad_nonneg
 have prod : |(y-p.center)*(w-q.center)|≤r^2*(p.amp*q.amp) := by
   rw [abs_mul]
   calc
    _≤(r*p.amp)*(r*q.amp):=mul_le_mul a.move b.move (abs_nonneg _) (mul_nonneg hr pp)
    _=_:=by ring
 constructor
 · simp [mul,a.center,b.center]
 · change 0≤|q.center| *p.amp+|p.center| *q.amp+R*(p.amp*q.amp); positivity
 · change 0≤|q.center| *p.quad+|p.center| *q.quad+p.amp*q.amp; positivity
 · intro t g ht; simp only [mul,a.hom t g ht,b.hom t g ht]; ring
 · change |y*w-p.center*q.center|≤r*(|q.center| *p.amp+|p.center| *q.amp+R*(p.amp*q.amp))
   rw [show y*w-p.center*q.center=q.center*(y-p.center)+p.center*(w-q.center)+(y-p.center)*(w-q.center) by ring]
   have bound := abs_sum3 (q.center*(y-p.center)) (p.center*(w-q.center)) ((y-p.center)*(w-q.center))
   rw [abs_mul q.center,abs_mul p.center] at bound
   have eq1 :=mul_le_mul_of_nonneg_left a.move (abs_nonneg q.center)
   have eq2 :=mul_le_mul_of_nonneg_left b.move (abs_nonneg p.center)
   have eq3 : r^2*(p.amp*q.amp)≤(r*R)*(p.amp*q.amp):=mul_le_mul_of_nonneg_right (by nlinarith : r^2≤r*R) (mul_nonneg pp qq)
   linarith [prod,eq1,eq2,eq3]
 · change |y*w-p.center*q.center-(q.center*p.tangent h+p.center*q.tangent h)|≤r^2*(|q.center| *p.quad+|p.center| *q.quad+p.amp*q.amp)
   rw [show y*w-p.center*q.center-(q.center*p.tangent h+p.center*q.tangent h)=q.center*(y-p.center-p.tangent h)+p.center*(w-q.center-q.tangent h)+(y-p.center)*(w-q.center) by ring]
   have bd:=abs_sum3 (q.center*(y-p.center-p.tangent h)) (p.center*(w-q.center-q.tangent h)) ((y-p.center)*(w-q.center))
   rw [abs_mul q.center,abs_mul p.center] at bd
   have e1:=mul_le_mul_of_nonneg_left a.remainder (abs_nonneg q.center)
   have e2:=mul_le_mul_of_nonneg_left b.remainder (abs_nonneg p.center)
   linarith [prod,e1,e2]

private theorem certified_gate {r : ℝ} {h : V} {x y : ℝ} {p : Dir}
 (hr : 0≤r) (a : Good r h x y p) : Good r h (pos x) (pos y) (gate p) := by
 have pp:=a.amp_nonneg; have pq:=a.quad_nonneg
 have sq : (y-p.center)^2≤r^2*p.amp^2 := by
   have h0 : 0≤r*p.amp:=mul_nonneg hr pp
   have hv:=sq_le_sq' (abs_le.mp a.move).1 (abs_le.mp a.move).2
   nlinarith [hv]
 constructor
 · simp [gate,a.center]
 · exact a.amp_nonneg
 · change 0≤(if p.center=0 then p.quad else (if 0<p.center then p.quad else 0)+p.amp^2/(4*|p.center|))
   split <;> try exact pq
   split <;> positivity
 · intro t g ht; unfold gate;dsimp
   split
   · exact a.hom t g ht
   · split
     · ring
     · rw [a.hom t g ht,pos_hom ht]
 · exact (pos_lip y p.center).trans a.move
 · change |pos y-pos p.center-(if 0<p.center then p.tangent h else if p.center<0 then 0 else pos (p.tangent h))|≤r^2*(if p.center=0 then p.quad else (if 0<p.center then p.quad else 0)+p.amp^2/(4*|p.center|))
   rcases lt_trichotomy p.center 0 with hn|hz|hp
   · simp [not_lt.mpr hn.le,hn,ne_of_lt hn]
     have e:=nonzero_negative_defect p.center (y-p.center) hn
     rw [show p.center+(y-p.center)=y by ring] at e
     have den : 0≤4*|p.center|:=by positivity
     calc
       _≤(y-p.center)^2/(4*|p.center|):=e
       _≤(r^2*p.amp^2)/(4*|p.center|):=div_le_div_of_nonneg_right sq den
       _=_:=by ring
   · simp only [hz,lt_irrefl,ite_false,ite_true,sub_zero,pos]
     have e:=pos_lip y (p.tangent h)
     have f := a.remainder
     rw [hz,sub_zero] at f
     simpa [pos] using e.trans f
   · simp [hp,ne_of_gt hp]
     have e:=nonzero_positive_defect p.center (y-p.center) hp
     rw [show p.center+(y-p.center)=y by ring] at e
     have den : 0≤4*|p.center|:=by positivity
     rw [show pos y-pos p.center-p.tangent h=(pos y-pos p.center-(y-p.center))+(y-p.center-p.tangent h) by ring]
     calc
       _≤|pos y-pos p.center-(y-p.center)|+|y-p.center-p.tangent h|:=abs_add_le _ _
       _≤(y-p.center)^2/(4*|p.center|)+r^2*p.quad:=add_le_add e a.remainder
       _≤(r^2*p.amp^2)/(4*|p.center|)+r^2*p.quad:=add_le_add (div_le_div_of_nonneg_right sq den) le_rfl
       _=_:=by ring

private theorem state_certified {r R : ℝ} {h : V} (hr : 0≤r) (hR : r≤R)
 (ops : List (Op ℝ)) (u v : V) (s : Vec Dir) (g : ∀ i, Good r h (u i) (v i) (s i)) :
 ∀ i, Good r h (run step ops u i) (run step ops v i) (run (evalDir R) ops s i) := by
 induction ops generalizing u v s with
 | nil => exact g
 | cons op rest ih =>
   have this : Good r h (step u op) (step v op) (evalDir R s op) := by
    cases op with
    | lit x => exact certified_lit _ _ _
    | plus i j => exact certified_add (g i) (g j)
    | times i j => exact certified_mul hr hR (g i) (g j)
    | gate i => exact certified_gate hr (g i)
   apply ih (push (step u op) u) (push (step v op) v) (push (evalDir R s op) s)
   intro i; cases i with | zero => exact this | succ i => exact g i

theorem uniform_direction (R r : ℝ) (u h : V) (ops : List (Op ℝ))
 (hr : 0≤r) (hR : r≤R) (box : ∀ i, |h i|≤r) : ∀ i,
 Good r h (run step ops u i) (run step ops (fun j=>u j+h j) i) (certificate R u ops i) := by
 apply state_certified hr hR ops u (fun j=>u j+h j) (initial u)
 intro i; constructor
 · rfl
 · norm_num [initial]
 · norm_num [initial]
 · intro t g ht; rfl
 · simpa [initial,show u i+h i-u i=h i by ring] using box i
 · simp [initial,show u i+h i-u i-h i=0 by ring]

-- Sufficiency is exact substitution; necessity uses arbitrary small positive scalar.
theorem common_linear_iff (T L : V→ℝ) (Q : ℝ) (F : V→ℝ)
 (ht : homogeneous T) (hl : homogeneous L) (q0 : 0≤Q)
 (R : ℝ) (hR : 0<R)
 (approx : ∀ h r, 0≤r → r≤R → (∀ i, |h i|≤r) → |F h-T h|≤Q*r^2) :
 (∃ M ρ : ℝ, 0≤M ∧ 0<ρ ∧ ∀ h r, 0≤r → r≤ρ → (∀ i, |h i|≤r) → |F h-L h|≤M*r^2) ↔
 ∀ h, (∃ s : ℝ, 0≤s ∧ ∀ i, |h i|≤s) → T h=L h := by
 constructor
 · rintro ⟨M,ρ,m0,ρ0,err⟩ h ⟨s,s0,bs⟩
   by_contra ne
   have dpos : 0 < |T h-L h| :=abs_pos.mpr (sub_ne_zero.mpr ne)
   let t : ℝ := min (R/(s+1)) (min (ρ/(s+1)) (|T h-L h|/((M+Q+1)*(s+1)^2*2)))
   have tt : 0<t:=by unfold t; positivity
   have tR : t*s≤R:=by have hh:=min_le_left (R/(s+1)) (min (ρ/(s+1)) (|T h-L h|/((M+Q+1)*(s+1)^2*2))); have h:= (le_div_iff₀ (by positivity : 0<s+1)).mp hh; nlinarith
   have tρ : t*s≤ρ:=by have hh : t≤ρ/(s+1):=(min_le_right _ _).trans (min_le_left _ _); have h := (le_div_iff₀ (by positivity : 0<s+1)).mp hh; nlinarith
   have tx : ∀ i, |scale t h i|≤t*s:=by intro i; simp only [scale,abs_mul,abs_of_pos tt]; exact mul_le_mul_of_nonneg_left (bs i) tt.le
   have e1:=approx (scale t h) (t*s) (mul_nonneg tt.le s0) tR tx
   have e2:=err (scale t h) (t*s) (mul_nonneg tt.le s0) tρ tx
   have E : |T (scale t h)-L (scale t h)|≤Q*(t*s)^2+M*(t*s)^2 := by
    rw [show T (scale t h)-L (scale t h)=(T (scale t h)-F (scale t h))+(F (scale t h)-L (scale t h)) by ring]
    exact (abs_add_le _ _).trans (add_le_add (by rwa [abs_sub_comm]) e2)
   rw [ht t h tt.le,hl t h tt.le,← mul_sub,abs_mul,abs_of_pos tt] at E
   have K : |T h-L h|≤(M+Q)*t*s^2 := by
    apply (le_of_mul_le_mul_left ?_ tt)
    nlinarith [E]
   have tsmall : t≤|T h-L h|/((M+Q+1)*(s+1)^2*2):=(min_le_right _ _).trans (min_le_right _ _)
   have b := (le_div_iff₀ (by positivity : 0<(M+Q+1)*(s+1)^2*2)).mp tsmall
   have C : (M+Q)*t*s^2 ≤ t*((M+Q+1)*(s+1)^2*2)/2 := by
     have c : 0≤ (M+Q)*(2*s+1):=by positivity
     have c' : 0≤t*((M+Q)*(2*s+1)+(s+1)^2):=by positivity
     nlinarith
   linarith
 · intro eq
   refine ⟨Q,R,q0,hR,?_⟩
   intro h r hr hR' b
   rw [← eq h ⟨r,hr,b⟩]
   exact approx h r hr hR' b
end
end DirectionalDAG
