import Std

namespace GainCheck29
open Lean.Grind Std

variable {I R : Type}
abbrev Vec (I R : Type) := I → R
abbrev Form (I R : Type) := Vec I R → Vec I R → R

variable [Field R]
def zero : Vec I R := fun _ => 0
def mix (t : R) (a x : Vec I R) : Vec I R := fun i => t * a i + x i

def Span : List (Vec I R) → Vec I R → Prop
  | [], x => x = zero
  | a::l, x => ∃ (t : R) (y : Vec I R), Span l y ∧ x = mix t a y

structure Law (B : Form I R) : Prop where
  sym : ∀ x y, B x y = B y x
  left : ∀ t x y z, B (mix t x y) z = t * B x z + B y z
  van : ∀ x, B zero x = 0

variable {B : Form I R}

theorem Law.right (b : Law B) (t : R) (x y z : Vec I R) :
    B z (mix t x y) = t * B z x + B z y := by
  rw [b.sym z,b.left,b.sym x z,b.sym y z]

theorem Law.expand (b : Law B) (t : R) (a y : Vec I R) :
    B (mix t a y) (mix t a y) = t*t*B a a + 2*t*B a y + B y y := by
  rw [b.left,b.right,b.right,b.sym y a]
  grind

def schur (a : Vec I R) (A : Form I R) : Form I R :=
  fun x y => A a a * A x y - A a x * A a y

theorem Law.schurLaw (b : Law B) (a : Vec I R) : Law (schur a B) := by
  constructor
  · intro x y; unfold schur; rw [b.sym x y]; grind
  · intro t x y z; unfold schur; rw [b.left,b.right]; grind
  · intro x; unfold schur; rw [b.sym a zero,b.van,b.van]; grind

private theorem atOrigin (l : List (Vec I R)) : Span l zero := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    refine ⟨0,zero,ih,?_⟩
    funext i
    simp only [mix,zero,Semiring.zero_mul,Semiring.add_zero]

private theorem contains (l : List (Vec I R)) (x : Vec I R) (h : x ∈ l) : Span l x := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with e|p
    · subst x
      exact ⟨1,zero,atOrigin l,by funext i; simp only [mix,zero,Semiring.one_mul,Semiring.add_zero]⟩
    · exact ⟨0,x,ih p,by funext i; simp only [mix,Semiring.zero_mul,AddCommMonoid.zero_add]⟩

theorem rowZero (b : Law B) (a : Vec I R) (l : List (Vec I R))
    (h : ∀ x ∈ l, B a x = 0) (y : Vec I R) (hy : Span l y) : B a y = 0 := by
  induction l generalizing y with
  | nil =>
    change y = zero at hy
    rw [hy,b.sym,b.van]
  | cons x l ih =>
    obtain ⟨t,u,hu,rfl⟩ := hy
    have hx := h x (by simp)
    have gu := ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) u hu
    rw [b.right,hx,gu]
    grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def Positive (A : Form I R) (l : List (Vec I R)) : Prop :=
  ∀ x, Span l x → 0 ≤ A x x

theorem positivePivot (b : Law B) (a : Vec I R) (l : List (Vec I R)) (p : 0 < B a a) :
    Positive B (a::l) ↔ Positive (schur a B) l := by
  have eq : ∀ (y : Vec I R) (t : R),
      B a a * B (mix t a y) (mix t a y) = (t * B a a + B a y)^2 + schur a B y y := by
    intro y t
    rw [b.expand]
    unfold schur
    grind
  constructor
  · intro h y hy
    let t := -(B a y) / B a a
    have id : t * B a a = -(B a y) := Field.div_mul_cancel (Preorder.ne_of_gt p)
    have g := OrderedRing.mul_nonneg (Preorder.le_of_lt p) (h _ ⟨t,y,hy,rfl⟩)
    rw [eq,id] at g
    grind
  · rintro h _ ⟨t,y,hy,rfl⟩
    have sq : 0 ≤ (t * B a a + B a y)^2 := OrderedRing.sq_nonneg
    have m := h y hy
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left p).mp
    rw [eq]
    grind

theorem nullPivot (b : Law B) (a : Vec I R) (l : List (Vec I R)) (p : B a a = 0) :
    Positive B (a::l) ↔ (∀ y ∈ l, B a y = 0) ∧ Positive B l := by
  constructor
  · intro h
    constructor
    · intro y hy
      by_cases z : B a y = 0
      · exact z
      have d : 2 * B a y ≠ 0 := by grind
      let t := -(B y y + 1) / (2 * B a y)
      have id : t * (2 * B a y) = -(B y y + 1) := Field.div_mul_cancel d
      have g := h _ ⟨t,y,contains l y hy,rfl⟩
      rw [b.expand,p] at g
      grind
    · intro y hy
      have g := h _ ⟨0,y,hy,rfl⟩
      rw [b.expand] at g
      grind
  · rintro ⟨r,h⟩ _ ⟨t,y,hy,rfl⟩
    have g := h y hy
    rw [b.expand,p,rowZero b a l r y hy]
    grind

variable [DecidableLE R] [DecidableEq R]

def check : List (Vec I R) → Form I R → Bool
  | [],_ => true
  | a::l,A =>
    if 0 ≤ A a a then
      if A a a = 0 then
        (l.all fun x => decide (A a x = 0)) && check l A
      else check l (schur a A)
    else false

theorem exactCheck (l : List (Vec I R)) (b : Law B) : check l B = true ↔ Positive B l := by
  induction l generalizing B with
  | nil =>
    rw [check]
    constructor
    · intro _ x hx
      change x = zero at hx
      rw [hx,b.van]
      exact Std.le_refl _
    · intro _; rfl
  | cons a l ih =>
    rw [check]
    by_cases p : 0 ≤ B a a
    · rw [if_pos p]
      by_cases z : B a a = 0
      · rw [if_pos z,Bool.and_eq_true,List.all_eq_true,ih b,nullPivot b a l z]
        simp only [decide_eq_true_eq]
      · rw [if_neg z,ih (b.schurLaw a),positivePivot b a l (by grind)]
    · rw [if_neg p]
      constructor
      · intro h; contradiction
      · intro h
        exact False.elim (p (h a (contains _ _ (by simp))))

section Analysis
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
     [DecidableLE R] [DecidableEq R]

def dot (xs : List I) (x y : Vec I R) : R :=
  match xs with
  | [] => 0
  | i::is => x i*y i + dot is x y

theorem dotLaw (xs : List I) : Law (dot xs : Form I R) := by
  induction xs with
  | nil => constructor <;> intros <;> simp only [dot] <;> grind
  | cons i is ih =>
    constructor
    · intro x y; rw [dot,dot,ih.sym x y]; grind
    · intro t x y z; rw [dot,dot,dot,ih.left]; simp only [mix]; grind
    · intro x; rw [dot,ih.van]; unfold zero; grind

def Linear (P : Vec I R → Vec I R) :=
  ∀ t x y, P (mix t x y) = mix t (P x) (P y)

variable {P : Vec I R → Vec I R}

theorem origin (lin : Linear P) : P zero = zero := by
  have e : mix (1:R) (zero : Vec I R) zero = zero := by
    funext i
    simp only [mix,zero,Semiring.one_mul,Semiring.add_zero]
  have g := lin 1 zero zero
  rw [e] at g
  funext i
  have h := congrFun g i
  change P zero i = 0
  change P zero i = 1 * P zero i + P zero i at h
  grind

def diff (xs : List I) (z g : Vec I R) (a w : R) (T : Vec I R → Vec I R)
    (x : Vec I R) : Vec I R :=
  fun i => g i * (a * T x i - z i * (a*a*a) * (w * dot xs z (T x)))

theorem linearDiff (xs : List I) (z g : Vec I R) (a w : R) (lin : Linear P) :
    Linear (diff xs z g a w P) := by
  intro t x y
  funext i
  unfold diff
  rw [lin t x y,(dotLaw xs).right]
  simp only [mix]
  grind

def gap (xs : List I) (F : Vec I R → Vec I R) (q : R) : Form I R :=
  fun x y => q * dot xs x y - dot xs (F x) (F y)

theorem gapLaw (xs : List I) (q : R) (lin : Linear P) : Law (gap xs P q) := by
  constructor
  · intro x y
    unfold gap
    rw [(dotLaw xs).sym x y,(dotLaw xs).sym (P x) (P y)]
  · intro t x y z
    unfold gap
    rw [lin t x y,(dotLaw xs).left,(dotLaw xs).left]
    grind
  · intro y
    unfold gap
    rw [origin lin,(dotLaw xs).van,(dotLaw xs).van]
    grind

variable [DecidableEq I]

def unitVec (j : I) : Vec I R := fun i => if i = j then 1 else 0

def restrict : List I → Vec I R → Vec I R
  | [],_ => zero
  | i::is,x => mix (x i) (unitVec i) (restrict is x)

theorem inSpan (xs : List I) (x : Vec I R) :
    Span (xs.map unitVec) (restrict xs x) := by
  induction xs with
  | nil => exact rfl
  | cons i is ih => exact ⟨x i,_,ih,rfl⟩

theorem select (xs : List I) (x : Vec I R) (i : I) (h : xs.Nodup) :
    restrict xs x i = if i ∈ xs then x i else 0 := by
  induction xs with
  | nil => simp [restrict,zero]
  | cons j js ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp h
    rw [restrict]
    change x j * unitVec j i + restrict js x i = _
    rw [ih d]
    by_cases e : i = j
    · subst i; simp [unitVec,n,Semiring.mul_one,Semiring.add_zero]
    · simp [unitVec,e,Semiring.mul_zero,AddCommMonoid.zero_add]

end Analysis

variable [DecidableEq I] {P : Vec I R → Vec I R}
theorem sharp (xs : List I) (nd : xs.Nodup) (full : ∀ i, i ∈ xs)
    (z g : Vec I R) (a w q : R) (lin : Linear P) :
    let J := diff xs z g a w P
    check (xs.map unitVec) (gap xs J q) = true ↔
      ∀ x, dot xs (J x) (J x) ≤ q * dot xs x x := by
  let J := diff xs z g a w P
  change check (xs.map unitVec) (gap xs J q) = true ↔
    ∀ x, dot xs (J x) (J x) ≤ q * dot xs x x
  rw [exactCheck _ (gapLaw xs q (linearDiff xs z g a w lin))]
  constructor
  · intro h x
    have e : restrict xs x = x := by
      funext i
      rw [select xs x i nd,if_pos (full i)]
    have u := inSpan xs x
    rw [e] at u
    have v := h x u
    unfold gap at v
    grind
  · intro h x _
    have v := h x
    unfold gap
    grind

-- For rational data only w/s and q*s enter the check. The square root is absent.
theorem scaledExact (xs : List I) (nd : xs.Nodup) (full : ∀ i, i ∈ xs)
    (z g : Vec I R) (a w q s b : R) (lin : Linear P)
    (hs : 0 < s) (ha : a*a*s = 1) (hb : s*b = w) :
    check (xs.map unitVec) (gap xs (diff xs z g 1 b P) (q*s)) = true ↔
    ∀ x, dot xs (diff xs z g a w P x) (diff xs z g a w P x) ≤ q * dot xs x x := by
  have alg : a*a*w = b := by
    rw [← hb,← Semiring.mul_assoc,ha,Semiring.one_mul]
  have scale (x : Vec I R) :
      diff xs z g a w P x = mix a (diff xs z g 1 b P x) zero := by
    funext i
    unfold mix zero diff
    rw [← alg]
    grind
  have ident (x : Vec I R) :
      s * dot xs (diff xs z g a w P x) (diff xs z g a w P x) =
        dot xs (diff xs z g 1 b P x) (diff xs z g 1 b P x) := by
    let y := diff xs z g 1 b P x
    rw [scale x]
    change s * dot xs (mix a y zero) (mix a y zero) = dot xs y y
    have u := dotLaw (R := R) xs
    rw [u.left,u.right,u.sym y zero,u.van,u.van]
    have e := congrArg (fun v => v * dot xs y y) ha
    grind
  refine Iff.trans (sharp xs nd full z g 1 b (q*s) lin) ?_
  constructor
  · intro h x
    have e := h x
    change dot xs (diff xs z g 1 b P x) (diff xs z g 1 b P x) ≤ q*s*dot xs x x at e
    rw [← ident x,show q*s*dot xs x x = s*(q*dot xs x x) by grind] at e
    exact (Field.IsOrdered.mul_le_mul_iff_of_pos_left hs).mp e
  · intro h x
    change dot xs (diff xs z g 1 b P x) (diff xs z g 1 b P x) ≤ q*s*dot xs x x
    rw [← ident x,show q*s*dot xs x x = s*(q*dot xs x x) by grind]
    exact (Field.IsOrdered.mul_le_mul_iff_of_pos_left hs).mpr (h x)

end GainCheck29
