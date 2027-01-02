import ProperFibres

namespace VisibleOrder
open Lean.Grind ProperFibres
open scoped Classical

variable {K X A B Z : Type} {n : Nat} [Field K] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def Refines (xs : List X) (a : X → A) (b : X → B) :=
  ∀ x ∈ xs, ∀ y ∈ xs, a x = a y → b x = b y

noncomputable def share (w : X → K) (a : X → A) (x y : X) :=
  if a x = a y then w y else 0

noncomputable def mass (xs : List X) (w : X → K) (a : X → A) (x : X) :=
  total xs (share w a x)

noncomputable def info (xs : List X) (w : X → K) (s : K → K) (a : X → A) :=
  total xs fun x => w x * s (mass xs w a x)

theorem masses (xs : List X) (w : X → K) (a : X → A) (b : X → B)
    (hw : ∀ x ∈ xs, 0 < w x) (finer : Refines xs a b) (x : X) (hx : x ∈ xs) :
    0 < mass xs w a x ∧ mass xs w a x ≤ mass xs w b x ∧
    (mass xs w a x = mass xs w b x ↔ ∀ y ∈ xs, b x = b y → a x = a y) := by
  have pos : 0 < mass xs w a x := by
    have h := compare xs (fun _ => 0) (share w a x) (by
      intro y hy
      have := hw y hy
      unfold share
      split <;> grind)
    have z (ys : List X) : total ys (fun _ => (0:K)) = 0 := by
      unfold total
      induction ys with
      | nil => rfl
      | cons y ys ih => simp [ih, AddCommMonoid.zero_add]
    rw [z] at h
    rcases PartialOrder.le_iff_lt_or_eq.mp h.1 with lt|eq
    · exact lt
    · have bad := h.2.mp eq x hx
      simp [share] at bad
      exact False.elim (Preorder.ne_of_lt (hw x hx) bad)
  have h := compare xs (share w a x) (share w b x) (by
    intro y hy
    have := hw y hy
    have key := finer x hx y hy
    unfold share
    split <;> split <;> grind)
  refine ⟨pos,h.1,h.2.trans ⟨?_,?_⟩⟩
  · intro eq y hy hit
    have e := eq y hy
    have p := hw y hy
    unfold share at e
    rw [if_pos hit] at e
    split at e <;> grind
  · intro rev y hy
    have both : a x = a y ↔ b x = b y := ⟨finer x hx y hy,rev y hy⟩
    simp only [share,both]

def Decreases (s : K → K) := ∀ u v, 0 < u → u < v → s v < s u

-- For normalized weights, s(u) = -log₂ u gives the Shannon functional.
theorem order (xs : List X) (w : X → K) (s : K → K) (a : X → A) (b : X → B)
    (hw : ∀ x ∈ xs, 0 < w x) (hs : Decreases s) (finer : Refines xs a b) :
    info xs w s b ≤ info xs w s a ∧
    (info xs w s b = info xs w s a ↔ Refines xs b a) := by
  have step (x : X) (hx : x ∈ xs) :
      w x * s (mass xs w b x) ≤ w x * s (mass xs w a x) ∧
      (w x * s (mass xs w b x) = w x * s (mass xs w a x) ↔
        ∀ y ∈ xs, b x = b y → a x = a y) := by
    obtain ⟨pos,le,e⟩ := masses xs w a b hw finer x hx
    rw [← e]
    rcases PartialOrder.le_iff_lt_or_eq.mp le with lt|eq
    · have h := OrderedRing.mul_lt_mul_of_pos_left (hs _ _ pos lt) (hw x hx)
      exact ⟨Preorder.le_of_lt h, ⟨fun eq => False.elim (Preorder.ne_of_lt h eq),
        fun eq => False.elim (Preorder.ne_of_lt lt eq)⟩⟩
    · simp only [eq]
      grind
  have h := compare xs (fun x => w x * s (mass xs w b x))
    (fun x => w x * s (mass xs w a x)) (fun x hx => (step x hx).1)
  exact ⟨h.1,h.2.trans ⟨fun eq x hx => (step x hx).2.mp (eq x hx),
    fun rev x hx => (step x hx).2.mpr (rev x hx)⟩⟩

theorem minimum [DecidableEq Z] (score : Vec K n → Vec K n) (strict : Strict score)
    (xs : List X) (w : X → K) (s : K → K) (p : X → Vec K n) (T : X → Z)
    (zs : List Z) (distinct : zs.Nodup) (cover : ∀ x ∈ xs, T x ∈ zs)
    (hw : ∀ x ∈ xs, 0 < w x) (hp : ∀ x ∈ xs, Prob (p x)) (hs : Decreases s)
    (zero : risk score xs w p p = risk score xs w p (posterior xs w p T ∘ T)) :
    info xs w s p ≤ info xs w s T ∧
    (info xs w s p = info xs w s T ↔ Refines xs p T) := by
  have read := (sameVisible strict xs w p T zs distinct cover hw hp).2.2.2.mp zero
  exact order xs w s T p hw hs read

def Bayes (xs : List X) (w : X → K) (p L : X → Vec K n) (prior : Vec K n) :=
  ∀ x ∈ xs, ∀ i, w x * p x i = prior i * L x i

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cancel {a u v : K} (ne : a ≠ 0) (h : a * u = a * v) : u = v := by
  have e := congrArg (fun t => a⁻¹ * t) h
  simpa only [← Semiring.mul_assoc,Field.inv_mul_cancel ne,Semiring.one_mul] using e

omit [Std.IsLinearOrder K] [OrderedRing K] in
theorem scaled {xs : List X} {w : X → K} {p L : X → Vec K n} {prior : Vec K n}
    (hw : ∀ x ∈ xs, 0 < w x) (hp : ∀ x ∈ xs, Prob (p x)) (law : Bayes xs w p L prior)
    {x y : X} (hx : x ∈ xs) (hy : y ∈ xs) (c : K) (h : ∀ i, L y i = c * L x i) :
    w y = c * w x ∧ p y = p x := by
  have e (i : Fin n) : w y * p y i = c * w x * p x i := by
    rw [Semiring.mul_assoc c,law y hy,law x hx,h]
    grind
  have eq : w y = c * w x := by
    have sum := congrArg (total (List.finRange n)) (funext e)
    rw [scale,scale,(hp x hx).2,(hp y hy).2,Semiring.mul_one,Semiring.mul_one] at sum
    exact sum
  refine ⟨eq,?_⟩
  funext i
  apply cancel (Preorder.ne_of_gt (hw y hy))
  rw [e,← eq]

theorem proportional {xs : List X} {w : X → K} {p L : X → Vec K n} {prior : Vec K n}
    (hw : ∀ x ∈ xs, 0 < w x) (hp : ∀ x ∈ xs, Prob (p x)) (law : Bayes xs w p L prior)
    (full : ∀ i, 0 < prior i) {x y : X} (hx : x ∈ xs) (hy : y ∈ xs) :
    p x = p y ↔ ∃ c, 0 < c ∧ ∀ i, L y i = c * L x i := by
  constructor
  · intro eq
    have h := hw x hx
    refine ⟨w y / w x,?_,?_⟩
    · rw [Field.div_eq_mul_inv]
      exact OrderedRing.mul_pos (hw y hy) (Field.IsOrdered.inv_pos_iff.mpr h)
    · intro i
      apply cancel (Preorder.ne_of_gt (full i))
      rw [← law y hy, ← eq]
      calc
        _ = (w y / w x * w x) * p x i := by rw [Field.div_mul_cancel (Preorder.ne_of_gt h)]
        _ = _ := by rw [Semiring.mul_assoc, law x hx]; grind
  · rintro ⟨c,_,e⟩
    exact (scaled hw hp law hx hy c e).2.symm

theorem likelihood {xs : List X} {w : X → K} {p L : X → Vec K n} {prior : Vec K n}
    (hw : ∀ x ∈ xs, 0 < w x) (hp : ∀ x ∈ xs, Prob (p x)) (law : Bayes xs w p L prior)
    (s : K → K) (hs : Decreases s) :
    info xs w s p ≤ info xs w s L ∧
    (info xs w s p = info xs w s L ↔ Refines xs p L) := by
  apply order _ _ _ _ _ hw hs
  intro x hx y hy same
  exact (scaled hw hp law hx hy 1 (by intro i; rw [same, Semiring.one_mul])).2.symm

theorem strictLoss {xs : List X} {w : X → K} {p L : X → Vec K n} {prior : Vec K n}
    (hw : ∀ x ∈ xs, 0 < w x) (hp : ∀ x ∈ xs, Prob (p x)) (law : Bayes xs w p L prior)
    (s : K → K) (hs : Decreases s) {x y : X} (hx : x ∈ xs) (hy : y ∈ xs)
    {c : K} (ne : c ≠ 1) (e : ∀ i, L y i = c * L x i) :
    info xs w s p < info xs w s L := by
  have h := likelihood hw hp law s hs
  rcases PartialOrder.le_iff_lt_or_eq.mp h.1 with lt|eq
  · exact lt
  · obtain ⟨m,same⟩ := scaled hw hp law hx hy c e
    have sameL := h.2.mp eq y hy x hx same
    have one := (scaled hw hp law hx hy 1 (by intro i; rw [sameL, Semiring.one_mul])).1
    have hmul : w x * c = w x * 1 := by rw [CommSemiring.mul_comm,← m,one]; grind
    exact False.elim (ne (cancel (Preorder.ne_of_gt (hw x hx)) hmul))

end VisibleOrder
