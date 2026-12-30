import Controlled
import AnonMathVerify.DistillationBound

/- Conditional identification from noisy observations on arbitrary domains.
   Integer units throughout. The center uses doubled output units. -/
namespace Inverse
open Controlled LegalAnonymizer.Spec.DistillationBound

variable {X I : Type}

/-- A nonempty bank of probes. The index type may name repeated observations. -/
structure Probes (X I : Type) where
  first : I
  rest : List I
  site : I → X
  lo : I → Int
  hi : I → Int

def seen (p : Probes X I) (i : I) : Prop := i ∈ p.first :: p.rest

structure Cost (X : Type) where
  d : X → X → Int
  diag : ∀ x, d x x = 0
  sym : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z

def model (p : Probes X I) (c : Cost X) (f : X → Int) : Prop :=
  (∀ x y, f x ≤ f y + c.d x y) ∧
  ∀ i, seen p i → p.lo i ≤ f (p.site i) ∧ f (p.site i) ≤ p.hi i

def compatible (p : Probes X I) (c : Cost X) : Prop :=
  ∀ i j, seen p i → seen p j → p.lo i ≤ p.hi j + c.d (p.site i) (p.site j)

/-- One ReLU per merge, with an affine residual branch. -/
def peak (v : I → Int) (a : I) : List I → Int
  | [] => v a
  | i :: tail =>
    let b := peak v a tail
    b + relu (v i - b)

private theorem peakBound (v : I → Int) (a : I) (l : List I) (r : Int) :
    peak v a l ≤ r ↔ ∀ i, i ∈ a :: l → v i ≤ r := by
  induction l with
  | nil =>
    simp [peak]
  | cons j js ih =>
    have pair : peak v a (j :: js) ≤ r ↔ peak v a js ≤ r ∧ v j ≤ r := by
      simp only [peak, relu]
      split <;> omega
    rw [pair, ih]
    constructor
    · rintro ⟨old, now⟩ i hi
      rcases List.mem_cons.mp hi with ha | h
      · exact old i (List.mem_cons.mpr (Or.inl ha))
      rcases List.mem_cons.mp h with hj | hjs
      · rw [hj]
        exact now
      · exact old i (List.mem_cons.mpr (Or.inr hjs))
    · intro all
      constructor
      · intro i hi
        rcases List.mem_cons.mp hi with ha | hjs
        · exact all i (List.mem_cons.mpr (Or.inl ha))
        · exact all i (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr hjs))))
      · exact all j (by simp)

def envelope (p : Probes X I) (c : Cost X) (v : I → Int) (x : X) :=
  peak (fun i => v i - c.d (p.site i) x) p.first p.rest

def lower (p : Probes X I) (c : Cost X) := envelope p c p.lo
def upper (p : Probes X I) (c : Cost X) (x : X) :=
  -envelope p c (fun i => -p.hi i) x

private theorem envelopeBound (p : Probes X I) (c : Cost X) (v : I → Int) (x : X)
    (r : Int) :
    envelope p c v x ≤ r ↔ ∀ i, seen p i → v i - c.d (p.site i) x ≤ r :=
  peakBound (fun i => v i - c.d (p.site i) x) p.first p.rest r

private theorem dominates (p : Probes X I) (c : Cost X) (v : I → Int) (x : X)
    (i : I) (hi : seen p i) : v i - c.d (p.site i) x ≤ envelope p c v x :=
  (envelopeBound p c v x _).mp (Int.le_refl _) i hi

private theorem envelopeChange (p : Probes X I) (c : Cost X) (v : I → Int) (x y : X) :
    envelope p c v x ≤ envelope p c v y + c.d x y := by
  apply (envelopeBound p c v x _).mpr
  intro i hi
  have h := dominates p c v y i hi
  have t := c.tri (p.site i) x y
  omega

/-- The two constructed functions themselves meet every probe and every pair
    of change constraints, from local inequalities between observations. -/
theorem extremal (p : Probes X I) (c : Cost X) (ok : compatible p c) :
    model p c (lower p c) ∧ model p c (upper p c) := by
  constructor
  · refine ⟨envelopeChange p c p.lo, ?_⟩
    intro i hi
    constructor
    · have h := dominates p c p.lo (p.site i) i hi
      rw [c.diag, Int.sub_zero] at h
      exact h
    · apply (envelopeBound p c p.lo (p.site i) _).mpr
      intro j hj
      have t := ok j i hj hi
      omega
  · constructor
    · intro x y
      have h := envelopeChange p c (fun i => -p.hi i) y x
      rw [c.sym y x] at h
      unfold upper
      omega
    · intro i hi
      unfold upper
      constructor
      · have t : envelope p c (fun j => -p.hi j) (p.site i) ≤ -p.lo i := by
          apply (envelopeBound p c _ _ _).mpr
          intro j hj
          have a := ok i j hi hj
          rw [c.sym (p.site i) (p.site j)] at a
          omega
        omega
      · have h := dominates p c (fun j => -p.hi j) (p.site i) i hi
        rw [c.diag, Int.sub_zero] at h
        change -p.hi i ≤ envelope p c (fun j => -p.hi j) (p.site i) at h
        omega

theorem realizable (p : Probes X I) (c : Cost X) :
    (∃ f, model p c f) ↔ compatible p c := by
  constructor
  · rintro ⟨f, h⟩ i j hi hj
    have a := h.1 (p.site i) (p.site j)
    have b := (h.2 i hi).1
    have d := (h.2 j hj).2
    omega
  · intro ok
    exact ⟨_, (extremal p c ok).1⟩

theorem sandwich (p : Probes X I) (c : Cost X) (f : X → Int) (hf : model p c f) (x : X) :
    lower p c x ≤ f x ∧ f x ≤ upper p c x := by
  constructor
  · apply (envelopeBound p c p.lo x _).mpr
    intro i hi
    have a := hf.1 (p.site i) x
    have b := (hf.2 i hi).1
    omega
  · have h : envelope p c (fun i => -p.hi i) x ≤ -f x := by
      apply (envelopeBound p c _ _ _).mpr
      intro i hi
      have a := hf.1 x (p.site i)
      rw [c.sym x (p.site i)] at a
      have b := (hf.2 i hi).2
      omega
    unfold upper
    omega

def center2 (p : Probes X I) (c : Cost X) (x : X) := lower p c x + upper p c x

/-- The same center works simultaneously at all x. The converse quantifies
    over any proposed doubled reading, including nonlinear estimators. -/
theorem sharpRadius (p : Probes X I) (c : Cost X) (ok : compatible p c) (x : X) (r : Int) :
    (∃ z : Int, ∀ f, model p c f → iabs (z - 2*f x) ≤ r) ↔
      upper p c x - lower p c x ≤ r := by
  constructor
  · rintro ⟨z, h⟩
    obtain ⟨lo, hi⟩ := extremal p c ok
    have a := (iabs_le_iff _ _).mp (h _ lo)
    have b := (iabs_le_iff _ _).mp (h _ hi)
    omega
  · intro gap
    refine ⟨center2 p c x, ?_⟩
    intro f hf
    obtain ⟨a,b⟩ := sandwich p c f hf x
    apply (iabs_le_iff _ _).mpr
    unfold center2
    omega

theorem identifiable (p : Probes X I) (c : Cost X) (ok : compatible p c) (x : X) :
    (∀ f g, model p c f → model p c g → f x = g x) ↔ lower p c x = upper p c x := by
  constructor
  · intro h
    obtain ⟨l,u⟩ := extremal p c ok
    exact h _ _ l u
  · intro eq f g hf hg
    have a := sandwich p c f hf x
    have b := sandwich p c g hg x
    omega

/-- Row offsets are precisely the lost degree of freedom on a nonempty
    fixed support when only comparisons against one reference are retained. -/
theorem rowGauge (live : I → Prop) (a : I) (u v : I → Int) (ha : live a) :
    (∀ i, live i → u i - u a = v i - v a) ↔
      ∃ k : Int, ∀ i, live i → u i = v i + k := by
  constructor
  · intro h
    refine ⟨u a - v a, ?_⟩
    intro i hi
    have q := h i hi
    omega
  · rintro ⟨k,h⟩ i hi
    rw [h i hi, h a ha]
    omega

/-- Four raw observations isolate the mixed response by subtraction.
    Each row and column may have a different nuisance offset. -/
theorem mixedProbe (r s b d w y11 y10 y01 y00 e : Int)
    (a : iabs (y11 - (r + b + w)) ≤ e)
    (f : iabs (y10 - (r + d)) ≤ e)
    (g : iabs (y01 - (s + b)) ≤ e)
    (h : iabs (y00 - (s + d)) ≤ e) :
    iabs ((y11-y10)-(y01-y00)-w) ≤ 4*e := by
  have i := (iabs_le_iff _ _).mp a
  have j := (iabs_le_iff _ _).mp f
  have k := (iabs_le_iff _ _).mp g
  have l := (iabs_le_iff _ _).mp h
  apply (iabs_le_iff _ _).mpr
  omega

def total (a : I → Int) : List I → Int
  | [] => 0
  | i :: tail => a i + total a tail

/-- Any nonnegative reference row and any approximate row, even when the
    approximation does not sum to the reference scale. One scalar output. -/
theorem blendBound (p q v w : I → Int) (indices : List I) (e m : Int)
    (positive : ∀ i, 0 ≤ p i)
    (valueError : ∀ i, iabs (v i - w i) ≤ e)
    (valueSize : ∀ i, iabs (w i) ≤ m) :
    iabs (total (fun i => p i * v i) indices - total (fun i => q i * w i) indices) ≤
      total p indices * e + total (fun i => iabs (p i - q i)) indices * m := by
  induction indices with
  | nil => simp [total, iabs]
  | cons i tail ih =>
    have left : iabs (p i * (v i - w i)) ≤ p i * e := by
      rw [iabs_mul]
      have pos : iabs (p i) = p i := if_pos (positive i)
      rw [pos]
      exact Int.mul_le_mul_of_nonneg_left (valueError i) (positive i)
    have right : iabs ((p i - q i) * w i) ≤ iabs (p i - q i) * m := by
      rw [iabs_mul]
      exact Int.mul_le_mul_of_nonneg_left (valueSize i) (iabs_nonneg _)
    rw [Int.mul_sub] at left
    rw [Int.sub_mul] at right
    have a := (iabs_le_iff _ _).mp left
    have b := (iabs_le_iff _ _).mp right
    have d := (iabs_le_iff _ _).mp ih
    apply (iabs_le_iff _ _).mpr
    simp only [total, Int.add_mul]
    omega

end Inverse
