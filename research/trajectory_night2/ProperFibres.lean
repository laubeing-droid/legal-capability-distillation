import Init

namespace ProperFibres
open Lean.Grind

variable {K X Y Z : Type} {n : Nat} [Field K]

def total (xs : List X) (f : X → K) : K := (xs.map f).sum

theorem split (xs : List X) (f g : X → K) (a b : K) :
    total xs (fun x => a * f x + b * g x) = a * total xs f + b * total xs g := by
  unfold total
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

theorem scale (xs : List X) (f : X → K) (a : K) :
    total xs (fun x => a * f x) = a * total xs f := by
  unfold total
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

theorem commute (xs : List X) (ys : List Y) (f : X → Y → K) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    simp only [total, List.map_nil, List.sum_nil]
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [List.map_cons, List.sum_cons, ← ih]; grind
  | cons x xs ih =>
    have eq := split ys (f x) (fun y => total xs (fun z => f z y)) 1 1
    simp only [Semiring.one_mul] at eq
    change total ys (f x) + total xs (fun u => total ys (f u)) =
      total ys (fun y => f x y + total xs (fun u => f u y))
    rw [eq, ih]

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem compare (xs : List X) (f g : X → K) (le : ∀ x ∈ xs, f x ≤ g x) :
    total xs f ≤ total xs g ∧
    (total xs f = total xs g ↔ ∀ x ∈ xs, f x = g x) := by
  unfold total
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.forall_mem_cons] at le
    have h := ih le.2
    have l := le.1
    simp only [List.map_cons, List.sum_cons, List.forall_mem_cons, ← h.2]
    grind

theorem positive (xs : List X) (w : X → K)
    (hw : ∀ x ∈ xs, 0 < w x) (hn : xs ≠ []) : 0 < total xs w := by
  unfold total
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.forall_mem_cons] at hw
    simp only [List.map_cons, List.sum_cons]
    by_cases h : xs = []
    · simp only [h, List.map_nil, List.sum_nil]; grind
    · have := ih hw.2 h
      grind

theorem nonnegative (xs : List X) (w : X → K)
    (hw : ∀ x ∈ xs, 0 ≤ w x) : 0 ≤ total xs w := by
  unfold total
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.forall_mem_cons] at hw
    have := ih hw.2
    simp only [List.map_cons, List.sum_cons]
    grind

abbrev Vec (K : Type) (n : Nat) := Fin n → K

def Prob (p : Vec K n) := (∀ i, 0 ≤ p i) ∧ total (List.finRange n) p = 1

def expect (score : Vec K n → Vec K n) (p q : Vec K n) :=
  total (List.finRange n) fun i => p i * score q i

def Proper (score : Vec K n → Vec K n) :=
  ∀ p q, Prob p → Prob q → expect score p p ≤ expect score p q

def Strict (score : Vec K n → Vec K n) :=
  ∀ p q, Prob p → Prob q → p ≠ q → expect score p p < expect score p q

variable {score : Vec K n → Vec K n}

theorem weak (h : Strict score) : Proper score := by
  intro p q hp hq
  by_cases e : p = q
  · rw [e]; grind
  · exact Preorder.le_of_lt (h _ _ hp hq e)

def joint (xs : List X) (w : X → K) (p : X → Vec K n) : Vec K n :=
  fun i => total xs (fun x => w x * p x i)

def pool (xs : List X) (w : X → K) (p : X → Vec K n) : Vec K n :=
  fun i => (total xs w)⁻¹ * joint xs w p i

theorem normalized (xs : List X) (w : X → K) (p : X → Vec K n)
    (hw : ∀ x ∈ xs, 0 < w x) (hp : ∀ x ∈ xs, Prob (p x)) (hn : xs ≠ []) :
    Prob (pool xs w p) := by
  have pos := positive xs w hw hn
  constructor
  · intro i
    apply OrderedRing.mul_nonneg (Field.IsOrdered.inv_nonneg_iff.mpr (Preorder.le_of_lt pos))
    exact nonnegative xs _ fun x hx =>
      OrderedRing.mul_nonneg (Preorder.le_of_lt (hw x hx)) ((hp x hx).1 i)
  · unfold pool
    rw [scale]
    have eq : total (List.finRange n) (joint xs w p) = total xs w := by
      unfold joint
      rw [← commute xs (List.finRange n) (fun x i => w x * p x i)]
      apply congrArg List.sum
      apply List.map_congr_left
      intro x hx
      rw [scale, (hp x hx).2, Semiring.mul_one]
    rw [eq, Field.inv_mul_cancel (Preorder.ne_of_gt pos)]

omit [Std.IsLinearOrder K] [OrderedRing K] in
theorem affine (xs : List X) (w : X → K) (p : X → Vec K n) (q : Vec K n)
    (pos : 0 < total xs w) :
    total xs (fun x => w x * expect score (p x) q) =
      total xs w * expect score (pool xs w p) q := by
  unfold expect
  simp only [← scale]
  rw [commute xs (List.finRange n) (fun x i => w x * (p x i * score q i))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  have t := Field.mul_inv_cancel (Preorder.ne_of_gt pos)
  unfold pool joint
  have e : (fun x => w x * (p x i * score q i)) =
      (fun x => score q i * (w x * p x i)) := by funext; grind
  rw [e, scale, ← Semiring.mul_assoc, ← Semiring.mul_assoc, t]
  grind

def risk (score : Vec K n → Vec K n) (xs : List X) (w : X → K)
    (p d : X → Vec K n) := total xs fun x => w x * expect score (p x) (d x)

theorem truthful (strict : Strict score) (xs : List X) (w : X → K) (p d : X → Vec K n)
    (hw : ∀ x ∈ xs, 0 < w x) (hp : ∀ x ∈ xs, Prob (p x)) (hd : ∀ x ∈ xs, Prob (d x)) :
    risk score xs w p p ≤ risk score xs w p d ∧
    (risk score xs w p p = risk score xs w p d ↔ ∀ x ∈ xs, p x = d x) := by
  have h := compare xs (fun x => w x * expect score (p x) (p x))
    (fun x => w x * expect score (p x) (d x)) fun x hx =>
      OrderedRing.mul_le_mul_of_nonneg_left (weak strict _ _ (hp x hx) (hd x hx))
        (Preorder.le_of_lt (hw x hx))
  refine ⟨h.1, h.2.trans ⟨?_,?_⟩⟩
  · intro e x hx
    apply Classical.byContradiction
    intro ne
    exact Preorder.ne_of_lt (OrderedRing.mul_lt_mul_of_pos_left
      (strict _ _ (hp x hx) (hd x hx) ne) (hw x hx)) (e x hx)
  · intro e x hx
    simp only [e x hx]

variable [DecidableEq Z]

def cell (xs : List X) (T : X → Z) (z : Z) := xs.filter fun x => decide (T x = z)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem group (xs : List X) (T : X → Z) (zs : List Z) (distinct : zs.Nodup)
    (cover : ∀ x ∈ xs, T x ∈ zs) (f : X → K) :
    total zs (fun z => total (cell xs T z) f) = total xs f := by
  let g := fun x z => if T x = z then f x else 0
  have mask (z : Z) :
      total (cell xs T z) f = total xs (fun x => g x z) := by
    clear cover
    unfold total cell g
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases e : T x = z
      · simp [e, ih]
      · simp [e, ih, AddCommMonoid.zero_add]
  simp only [mask]
  rw [← commute xs zs g]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  have hit := cover x hx
  clear cover
  suffices eq : total zs (g x) = (if T x ∈ zs then f x else 0) by rw [eq, if_pos hit]
  unfold total g
  clear hit
  induction zs with
  | nil => simp
  | cons z zs ih =>
    rw [List.nodup_cons] at distinct
    specialize ih distinct.2
    by_cases e : T x = z
    · simp [e] at ih
      simp [e, ih, distinct.1, AddCommMonoid.add_zero]
    · simp [e, ih, AddCommMonoid.zero_add]

def posterior (xs : List X) (w : X → K) (p : X → Vec K n) (T : X → Z) :=
  fun z => pool (cell xs T z) w p

theorem valid (xs : List X) (w : X → K) (p : X → Vec K n) (T : X → Z)
    (hw : ∀ x ∈ xs, 0 < w x) (hp : ∀ x ∈ xs, Prob (p x)) :
    ∀ x ∈ xs, Prob (posterior xs w p T (T x)) := by
  intro x hx
  exact normalized _ _ _ (fun y hy => hw y (List.mem_filter.mp hy).1)
    (fun y hy => hp y (List.mem_filter.mp hy).1)
    (List.ne_nil_of_mem (a := x) (by simp [cell, hx]))

theorem coarseMinimum (proper : Proper score) (xs : List X) (w : X → K)
    (p : X → Vec K n) (T : X → Z) (zs : List Z) (distinct : zs.Nodup)
    (cover : ∀ x ∈ xs, T x ∈ zs) (hw : ∀ x ∈ xs, 0 < w x)
    (hp : ∀ x ∈ xs, Prob (p x)) (d : Z → Vec K n) (hd : ∀ x ∈ xs, Prob (d (T x))) :
    risk score xs w p (posterior xs w p T ∘ T) ≤ risk score xs w p (d ∘ T) := by
  unfold risk
  rw [← group xs T zs distinct cover, ← group xs T zs distinct cover (fun x =>
    w x * expect score (p x) ((d ∘ T) x))]
  apply (compare _ _ _ ?_).1
  intro z _
  by_cases h : cell xs T z = []
  · simp [h, total]
  have pos := positive (cell xs T z) w (fun x hx => hw x (List.mem_filter.mp hx).1) h
  have eq (u : Z → Vec K n) :
      total (cell xs T z) (fun x => w x * expect score (p x) ((u ∘ T) x)) =
        total (cell xs T z) w * expect score (posterior xs w p T z) (u z) := by
    rw [← show total (cell xs T z) (fun x => w x * expect score (p x) (u z)) =
      total (cell xs T z) w * expect score (posterior xs w p T z) (u z)
      from affine _ _ _ _ pos]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    simp only [Function.comp_apply, _root_.of_decide_eq_true (List.mem_filter.mp hx).2]
  rw [eq, eq]
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨m,e⟩ := List.mem_filter.mp hx
  have prob := valid xs w p T hw hp x m
  have adm := hd x m
  rw [_root_.of_decide_eq_true e] at prob adm
  exact OrderedRing.mul_le_mul_of_nonneg_left (proper _ _ prob adm) (Preorder.le_of_lt pos)

theorem sameVisible (strict : Strict score) (xs : List X) (w : X → K)
    (p : X → Vec K n) (T : X → Z) (zs : List Z) (distinct : zs.Nodup)
    (cover : ∀ x ∈ xs, T x ∈ zs) (hw : ∀ x ∈ xs, 0 < w x)
    (hp : ∀ x ∈ xs, Prob (p x)) :
    let r := posterior xs w p T
    risk score xs w p p ≤ risk score xs w p (r ∘ T) ∧
    (risk score xs w p p = risk score xs w p (r ∘ T) ↔ ∀ x ∈ xs, p x = r (T x)) ∧
    (risk score xs w p p = risk score xs w p (r ∘ T) ↔
      ∃ d : Z → Vec K n, ∀ x ∈ xs, p x = d (T x)) ∧
    (risk score xs w p p = risk score xs w p (r ∘ T) ↔
      ∀ x ∈ xs, ∀ y ∈ xs, T x = T y → p x = p y) := by
  intro r
  have h := truthful strict xs w p (r ∘ T) hw hp (valid xs w p T hw hp)
  have factor : risk score xs w p p = risk score xs w p (r ∘ T) ↔
      ∃ d : Z → Vec K n, ∀ x ∈ xs, p x = d (T x) := by
    refine ⟨fun e => ⟨r,h.2.mp e⟩,?_⟩
    rintro ⟨d,e⟩
    have ad : ∀ x ∈ xs, Prob (d (T x)) := fun x hx => e x hx ▸ hp x hx
    have le := coarseMinimum (weak strict) xs w p T zs distinct cover hw hp d ad
    have eq := (truthful strict xs w p (d ∘ T) hw hp ad).2.mpr e
    rw [← eq] at le
    exact Std.le_antisymm h.1 le
  refine ⟨h.1,h.2,factor,factor.trans ⟨?_,?_⟩⟩
  · rintro ⟨d,e⟩ x hx y hy eq
    rw [e x hx, e y hy, eq]
  · intro same
    let d := fun z => match (cell xs T z).head? with
      | none => fun _ => 0
      | some y => p y
    refine ⟨d,?_⟩
    intro x hx
    have m : x ∈ cell xs T (T x) := by simp [cell,hx]
    unfold d
    split
    next e => exact False.elim (List.ne_nil_of_mem m (List.head?_eq_none_iff.mp e))
    next y e =>
      have a := List.mem_filter.mp (List.mem_of_mem_head? (show y ∈ (cell xs T (T x)).head? from e))
      exact same x hx y a.1 (_root_.of_decide_eq_true a.2).symm

def mix (p q : Vec K n) (t : K) : Vec K n := fun i => t * p i + (1-t) * q i

theorem mixture {p q : Vec K n} (hp : Prob p) (hq : Prob q)
    (t : K) (lo : 0 < t) (hi : t < 1) : Prob (mix p q t) := by
  constructor
  · intro i
    have a := OrderedRing.mul_nonneg (Preorder.le_of_lt lo) (hp.1 i)
    have b := OrderedRing.mul_nonneg (show 0 ≤ 1-t by grind) (hq.1 i)
    unfold mix
    grind
  · unfold mix
    rw [split, hp.2, hq.2]
    grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem linear (p q r : Vec K n) (t : K) :
    expect score (mix p q t) r = t * expect score p r + (1-t) * expect score q r := by
  unfold expect
  rw [← split]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  unfold mix
  grind

def entropy (score : Vec K n → Vec K n) (p : Vec K n) := expect score p p

def StrictConcave (H : Vec K n → K) :=
  ∀ p q, Prob p → Prob q → p ≠ q → ∀ t, 0 < t → t < 1 →
    t * H p + (1-t) * H q < H (mix p q t)

theorem geometry (proper : Proper score) :
    Strict score ↔ StrictConcave (entropy score) := by
  constructor
  · intro h p q hp hq ne t lo hi
    let r := mix p q t
    have hr := mixture hp hq t lo hi
    have pos : 0 < 1-t := by grind
    unfold entropy
    rw [linear]
    by_cases e : p = r
    · have hn : q ≠ r := fun a => ne (e.trans a.symm)
      have l := OrderedRing.mul_lt_mul_of_pos_left (h q r hq hr hn) pos
      have a : expect score p p = expect score p r := congrArg (expect score p) e
      change t * expect score p p + (1-t) * expect score q q <
        t * expect score p r + (1-t) * expect score q r
      rw [a]
      grind
    · have a := OrderedRing.mul_lt_mul_of_pos_left (h p r hp hr e) lo
      have b := OrderedRing.mul_le_mul_of_nonneg_left (proper q r hq hr) (Preorder.le_of_lt pos)
      change t * expect score p p + (1-t) * expect score q q <
        t * expect score p r + (1-t) * expect score q r
      grind
  · intro h p q hp hq ne
    have lo : (0:K) < 1/2 := by grind
    have hi : (1:K)/2 < 1 := by grind
    have hr := mixture hp hq _ lo hi
    have le := proper _ _ hr hq
    rw [linear (r := q)] at le
    have lt := h p q hp hq ne _ lo hi
    unfold entropy at lt
    grind

-- The loss vector at q defines a supporting functional for -entropy.
def divergence (score : Vec K n → Vec K n) (p q : Vec K n) :=
  -entropy score p - (-entropy score q) -
    total (List.finRange n) (fun i => (-score q i) * (p i - q i))

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem regret (p q : Vec K n) :
    divergence score p q = expect score p q - expect score p p := by
  have eq : total (List.finRange n) (fun i => (-score q i) * (p i - q i)) =
      (-1) * expect score p q + 1 * expect score q q := by
    unfold expect
    rw [← split]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    grind
  unfold divergence entropy
  rw [eq]
  grind

theorem support (proper : Proper score) (p q : Vec K n) (hp : Prob p) (hq : Prob q) :
    0 ≤ divergence score p q := by
  rw [regret]
  have := proper p q hp hq
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem decomposition (xs : List X) (w : X → K) (p d : X → Vec K n) :
    risk score xs w p d - risk score xs w p p =
      total xs (fun x => w x * divergence score (p x) (d x)) := by
  have e := split xs (fun x => w x * expect score (p x) (d x))
    (fun x => w x * expect score (p x) (p x)) 1 (-1)
  unfold risk
  rw [show ∀ a b : K, a-b = 1*a + (-1)*b by intros; grind, ← e]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [regret]
  grind

-- Full unit-scale multiclass Brier, expanding the squared distance to a one-hot label.
def brier (q : Vec K n) (i : Fin n) :=
  1 + total (List.finRange n) (fun j => (q j)^2) - 2 * q i

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem brierRisk {p : Vec K n} (q : Vec K n) (hp : Prob p) :
    expect brier p q = 1 + total (List.finRange n) (fun j => (q j)^2)
      - 2 * total (List.finRange n) (fun i => p i * q i) := by
  let c := 1 + total (List.finRange n) (fun j => (q j)^2)
  have e := split (List.finRange n) p (fun i => p i * q i) c (-2)
  rw [hp.2] at e
  suffices expect brier p q =
      total (List.finRange n) (fun i => c * p i + -2 * (p i * q i)) by
    rw [this, e]
    unfold c
    grind
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  unfold brier c
  grind

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem brierExcess {p : Vec K n} (q : Vec K n) (hp : Prob p) :
    expect brier p q - expect brier p p =
      total (List.finRange n) (fun i => (p i - q i)^2) := by
  rw [brierRisk q hp,brierRisk p hp]
  let ys := List.finRange n
  have e := split ys (fun i => p i * p i) (fun i => q i * q i) 1 1
  have f := split ys (fun i => 1 * (p i * p i) + 1 * (q i * q i))
    (fun i => p i * q i) 1 (-2)
  rw [e] at f
  have eq : (fun i => (p i - q i)^2) =
      (fun i => 1 * (1 * (p i * p i) + 1 * (q i * q i)) + -2 * (p i * q i)) := by
    funext i
    grind
  rw [eq, f]
  simp only [Semiring.pow_two]
  grind

theorem brierStrict : Strict (brier (n := n) (K := K)) := by
  intro p q hp _ ne
  have le (i : Fin n) : 0 ≤ (p i - q i)^2 := OrderedRing.sq_nonneg
  have a := compare (List.finRange n) (fun _ => (0:K)) (fun i => (p i - q i)^2)
    (fun i _ => le i)
  have z (ys : List (Fin n)) : total ys (fun _ => (0:K)) = 0 := by
    unfold total
    induction ys with
    | nil => rfl
    | cons i ys ih => simp [ih, AddCommMonoid.zero_add]
  rw [z, ← brierExcess q hp] at a
  have nz : 0 ≠ expect brier p q - expect brier p p := by
    intro e
    apply ne
    funext i
    have r := a.2.mp e i (by simp)
    apply Classical.byContradiction
    intro hn
    have pos := OrderedRing.sq_pos (show p i - q i ≠ 0 by grind)
    exact Preorder.ne_of_lt pos r
  have := a.1
  grind

-- Calibration transfer and intersection of two evidence bands.
def prior3 (i : Fin 3) : Nat := if i = 0 then 40 else if i = 1 then 39 else 21

def channel3 (i j : Fin 3) : Nat :=
  if i = 0 then (if j = 0 then 60 else if j = 1 then 40 else 0)
  else if i = j then 100 else 0

def after3 (j : Fin 3) :=
  ((List.finRange 3).map (fun i => prior3 i * channel3 i j)).sum

theorem flip3 :
    ((List.finRange 3).map prior3).sum = 100 ∧
    (∀ i, ((List.finRange 3).map (channel3 i)).sum = 100) ∧
    (∀ i j, i ≠ j → channel3 i j < channel3 i i) ∧
    (∀ j, j ≠ 0 → prior3 j < prior3 0) ∧
    (∀ j, j ≠ 1 → after3 j < after3 1) ∧
    [after3 0,after3 1,after3 2] = [2400,5500,2100] := by decide

def band (lo hi x : K) := lo ≤ x ∧ x ≤ hi

theorem nested (T B g b : K) (radius : 0 ≤ b) :
    (∀ x, band (T-g-b) (T-g+b) x → band (T-B) T x) ↔ b ≤ g ∧ g ≤ B-b := by
  unfold band
  constructor
  · intro all
    have l := all (T-g-b) (by grind)
    have u := all (T-g+b) (by grind)
    grind
  · grind

theorem feasible (T B g b : K) (width : 0 ≤ B) (radius : 0 ≤ b) :
    (∃ x, band (T-B) T x ∧ band (T-g-b) (T-g+b) x) ↔ -b ≤ g ∧ g ≤ B+b := by
  unfold band
  constructor
  · grind
  · intro h
    by_cases e : T-B ≤ T-g-b
    · exact ⟨T-g-b, by grind⟩
    · exact ⟨T-B, by grind⟩

theorem determined (S : X → Prop) (out : X → Y) :
    (∃ y, (∃ x, S x ∧ out x = y) ∧ ∀ z, (∃ x, S x ∧ out x = z) → z = y) ↔
      (∃ x, S x) ∧ ∀ x, S x → ∀ x', S x' → out x = out x' := by
  constructor
  · rintro ⟨y,⟨x,sx,_⟩,unique⟩
    exact ⟨⟨x,sx⟩, fun a sa b sb =>
      (unique _ ⟨a,sa,rfl⟩).trans (unique _ ⟨b,sb,rfl⟩).symm⟩
  · rintro ⟨⟨x,sx⟩,same⟩
    exact ⟨out x,⟨x,sx,rfl⟩,by rintro y ⟨a,sa,rfl⟩; exact same a sa x sx⟩

end ProperFibres
