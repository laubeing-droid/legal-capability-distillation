import Mat8Calc

namespace AttnBound
open Mat8Calc

variable {t d v h m : Nat} {I : Type}

-- Row indices are absolute positions in a common bounded prefix.
-- A score bias can include a finite shift. Illegal positions are removed.
structure Row (t d v : Nat) where
  query : Vec d
  key : Mat t d
  value : Mat t v
  scale : Rat
  atom : Rat → Rat
  mask : Fin t → Bool
  now : Nat
  bias : Vec t := fun _ => 0

structure Budget (t : Nat) where
  query : Rat
  key : Vec t
  value : Vec t
  vmax : Rat

def active (a : Row t d v) :=
  (List.finRange t).filter fun i => decide (i.val ≤ a.now) && a.mask i

def dot (x y : Vec d) := total (fun j => x j * y j) (List.finRange d)
def norm (x : Vec d) := total (fun j => (x j).abs) (List.finRange d)
def score (a : Row t d v) (i : Fin t) := a.scale * dot a.query (a.key i) + a.bias i
def mass (a : Row t d v) (i : Fin t) := a.atom (score a i)
def den (a : Row t d v) := total (mass a) (active a)
def weight (a : Row t d v) (i : Fin t) := mass a i * (den a)⁻¹

def usable (a : Row t d v) :=
  (active a).all (fun i => decide (0 ≤ mass a i)) && decide (0 < den a)

def head (a : Row t d v) : Vec v :=
  fun j => total (fun i => weight a i * a.value i j) (active a)

def evaluate (a : Row t d v) : Option (Vec v) := if usable a then some (head a) else none

structure Ready (a b : Row t d v) (c : Budget t) : Prop where
  support : active a = active b
  left : usable a = true
  right : usable b = true
  mono : ∀ x y, x ≤ y → a.atom x ≤ a.atom y
  query : box (minus a.query b.query) c.query
  keys : ∀ i ∈ active a, box (minus (a.key i) (b.key i)) (c.key i)
  values : ∀ i ∈ active a, box (minus (a.value i) (b.value i)) (c.value i)
  size : ∀ i ∈ active a, box (a.value i) c.vmax
  valNonneg : ∀ i ∈ active b, 0 ≤ c.value i
  positive : 0 ≤ c.vmax

private theorem plus {x y r s : Rat} (a : x ≤ r) (b : y ≤ s) : x+y ≤ r+s := by grind
private theorem sumScale (f : I → Rat) (c : Rat) (is : List I) :
    total (fun i => f i*c) is = total f is * c := by
  induction is with
  | nil => simp [total]
  | cons i is ih => rw [total,total,ih,Rat.add_mul]

private theorem sumPlus (f g : I → Rat) (is : List I) :
    total (fun i => f i + g i) is = total f is + total g is := by
  induction is <;> simp only [total] at * <;> grind

private theorem sumLe (f g : I → Rat) (is : List I)
    (ok : ∀ i ∈ is, f i ≤ g i) : total f is ≤ total g is := by
  induction is with
  | nil => exact Rat.le_refl
  | cons i is ih =>
    exact plus (ok i List.mem_cons_self) (ih (fun j a => ok j (List.mem_cons_of_mem _ a)))

private theorem sumGap (f g e : I → Rat) (is : List I)
    (ok : ∀ i ∈ is, (f i-g i).abs ≤ e i) :
    (total f is-total g is).abs ≤ total e is := by
  induction is with
  | nil => simp only [total]; decide +kernel
  | cons i is ih =>
    simp only [total]
    rw [show f i + total f is - (g i + total g is) =
      (f i-g i) + (total f is - total g is) by grind]
    exact Rat.le_trans (absPlus _ _) (plus (ok i List.mem_cons_self)
      (ih (fun j a => ok j (List.mem_cons_of_mem _ a))))

private theorem pos (a : Row t d v) (ok : usable a = true) : 0 < den a :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2

theorem probability (a : Row t d v) (ok : usable a = true) :
    (∀ i ∈ active a, 0 ≤ weight a i) ∧ total (weight a) (active a) = 1 := by
  have positive := pos a ok
  constructor
  · intro i h
    have e := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 i h
    exact Rat.mul_nonneg (of_decide_eq_true e) (Rat.le_of_lt (Rat.inv_pos.mpr positive))
  · unfold weight
    rw [sumScale]
    exact Rat.mul_inv_cancel _ (Rat.ne_of_gt positive)

private theorem cancel (a : Row t d v) (ok : usable a = true) (i : Fin t) :
    weight a i * den a = mass a i := by
  rw [weight,Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt (pos a ok)),Rat.mul_one]

private theorem split (u v x y : Rat) : u*x-v*y = (u-v)*x+v*(x-y) := by grind

private theorem products (x y a b : Vec d) (e f : Rat)
    (qx : box (minus x y) e) (ka : box (minus a b) f) :
    (dot x a - dot y b).abs ≤ norm a * e + norm y * f := by
  unfold norm
  rw [← sumScale,← sumScale,← sumPlus]
  apply sumGap
  intro i _
  rw [split]
  apply Rat.le_trans (absPlus _ _)
  rw [absTimes,absTimes,Rat.mul_comm (x i - y i).abs]
  exact plus (Rat.mul_le_mul_of_nonneg_left (qx i) Rat.abs_nonneg)
    (Rat.mul_le_mul_of_nonneg_left (ka i) Rat.abs_nonneg)

def radius (a b : Row t d v) (c : Budget t) (i : Fin t) :=
  a.scale.abs * (norm (a.key i)*c.query + norm b.query*c.key i) +
    (a.scale-b.scale).abs * (dot b.query (b.key i)).abs + (a.bias i-b.bias i).abs

theorem scoreGap (a b : Row t d v) (c : Budget t) (ok : Ready a b c)
    (i : Fin t) (hi : i ∈ active a) :
    (score a i-score b i).abs ≤ radius a b c i := by
  let u := dot a.query (a.key i)
  let z := dot b.query (b.key i)
  have f : score a i-score b i =
      (a.scale*(u-z)+(a.scale-b.scale)*z)+(a.bias i-b.bias i) := by
    unfold score
    dsimp only [u,z]
    grind
  rw [f,radius]
  apply Rat.le_trans (absPlus _ _)
  apply plus _ (Rat.le_refl)
  apply Rat.le_trans (absPlus _ _)
  rw [absTimes,absTimes]
  exact plus (Rat.mul_le_mul_of_nonneg_left
    (products _ _ _ _ _ _ ok.query (ok.keys i hi)) Rat.abs_nonneg) (Rat.le_refl)

-- Only the reference atom is required to be monotone. The other side may
-- use a different rational approximation. Both are evaluated, not fitted.
def spread (a b : Row t d v) (c : Budget t) (i : Fin t) :=
  let z := score b i
  let e := radius a b c i
  max (a.atom (z-e) - mass b i).abs (a.atom (z+e) - mass b i).abs

private theorem endpoints (x y u z : Rat) (l : x ≤ u) (r : u ≤ y) :
    (u-z).abs ≤ max (x-z).abs (y-z).abs := by
  simp only [Rat.max_def,Rat.abs]
  split <;> split <;> split <;> split <;> grind

private theorem window (s z r : Rat) (e : (s-z).abs ≤ r) : z-r ≤ s ∧ s ≤ z+r := by
  simp only [Rat.abs] at e
  split at e <;> grind

theorem massGap (a b : Row t d v) (c : Budget t) (ok : Ready a b c)
    (i : Fin t) (hi : i ∈ active a) : (mass a i-mass b i).abs ≤ spread a b c i := by
  obtain ⟨l,r⟩ := window _ _ _ (scoreGap a b c ok i hi)
  exact endpoints _ _ _ _ (ok.mono _ _ l) (ok.mono _ _ r)

def l1 (a b : Row t d v) :=
  total (fun i => (weight a i-weight b i).abs) (active a)

def weighted (b : Row t d v) (c : Budget t) :=
  total (fun i => weight b i * c.value i) (active b)

def allowance (a b : Row t d v) (c : Budget t) :=
  min 2 (2 * total (spread a b c) (active a) / den b)

def limit (a b : Row t d v) (c : Budget t) := weighted b c + allowance a b c * c.vmax

private theorem unitGap (p q : Rat) (hp : 0 ≤ p) (hq : 0 ≤ q) : (p-q).abs ≤ p+q := by
  simp only [Rat.abs]
  split <;> grind

private theorem oneNorm (a b : Row t d v) (c : Budget t) (ok : Ready a b c) :
    l1 a b ≤ 2 := by
  obtain ⟨pa,ua⟩ := probability _ ok.left
  obtain ⟨pb,ub⟩ := probability _ ok.right
  unfold l1
  apply Rat.le_trans (b := total (fun i => weight a i + weight b i) (active a))
  · apply sumLe
    intro i hi
    exact unitGap _ _ (pa i hi) (pb i (ok.support ▸ hi))
  · rw [sumPlus,ua,ok.support,ub]; decide +kernel

private theorem normalized (a b : Row t d v) (c : Budget t) (ok : Ready a b c)
    (i : Fin t) (hi : i ∈ active a) :
    (weight a i-weight b i).abs * den b ≤
      spread a b c i + weight a i * (den a-den b).abs := by
  have f : (weight a i-weight b i)*den b =
      (mass a i-mass b i)+weight a i*(den b-den a) := by
    have left := cancel a ok.left i
    have right := cancel b ok.right i
    grind
  have nn := (probability a ok.left).1 i hi
  have absD := Rat.abs_of_nonneg (Rat.le_of_lt (pos b ok.right))
  have u : (weight a i-weight b i).abs * den b =
      ((weight a i-weight b i)*den b).abs := by rw [absTimes,absD]
  rw [u,f]
  apply Rat.le_trans (absPlus _ _)
  rw [absTimes,Rat.abs_of_nonneg nn,Rat.abs_sub_comm (x := den b)]
  exact plus (massGap _ _ _ ok i hi) Rat.le_refl

theorem weightGap (a b : Row t d v) (c : Budget t) (ok : Ready a b c) :
    l1 a b ≤ allowance a b c := by
  let E := total (spread a b c) (active a)
  have d : (den a-den b).abs ≤ E := by
    unfold den
    rw [← ok.support]
    exact sumGap _ _ _ _ (massGap a b c ok)
  have e : l1 a b * den b ≤ E + (den a-den b).abs := by
    unfold l1
    rw [← sumScale]
    have u := sumLe _ _ _ (normalized a b c ok)
    rw [sumPlus,sumScale (weight a),(probability a ok.left).2,Rat.one_mul] at u
    exact u
  have ratio : l1 a b ≤ 2 * E / den b := by
    apply Rat.le_of_mul_le_mul_right _ (pos b ok.right)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt (pos b ok.right))]
    grind
  have h := oneNorm a b c ok
  unfold allowance
  rw [Rat.min_def]
  split <;> assumption

-- Use the candidate's actual nonnegative row for value errors. A large
-- error on an unused entry can contribute zero rather than its maximum.
theorem realized (a b : Row t d v) (c : Budget t) (ok : Ready a b c) :
    box (minus (head a) (head b)) (weighted b c + l1 a b * c.vmax) := by
  intro j
  unfold head minus weighted l1
  rw [← ok.support,← sumScale (fun i => (weight a i - weight b i).abs),← sumPlus]
  apply sumGap
  intro i hi
  have p := (probability b ok.right).1 i (ok.support ▸ hi)
  rw [split]
  apply Rat.le_trans (absPlus _ _)
  rw [absTimes,absTimes,Rat.abs_of_nonneg p,Rat.add_comm]
  exact plus (Rat.mul_le_mul_of_nonneg_left (ok.values i hi j) p)
    (Rat.mul_le_mul_of_nonneg_left (ok.size i hi j) Rat.abs_nonneg)

theorem headBound (a b : Row t d v) (c : Budget t) (ok : Ready a b c) :
    box (minus (head a) (head b)) (limit a b c) := by
  intro i
  exact Rat.le_trans (realized _ _ _ ok i)
    (plus Rat.le_refl (Rat.mul_le_mul_of_nonneg_right (weightGap _ _ _ ok) ok.positive))

def block (a : Fin h → Row t d v) (W : Fin h → Mat m v) (x : Vec m) : Vec m :=
  fun i => x i + total (fun j => mv (W j) (head (a j)) i) (List.finRange h)

def bound (a b : Fin h → Row t d v) (c : Fin h → Budget t) (gain : Vec h) (e : Rat) :=
  e + total (fun j => gain j * limit (a j) (b j) (c j)) (List.finRange h)

private theorem sumPositive (f : I → Rat) (is : List I) (l : ∀ i ∈ is, 0 ≤ f i) :
    0 ≤ total f is := by
  induction is with
  | nil => exact Rat.le_refl
  | cons i is ih =>
    exact Rat.add_nonneg (l i List.mem_cons_self)
      (ih (fun j h => l j (List.mem_cons_of_mem _ h)))

theorem nonneg (a b : Row t d v) (c : Budget t) (ok : Ready a b c) : 0 ≤ limit a b c := by
  apply Rat.add_nonneg _ (Rat.mul_nonneg _ ok.positive)
  · apply sumPositive
    intro i hi
    apply Rat.mul_nonneg ((probability b ok.right).1 i hi)
    exact ok.valNonneg i hi
  · exact Rat.le_trans (sumPositive _ _ (fun _ _ => Rat.abs_nonneg)) (weightGap _ _ _ ok)

theorem residual (a b : Fin h → Row t d v) (c : Fin h → Budget t)
    (W : Fin h → Mat m v) (gain : Vec h) (x y : Vec m) (e : Rat)
    (ok : ∀ j, Ready (a j) (b j) (c j)) (hw : ∀ j, rows (W j) (gain j))
    (hx : box (minus x y) e) :
    box (minus (block a W x) (block b W y)) (bound a b c gain e) := by
  intro i
  let f (z : Fin h → Row t d v) := fun j => mv (W j) (head (z j)) i
  have err : (total (f a) (List.finRange h) - total (f b) (List.finRange h)).abs ≤
      total (fun j => gain j * limit (a j) (b j) (c j)) (List.finRange h) := by
    apply sumGap
    intro j _
    have q := action (W j) _ (hw j) (headBound _ _ _ (ok j)) (nonneg _ _ _ (ok j)) i
    rw [move] at q
    exact q
  have eq : minus (block a W x) (block b W y) i =
      minus x y i + (total (f a) (List.finRange h) - total (f b) (List.finRange h)) := by
    dsimp only [minus,block,f]
    grind
  rw [eq]
  exact Rat.le_trans (absPlus _ _) (plus (hx i) err)

-- Slots are addressed by absolute token, never by a shifting window rank.
-- An update to an older slot contributes its local signed change, e.g.
-- the difference between a decoded rewrite and the previous decoded value.
structure Rewrite (t d : Nat) where
  delta : Nat → Mat t d
  error : Nat → Vec t
  localBound : ∀ n i, i.val < n → box (delta n i) (error n i) ∧ 0 ≤ error n i

def fixed (t d : Nat) : Rewrite t d :=
  ⟨fun _ _ _ => 0,fun _ _ => 0,fun _ _ _ => ⟨fun _ => by change (0:Rat).abs ≤ 0; decide +kernel,Rat.le_refl⟩⟩

def read (x : Mat t d) (r : Rewrite t d) : Nat → Mat t d
  | 0 => fun _ _ => 0
  | n+1 => fun i =>
    if i.val = n then x i
    else if i.val < n then fun j => read x r n i j + r.delta n i j
    else fun _ => 0

def charge (b : Vec t) (r : Rewrite t d) : Nat → Vec t
  | 0 => fun _ => 0
  | n+1 => fun i =>
    if i.val = n then b i
    else if i.val < n then charge b r n i + r.error n i
    else 0

private theorem difference (x y z : Rat) :
    (x-(y+z)).abs ≤ (x-y).abs + z.abs := by
  rw [show x-(y+z) = (x-y)+(-z) by grind]
  exact Rat.le_trans (absPlus _ _) (by rw [Rat.abs_neg]; exact Rat.le_refl)

theorem readGap (x y : Mat t d) (b : Vec t) (r : Rewrite t d)
    (i : Fin t) (initial : box (minus (x i) (y i)) (b i)) (n : Nat) (visible : i.val < n) :
    box (minus (x i) (read y r n i)) (charge b r n i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases same : i.val = n
    · simpa only [read,charge,same,if_true] using initial
    · have h : i.val < n := by omega
      intro j
      simp only [minus,read,charge,same,h,if_true,if_false]
      exact Rat.le_trans (difference _ _ _) (plus (ih h j) ((r.localBound n i h).1 j))

theorem unchanged (x : Mat t d) (r : Rewrite t d) (i : Fin t) (n : Nat)
    (visible : i.val < n) (stable : ∀ j, i.val < j → j < n → ∀ k, r.delta j i k = 0) :
    read x r n i = x i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases same : i.val = n
    · simp only [read,same,if_true]
    · have h : i.val < n := by omega
      funext k
      simp only [read,same,h,if_true,if_false,stable n h (by omega),
        ih h (fun j l u => stable j l (by omega)),Rat.add_zero]

def cached (b : Row t d v) (k : Rewrite t d) (z : Rewrite t v) : Row t d v :=
  {b with key := read b.key k (b.now+1),value := read b.value z (b.now+1)}

def ledger (c : Budget t) (k : Rewrite t d) (z : Rewrite t v) (now : Nat) : Budget t :=
  {c with key := charge c.key k (now+1),value := charge c.value z (now+1)}

private theorem legal (b : Row t d v) (i : Fin t) (hi : i ∈ active b) : i.val < b.now+1 :=
  Nat.lt_succ_of_le (of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp hi).2).1)

private theorem positiveCharge (b : Vec t) (r : Rewrite t d) (n : Nat) (i : Fin t)
    (posB : 0 ≤ b i) : 0 ≤ charge b r n i := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    unfold charge
    split
    · exact posB
    · split
      · next h => exact Rat.add_nonneg ih (r.localBound n i h).2
      · exact Rat.le_refl

-- Each original comparison is between newly projected token rows.
-- Later rewrites affect both key scores and values, through distinct ledgers.
theorem fromCache (a b : Row t d v) (c : Budget t) (k : Rewrite t d) (z : Rewrite t v)
    (ok : Ready a b c) (valid : usable (cached b k z) = true) :
    Ready a (cached b k z) (ledger c k z b.now) := by
  refine ⟨ok.support,ok.left,valid,ok.mono,ok.query,?_,?_,ok.size,?_,ok.positive⟩
  · intro i hi
    exact readGap a.key b.key c.key k i (ok.keys i hi) _ (legal b i (ok.support ▸ hi))
  · intro i hi
    exact readGap a.value b.value c.value z i (ok.values i hi) _ (legal b i (ok.support ▸ hi))
  · intro i hi
    exact positiveCharge _ _ _ _ (ok.valNonneg i hi)

theorem cacheResidual (a b : Fin h → Row t d v) (c : Fin h → Budget t)
    (k : Fin h → Rewrite t d) (z : Fin h → Rewrite t v)
    (W : Fin h → Mat m v) (gain : Vec h) (x y : Vec m) (e : Rat)
    (ok : ∀ j, Ready (a j) (b j) (c j))
    (valid : ∀ j, usable (cached (b j) (k j) (z j)) = true)
    (hw : ∀ j, rows (W j) (gain j)) (hx : box (minus x y) e) :
    let r := fun j => cached (b j) (k j) (z j)
    let u := fun j => ledger (c j) (k j) (z j) (b j).now
    box (minus (block a W x) (block r W y)) (bound a r u gain e) :=
  residual _ _ _ _ _ _ _ _ (fun j => fromCache _ _ _ _ _ (ok j) (valid j)) hw hx


-- One concrete monotone rational atom. On a strict interior interval
-- the reflected reciprocal supplies a second, finite endpoint.
def powered (n : Nat) (x : Rat) :=
  (max 0 (1 + x * ((n:Rat)+1)⁻¹))^(n+1)

private theorem powerOrder (x y : Rat) (a : 0 ≤ x) (b : x ≤ y) (n : Nat) :
    x^n ≤ y^n := by
  induction n with
  | zero => rw [Rat.pow_zero,Rat.pow_zero]; exact Rat.le_refl
  | succ n ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih a)
      (Rat.mul_le_mul_of_nonneg_left b (Rat.pow_nonneg (Rat.le_trans a b)))

theorem poweredMono (n : Nat) (x y : Rat) (le : x ≤ y) : powered n x ≤ powered n y := by
  have q : 0 < (n:Rat)+1 := by have z : 0 ≤ (n:Rat) := Rat.natCast_nonneg; grind
  have k := Rat.mul_le_mul_of_nonneg_right le (Rat.le_of_lt (Rat.inv_pos.mpr q))
  apply powerOrder
  · simp only [Rat.max_def]; split <;> grind
  · simp only [Rat.max_def]; split <;> split <;> grind

private theorem paired (x y : Rat) (l : 0 < x) (r : 0 < y) (b : x*y ≤ 1) (n : Nat) :
    x^n * y^n ≤ 1 := by
  induction n with
  | zero => rw [Rat.pow_zero,Rat.pow_zero,Rat.one_mul]; exact Rat.le_refl
  | succ n ih =>
    rw [Rat.pow_succ,Rat.pow_succ,show x^n*x*(y^n*y)=x^n*y^n*(x*y) by grind]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih (Rat.le_of_lt (Rat.mul_pos l r)))
      (by rw [Rat.one_mul]; exact b)

theorem interval (n : Nat) (x : Rat) (l : -1 < x*((n:Rat)+1)⁻¹)
    (r : x*((n:Rat)+1)⁻¹ < 1) : 0 < powered n x ∧ powered n x ≤ (powered n (-x))⁻¹ := by
  let u := x*((n:Rat)+1)⁻¹
  have left : 0 < 1+u := by unfold u; grind
  have right : 0 < 1+ -u := by unfold u; grind
  have sq : 0 ≤ u*u := by
    by_cases p : 0 ≤ u
    · exact Rat.mul_nonneg p p
    · have nn : 0 ≤ -u := by grind
      have q := Rat.mul_nonneg nn nn
      grind
  have h : (1+u)*(1+ -u) ≤ 1 := by grind
  have inv : 0 < (1+ -u)^(n+1) := Rat.pow_pos right
  unfold powered
  rw [Rat.neg_mul]
  change 0 < (max 0 (1+u))^(n+1) ∧ (max 0 (1+u))^(n+1) ≤ ((max 0 (1+ -u))^(n+1))⁻¹
  simp only [Rat.max_def,if_pos (Rat.le_of_lt left),if_pos (Rat.le_of_lt right)]
  refine ⟨Rat.pow_pos left,Rat.le_of_mul_le_mul_right ?_ inv⟩
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt inv)]
  exact paired _ _ left right h _

private def sample : Row 2 1 1 :=
  ⟨fun _ => 1,fun _ _ => 0,fun i _ => if i.val = 0 then 4 else 0,
    1,powered 0,fun _ => true,1,fun _ => 0⟩

private def shifted : Row 2 1 1 := {sample with mask := fun i => decide (i.val = 1)}

theorem maskMismatch :
    active sample ≠ active shifted ∧ usable sample = true ∧ usable shifted = true ∧
    head sample 0 = 2 ∧ head shifted 0 = 0 ∧
    (evaluate {sample with mask := fun _ => false}).isNone = true ∧
    (evaluate {sample with atom := fun _ => 0}).isNone = true := by
  decide +kernel

private def changeBy (p : Rat) : Rewrite 2 1 :=
  ⟨fun _ _ _ => p,fun _ _ => p.abs,fun _ _ _ => ⟨fun _ => Rat.le_refl,Rat.abs_nonneg⟩⟩

theorem drift :
    let old : Budget 2 := ⟨0,fun _ => 0,fun _ => 0,4⟩
    let fresh := cached sample (changeBy 1) (changeBy 2)
    let bill := ledger old (changeBy 1) (changeBy 2) sample.now
    limit sample sample old = 0 ∧ usable fresh = true ∧ head fresh 0 = 4 ∧
    l1 sample fresh = 1/3 ∧ weighted fresh bill = 4/3 ∧ limit sample fresh bill = 4 := by
  decide +kernel

end AttnBound
