import GateSlice
import AttnBound

namespace LayerTransfer
open Mat8Calc

variable {n d t h v : Nat}

-- Least nonnegative upper bound on a finite row, including empty rows.
def cap (x : Vec n) := (List.finRange n).foldr (fun i a => max (x i) a) 0

private theorem scan (x : Vec n) (js : List (Fin n)) :
    let u := js.foldr (fun i a => max (x i) a) 0
    0 ≤ u ∧ ∀ i ∈ js, x i ≤ u := by
  induction js with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldr_cons,List.mem_cons,Rat.max_def] at *
    split <;> grind

theorem above (x : Vec n) (i : Fin n) : x i ≤ cap x :=
  (scan x _).2 i (List.mem_finRange i)

def mag (x : Vec n) := cap (fun i => (x i).abs)
def op (A : Mat d n) := cap (fun i => GateSlice.size (A i))
private theorem nn (x : Vec n) : 0 ≤ cap x := (scan x _).1
private theorem inside (x : Vec n) : box x (mag x) := fun i => above _ i
private theorem rowBound (A : Mat d n) : rows A (op A) :=
  fun i => above (fun k => GateSlice.size (A k)) i

-- Projectors fold constant diagonal gains and the position-specific rotation
-- into the output matrix. Inner holds the pre-head row map for computing RMS.
-- For V and the two plain norm ports set second to the constant one function.
structure Port (n d : Nat) where
  inner : Mat d n
  output : Mat d n
  eps : Rat
  first : Rat → Rat
  second : Rat → Rat

def square (x : Vec n) := total (fun i => x i * x i) (List.finRange n)
def scale (p : Port n d) (x : Vec n) :=
  let s := p.first (p.eps + square x / (n:Rat))
  s * p.second (p.eps + s*s*square (mv p.inner x) / (d:Rat))
def port (p : Port n d) (x : Vec n) : Vec d :=
  fun i => scale p x * mv p.output x i
def portErr (p : Port n d) (x y : Vec n) (e : Rat) :=
  (scale p x).abs * (op p.output * e) +
  (scale p x - scale p y).abs * mag (mv p.output y)

private theorem add {a b u w : Rat} (h : a ≤ u) (k : b ≤ w) : a+b ≤ u+w := by grind

-- Two-scale audit. The actual scale gap is charged, not silently discarded.
theorem projection (p : Port n d) (x y : Vec n) (e : Rat)
    (hxy : box (minus x y) e) (pe : 0 ≤ e) :
    box (minus (port p x) (port p y)) (portErr p x y e) := by
  have f := action p.output _ (rowBound p.output) hxy pe
  rw [move] at f
  intro i
  let a := scale p x
  let b := scale p y
  let u := mv p.output x i
  let w := mv p.output y i
  change (a*u-b*w).abs ≤ _
  rw [show a*u-b*w=a*(u-w)+(a-b)*w by grind]
  apply Rat.le_trans (absPlus _ _)
  rw [absTimes,absTimes]
  exact add (Rat.mul_le_mul_of_nonneg_left (f i) Rat.abs_nonneg)
    (Rat.mul_le_mul_of_nonneg_left (inside _ i) Rat.abs_nonneg)

private theorem positive (p : Port n d) (x y : Vec n) (e : Rat) (pe : 0 ≤ e) :
    0 ≤ portErr p x y e :=
  Rat.add_nonneg (Rat.mul_nonneg Rat.abs_nonneg (Rat.mul_nonneg (nn _) pe))
    (Rat.mul_nonneg Rat.abs_nonneg (nn _))

structure Head (n t d v : Nat) where
  Q : Fin t → Port n d
  K : Fin t → Port n d
  V : Port n v
  factor : Rat
  atom : Rat → Rat
  mask : Fin t → Bool

def row (a : Head n t d v) (X : Mat t n) (i : Fin t) : AttnBound.Row t d v :=
  { query := port (a.Q i) (X i)
    key := fun j => port (a.K j) (X j)
    value := fun j => port a.V (X j)
    scale := a.factor
    atom := a.atom
    now := i.val
    mask := a.mask }

def visible (a : Head n t d v) (X : Mat t n) (i j : Fin t) :=
  if decide (j.val ≤ i.val) && a.mask j then mag (port a.V (X j)) else 0

def allowance (a : Head n t d v) (X Y : Mat t n) (E : Vec t) (i : Fin t) :
    AttnBound.Budget t :=
  { query := portErr (a.Q i) (X i) (Y i) (E i)
    key := fun j => portErr (a.K j) (X j) (Y j) (E j)
    value := fun j => portErr a.V (X j) (Y j) (E j)
    vmax := cap (visible a X i) }

def Encloses (X Y : Mat t n) (E : Vec t) :=
  ∀ i, box (minus (X i) (Y i)) (E i) ∧ 0 ≤ E i

def Legal (a : Head n t d v) (X Y : Mat t n) (i : Fin t) :=
  AttnBound.usable (row a X i) = true ∧ AttnBound.usable (row a Y i) = true ∧
    ∀ x y, x ≤ y → a.atom x ≤ a.atom y

theorem inputs (a : Head n t d v) (X Y : Mat t n) (E : Vec t) (i : Fin t)
    (l : Legal a X Y i) (ok : Encloses X Y E) :
    AttnBound.Ready (row a X i) (row a Y i) (allowance a X Y E i) := by
  have u : AttnBound.active (row a X i) = AttnBound.active (row a Y i) := by
    simp only [AttnBound.active,row]
    rfl
  apply AttnBound.Ready.mk u l.1 l.2.1 l.2.2
  · exact projection (a.Q i) (X i) (Y i) (E i) (ok i).1 (ok i).2
  · intro j _
    exact projection (a.K j) (X j) (Y j) (E j) (ok j).1 (ok j).2
  · intro j _
    exact projection a.V (X j) (Y j) (E j) (ok j).1 (ok j).2
  · intro j hj k
    have e : (decide (j.val ≤ i.val) && a.mask j) = true := (List.mem_filter.mp hj).2
    have z := above (visible a X i) j
    rw [show visible a X i j = mag (port a.V (X j)) by simp [visible,e]] at z
    exact Rat.le_trans (inside (port a.V (X j)) k) z
  · intro j _
    exact positive a.V (X j) (Y j) (E j) (ok j).2
  · exact nn (visible a X i)

structure Layer (n t d v h : Nat) where
  heads : Fin h → Head n t d v
  keys : Fin h → AttnBound.Rewrite t d
  values : Fin h → AttnBound.Rewrite t v
  output : Fin h → Mat n v
  norm : Port n n
  activation : GateSlice.Activation
  cells : List (GateSlice.Cell n)

variable (s : Layer n t d v h)

def headsAt (X : Mat t n) (i : Fin t) := fun j => row (s.heads j) X i
def stored (X : Mat t n) (i : Fin t) :=
  fun j => AttnBound.cached (headsAt s X i j) (s.keys j) (s.values j)
def mid (lite : Bool) (X : Mat t n) (i : Fin t) :=
  AttnBound.block (if lite then stored s X i else headsAt s X i) s.output (X i)
def midErr (X Y : Mat t n) (E : Vec t) (i : Fin t) :=
  AttnBound.bound (headsAt s X i) (stored s Y i)
    (fun j => AttnBound.ledger (allowance (s.heads j) X Y E i) (s.keys j) (s.values j) i.val) (fun j => op (s.output j)) (E i)

def skip (z w : Vec n) : Vec n := fun i => z i + w i
def run (lite : Bool) (X : Mat t n) : Mat t n :=
  fun i =>
    let z := mid s lite X i
    let f := if lite then s.activation.lite else s.activation.full
    let c := if lite then GateSlice.cut s.cells else s.cells
    skip z (GateSlice.fire f c (port s.norm z))

def tailErr (x y : Vec n) (e : Rat) :=
  let u := port s.norm x
  let w := port s.norm y
  let e' := portErr s.norm x y e
  cap (fun k => GateSlice.bill s.activation (mag u) (mag w) e' k s.cells)

def next (X Y : Mat t n) (E : Vec t) : Vec t :=
  fun i =>
    let f := (midErr s X Y E i).abs
    (f + tailErr s (mid s false X i) (mid s true Y i) f).abs

private theorem grow (z : Rat) : z ≤ z.abs := by unfold Rat.abs; split <;> grind

theorem advance (X Y : Mat t n) (E : Vec t) (ok : Encloses X Y E)
    (legal : ∀ i j, Legal (s.heads j) X Y i ∧ AttnBound.usable (stored s Y i j) = true) :
    Encloses (run s false X) (run s true Y) (next s X Y E) := by
  intro i
  let x := mid s false X i
  let y := mid s true Y i
  let f := (midErr s X Y E i).abs
  have hx : box (minus x y) f := by
    have b := AttnBound.cacheResidual (headsAt s X i) (headsAt s Y i)
      (fun j => allowance (s.heads j) X Y E i) s.keys s.values s.output (fun j => op (s.output j))
      (X i) (Y i) (E i) (fun j => inputs (s.heads j) X Y E i (legal i j).1 ok)
      (fun j => (legal i j).2) (fun j => rowBound (s.output j)) (ok i).1
    exact fun j => Rat.le_trans (b j) (grow _)
  refine ⟨?_,Rat.abs_nonneg⟩
  intro k
  have pr := projection s.norm x y f hx Rat.abs_nonneg
  let u := port s.norm x
  let w := port s.norm y
  have c := GateSlice.filtered s.activation s.cells u w (mag u) (mag w)
    (portErr s.norm x y f) (inside u) (inside w) pr (nn (fun j => (u j).abs)) (nn (fun j => (w j).abs))
    (positive s.norm x y f Rat.abs_nonneg) k
  let a := GateSlice.fire s.activation.full s.cells u
  let b := GateSlice.fire s.activation.lite (GateSlice.cut s.cells) w
  change (x k + a k - (y k + b k)).abs ≤ (f + tailErr s x y f).abs
  rw [show x k + a k - (y k + b k) = minus x y k + (a k - b k) by unfold minus; grind]
  apply Rat.le_trans (absPlus _ _)
  apply Rat.le_trans _ (grow _)
  exact add (hx k) (Rat.le_trans c (above
    (fun j => GateSlice.bill s.activation (mag u) (mag w) (portErr s.norm x y f) j s.cells) k))

end LayerTransfer
