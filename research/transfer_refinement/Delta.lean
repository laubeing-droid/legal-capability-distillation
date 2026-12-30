import Teacher

/- Integer lattice semantics with one exact numerator and a common
   rounding operation per state coordinate. One head, one value column,
   any key dimension. Float kernels incur additional errors (Delta.md). -/
namespace Delta
open LegalAnonymizer.Spec.DistillationBound
variable {J : Type}
abbrev Vec (J : Type) := J → Int

def dot : List J → Vec J → Vec J → Int
  | [], _, _ => 0
  | i :: js, x, y => x i * y i + dot js x y

def diff (x y : Vec J) : Vec J := fun i => x i - y i
def scale (a : Int) (x : Vec J) : Vec J := fun i => a * x i
def mix (a b : Int) (x y : Vec J) : Vec J := fun i => a * x i - b * y i
def within (js : List J) (x : Vec J) (r : Int) := 0 ≤ r ∧ dot js x x ≤ r*r

private theorem cancel {a b c : Int} (ha : 0 < a) (h : a*b ≤ a*c) : b ≤ c := by
  by_cases t : b ≤ c
  · exact t
  · have q := Int.mul_le_mul_of_nonneg_left (show c+1 ≤ b by omega)
      (show 0 ≤ a by omega)
    rw [Int.mul_add,Int.mul_one] at q
    omega

private theorem sq (a : Int) : 0 ≤ a*a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · rw [← Int.neg_mul_neg a a]
    exact Int.mul_nonneg (by omega) (by omega)

private theorem sqAbs (a : Int) : iabs a * iabs a = a*a := by
  unfold iabs
  split
  · rfl
  · exact Int.neg_mul_neg _ _

private theorem sqMono {a b : Int} (ha : 0 ≤ a) (le : a ≤ b) : a*a ≤ b*b :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_left le ha)
    (Int.mul_le_mul_of_nonneg_right le (Int.le_trans ha le))

private theorem nonneg (js : List J) (x : Vec J) : 0 ≤ dot js x x := by
  induction js with
  | nil => exact Int.le_refl _
  | cons i js ih => exact Int.add_nonneg (sq (x i)) ih

private theorem dotDiff (js : List J) (x y z : Vec J) :
    dot js (diff x y) z = dot js x z - dot js y z := by
  induction js with
  | nil => simp [dot]
  | cons i js ih =>
    simp only [dot,ih]
    simp only [diff,Int.sub_mul]
    omega

theorem energy (js : List J) (a b : Int) (x y : Vec J) :
    dot js (mix a b x y) (mix a b x y) =
    a*a*dot js x x - (2*a*b)*dot js x y + b*b*dot js y y := by
  induction js with
  | nil => simp [dot]
  | cons i js ih =>
    simp only [dot, ih]
    unfold mix
    grind

private theorem scaled (js : List J) (a : Int) (x : Vec J) :
    dot js (scale a x) (scale a x) = a*a*dot js x x := by
  have eq : scale a x = mix a 0 x x := by funext i; simp [scale,mix]
  rw [eq,energy]
  simp

private theorem nullDot (js : List J) (x y : Vec J) (h : dot js y y = 0) :
    dot js x y = 0 := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    rw [dot] at h
    have nx := sq (y i)
    have ny := nonneg js y
    have tail := ih (by omega)
    have zero : y i = 0 := by
      have e : y i * y i = 0 := by omega
      by_cases z : y i = 0
      · exact z
      have le : 1 ≤ iabs (y i) := by unfold iabs; split <;> omega
      have x := sqMono (show 0 ≤ (1 : Int) by omega) le
      rw [sqAbs] at x
      omega
    rw [dot,zero,Int.mul_zero,tail,Int.add_zero]

theorem cauchy (js : List J) (x y : Vec J) :
    dot js x y * dot js x y ≤ dot js y y * dot js x x := by
  have nn := nonneg js y
  by_cases h : dot js y y = 0
  · rw [nullDot js x y h,h,Int.mul_zero,Int.zero_mul]
    exact Int.le_refl _
  have t := nonneg js (mix (dot js y y) (dot js x y) x y)
  rw [energy] at t
  apply cancel (show 0 < dot js y y by omega)
  have eq (u v w : Int) : u*u*v - 2*u*w*w + w*w*u = u*(u*v) - u*(w*w) := by grind
  rw [eq] at t
  omega

theorem pairing (js : List J) {x y : Vec J} {a b : Int}
    (hx : within js x a) (hy : within js y b) :
    iabs (dot js x y) ≤ a*b := by
  have t := cauchy js x y
  have k := Int.mul_le_mul_of_nonneg_right hy.2 (nonneg js x)
  have l := Int.mul_le_mul_of_nonneg_left hx.2 (sq b)
  have eq : b*b*(a*a) = (a*b)*(a*b) := by grind
  have m := Int.le_trans t (Int.le_trans k l)
  rw [eq, ← sqAbs (dot js x y)] at m
  have p := Int.mul_nonneg hx.1 hy.1
  by_cases fits : iabs (dot js x y) ≤ a*b
  · exact fits
  have low := sqMono (show 0 ≤ a*b+1 by omega) (show a*b+1 ≤ iabs (dot js x y) by omega)
  rw [Int.add_mul,Int.one_mul,Int.mul_add,Int.mul_one] at low
  omega

private theorem triangle (js : List J) {x y : Vec J} {a b : Int}
    (hx : within js x a) (hy : within js y b) :
    within js (fun i => x i + y i) (a+b) := by
  have cross := (iabs_le_iff _ _).mp (pairing js hx hy)
  have eq : (fun i => x i + y i) = mix 1 (-1) x y := by funext i; simp [mix]
  refine ⟨Int.add_nonneg hx.1 hy.1, ?_⟩
  rw [eq,energy]
  have c := hx.2
  have d := hy.2
  have identity (u v w : Int) :
      1*1*u - (2*1*(-1))*v + (-1)*(-1)*w = u + v + v + w := by grind
  rw [identity,Int.add_mul,Int.mul_add,Int.mul_add,Int.mul_comm b a]
  omega

/-- Key k, denominator d, correction coefficient b, numerator a*d
    for old-state decay. The injection has already been scaled. -/
structure Coeff (J : Type) where
  k : Vec J
  d : Int
  b : Int
  a : Int
  inject : Vec J

def linear (js : List J) (p : Coeff J) (x : Vec J) :=
  scale p.a (mix p.d (p.b * dot js x p.k) x p.k)

def num (js : List J) (p : Coeff J) (x : Vec J) : Vec J :=
  fun i => linear js p x i + p.inject i

def contraction (js : List J) (p : Coeff J) (den : Int) :=
  0 < den ∧ 0 < p.d ∧ 0 ≤ p.a ∧ p.a*p.d ≤ den ∧ 0 ≤ p.b ∧
  p.b * dot js p.k p.k ≤ 2*p.d

/-- Exact rank-one energy identity, with no norm inequality assumed. -/
theorem deltaEnergy (js : List J) (p : Coeff J) (x : Vec J) :
    dot js (linear js p x) (linear js p x) =
    p.a*p.a*(p.d*p.d*dot js x x -
      p.b*(2*p.d-p.b*dot js p.k p.k)*(dot js x p.k * dot js x p.k)) := by
  unfold linear
  rw [scaled,energy]
  grind

theorem decay (js : List J) {p : Coeff J} {den r : Int} {x : Vec J}
    (h : contraction js p den) (hx : within js x r) :
    within js (linear js p x) (p.a*p.d*r) := by
  obtain ⟨_,hd,ha,_,hb,hk⟩ := h
  refine ⟨Int.mul_nonneg (Int.mul_nonneg ha (by omega)) hx.1,?_⟩
  rw [deltaEnergy]
  have gain := Int.mul_nonneg (Int.mul_nonneg hb
    (show 0 ≤ 2*p.d-p.b*dot js p.k p.k by omega)) (sq (dot js x p.k))
  have est := Int.mul_le_mul_of_nonneg_left hx.2 (sq p.d)
  have eq : p.a*p.d*r*(p.a*p.d*r) = p.a*p.a*(p.d*p.d*(r*r)) := by grind
  rw [eq]
  exact Int.mul_le_mul_of_nonneg_left (by omega) (sq p.a)

/-- Ties go toward positive infinity. -/
def nearest (den z : Int) := (z + den/2) / den

theorem roundGap (d u v : Int) (h : 0 < d) :
    iabs (d*(nearest d u-nearest d v)-(u-v)) ≤ d-1 := by
  have e (x : Int) : x+d/2 = (x+d/2)%d + d*nearest d x :=
    (Int.emod_add_mul_ediv _ _).symm
  have lo (x : Int) := Int.emod_nonneg (x+d/2) (show d ≠ 0 by omega)
  have hi (x : Int) := Int.emod_lt_of_pos (x+d/2) h
  have u1 := e u
  have v1 := e v
  have u2 := lo u
  have v2 := lo v
  have u3 := hi u
  have v3 := hi v
  rw [Int.mul_sub]
  apply (iabs_le_iff _ _).mpr
  omega

private theorem localNoise (d u v w z : Int) (h : 0 < d) (eq : u = w + z) :
    iabs (d*(nearest d u-nearest d v)-w) ≤ iabs (z-v)+d-1 := by
  have a := (iabs_le_iff _ _).mp (roundGap d u v h)
  have b := (iabs_le_iff _ _).mp (Int.le_refl (iabs (z-v)))
  apply (iabs_le_iff _ _).mpr
  omega

private theorem majorize (js : List J) (x y : Vec J) (h : ∀ i, iabs (x i) ≤ y i) :
    dot js x x ≤ dot js y y := by
  induction js with
  | nil => exact Int.le_refl _
  | cons i js ih =>
    have a := sqMono (iabs_nonneg _) (h i)
    rw [sqAbs] at a
    exact Int.add_le_add a ih

private theorem removeScale (js : List J) (d r : Int) (x : Vec J)
    (hd : 0 < d) (hr : 0 ≤ r)
    (bound : within js (scale d x) (d*r)) : within js x r := by
  have t := bound.2
  rw [scaled,show d*r*(d*r) = d*d*(r*r) by grind] at t
  have pos := sqMono (show 0 ≤ (1 : Int) by omega) (show 1 ≤ d by omega)
  exact ⟨hr,cancel (show 0 < d*d by omega) t⟩

structure Step (J : Type) where
  side : Bool → Coeff J
  den : Int
  force : Int
  radius : Int

variable (js : List J)

def update (s : Step J) (b : Bool) (x : Vec J) : Vec J :=
  fun i => nearest s.den (num js (s.side b) x i)

def noise (s : Step J) (y : Vec J) : Vec J :=
  fun i => iabs (num js (s.side true) y i - num js (s.side false) y i) + s.den - 1

/-- The forcing certificate uses only the cheaper state, both coefficient
    records, and the grid width. It never reads the next reference state. -/
def valid (s : Step J) (y : Vec J) (r : Int) :=
  contraction js (s.side true) s.den ∧ within js (noise js s y) s.force ∧
  0 ≤ s.radius ∧
  (s.side true).a * (s.side true).d * r + s.force ≤ s.den * s.radius

theorem advance (s : Step J) (x y : Vec J) (r : Int)
    (h : valid js s y r) (hx : within js (diff x y) r) :
    within js (diff (update js s true x) (update js s false y)) s.radius := by
  obtain ⟨contract,force,nn,le⟩ := h
  let v := diff (update js s true x) (update js s false y)
  let old := linear js (s.side true) (diff x y)
  let rem := diff (scale s.den v) old
  have residual : within js rem s.force := by
    refine ⟨force.1,Int.le_trans (majorize js rem (noise js s y) ?_) force.2⟩
    intro i
    apply localNoise s.den (num js (s.side true) x i) (num js (s.side false) y i)
      (old i) (num js (s.side true) y i) contract.1
    unfold old num linear
    rw [dotDiff]
    simp only [scale,mix,diff]
    grind
  have both := triangle js (decay js contract hx) residual
  have eq : (fun i => old i + rem i) = scale s.den v := by
    funext i
    unfold rem diff
    omega
  change within js (fun i => old i + rem i) _ at both
  rw [eq] at both
  exact removeScale js s.den s.radius v contract.1 nn
    ⟨Int.le_trans both.1 le,Int.le_trans both.2 (sqMono both.1 le)⟩

def scan (b : Bool) : List (Step J) → Vec J → Vec J
  | [], x => x
  | t :: ts, x => scan b ts (update js t b x)

def lastRadius : List (Step J) → Int → Int
  | [], r => r
  | t :: ts, _ => lastRadius ts t.radius

def contract : List (Step J) → Vec J → Int → Prop
  | [], _, _ => True
  | t :: ts, y, r => valid js t y r ∧ contract ts (update js t false y) t.radius

theorem across (ts : List (Step J)) (x y : Vec J) (r : Int)
    (h : contract js ts y r) (init : within js (diff x y) r) :
    within js (diff (scan js true ts x) (scan js false ts y)) (lastRadius ts r) := by
  induction ts generalizing x y r with
  | nil => exact init
  | cons t ts ih =>
    rw [contract] at h
    exact ih _ _ _ h.2 (advance js t x y r h.1 init)

structure Query (J : Type) where
  coeff : Bool → Vec J
  bias : Bool → Int
  norm : Int
  den : Int
  error : Int

def raw (q : Query J) (b : Bool) (x : Vec J) := dot js x (q.coeff b) + q.bias b

def ready (q : Query J) (y : Vec J) (r : Int) :=
  0 < q.den ∧ within js (q.coeff true) q.norm ∧
  r*q.norm + iabs (raw js q true y - raw js q false y) + q.den - 1 ≤ q.den*q.error

theorem readout (q : Query J) (x y : Vec J) (r : Int)
    (hr : ready js q y r) (h : within js (diff x y) r) :
    iabs (nearest q.den (raw js q true x) - nearest q.den (raw js q false y)) ≤ q.error := by
  obtain ⟨hd,norm,le⟩ := hr
  have est := (iabs_le_iff _ _).mp (pairing js h norm)
  have rem := (iabs_le_iff _ _).mp (localNoise q.den
    (raw js q true x) (raw js q false y) (dot js (diff x y) (q.coeff true))
    (raw js q true y) hd (by rw [dotDiff]; unfold raw; omega))
  apply cancel hd
  have nonnegDen : iabs q.den = q.den := by unfold iabs; rw [if_pos (by omega)]
  have value := iabs_mul q.den (nearest q.den (raw js q true x) - nearest q.den (raw js q false y))
  rw [nonnegDen] at value
  rw [← value]
  apply (iabs_le_iff _ _).mpr
  omega

structure Run (J : Type) where
  sites : List J
  initial : Bool → Vec J
  radius : Int
  steps : List (Step J)
  query : Query J

def response (r : Run J) (b : Bool) :=
  nearest r.query.den (raw r.sites r.query b (scan r.sites b r.steps (r.initial b)))

def admitted (r : Run J) :=
  within r.sites (diff (r.initial true) (r.initial false)) r.radius ∧
  contract r.sites r.steps (r.initial false) r.radius ∧
  ready r.sites r.query (scan r.sites false r.steps (r.initial false)) (lastRadius r.steps r.radius)

theorem rollout (r : Run J) (h : admitted r) :
    iabs (response r true - response r false) ≤ r.query.error :=
  readout r.sites r.query _ _ _ h.2.2
    (across r.sites r.steps (r.initial true) _ _ h.2.1 h.1)

end Delta
