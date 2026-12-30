import Mixed

namespace Interval
open LegalAnonymizer.Spec.DistillationBound
variable {J : Type}

/- The reference accumulator has q fine units per old lattice unit.
   No new scores, coefficient ports or tables are supplied. -/
def up (r d : Int) := (r + d - 1) / d

theorem enough (r d : Int) (hd : 0 < d) : r ≤ d * up r d := by
  have eq := Int.emod_add_mul_ediv (r+d-1) d
  have hi := Int.emod_lt_of_pos (r+d-1) hd
  unfold up
  omega

private theorem divideOut (x d r : Int) (hd : 0 < d) (ok : iabs (d*x) ≤ r) :
    iabs x ≤ up r d := by
  rw [iabs_mul,show iabs d = d by unfold iabs; split <;> omega] at ok
  have en := enough r d hd
  by_cases h : iabs x ≤ up r d
  · exact h
  have p := Int.mul_le_mul_of_nonneg_left (show up r d + 1 ≤ iabs x by omega)
    (show 0 ≤ d by omega)
  rw [Int.mul_add,Int.mul_one] at p
  omega

theorem halfUnit (d x : Int) (hd : 0 < d) :
    iabs (d * Delta.nearest d x - x) ≤ d/2 := by
  have eq := Int.emod_add_mul_ediv (x+d/2) d
  have hi := Int.emod_lt_of_pos (x+d/2) hd
  have lo := Int.emod_nonneg (x+d/2) (show d ≠ 0 by omega)
  unfold Delta.nearest
  apply (iabs_le_iff _ _).mpr
  omega

theorem exactScale (d x : Int) (hd : 0 < d) : Delta.nearest d (d*x) = x := by
  have h := (iabs_le_iff _ _).mp (halfUnit d (d*x) hd)
  by_cases a : Delta.nearest d (d*x) < x
  · have p := Int.mul_le_mul_of_nonneg_left (show Delta.nearest d (d*x)+1 ≤ x by omega)
      (show 0 ≤ d by omega)
    rw [Int.mul_add,Int.mul_one] at p
    omega
  by_cases b : x < Delta.nearest d (d*x)
  · have p := Int.mul_le_mul_of_nonneg_left (show x+1 ≤ Delta.nearest d (d*x) by omega)
      (show 0 ≤ d by omega)
    rw [Int.mul_add,Int.mul_one] at p
    omega
  omega

private theorem times (k x y r : Int) (ok : iabs (x-y) ≤ r) :
    iabs (k*x-k*y) ≤ iabs k*r := by
  rw [← Int.mul_sub,iabs_mul]
  exact Int.mul_le_mul_of_nonneg_left ok (iabs_nonneg _)

def castFee (q d r : Int) := up (d/2 + r + iabs q * (d/2)) d

theorem scaleRound (q d u v r : Int) (hd : 0 < d) (ok : iabs (u-q*v) ≤ r) :
    iabs (Delta.nearest d u - q*Delta.nearest d v) ≤ castFee q d r := by
  have a := distillation_pointwise_triangle _ _ _ _ _ (halfUnit d u hd) ok
  have b := times q _ _ _ (halfUnit d v hd)
  rw [iabs_sub_comm] at b
  apply divideOut _ d _ hd
  rw [Int.mul_sub,show d*(q*Delta.nearest d v) = q*(d*Delta.nearest d v) by ac_rfl]
  exact distillation_pointwise_triangle _ _ _ _ _ a b

/-- Division by different computed normalizers. Only a positive lower
    bound, numerator/denominator errors and the cheap quotient are used. -/
theorem ratio (u v a b floorVal ru ra : Int)
    (hp : 0 < floorVal) (ha : floorVal ≤ a) (hb : floorVal ≤ b)
    (num : iabs (u-v) ≤ ru) (den : iabs (a-b) ≤ ra) :
    iabs (Delta.nearest a u - Delta.nearest b v) ≤
      up (a/2 + ru + b/2 + iabs (Delta.nearest b v)*ra) floorVal := by
  have h := distillation_pointwise_triangle _ _ _ _ _ (halfUnit a u (by omega)) num
  have k := halfUnit b v (by omega)
  rw [iabs_sub_comm] at k
  have z := times (Delta.nearest b v) a b ra den
  rw [Int.mul_comm (Delta.nearest b v) a, Int.mul_comm (Delta.nearest b v) b,
      iabs_sub_comm] at z
  have s := distillation_pointwise_triangle _ _ _ _ _
    (distillation_pointwise_triangle _ _ _ _ _ h k) z
  rw [← Int.mul_sub,iabs_mul,show iabs a = a by unfold iabs; split <;> omega] at s
  apply divideOut _ floorVal _ hp
  rw [iabs_mul,show iabs floorVal = floorVal by unfold iabs; split <;> omega]
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_right ha (iabs_nonneg _)) s

-- The floating arithmetic here is the local integer model of a binade,
-- with an externally verified spacing in units of the common fine grid.
def even (d x : Int) :=
  let r := x % d
  if d < 2*r ∨ (d = 2*r ∧ (x / d) % 2 ≠ 0)
    then d*(x/d+1) else d*(x/d)

theorem evenError (d x : Int) (hd : 0 < d) : iabs (even d x - x) ≤ d/2 := by
  have eq := Int.emod_add_mul_ediv x d
  have hi := Int.emod_lt_of_pos x hd
  have lo := Int.emod_nonneg x (show d ≠ 0 by omega)
  apply (iabs_le_iff _ _).mpr
  unfold even
  dsimp only
  split
  · rw [Int.mul_add,Int.mul_one]
    omega
  · omega

def store (d threshold cap x : Int) : Option Int :=
  let z := even d x
  if iabs z > cap then none else if iabs z < threshold then some 0 else some z

theorem finiteStore (d threshold cap x y : Int) (hd : 0 < d) (ht : 0 ≤ threshold)
    (ok : store d threshold cap x = some y) :
    iabs y ≤ cap ∧ iabs (y-x) ≤ threshold + d/2 := by
  have z := evenError d x hd
  have nn := iabs_nonneg (even d x)
  unfold store at ok
  dsimp only at ok
  split at ok
  · contradiction
  · split at ok
    · have l := iabs_triangle 0 (even d x) x
      rw [iabs_sub_comm 0 (even d x),Int.sub_zero] at l
      have e := Option.some.inj ok
      rw [← e]
      have zero : iabs 0 = 0 := by simp [iabs]
      omega
    · have e := Option.some.inj ok
      rw [← e]
      omega


/- A proof-only comparator for two scales of the *same* cache.
   The coarse comparison value is fixed by Delta.update at the old
   precision. The high side never reads that value. -/
def high (q : Int) (p : Delta.Coeff J) : Delta.Coeff J :=
  { p with inject := Delta.scale q p.inject }

def force (js : List J) (q d : Int) := (js.length:Int) * (q*(d/2)+d-1)

def refineStep (js : List J) (q : Int) (s : Delta.Step J) (y : Delta.Vec J)
    (r : Int) : Delta.Step J :=
  let p := s.side true
  let shadow : Delta.Coeff J :=
    ⟨fun _ => 0,1,0,0,Delta.scale s.den (Delta.scale q (Delta.update js s true y))⟩
  let f := force js q s.den
  ⟨fun b => if b then high q p else shadow,s.den,f,up (p.a*p.d*r+f) s.den⟩

theorem coarseStep (js : List J) (q : Int) (s : Delta.Step J) (y : Delta.Vec J)
    (r : Int) (hd : 0 < s.den) :
    Delta.update js (refineStep js q s y r) false (Delta.scale q y) =
      Delta.scale q (Delta.update js s true y) := by
  funext i
  simp only [Delta.update,refineStep,Delta.num,Delta.linear,Delta.scale,
    Bool.false_eq_true,if_false,Int.zero_mul,Int.zero_add]
  exact exactScale s.den _ hd

def refineQuery (q : Int) (p : Delta.Query J) (js : List J)
    (y : Delta.Vec J) (r : Int) : Delta.Query J :=
  let u := Delta.nearest p.den (Delta.raw js p true y)
  let prop := q * p.bias true
  let adjust := p.den * (q*u) - Delta.dot js (Delta.scale q y) (p.coeff true)
  ⟨fun _ => p.coeff true,fun b => if b then prop else adjust,p.norm,p.den,
    up (r*p.norm + iabs (prop-adjust) + p.den-1) p.den⟩

theorem coarseQuery (q : Int) (p : Delta.Query J) (js : List J)
    (y : Delta.Vec J) (r : Int) (hd : 0 < p.den) :
    Delta.nearest p.den
      (Delta.raw js (refineQuery q p js y r) false (Delta.scale q y)) =
        q * Delta.nearest p.den (Delta.raw js p true y) := by
  simp only [Delta.raw,refineQuery,Bool.false_eq_true,if_false]
  rw [show ∀ a b : Int, a+(b-a) = b by intros; omega]
  exact exactScale p.den _ hd

def ready (js : List J) (q : Int) (p : Delta.Query J) :
    List (Delta.Step J) → Delta.Vec J → Int → Prop
  | [], y, r => Delta.ready js (refineQuery q p js y r) (Delta.scale q y) r
  | s :: ss, y, r =>
    let t := refineStep js q s y r
    Delta.valid js t (Delta.scale q y) r ∧
      ready js q p ss (Delta.update js s true y) t.radius

def cacheFee (js : List J) (q : Int) (p : Delta.Query J) :
    List (Delta.Step J) → Delta.Vec J → Int → Int
  | [], y, r => (refineQuery q p js y r).error
  | s :: ss, y, r => cacheFee js q p ss (Delta.update js s true y)
      (refineStep js q s y r).radius

-- Standalone fine semantics. No comparison lane in its implementation.
def fineStep (q : Int) (s : Delta.Step J) : Delta.Step J :=
  ⟨fun _ => high q (s.side true),s.den,0,0⟩

def fineRead (js : List J) (q : Int) (p : Delta.Query J) (y : Delta.Vec J) :=
  Delta.nearest p.den (Delta.dot js y (p.coeff true) + q*p.bias true)

theorem cachePath (js : List J) (q : Int) (p : Delta.Query J)
    (steps : List (Delta.Step J)) (x y : Delta.Vec J) (r : Int)
    (h : ready js q p steps y r)
    (init : Delta.within js (Delta.diff x (Delta.scale q y)) r) :
    iabs (fineRead js q p (Delta.scan js true (steps.map (fineStep q)) x) -
      q * Delta.nearest p.den (Delta.raw js p true (Delta.scan js true steps y))) ≤
      cacheFee js q p steps y r := by
  induction steps generalizing x y r with
  | nil =>
    rw [ready] at h
    have z := Delta.readout js (refineQuery q p js y r) _ _ r h init
    have hd : 0 < p.den := h.1
    change iabs (fineRead js q p x - Delta.nearest p.den
      (Delta.raw js (refineQuery q p js y r) false (Delta.scale q y))) ≤ _ at z
    rw [coarseQuery q p js y r hd] at z
    exact z
  | cons s ss ih =>
    rw [ready] at h
    have hd : 0 < s.den := h.1.1.1
    have z := Delta.advance js (refineStep js q s y r) _ _ r h.1 init
    rw [coarseStep js q s y r hd] at z
    exact ih (Delta.update js (fineStep q s) true x)
      (Delta.update js s true y) _ h.2 z

def cache (q : Int) (p : Delta.Run J) :=
  fineRead p.sites q p.query
    (Delta.scan p.sites true (p.steps.map (fineStep q)) (Delta.scale q (p.initial true)))

private theorem zero (js : List J) (z : Delta.Vec J) :
    Delta.within js (Delta.diff z z) 0 := by
  refine ⟨Int.le_refl _,?_⟩
  induction js with
  | nil => exact Int.le_refl _
  | cons j js ih =>
    rw [Delta.dot,show Delta.diff z z j = 0 by simp [Delta.diff],Int.zero_mul,Int.zero_add]
    exact ih

theorem cacheBound (q : Int) (p : Delta.Run J)
    (ok : ready p.sites q p.query p.steps (p.initial true) 0) :
    iabs (cache q p - q*Delta.response p true) ≤
      cacheFee p.sites q p.query p.steps (p.initial true) 0 :=
  cachePath _ _ _ _ _ _ _ ok (zero _ _)


private theorem scaledClip (q : Int) (m : Nat) (x : Int) (hp : 0 < q) :
    Teacher.clamp (q*m).toNat (q*x) = q*Teacher.clamp m x := by
  have nn := Int.mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ (m:Int) by omega)
  have mono (a b : Int) (ok : a ≤ b) :=
    Int.mul_le_mul_of_nonneg_left ok (show 0 ≤ q by omega)
  unfold Teacher.clamp
  rw [show ((q*(m:Int)).toNat:Int) = q*m by omega]
  by_cases l : x < -(m:Int)
  · have p := mono x (-(m:Int)) (by omega)
    rw [Int.mul_neg] at p
    rw [if_pos l,Int.mul_neg]
    split <;> (try split) <;> omega
  by_cases r : (m:Int) < x
  · have p := mono m x (by omega)
    rw [if_neg l,if_pos r]
    split <;> (try split) <;> omega
  have a := mono (-(m:Int)) x (by omega)
  have b := mono x m (by omega)
  rw [Int.mul_neg] at a
  rw [if_neg l,if_neg r]
  split <;> (try split) <;> omega

private theorem scaledRelu (q x : Int) (hp : 0 < q) :
    Program.act true (q*x) = q*Program.act true x := by
  simp only [Program.act,if_true,Controlled.relu]
  by_cases h : x < 0
  · have p := Int.mul_le_mul_of_nonneg_left (show x ≤ 0 by omega) (show 0 ≤ q by omega)
    rw [if_pos h,Int.mul_zero]
    rw [Int.mul_zero] at p
    split <;> omega
  · have p := Int.mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ x by omega)
    rw [if_neg h,if_neg (by omega)]

theorem liftedProduct (q : Int) (a b : Nat) (x y u v r t : Int)
    (hp : 0 < q) (l : iabs (x-q*u) ≤ r) (h : iabs (y-q*v) ≤ t) :
    iabs (Delta.nearest q
      (Teacher.clamp (q*a).toNat x * Teacher.clamp (q*b).toNat y) -
      q*(Teacher.clamp a u * Teacher.clamp b v)) ≤ (a:Int)*t+(b:Int)*r := by
  have left := Int.mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ (a:Int) by omega)
  have right := Int.mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ (b:Int) by omega)
  have p := Teacher.gateBound (q*a).toNat (q*b).toNat _ _ _ _ _ _ l h
  rw [scaledClip _ _ _ hp,scaledClip _ _ _ hp,
    show ((q*(a:Int)).toNat:Int) = q*a by omega,
    show ((q*(b:Int)).toNat:Int) = q*b by omega,
    show ∀ g k : Int, q*g*(q*k) = q*(q*(g*k)) by intros; ac_rfl] at p
  have z := Lattice.cast q _ _ _ ((a:Int)*t+(b:Int)*r) hp p
    (by rw [Int.mul_add,← Int.mul_assoc,← Int.mul_assoc q (b:Int)]; exact Int.le_refl _)
  rw [exactScale _ _ hp] at z
  exact z

def fine (q : Int) : Mixed.Expr J → Int
  | .fixed x => q*x
  | .cache p => cache q p
  | .lookup g u => q*g.ref (Delta.nearest q (fine q u))
  | .cast d _ u => Delta.nearest d (fine q u)
  | .weight k u => k*fine q u
  | .add u v => fine q u + fine q v
  | .product a b u v => Delta.nearest q
      (Teacher.clamp (q*a).toNat (fine q u) * Teacher.clamp (q*b).toNat (fine q v))
  | .relu u => Program.act true (fine q u)

def error (q : Int) : Mixed.Expr J → Int
  | .fixed _ => 0
  | .cache p => cacheFee p.sites q p.query p.steps (p.initial true) 0
  | .lookup g u => iabs q * (g.slope * up (error q u) q)
  | .cast d _ u => castFee q d (error q u)
  | .weight k u => iabs k * error q u
  | .add u v => error q u + error q v
  | .product a b u v => (a:Int)*error q v + (b:Int)*error q u
  | .relu u => error q u

def valid (q : Int) : Mixed.Expr J → Prop
  | .fixed _ => True
  | .cache p => ready p.sites q p.query p.steps (p.initial true) 0
  | .lookup g u => valid q u ∧
      g.lo ≤ Delta.nearest q (fine q u) ∧ Delta.nearest q (fine q u) ≤ g.hi ∧
      g.lo ≤ Mixed.eval true u ∧ Mixed.eval true u ≤ g.hi
  | .cast d _ u => valid q u ∧ 0 < d
  | .weight _ u | .relu u => valid q u
  | .add u v | .product _ _ u v => valid q u ∧ valid q v

def score (q : Int) (e : Mixed.Expr J) := Delta.nearest q (fine q e)
def radius (q : Int) (e : Mixed.Expr J) := up (error q e) q

theorem project (q u v r : Int) (hp : 0 < q) (h : iabs (u-q*v) ≤ r) :
    iabs (Delta.nearest q u-v) ≤ up r q := by
  have p := Lattice.cast q _ _ _ _ hp h (enough _ _ hp)
  rw [exactScale _ _ hp] at p
  exact p

private theorem lookup (g : Lattice.Grid) (x y r : Int)
    (a : g.lo ≤ x) (b : x ≤ g.hi) (c : g.lo ≤ y) (d : y ≤ g.hi)
    (h : iabs (x-y) ≤ r) : iabs (g.ref x-g.ref y) ≤ g.slope*r := by
  have e := (iabs_le_iff _ _).mp h
  by_cases k : y ≤ x
  · have t := Lattice.along g y c (x-y).toNat (by omega)
    rw [show y + ((x-y).toNat:Int) = x by omega] at t
    exact Int.le_trans t (Int.mul_le_mul_of_nonneg_left (by omega) g.nn)
  · have t := Lattice.along g x a (y-x).toNat (by omega)
    rw [show x + ((y-x).toNat:Int) = y by omega] at t
    rw [iabs_sub_comm]
    exact Int.le_trans t (Int.mul_le_mul_of_nonneg_left (by omega) g.nn)

theorem accumulate (q : Int) (e : Mixed.Expr J) (positive : 0 < q) (ok : valid q e) :
    iabs (fine q e - q*Mixed.eval true e) ≤ error q e := by
  induction e with
  | fixed x => simp [fine,Mixed.eval,error,iabs]
  | cache p => exact cacheBound _ _ ok
  | lookup g u ih =>
    rw [valid] at ok
    have p := project _ _ _ _ positive (ih ok.1)
    exact times q _ _ _ (lookup g _ _ _ ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2 p)
  | cast d t u ih =>
    rw [valid] at ok
    exact scaleRound q d _ _ _ ok.2 (ih ok.1)
  | weight k u ih =>
    rw [fine,Mixed.eval,error,show q*(k*Mixed.eval true u) = k*(q*Mixed.eval true u) by ac_rfl]
    exact times k _ _ _ (ih ok)
  | add u v ih ik =>
    rw [valid] at ok
    rw [fine,Mixed.eval,error,Int.mul_add]
    exact Int.le_trans (Program.sumError _ _ _ _) (Int.add_le_add (ih ok.1) (ik ok.2))
  | product a b u v ih ik =>
    rw [valid] at ok
    exact liftedProduct q a b _ _ _ _ _ _ positive (ih ok.1) (ik ok.2)
  | relu u ih =>
    rw [fine,Mixed.eval,error,← scaledRelu q _ positive]
    exact Int.le_trans (Program.nonexpansive true _ _) (ih ok)

theorem propagate (q : Int) (e : Mixed.Expr J) (positive : 0 < q) (ok : valid q e) :
    iabs (score q e - Mixed.eval true e) ≤ radius q e :=
  project _ _ _ _ positive (accumulate _ _ positive ok)

theorem strict (u v a b r t : Int)
    (l : iabs (u-a) ≤ r) (h : iabs (v-b) ≤ t)
    (gap : r+t < a-b) : v < u := by
  have x := (iabs_le_iff _ _).mp l
  have y := (iabs_le_iff _ _).mp h
  omega


/- Each format is specified in fine integer units. fraction counts
   explicit fraction bits, span counts upward normal exponent steps. -/
structure Format where
  minStep : Int
  fraction : Nat
  span : Nat
  flush : Bool

def pitch (normal : Int) (x : Int) : Nat → Int → Int
  | 0, d => d
  | n+1, d =>
      if normal*(2*d) ≤ iabs x then pitch normal x n (2*d) else d

def spacing (f : Format) (x : Int) := pitch (2^f.fraction) x f.span f.minStep
def floorSize (f : Format) := if f.flush then f.minStep * 2^f.fraction else 0
def largest (f : Format) := f.minStep * 2^f.span * (2^(f.fraction+1)-1)

structure Trace where
  value : Int
  cost : Int
  safe : Prop

def rounded (f : Format) (x r : Int) (prior : Prop) : Trace :=
  let d := spacing f x
  let z := store d (floorSize f) (largest f) x
  ⟨z.getD 0, floorSize f + d/2 + r,
    prior ∧ 0 < f.minStep ∧ 0 < d ∧ 0 ≤ floorSize f ∧ z = some (z.getD 0)⟩

private theorem deliver (f : Format) (x r v : Int) (p : Prop)
    (h : (rounded f x r p).safe)
    (bound : p → iabs (x-v) ≤ r) :
    iabs ((rounded f x r p).value - v) ≤ (rounded f x r p).cost := by
  have a := finiteStore (spacing f x) (floorSize f) (largest f) x
    (rounded f x r p).value h.2.2.1 h.2.2.2.1 h.2.2.2.2
  exact distillation_pointwise_triangle _ _ _ _ _ a.2 (bound h.1)

/- Each finite cache column is written at the end of every step. A
   query at that same step reads the pre-write value. Later calls read
   only the stored value; in particular their old-state error includes
   the sum of the local representation budgets. -/
def saved (f : Format) (x : Delta.Vec J) : Delta.Vec J :=
  fun j => (rounded f (x j) 0 True).value

def writes (f : Format) (x : Delta.Vec J) (js : List J) :=
  ∀ j, j ∈ js → (rounded f (x j) 0 True).safe

def storage (f : Format) (x : Delta.Vec J) : List J → Int
  | [] => 0
  | j :: js => (rounded f (x j) 0 True).cost + storage f x js

private theorem squareBound (d r : Int) (ok : iabs d ≤ r) : d*d ≤ r*r := by
  have nn := iabs_nonneg d
  have l := Int.mul_le_mul_of_nonneg_right ok nn
  have h := Int.mul_le_mul_of_nonneg_left ok (show 0 ≤ r by omega)
  have eq : iabs d * iabs d = d*d := by
    unfold iabs
    split
    · rfl
    · exact Int.neg_mul_neg _ _
  rw [eq] at l
  exact Int.le_trans l h

theorem written (f : Format) (x : Delta.Vec J) (js : List J) (ok : writes f x js) :
    Delta.within js (Delta.diff (saved f x) x) (storage f x js) := by
  induction js with
  | nil => exact ⟨Int.le_refl _,Int.le_refl _⟩
  | cons j js ih =>
    have tail := ih (fun i m => ok i (List.mem_cons_of_mem _ m))
    have h : iabs (Delta.diff (saved f x) x j) ≤ (rounded f (x j) 0 True).cost :=
      deliver f (x j) 0 (x j) True (ok j (by simp)) (by simp [iabs])
    have nn := Int.le_trans (iabs_nonneg _) h
    refine ⟨Int.add_nonneg nn tail.1,?_⟩
    rw [Delta.dot,storage]
    have z := Int.add_le_add (squareBound _ _ h) tail.2
    have cross := Int.mul_nonneg nn tail.1
    have rev := Int.mul_nonneg tail.1 nn
    rw [Int.add_mul,Int.mul_add,Int.mul_add]
    omega

theorem carry (f : Format) (x y : Delta.Vec J) (js : List J) (r : Int)
    (ok : writes f x js) (old : Delta.within js (Delta.diff x y) r) :
    Delta.within js (Delta.diff (saved f x) y) (r + storage f x js) := by
  have localFee := written f x js ok
  have cross := (iabs_le_iff _ _).mp (Delta.pairing js old localFee)
  have eq : Delta.diff (saved f x) y =
      Delta.mix 1 (-1) (Delta.diff x y) (Delta.diff (saved f x) x) := by
    funext i
    simp only [Delta.mix,Delta.diff,Int.one_mul,Int.neg_mul]
    omega
  refine ⟨Int.add_nonneg old.1 localFee.1,?_⟩
  rw [eq,Delta.energy]
  have a := old.2
  have b := localFee.2
  have ident (u v w : Int) :
      1*1*u - 2*1*(-1)*v + (-1)*(-1)*w = u + v + v + w := by grind
  rw [ident,Int.add_mul,Int.mul_add,Int.mul_add,Int.mul_comm (storage f x js) r]
  omega

def nextValue (f : Format) (x : Delta.Vec J) (ss : List (Delta.Step J)) :=
  if ss.isEmpty then x else saved f x

def nextCost (f : Format) (x : Delta.Vec J) (js : List J) (r : Int)
    (ss : List (Delta.Step J)) :=
  if ss.isEmpty then r else r + storage f x js

private theorem nextBound (f : Format) (x y : Delta.Vec J) (js : List J) (r : Int)
    (ss : List (Delta.Step J))
    (ok : writes f x js) (old : Delta.within js (Delta.diff x y) r) :
    Delta.within js (Delta.diff (nextValue f x ss) y) (nextCost f x js r ss) := by
  cases ss with
  | nil => exact old
  | cons _ _ => exact carry _ _ _ _ _ ok old

def runStored (f : Format) (js : List J) (q : Int) (p : Delta.Query J) :
    List (Delta.Step J) → Delta.Vec J → Delta.Vec J → Int → Trace
  | [], x, y, r =>
    let c := refineQuery q p js y r
    ⟨fineRead js q p x,c.error,Delta.ready js c (Delta.scale q y) r⟩
  | s :: ss, x, y, r =>
    let c := refineStep js q s y r
    let u := Delta.update js (fineStep q s) true x
    let z := runStored f js q p ss (nextValue f u ss)
      (Delta.update js s true y) (nextCost f u js c.radius ss)
    ⟨z.value,z.cost,(Delta.valid js c (Delta.scale q y) r ∧ writes f u js) ∧ z.safe⟩

theorem storedPath (f : Format) (js : List J) (q : Int) (p : Delta.Query J)
    (steps : List (Delta.Step J)) (x y : Delta.Vec J) (r : Int)
    (h : (runStored f js q p steps x y r).safe)
    (init : Delta.within js (Delta.diff x (Delta.scale q y)) r) :
    iabs ((runStored f js q p steps x y r).value -
      q * Delta.nearest p.den (Delta.raw js p true (Delta.scan js true steps y))) ≤
      (runStored f js q p steps x y r).cost := by
  induction steps generalizing x y r with
  | nil =>
    have check : Delta.ready js (refineQuery q p js y r) (Delta.scale q y) r := h
    have z := Delta.readout js (refineQuery q p js y r) _ _ r check init
    have hd : 0 < p.den := check.1
    change iabs (fineRead js q p x - Delta.nearest p.den
      (Delta.raw js (refineQuery q p js y r) false (Delta.scale q y))) ≤ _ at z
    rw [coarseQuery q p js y r hd] at z
    exact z
  | cons s ss ih =>
    rw [runStored] at h
    have check : Delta.valid js (refineStep js q s y r) (Delta.scale q y) r := h.1.1
    have hd : 0 < s.den := check.1.1
    have z := Delta.advance js _ _ _ _ check init
    rw [coarseStep js q s y r hd] at z
    let u := Delta.update js (fineStep q s) true x
    let v := Delta.update js s true y
    let b := (refineStep js q s y r).radius
    have step := nextBound f u (Delta.scale q v) js b ss h.1.2 z
    exact ih (nextValue f u ss) v (nextCost f u js b ss) h.2 step

def cacheStored (q : Int) (f : Format) (p : Delta.Run J) :=
  runStored f p.sites q p.query p.steps (Delta.scale q (p.initial true)) (p.initial true) 0

theorem writeBound (q : Int) (f : Format) (p : Delta.Run J) (h : (cacheStored q f p).safe) :
    iabs ((cacheStored q f p).value - q*Delta.response p true) ≤ (cacheStored q f p).cost :=
  storedPath f p.sites q p.query p.steps (Delta.scale q (p.initial true)) (p.initial true) 0 h (zero _ _)

def simulate (q : Int) (f : Format) : Mixed.Expr J → Trace
  | .fixed x => rounded f (q*x) 0 True
  | .cache p =>
    let t := cacheStored q f p
    rounded f t.value t.cost t.safe
  | .lookup g u =>
    let a := simulate q f u
    let k := Delta.nearest q a.value
    rounded f (q*g.ref k) (iabs q * (g.slope * up a.cost q))
      (a.safe ∧ g.lo ≤ k ∧ k ≤ g.hi ∧ g.lo ≤ Mixed.eval true u ∧ Mixed.eval true u ≤ g.hi)
  | .cast d _ u =>
    let a := simulate q f u
    rounded f (Delta.nearest d a.value) (castFee q d a.cost) (a.safe ∧ 0 < d)
  | .weight k u =>
    let a := simulate q f u
    rounded f (k*a.value) (iabs k*a.cost) a.safe
  | .add u v =>
    let a := simulate q f u
    let b := simulate q f v
    rounded f (a.value+b.value) (a.cost+b.cost) (a.safe ∧ b.safe)
  | .product m n u v =>
    let a := simulate q f u
    let b := simulate q f v
    let z := Delta.nearest q (Teacher.clamp (q*m).toNat a.value * Teacher.clamp (q*n).toNat b.value)
    rounded f z ((m:Int)*b.cost + (n:Int)*a.cost) (a.safe ∧ b.safe)
  | .relu u =>
    let a := simulate q f u
    rounded f (Program.act true a.value) a.cost a.safe

def prepared (q : Int) (f : Format) (e : Mixed.Expr J) := (simulate q f e).safe
def fscore (q : Int) (f : Format) (e : Mixed.Expr J) := Delta.nearest q (simulate q f e).value
def fradius (q : Int) (f : Format) (e : Mixed.Expr J) := up (simulate q f e).cost q

theorem floatInside (q : Int) (e : Mixed.Expr J) (fmt : Format)
    (hp : 0 < q) (ok : (simulate q fmt e).safe) :
    iabs ((simulate q fmt e).value - q * Mixed.eval true e) ≤ (simulate q fmt e).cost := by
  induction e with
  | fixed x =>
    rw [simulate] at ok ⊢
    apply deliver _ _ _ _ _ ok
    intro _
    simp [Mixed.eval,iabs]
  | cache p =>
    rw [simulate] at ok ⊢
    apply deliver _ _ _ _ _ ok
    exact fun h => writeBound q fmt p h
  | lookup g u ih =>
    rw [simulate] at ok ⊢
    apply deliver _ _ _ _ _ ok
    intro h
    have a := project _ _ _ _ hp (ih h.1)
    exact times q _ _ _ (lookup g _ _ _ h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 a)
  | cast d t u ih =>
    rw [simulate] at ok ⊢
    apply deliver _ _ _ _ _ ok
    intro h
    exact scaleRound q d _ _ _ h.2 (ih h.1)
  | weight k u ih =>
    rw [simulate] at ok ⊢
    apply deliver _ _ _ _ _ ok
    intro h
    rw [Mixed.eval,show q*(k*Mixed.eval true u) = k*(q*Mixed.eval true u) by ac_rfl]
    exact times k _ _ _ (ih h)
  | add u v ih ik =>
    rw [simulate] at ok ⊢
    apply deliver _ _ _ _ _ ok
    intro h
    rw [Mixed.eval,Int.mul_add]
    exact Int.le_trans (Program.sumError _ _ _ _) (Int.add_le_add (ih h.1) (ik h.2))
  | product a b u v ih ik =>
    rw [simulate] at ok ⊢
    apply deliver _ _ _ _ _ ok
    intro h
    exact liftedProduct q a b _ _ _ _ _ _ hp (ih h.1) (ik h.2)
  | relu u ih =>
    rw [simulate] at ok ⊢
    apply deliver _ _ _ _ _ ok
    intro h
    rw [Mixed.eval,← scaledRelu q _ hp]
    exact Int.le_trans (Program.nonexpansive true _ _) (ih h)

theorem floatBound (q : Int) (e : Mixed.Expr J) (fmt : Format)
    (hp : 0 < q) (ok : prepared q fmt e) :
    iabs (fscore q fmt e - Mixed.eval true e) ≤ fradius q fmt e :=
  project _ _ _ _ hp (floatInside _ _ _ hp ok)


/-- A nonempty stable softmax row has one unmasked anchor. Omitted
    coordinates are not evaluated. Both sides use the same support. -/
structure Weights where
  seen : Bool
  left : Int
  right : Int
  fee : Int

def mass (anchor : Int) (b : Bool) : List Weights → Int
  | [] => anchor
  | t :: ts => if t.seen then
      (if b then t.left else t.right) + mass anchor b ts
    else mass anchor b ts

def total : List Weights → Int
  | [] => 0
  | t :: ts => if t.seen then t.fee + total ts else total ts

def nonnegative : List Weights → Prop
  | [] => True
  | t :: ts => (t.seen = true →
      0 ≤ t.left ∧ 0 ≤ t.right ∧ iabs (t.left-t.right) ≤ t.fee) ∧ nonnegative ts

theorem supported (a : Int) (ts : List Weights) (ok : nonnegative ts) :
    a ≤ mass a true ts ∧ a ≤ mass a false ts ∧
    iabs (mass a true ts - mass a false ts) ≤ total ts := by
  induction ts with
  | nil => simp [mass,total,iabs]
  | cons t ts ih =>
    rw [nonnegative] at ok
    obtain ⟨l,h,d⟩ := ih ok.2
    cases mask : t.seen with
    | false => simpa only [mass,total,mask,Bool.false_eq_true,if_false] using And.intro l (And.intro h d)
    | true =>
      obtain ⟨lo,hi,k⟩ := ok.1 mask
      simp only [mass,total,mask,Bool.false_eq_true,if_false,if_true]
      exact ⟨by omega,by omega,Int.le_trans (Program.sumError _ _ _ _) (Int.add_le_add k d)⟩

theorem softComponent (a u v r : Int) (ts : List Weights)
    (pos : 0 < a) (ok : nonnegative ts) (num : iabs (u-v) ≤ r) :
    let b := mass a true ts
    let c := mass a false ts
    iabs (Delta.nearest b u - Delta.nearest c v) ≤
      up (b/2+r+c/2+iabs (Delta.nearest c v)*total ts) a := by
  obtain ⟨lo,hi,k⟩ := supported a ts ok
  exact ratio _ _ _ _ _ _ _ pos lo hi num k

-- Check an integer square-root bracket by two products, without
-- attributing correct rounding to a library reciprocal square root.
def bracket (u a : Int) := 0 ≤ a ∧ a*a ≤ u ∧ u < (a+1)*(a+1)

theorem denominator (u a d : Int) (floorVal : d*d ≤ u) (ok : bracket u a) : d ≤ a := by
  obtain ⟨nn,_,hi⟩ := ok
  by_cases le : d ≤ a
  · exact le
  have lo : a+1 ≤ d := by omega
  have l := Int.mul_le_mul_of_nonneg_right lo (show 0 ≤ a+1 by omega)
  have r := Int.mul_le_mul_of_nonneg_left lo (show 0 ≤ d by omega)
  omega

private theorem slack (u a : Int) (ok : bracket u a) : iabs (a*a-u) ≤ 2*a := by
  obtain ⟨_,l,h⟩ := ok
  rw [Int.add_mul,Int.one_mul,Int.mul_add,Int.mul_one] at h
  apply (iabs_le_iff _ _).mpr
  omega

theorem rootChange (u v a b d r : Int) (pos : 0 < d)
    (flo : d*d ≤ u) (fhi : d*d ≤ v) (qa : bracket u a) (qb : bracket v b)
    (diff : iabs (u-v) ≤ r) :
    iabs (a-b) ≤ up (2*a+r+2*b) (2*d) := by
  have l := denominator _ _ _ flo qa
  have h := denominator _ _ _ fhi qb
  have z := slack v b qb
  rw [iabs_sub_comm] at z
  have t := distillation_pointwise_triangle _ _ _ _ _
    (distillation_pointwise_triangle _ _ _ _ _ (slack u a qa) diff) z
  rw [show a*a-b*b = (a+b)*(a-b) by grind,iabs_mul,
    show iabs (a+b) = a+b by unfold iabs; split <;> omega] at t
  apply divideOut _ (2*d) _ (by omega)
  rw [iabs_mul,show iabs (2*d) = 2*d by unfold iabs; split <;> omega]
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_right
    (show 2*d ≤ a+b by omega) (iabs_nonneg _)) t

end Interval
