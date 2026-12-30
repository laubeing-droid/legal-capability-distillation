import Requests

namespace Pairwise
open LegalAnonymizer.Spec.DistillationBound

-- Signed difference from the paired reference, in fine units.
structure Band where
  lo : Int
  hi : Int

def Holds (b : Band) (x : Int) := b.lo ≤ x ∧ x ≤ b.hi
def size (b : Band) := max (-b.lo) b.hi
def sym (r : Int) : Band := ⟨-r,r⟩
def plus (a b : Band) : Band := ⟨a.lo+b.lo,a.hi+b.hi⟩
def times (k : Int) (b : Band) : Band :=
  if 0 ≤ k then ⟨k*b.lo,k*b.hi⟩ else ⟨k*b.hi,k*b.lo⟩

private theorem mul (k : Int) {b : Band} {x : Int} (h : Holds b x) :
    Holds (times k b) (k*x) := by
  unfold times
  split
  · next nn => exact ⟨Int.mul_le_mul_of_nonneg_left h.1 nn,Int.mul_le_mul_of_nonneg_left h.2 nn⟩
  · next neg =>
    have a := Int.mul_le_mul_of_nonneg_left h.1 (show 0 ≤ -k by omega)
    have z := Int.mul_le_mul_of_nonneg_left h.2 (show 0 ≤ -k by omega)
    rw [Int.neg_mul,Int.neg_mul] at a z
    exact ⟨by dsimp; omega,by dsimp; omega⟩

private theorem sum {a b : Band} {x y : Int} (p : Holds a x) (q : Holds b y) :
    Holds (plus a b) (x+y) :=
  ⟨Int.add_le_add p.1 q.1,Int.add_le_add p.2 q.2⟩

-- A monotone scalar map is applied to the two shifted endpoints.
-- The reference output need not be the image of the reference input.
def lift (g : Int → Int) (x y : Int) (b : Band) : Band :=
  ⟨g (x+b.lo)-y,g (x+b.hi)-y⟩

private theorem mapped (g : Int → Int) (mono : ∀ x y, x ≤ y → g x ≤ g y)
    (x y : Int) {b : Band} {z : Int} (h : Holds b (z-x)) :
    Holds (lift g x y b) (g z-y) := by
  unfold Holds at h
  have l := mono (x+b.lo) z (by omega)
  have u := mono z (x+b.hi) (by omega)
  dsimp [Holds,lift]
  omega

private theorem rect (x y : Int) (h : x ≤ y) :
    Program.act true x ≤ Program.act true y := by
  simp only [Program.act,if_true,Controlled.relu]
  split <;> split <;> omega

private theorem clip (a : Nat) (x y : Int) (h : x ≤ y) :
    Teacher.clamp a x ≤ Teacher.clamp a y := by
  unfold Teacher.clamp
  split <;> split <;> (try split) <;> (try split) <;> omega

private theorem monotone (d : Int) (hd : 0 < d) (x y : Int) (h : x ≤ y) :
    Delta.nearest d x ≤ Delta.nearest d y := by
  have a := (iabs_le_iff _ _).mp (Delta.roundGap d x y hd)
  by_cases b : Delta.nearest d x ≤ Delta.nearest d y
  · exact b
  have p := Int.mul_le_mul_of_nonneg_left
    (show 1 ≤ Delta.nearest d x - Delta.nearest d y by omega) (show 0 ≤ d by omega)
  rw [Int.mul_one] at p
  omega

-- Differential affine rule, also used when the second argument is
-- the observed factor of a cross-position multiplication.
def cross (x v : Int) (a b : Band) := plus (times v a) (times x b)

theorem bilinear (x y u v : Int) (a b : Band) (l : Holds a (u-x)) (r : Holds b (v-y)) :
    Holds (cross x v a b) (u*v-x*y) := by
  have h := sum (mul v l) (mul x r)
  rw [Int.mul_sub,Int.mul_sub,Int.mul_comm v u,Int.mul_comm v x] at h
  rw [show u*v-x*y = v*u-v*x+(x*v-x*y) by rw [Int.mul_comm v u,Int.mul_comm v x]; omega]
  rw [Int.mul_comm v u,Int.mul_comm v x]
  exact h

-- Signed storage residual at the actual write, including flush and ties.
-- The caller must separately check every write's success.
def post (f : Interval.Format) (v : Int) (b : Band) :=
  let e := (Interval.rounded f v 0 True).value-v
  plus b ⟨e,e⟩

private theorem saved (f : Interval.Format) (v r : Int) (p : Prop) (y : Int) (b : Band)
    (ok : Holds b (v-y)) :
    Holds (post f v b) ((Interval.rounded f v r p).value-y) := by
  change Holds (post f v b) ((Interval.rounded f v 0 True).value-y)
  dsimp [post,Holds,plus] at *
  omega

def product (q : Int) (a b : Nat) (x y v : Int) (l r : Band) :=
  let s := Teacher.clamp a x
  let t := Teacher.clamp b y
  let left := lift (Teacher.clamp (q*a).toNat) (q*x) (q*s) l
  let right := lift (Teacher.clamp (q*b).toNat) (q*y) (q*t) r
  let z := cross (q*s) (Teacher.clamp (q*b).toNat v) left right
  lift (Delta.nearest q) (q*s*(q*t)) (q*(s*t)) z

theorem gate (q : Int) (hp : 0 < q) (a b : Nat) (x y u v : Int) (l r : Band)
    (p : Holds l (u-q*x)) (h : Holds r (v-q*y)) :
    Holds (product q a b x y v l r)
      (Delta.nearest q (Teacher.clamp (q*a).toNat u * Teacher.clamp (q*b).toNat v) -
        q*(Teacher.clamp a x * Teacher.clamp b y)) := by
  have i := mapped _ (clip (q*a).toNat) _ (q*Teacher.clamp a x) p
  have j := mapped _ (clip (q*b).toNat) _ (q*Teacher.clamp b y) h
  exact mapped _ (monotone q hp) _ _ (bilinear _ _ _ _ _ _ i j)

variable {J : Type}
def fine (q : Int) (f : Interval.Format) (e : Mixed.Expr J) := (Interval.simulate q f e).value

def band (q : Int) (f : Interval.Format) : Mixed.Expr J → Band
  | .fixed x => post f (q*x) ⟨0,0⟩
  | .cache p => sym (Interval.simulate q f (.cache p)).cost
  | .lookup g u => sym (Interval.simulate q f (.lookup g u)).cost
  | .weight k u => post f (k*fine q f u) (times k (band q f u))
  | .add u v => post f (fine q f u+fine q f v) (plus (band q f u) (band q f v))
  | .relu u => post f (Program.act true (fine q f u))
      (lift (Program.act true) (q*Mixed.eval true u)
        (q*Program.act true (Mixed.eval true u)) (band q f u))
  | .cast d _ u => post f (Delta.nearest d (fine q f u))
      (lift (Delta.nearest d) (q*Mixed.eval true u)
        (q*Delta.nearest d (Mixed.eval true u)) (band q f u))
  | .product a b u v =>
      post f (Delta.nearest q
        (Teacher.clamp (q*a).toNat (fine q f u)*Teacher.clamp (q*b).toNat (fine q f v)))
        (product q a b (Mixed.eval true u) (Mixed.eval true v) (fine q f v)
          (band q f u) (band q f v))

theorem propagate (q : Int) (f : Interval.Format) (e : Mixed.Expr J)
    (hp : 0 < q) (ok : (Interval.simulate q f e).safe) :
    Holds (band q f e) ((Interval.simulate q f e).value-q*Mixed.eval true e) := by
  induction e with
  | fixed x =>
    rw [band,Interval.simulate,Mixed.eval]
    apply saved
    simp [Holds]
  | cache p => exact (iabs_le_iff _ _).mp (Interval.floatInside q _ f hp ok)
  | lookup g u ih => exact (iabs_le_iff _ _).mp (Interval.floatInside q _ f hp ok)
  | weight k u ih =>
    rw [Interval.simulate] at ok ⊢
    rw [band,Mixed.eval]
    apply saved
    rw [show q*(k*Mixed.eval true u) = k*(q*Mixed.eval true u) by ac_rfl,← Int.mul_sub]
    exact mul _ (ih ok.1)
  | add u v ih ik =>
    rw [Interval.simulate] at ok ⊢
    rw [band,Mixed.eval]
    apply saved
    rw [Int.mul_add]
    have h := sum (ih ok.1.1) (ik ok.1.2)
    simp only [Holds,plus,fine] at h ⊢
    omega
  | relu u ih =>
    rw [Interval.simulate] at ok ⊢
    rw [band,Mixed.eval]
    apply saved
    exact mapped _ rect _ _ (ih ok.1)
  | cast d t u ih =>
    rw [Interval.simulate] at ok ⊢
    rw [band,Mixed.eval]
    apply saved
    exact mapped _ (monotone d ok.1.2) _ _ (ih ok.1.1)
  | product a b u v ih ik =>
    rw [Interval.simulate] at ok ⊢
    rw [band,Mixed.eval]
    apply saved
    exact gate _ hp _ _ _ _ _ _ _ _ (ih ok.1.1) (ik ok.1.2)

def paired (q : Int) (f : Interval.Format) (e : Mixed.Expr J) :=
  Interval.up (size (band q f e)) q

def cap (q : Int) (f : Interval.Format) (e : Mixed.Expr J) :=
  min (Interval.fradius q f e) (paired q f e)

theorem improve (q : Int) (f : Interval.Format) (e : Mixed.Expr J) :
    cap q f e ≤ Interval.fradius q f e := by
  unfold cap
  omega

theorem bounded (q : Int) (f : Interval.Format) (e : Mixed.Expr J)
    (hp : 0 < q) (ok : Interval.prepared q f e) :
    iabs (Interval.fscore q f e - Mixed.eval true e) ≤ cap q f e := by
  have h := propagate q f e hp ok
  have l := Interval.floatBound q e f hp ok
  have a : iabs ((Interval.simulate q f e).value-q*Mixed.eval true e) ≤ size (band q f e) := by
    apply (iabs_le_iff _ _).mpr
    unfold Holds at h
    unfold size
    omega
  have b : iabs (Interval.fscore q f e - Mixed.eval true e) ≤ paired q f e :=
    Interval.project _ _ _ _ hp a
  unfold cap
  omega

def projected (q : Int) (f : Interval.Format) (e : Mixed.Expr J) :=
  lift (Delta.nearest q) (q*Mixed.eval true e) (Mixed.eval true e) (band q f e)

theorem signedOutput (q : Int) (f : Interval.Format) (e : Mixed.Expr J)
    (hp : 0 < q) (ok : Interval.prepared q f e) :
    Holds (projected q f e) (Interval.fscore q f e - Mixed.eval true e) :=
  mapped _ (monotone q hp) _ _ (propagate q f e hp ok)

variable {src : Origin.Image} (d : Bridge.Rig src J) (z : Clocked.Input src)

def window (i : Clocked.Reg src) := projected d.scale d.format (Bridge.expr d z i)

theorem winner (i j : Clocked.Reg src) (hp : 0 < d.scale)
    (a : Interval.prepared d.scale d.format (Bridge.expr d z i))
    (b : Interval.prepared d.scale d.format (Bridge.expr d z j))
    (gap : (window d z j).hi - (window d z i).lo < Bridge.ideal d z i - Bridge.ideal d z j) :
    Bridge.score d z j < Bridge.score d z i := by
  have l : Holds (window d z i) (Bridge.score d z i - Bridge.ideal d z i) :=
    signedOutput _ _ _ hp a
  have u : Holds (window d z j) (Bridge.score d z j - Bridge.ideal d z j) :=
    signedOutput _ _ _ hp b
  unfold Holds at l u
  omega

def check (heads : List (Clocked.Reg src)) (B : Int) :=
  heads.all fun i => decide (cap d.scale d.format (Bridge.expr d z i) ≤ B)

theorem every (heads : List (Clocked.Reg src)) (B : Int)
    (hp : 0 < d.scale) (safe : ∀ i ∈ heads, Interval.prepared d.scale d.format (Bridge.expr d z i))
    (passed : check d z heads B = true) (i : Clocked.Reg src) (mem : i ∈ heads) :
    iabs (Bridge.score d z i - Bridge.ideal d z i) ≤ B := by
  have price : cap d.scale d.format (Bridge.expr d z i) ≤ B :=
    of_decide_eq_true (List.all_eq_true.mp passed i mem)
  exact Int.le_trans (bounded _ _ _ hp (safe i mem)) price

-- Strict improvement on an exact pair of opposite half-grid writes.
theorem cancellation :
    let e : Mixed.Expr Unit := .add (.fixed 1) (.fixed (-1))
    let f : Interval.Format := ⟨2,4,0,false⟩
    cap 1 f e = 0 ∧ Interval.fradius 1 f e = 3 := by
  exact ⟨rfl,rfl⟩

end Pairwise
