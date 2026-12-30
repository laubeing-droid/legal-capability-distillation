import Delta

namespace Lattice
open LegalAnonymizer.Spec.DistillationBound
variable {J : Type}

/- Unary kernels on a bounded fixed-point grid. Adjacent differences of
   the reference kernel and same-input defects of the replacement are
   local, finite checks; neither check compares the two pipeline outputs. -/
structure Grid where
  lo : Int
  hi : Int
  ref : Int → Int
  approx : Int → Int
  slope : Int
  localError : Int
  nn : 0 ≤ slope
  edge : ∀ i, lo ≤ i → i < hi → iabs (ref (i+1) - ref i) ≤ slope
  same : ∀ i, lo ≤ i → i ≤ hi → iabs (ref i - approx i) ≤ localError

theorem along (g : Grid) (i : Int) (a : g.lo ≤ i) (n : Nat)
    (b : i + (n : Int) ≤ g.hi) :
    iabs (g.ref (i + (n : Int)) - g.ref i) ≤ g.slope * (n : Int) := by
  induction n with
  | zero => simp [iabs]
  | succ k ih =>
    have h := ih (by omega)
    have e := g.edge (i + (k : Int)) (by omega) (by omega)
    have t := iabs_triangle (g.ref (i + (k : Int) + 1)) (g.ref (i + (k : Int))) (g.ref i)
    rw [show ((k+1 : Nat) : Int) = (k : Int) + 1 by omega,
        ← Int.add_assoc,Int.mul_add,Int.mul_one]
    omega

theorem transfer (g : Grid) {u v r : Int} (a : g.lo ≤ u) (b : u ≤ g.hi)
    (c : g.lo ≤ v) (d : v ≤ g.hi) (near : iabs (u-v) ≤ r) :
    iabs (g.ref u - g.approx v) ≤ g.slope*r + g.localError := by
  have diff := (iabs_le_iff _ _).mp near
  have z : iabs (g.ref u - g.ref v) ≤ g.slope*r := by
    by_cases h : v ≤ u
    · have t := along g v c (u-v).toNat (by omega)
      rw [show v + ((u-v).toNat : Int) = u by omega] at t
      exact Int.le_trans t (Int.mul_le_mul_of_nonneg_left (by omega) g.nn)
    · have t := along g u a (v-u).toNat (by omega)
      rw [show u + ((v-u).toNat : Int) = v by omega] at t
      rw [iabs_sub_comm]
      exact Int.le_trans t (Int.mul_le_mul_of_nonneg_left (by omega) g.nn)
  exact distillation_pointwise_triangle _ _ _ _ _ z (g.same v c d)

/-- Shared-scale cast with arbitrary positive denominator. The proposed
    integer radius can be ceil(r/d); no charge when the inputs coincide. -/
theorem cast (d u v r t : Int) (hd : 0 < d) (hr : iabs (u-v) ≤ r)
    (ht : r ≤ d*t) :
    iabs (Delta.nearest d u - Delta.nearest d v) ≤ t := by
  have g := (iabs_le_iff _ _).mp (Delta.roundGap d u v hd)
  have h := (iabs_le_iff _ _).mp hr
  apply (iabs_le_iff _ _).mpr
  let z := Delta.nearest d u - Delta.nearest d v
  have high : z ≤ t := by
    by_cases p : z ≤ t
    · exact p
    · have k := Int.mul_le_mul_of_nonneg_left (show t+1 ≤ z by omega)
        (show 0 ≤ d by omega)
      rw [Int.mul_add,Int.mul_one] at k
      unfold z at *
      omega
  have low : -t ≤ z := by
    by_cases p : -t ≤ z
    · exact p
    · have k := Int.mul_le_mul_of_nonneg_left (show z+1 ≤ -t by omega)
        (show 0 ≤ d by omega)
      rw [Int.mul_add,Int.mul_one,Int.mul_neg] at k
      unfold z at *
      omega
  unfold z at *
  omega

/-- Scalar projections of two expression traces, in matching units.
    A certificate is built from the leaves, not a post-hoc score test. -/
inductive Link (J : Type) : Int → Int → Int → Prop where
  | literal (x : Int) : Link J x x 0
  | cache (run : Delta.Run J) : Delta.admitted run →
      Link J (Delta.response run true) (Delta.response run false) run.query.error
  | unary (g : Grid) {u v r} : Link J u v r →
      g.lo ≤ u → u ≤ g.hi → g.lo ≤ v → v ≤ g.hi →
      Link J (g.ref u) (g.approx v) (g.slope*r + g.localError)
  | scale (d : Int) {u v r t} : Link J u v r → 0 < d → r ≤ d*t →
      Link J (Delta.nearest d u) (Delta.nearest d v) t
  | weight (w : Int) {u v r} : Link J u v r → Link J (w*u) (w*v) (iabs w * r)
  | add {u v x y r t} : Link J u v r → Link J x y t → Link J (u+x) (v+y) (r+t)
  | product {u v x y r t} (a b : Nat) : Link J u v r → Link J x y t →
      Link J (Teacher.clamp a u * Teacher.clamp b x)
        (Teacher.clamp a v * Teacher.clamp b y) ((a : Int)*t+(b : Int)*r)
  | activate {u v r} (flag : Bool) : Link J u v r →
      Link J (Program.act flag u) (Program.act flag v) r

theorem sound {u v r : Int} (cert : Link J u v r) : iabs (u-v) ≤ r := by
  induction cert with
  | literal x => simp [iabs]
  | cache run h => exact Delta.rollout run h
  | unary g _ a b c d ih => exact transfer g a b c d ih
  | scale d _ hd ht ih => exact cast d _ _ _ _ hd ih ht
  | weight w _ ih =>
    rw [← Int.mul_sub,iabs_mul]
    exact Int.mul_le_mul_of_nonneg_left ih (iabs_nonneg _)
  | add _ _ left right =>
    exact Int.le_trans (Program.sumError _ _ _ _) (Int.add_le_add left right)
  | product a b _ _ left right => exact Teacher.gateBound a b _ _ _ _ _ _ left right
  | activate flag _ ih => exact Int.le_trans (Program.nonexpansive flag _ _) ih

end Lattice
