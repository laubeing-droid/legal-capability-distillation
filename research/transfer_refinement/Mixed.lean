import Cover

namespace Mixed
open LegalAnonymizer.Spec.DistillationBound
open Flow Fast SystemProof EndToEnd Evolution
variable {J I X Z O K : Type} [DecidableEq I]

/-- A paired arithmetic trace. The differing projections of each cache
    are computed recursively; they are not free scalar inputs. -/
inductive Expr (J : Type) where
  | fixed (x : Int)
  | cache (r : Delta.Run J)
  | lookup (g : Lattice.Grid) (u : Expr J)
  | cast (d t : Int) (u : Expr J)
  | weight (k : Int) (u : Expr J)
  | add (u v : Expr J)
  | product (a b : Nat) (u v : Expr J)
  | relu (u : Expr J)

def eval (side : Bool) : Expr J → Int
  | .fixed x => x
  | .cache r => Delta.response r side
  | .lookup g u => (if side then g.ref else g.approx) (eval side u)
  | .cast d _ u => Delta.nearest d (eval side u)
  | .weight k u => k * eval side u
  | .add u v => eval side u + eval side v
  | .product a b u v => Teacher.clamp a (eval side u) * Teacher.clamp b (eval side v)
  | .relu u => Program.act true (eval side u)

def radius : Expr J → Int
  | .fixed _ => 0
  | .cache r => r.query.error
  | .lookup g u => g.slope * radius u + g.localError
  | .cast _ t _ => t
  | .weight k u => iabs k * radius u
  | .add u v => radius u + radius v
  | .product a b u v => (a : Int)*radius v + (b : Int)*radius u
  | .relu u => radius u

def ok : Expr J → Prop
  | .fixed _ => True
  | .cache r => Delta.admitted r
  | .lookup g u => ok u ∧ g.lo ≤ eval true u ∧ eval true u ≤ g.hi ∧
      g.lo ≤ eval false u ∧ eval false u ≤ g.hi
  | .cast d t u => ok u ∧ 0 < d ∧ radius u ≤ d*t
  | .weight _ u => ok u
  | .add u v => ok u ∧ ok v
  | .product _ _ u v => ok u ∧ ok v
  | .relu u => ok u

theorem derive (e : Expr J) (h : ok e) :
    Lattice.Link J (eval true e) (eval false e) (radius e) := by
  induction e with
  | fixed x => exact .literal x
  | cache r => exact .cache r h
  | lookup g u ih =>
    rw [ok] at h
    exact .unary g (ih h.1) h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  | cast d t u ih =>
    rw [ok] at h
    exact .scale d (ih h.1) h.2.1 h.2.2
  | weight k u ih => exact .weight k (ih h)
  | add u v ih ik =>
    rw [ok] at h
    exact .add (ih h.1) (ik h.2)
  | product a b u v ih ik =>
    rw [ok] at h
    exact .product a b (ih h.1) (ik h.2)
  | relu u ih => exact .activate true (ih h)

variable (p : Subject X Z I O K) (g : Z → I → Expr J)

/- Equality on the surrogate side is a wiring check. It never involves
   the original mixed score or the recovered deployment. -/
structure Alignment (A : Int) : Prop where
  matchProxy : ∀ z i, eval false (g z i) = Teacher.truth (src p) z i
  localTests : ∀ z i, ok (g z i)
  allowance : ∀ z i, radius (g z i) ≤ A
  nonneg : 0 ≤ A

def reference (x : X) (i : I) := eval true (g (p.base.raw x) i)

theorem transfer {A : Int} (h : Alignment p g A) (a : Trial X I) (x : X) (i : I) :
    iabs (reference p g x i - teacher (job p a) x i) ≤ A := by
  have cert := Lattice.sound (derive _ (h.localTests (p.base.raw x) i))
  rw [h.matchProxy] at cert
  exact Int.le_trans cert (h.allowance _ _)

/-- This counterfactual rival is evaluated at the actual visited states,
    without changing the response history of the deployed program. -/
def regret (a : Trial X I) (b : Rival X I) : (X → Prop) → X → History I O X → Int
  | _, _, [] => 0
  | s, x, (i,o,y)::t =>
      (reference p g x (b s x i) - reference p g x i) +
      regret a b (Flow.next (job p a) s i o) y t

theorem accumulate {A : Int} (h : Alignment p g A) (a : Trial X I)
    (b : Rival X I) (s : X → Prop) (x : X) (t : History I O X) :
    regret p g a b s x t ≤ gap (job p a) b s x t + (t.length : Int)*(A+A) := by
  induction t generalizing s x with
  | nil => simp [regret,gap]
  | cons entry t ih =>
    obtain ⟨i,o,y⟩ := entry
    have l := (iabs_le_iff _ _).mp (transfer p g h a x (b s x i))
    have r := (iabs_le_iff _ _).mp (transfer p g h a x i)
    have tail := ih (Flow.next (job p a) s i o) y
    rw [regret,gap,List.length_cons,
      show ((t.length + 1 : Nat) : Int) = (t.length : Int)+1 by omega,
      Int.add_mul,Int.one_mul]
    omega

theorem trajectory {A : Int} (h : Alignment p g A) (a : Trial X I)
    {cap n : Nat} {err : Int} {s x t d z}
    (run : Report (job p a) cap err n s x t d z)
    (b : Rival X I) (valid : allowedRival (job p a) b) :
    regret p g a b s x t ≤ (n : Int) * ((err+err) + (A+A)) := by
  have len := run.length
  have budget := Int.mul_le_mul_of_nonneg_right
    (show (t.length : Int) ≤ (n : Int) by omega) (Int.add_nonneg h.nonneg h.nonneg)
  rw [Int.mul_add]
  exact Int.le_trans (accumulate p g h a b s x t) (Int.add_le_add (run.regret b valid) budget)

theorem point {A : Int} (h : Alignment p g A) (a : Trial X I)
    (law : Inputs (job p a)) {s : X → Prop} (hs : Reach (job p a) s)
    (fund : funds (job p a) s) (x : X) (hx : s x) (i : I) :
    iabs (reference p g x i - score (job p a) s i) ≤ A + radiusAt (job p a) s i :=
  distillation_pointwise_triangle _ _ _ _ _ (transfer p g h a x i)
    (calibrated _ law hs fund x hx i)

theorem strict {A : Int} (h : Alignment p g A) (a : Trial X I)
    (law : Inputs (job p a)) {s : X → Prop} (hs : Reach (job p a) s)
    (fund : funds (job p a) s) (x : X) (hx : s x)
    (gateOK : gate (net (job p a) s) 1) (fee reserveFee : Nat)
    (reserve : (fee : Int) + 2*A ≤ reserveFee)
    (escrow : let q := job p a
              let i := (net q s).focus
              (reserveFee : Int) + 2 * (q.blur s i + q.fit.error (q.encode s) i) ≤
                ((net q s).price : Int)) :
    let q := job p a
    let i := (net q s).focus
    iabs (score q s i - reference p g x i) + fee <
      iabs (Program.read (cached (net q s) i) - reference p g x i) := by
  let q := job p a
  let i := (net q s).focus
  have now := Gain.teacherGain q law hs fund gateOK reserveFee escrow x hx
  have t := transfer p g h a x i
  have near := iabs_triangle (score q s i) (teacher q x i) (reference p g x i)
  rw [iabs_sub_comm (teacher q x i) (reference p g x i)] at near
  have old := iabs_triangle (Program.read (cached (net q s) i)) (reference p g x i)
    (teacher q x i)
  change iabs (score q s i - reference p g x i) + fee <
    iabs (Program.read (cached (net q s) i) - reference p g x i)
  change iabs (score q s i - teacher q x i) + reserveFee <
    iabs (Program.read (cached (net q s) i) - teacher q x i) at now
  change iabs (reference p g x i - teacher q x i) ≤ A at t
  omega

end Mixed
