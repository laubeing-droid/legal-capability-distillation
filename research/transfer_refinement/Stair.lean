import Frozen

namespace Stair
open Teacher
variable {I : Type}

/- Exact local lowering of a bounded integer primitive, including a
   division with a specified tie rule. No queries to a terminal head. -/
def hinge (i : I) (j : Int) : Expr I :=
  .act (.sum (.input i) (.bias (fun _ => -j)))

def step (i : I) (j : Int) : Expr I :=
  .sum (hinge i j) (.scale (fun _ => -1) (hinge i (j+1)))

theorem switchAt (i : I) (j : Int) (x : I → Int) :
    eval true x (step i j) = if x i ≤ j then 0 else 1 := by
  simp only [step,hinge,eval,Program.act,Controlled.relu,if_true,Int.neg_mul,Int.one_mul]
  split <;> split <;> split <;> omega

def lower (i : I) (f : Int → Int) (lo : Int) : Nat → Expr I
  | 0 => .bias (fun _ => f lo)
  | n+1 => .sum (lower i f lo n)
      (.scale (fun _ => f (lo+n+1) - f (lo+n)) (step i (lo+n)))

theorem saturating (i : I) (f : Int → Int) (lo : Int) (n : Nat) (x : I → Int)
    (start : lo ≤ x i) :
    eval true x (lower i f lo n) = f (min (x i) (lo+n)) := by
  induction n with
  | zero =>
    rw [show min (x i) (lo + ((0:Nat):Int)) = lo by omega]
    rfl
  | succ n ih =>
    simp only [lower,eval,ih,switchAt,show ((n+1:Nat):Int) = (n:Int)+1 by omega,← Int.add_assoc]
    by_cases h : x i ≤ lo + n
    · rw [if_pos h,Int.mul_zero,Int.add_zero]
      congr 1
      omega
    · rw [if_neg h,Int.mul_one,show min (x i) (lo+n) = lo+n by omega,
        show min (x i) (lo+n+1) = lo+n+1 by omega]
      omega

theorem primitive (i : I) (f : Int → Int) (lo hi k : Int)
    (a : lo ≤ k) (b : k ≤ hi) :
    f k = eval true (fun _ => k) (lower i f lo (hi-lo).toNat) := by
  rw [saturating i f lo _ _ a]
  exact congrArg f (by omega)

end Stair
