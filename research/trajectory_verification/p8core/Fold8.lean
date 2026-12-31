import Init

namespace Fold8

-- Exact integer coordinates on any rational grid, x/N in [0,1].
def tent (N x : Nat) := if 2*x ≤ N then 2*x else 2*N-2*x
def iter (N : Nat) : Nat → Nat → Nat
  | 0,x => x
  | k+1,x => tent N (iter N k x)

theorem hinge (N x : Nat) (h : x ≤ N) :
    ((tent N x : Nat) : Int) =
      2*max 0 (x:Int) - 2*max 0 (2*(x:Int)-N) + 2*max 0 ((x:Int)-N) := by
  simp only [tent]
  split <;> omega

private theorem half (N a : Nat) (h : a ≤ N) (b : Bool) :
    tent (2*N) (if b then a else 2*N-a) = 2*a ∧
    tent (2*N) (if b then N+a else 2*N-(N+a)) = 2*N-2*a := by
  cases b <;> simp only [tent,Bool.false_eq_true,if_true,if_false] <;> constructor <;> split <;> omega

-- The denominator may be refined arbitrarily. Each branch contains its
-- endpoints and its interior, not merely a sample of critical points.
theorem pieces (k m i r : Nat) (hi : i < 2^k) (hr : r ≤ m) :
    iter (m*2^k) k (i*m+r) =
      if i%2 = 0 then r*2^k else m*2^k-r*2^k := by
  induction k generalizing i m r with
  | zero =>
    have h : i = 0 := by simpa using hi
    simp [h,iter]
  | succ k ih =>
    rw [Nat.pow_succ] at hi ⊢
    have h : i/2 < 2^k := by omega
    have n : m*(2^k*2) = 2*(m*2^k) := by rw [Nat.mul_comm (2^k) 2,← Nat.mul_assoc,Nat.mul_comm m 2,Nat.mul_assoc]
    have a : r*(2^k*2) = 2*(r*2^k) := by rw [← Nat.mul_assoc,Nat.mul_comm _ 2]
    have b : 2*m*2^k = 2*(m*2^k) := Nat.mul_assoc ..
    have both := half _ _ (Nat.mul_le_mul_right (2^k) hr) (decide (i/2%2=0))
    simp only [decide_eq_true_eq] at both
    simp only [iter,n,a]
    by_cases e : i%2 = 0
    · have j : i/2*2 = i := by omega
      have q := ih (2*m) (i/2) r h (by omega)
      rw [b,← Nat.mul_assoc (i/2) 2 m,j] at q
      rw [if_pos e, q]
      exact both.1
    · have j : i/2*2+1 = i := by omega
      have q := ih (2*m) (i/2) (m+r) h (by omega)
      have f : i/2*(2*m)+(m+r) = i*m+r := by
        rw [← Nat.mul_assoc,← Nat.add_assoc,← Nat.succ_mul,show (i/2*2).succ = i by omega]
      rw [b,f,Nat.add_mul] at q
      rw [if_neg e,q]
      exact both.2

def locate (m k x : Nat) :=
  if m=0 || x>m*2^k then none else
  let j := min (x/m) (2^k-1)
  let y := (x-j*m)*2^k
  some (if j%2=0 then y else m*2^k-y)

theorem lookup (k m x : Nat) (hm : 0 < m) (hx : x ≤ m*2^k) :
    locate m k x = some (iter (m*2^k) k x) := by
  have hp : 0 < 2^k := Nat.pow_pos (by decide)
  let j := min (x/m) (2^k-1)
  have hj : j < 2^k := by unfold j; omega
  have lo : j*m ≤ x := (Nat.le_div_iff_mul_le hm).mp (by unfold j;omega)
  have up : x ≤ (j+1)*m := by
    by_cases h : x/m < 2^k
    · have b : x/m < j+1 := by unfold j;omega
      exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hm).mp b)
    · have b : j+1 = 2^k := by unfold j;omega
      rw [b,Nat.mul_comm]
      exact hx
  rw [Nat.succ_mul] at up
  have q := pieces k m j (x-j*m) hj (by omega)
  rw [Nat.add_sub_of_le lo] at q
  simpa [locate,Nat.ne_of_gt hm,Nat.not_lt_of_le hx,j] using congrArg some q.symm

theorem bend (k i : Nat) (h : i+1 < 2^k) :
    iter (2^k) k i + iter (2^k) k (i+2) ≠ 2*iter (2^k) k (i+1) := by
  have a := pieces k 1 i 0 (by omega) (by decide)
  have b := pieces k 1 i 1 (by omega) (by decide)
  have c := pieces k 1 (i+1) 1 h (by decide)
  have p : 0 < 2^k := Nat.pow_pos (by decide)
  simp at a b c
  rw [a,b, show i+2=i+1+1 from rfl,c]
  split <;> split <;> omega

end Fold8
