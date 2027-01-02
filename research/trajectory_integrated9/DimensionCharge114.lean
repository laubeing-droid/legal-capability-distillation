import NestedTotal114
namespace DimensionCharge114
open NestedIndex114 NestedSweep114 NestedOutput114 NestedTotal114

def lexCells : (k : Nat) → Key k → Key k → Nat
  | 0,_,_=>1
  | k+1,a,b=>if b.1<a.1 then 1 else if a.1=b.1 then 2+lexCells k a.2 b.2 else 2

def eqCells : (k : Nat) → Key k → Key k → Nat
  | 0,_,_=>1
  | k+1,a,b=>1+if a.1=b.1 then eqCells k a.2 b.2 else 0

theorem lex_cells_bound (k : Nat) (a b : Key k) : lexCells k a b≤2*(k+1) := by
  induction k with
  | zero => simp [lexCells]
  | succ k ih =>
    have t := ih a.2 b.2
    simp only [lexCells]
    split
    · omega
    · split <;> omega

theorem eq_cells_bound (k : Nat) (a b : Key k) : eqCells k a b≤k+1 := by
  induction k with
  | zero => simp [eqCells]
  | succ k ih =>
    have t := ih a.2 b.2
    simp only [eqCells]
    split <;> omega

theorem comparator_dimension_bound (k : Nat) (a b : Key k) :
    lexCells k a b+eqCells k a b≤3*(k+1) := by
  have a' := lex_cells_bound k a b
  have b' := eq_cells_bound k a b
  omega

-- Covers every fixed-coordinate comparison invocation in the aggregate;
-- other charged scalar operations are multiplied conservatively as well.
def dimensionCharge (k : Nat) (ps : List (Point k)) := 3*(k+2)*fullMeter k ps

theorem dimension_weighted_bound (k : Nat) (ps : List (Point k))
    (hk : 0<k) (hn : ps.length≠0) :
    dimensionCharge k ps≤3*(k+2)*(60*(k+1)*ps.length*(ps.length.log2+3)^k) :=
  Nat.mul_le_mul_left _ (fixed_dimension_bound k ps hk hn)
end DimensionCharge114
