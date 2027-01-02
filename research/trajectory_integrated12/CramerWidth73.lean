import FlagCount73
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Data.Nat.Log
namespace CramerWidth73
open scoped BigOperators Matrix
noncomputable section

def rowDen {m:Nat} (a:Fin m→ℚ):Nat:=∏ j,(a j).den

-- The product excluding the target denominator is formed directly, not via
-- multiplying all denominators and then an uncharged exact division.
def clear {m:Nat} (a:Fin m→ℚ) (j:Fin m):Int:=
 (a j).num*(∏ k∈Finset.univ.erase j,(a k).den:Nat)

theorem rowDen_positive {m:Nat} (a:Fin m→ℚ):0<rowDen a:=by
 unfold rowDen;exact Finset.prod_pos (fun i hi=>(a i).den_pos)

theorem clear_exact {m:Nat} (a:Fin m→ℚ) (j:Fin m) :
 (clear a j:ℚ)=a j*(rowDen a:ℚ) := by
 unfold clear rowDen
 push_cast
 have h : ((a j).den:ℚ) * ∏k∈Finset.univ.erase j,((a k).den:ℚ) = ∏k,((a k).den:ℚ) :=
 Finset.mul_prod_erase _ (fun k=>((a k).den:ℚ)) (Finset.mem_univ j)
 rw [←h]
 have p : ((a j).den:ℚ)≠0:=by exact_mod_cast (a j).den_pos.ne'
 have e:((a j).num:ℚ)=a j*((a j).den:ℚ):=(div_eq_iff p).mp (Rat.num_div_den (a j))
 rw [e];ring

theorem clear_width {m:Nat} (a:Fin m→ℚ) (j:Fin m) (B:Nat)
 (hn:∀i, |(a i).num|≤(2^B:Int)) (hd:∀i,(a i).den≤2^B) :
 |clear a j|≤(2^(B*m):Int) := by
 have b : (∏ k∈Finset.univ.erase j,(a k).den:Nat)≤∏ k∈Finset.univ.erase j,2^B :=
   Finset.prod_le_prod' (fun k _=>hd k)
 rw [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,Fintype.card_fin] at b
 have b':((∏ k∈Finset.univ.erase j,(a k).den:Nat):Int)≤(2^B:Int)^(m-1):=by exact_mod_cast b
 unfold clear
 rw [abs_mul,abs_of_nonneg (show (0:Int)≤((∏ k∈Finset.univ.erase j,(a k).den:Nat):Int) from Int.ofNat_zero_le _)]
 calc
  _≤(2^B:Int)*(2^B:Int)^(m-1):=mul_le_mul (hn j) b' (by positivity) (by positivity)
  _=(2^B:Int)^m:=by
    have h:0<m:=Nat.zero_lt_of_lt j.isLt
    rw [←pow_succ',show m-1+1=m by omega]
  _= (2^(B*m):Int):=(pow_mul (2:Int) B m).symm

def detWidth (d B:Nat):Nat:=d*B+d*(d.log2+1)+1

theorem determinant_width {d:Nat} (A:Matrix (Fin d) (Fin d) Int) (B:Nat)
 (h:∀i j,|A i j|≤(2^B:Int)) :
 |A.det|<(2^(detWidth d B):Int) := by
 have e:=Matrix.det_le (A:=A) (abv:=AbsoluteValue.abs) (x:=(2^B:Int)) (fun i j=>h i j)
 simp only [AbsoluteValue.abs_apply,Fintype.card_fin,nsmul_eq_mul] at e
 have fac : d.factorial≤2^(d*(d.log2+1)):=by
   calc
    _≤d^d:=Nat.factorial_le_pow d
    _≤(2^(d.log2+1))^d:=Nat.pow_le_pow_left Nat.lt_log2_self.le _
    _=_:=by rw [←pow_mul,Nat.mul_comm]
 have f : (d.factorial:Int)≤(2^(d*(d.log2+1)):Int):=by exact_mod_cast fac
 apply lt_of_le_of_lt e
 calc
  (d.factorial:Int)*(2^B:Int)^d ≤ (2^(d*(d.log2+1)):Int)*(2^B:Int)^d := mul_le_mul_of_nonneg_right f (by positivity)
  _ = (2^(d*B+d*(d.log2+1)):Int) := by rw [←pow_mul,←pow_add,Nat.mul_comm B d,Nat.add_comm]
  _ < _ := by
    unfold detWidth;rw [pow_succ]
    have hp : (0:Int)<2^(d*B+d*(d.log2+1)):=by positivity
    omega

theorem cramer_width {d:Nat} (A:Matrix (Fin d) (Fin d) Int) (b:Fin d→Int) (B:Nat)
 (h:∀i j,|A i j|≤(2^B:Int)) (hb:∀i,|b i|≤(2^B:Int)) :
 |A.det|<(2^(detWidth d B):Int) ∧ ∀ i,|A.cramer b i|<(2^(detWidth d B):Int) := by
 refine ⟨determinant_width A B h,?_⟩
 intro i;rw [Matrix.cramer_apply]
 apply determinant_width
 intro r c;rw [Matrix.updateCol_apply]
 split <;> first | exact hb r | exact h r c

def augmented {d:Nat} (A:Matrix (Fin d) (Fin d) ℚ) (b:Fin d→ℚ) (i:Fin d):Fin (d+1)→ℚ :=
 fun j=>if h:j.val<d then A i ⟨j,h⟩ else b i

def clearA {d:Nat} (A:Matrix (Fin d) (Fin d) ℚ) (b:Fin d→ℚ):Matrix (Fin d) (Fin d) Int :=
 fun i j=>clear (augmented A b i) j.castSucc
def clearB {d:Nat} (A:Matrix (Fin d) (Fin d) ℚ) (b:Fin d→ℚ):Fin d→Int :=
 fun i=>clear (augmented A b i) (Fin.last d)

theorem augmented_width {d:Nat} (A:Matrix (Fin d) (Fin d) ℚ) (b:Fin d→ℚ) (B:Nat)
 (hn:∀i j,|(augmented A b i j).num|≤(2^B:Int)) (hd:∀i j,(augmented A b i j).den≤2^B) :
 |(clearA A b).det|<(2^(detWidth d (B*(d+1))):Int) ∧
 ∀i,|(clearA A b).cramer (clearB A b) i|<(2^(detWidth d (B*(d+1))):Int) := by
 apply cramer_width
 · intro i j;exact clear_width (augmented A b i) j.castSucc B (hn i) (hd i)
 · intro i;exact clear_width (augmented A b i) (Fin.last d) B (hn i) (hd i)

theorem clear_system_exact {d:Nat} (A:Matrix (Fin d) (Fin d) ℚ) (b x:Fin d→ℚ):
 (A *ᵥ x=b) ↔ ((clearA A b).map (Int.castRingHom ℚ) *ᵥ x = fun i=>(clearB A b i:ℚ)) := by
 have e : ∀i j,(clearA A b i j:ℚ)=A i j*(rowDen (augmented A b i):ℚ):=by
   intro i j;rw [clearA,clear_exact];simp [augmented,Fin.isLt j]
 have f : ∀i,(clearB A b i:ℚ)=b i*(rowDen (augmented A b i):ℚ):=by
   intro i;rw [clearB,clear_exact];simp [augmented]
 rw [funext_iff,funext_iff]
 constructor
 · intro h i
   change (∑ j,(clearA A b i j:ℚ)*x j)=(clearB A b i:ℚ)
   rw [f,←h i]
   simp only [e,Matrix.mulVec,dotProduct,Finset.sum_mul]
   apply Finset.sum_congr rfl;intro j hj;ring
 · intro h i
   have hi:=h i
   change (∑ j,(clearA A b i j:ℚ)*x j)=(clearB A b i:ℚ) at hi
   rw [f] at hi
   have a : (∑ j,(clearA A b i j:ℚ)*x j)=(∑ j,A i j*x j)*(rowDen (augmented A b i):ℚ):=by
     rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro j hj;rw [e];ring
   rw [a] at hi
   exact mul_right_cancel₀ (by exact_mod_cast (rowDen_positive (augmented A b i)).ne') hi

end
end CramerWidth73
