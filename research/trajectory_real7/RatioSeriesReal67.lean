import RatioSeriesTail
import RealDyadicAnalytic
namespace RatioSeriesReal67
open RatioSeriesTail
open scoped BigOperators
open Filter Topology
noncomputable section

theorem cast_term (t : Rat) (j : ℕ) :
 (term t j:ℝ) = (2:ℝ)*(1/(2*j+1))*(t:ℝ)^(2*j+1) := by
 unfold term
 rw [native_pow,native_nat]
 push_cast;ring

theorem cast_partial (t : Rat) (n : ℕ) : (sSum t n:ℝ)=∑i ∈ Finset.range n,(2:ℝ)*(1/(2*i+1))*(t:ℝ)^(2*i+1) := by
 induction n with
 | zero=>simp [sSum]
 | succ n ih=>simp only [sSum,Finset.sum_range_succ,Rat.cast_add,ih,cast_term]

theorem true_log_sum (x : Rat) (h1 : 1≤x) (h2 : x≤2) :
 Tendsto (fun n : ℕ => (sSum (tOf x) n : ℝ)) atTop (𝓝 (Real.log (x:ℝ))) := by
 let t : ℝ := (tOf x:ℝ)
 obtain ⟨a,b⟩:=t_bounds x h1 h2
 have a' : 0≤t:=by unfold t; exact_mod_cast a
 have b' : t≤1/3:=by
   have bb : ((tOf x:Rat):ℝ)≤((1/3:Rat):ℝ):=Rat.cast_le.mpr b
   simpa [t] using bb
 have hx : 1≤(x:ℝ):=by exact_mod_cast h1
 have tdef : t=((x:ℝ)-1)/((x:ℝ)+1):=by simp [t,tOf]
 have eq : (1+t)/(1-t)=(x:ℝ) := by
   have e : (1-t)≠0:=by linarith
   apply (div_eq_iff e).mpr
   rw [tdef]
   field_simp [show (x:ℝ)+1≠0 by linarith]
   ring
 have hs:=Real.hasSum_log_sub_log_of_abs_lt_one (x:=t) (by rw [abs_of_nonneg a'];linarith)
 rw [←Real.log_div (by linarith) (by linarith),eq] at hs
 have lim:=hs.tendsto_sum_nat
 convert lim using 1
 funext n
 exact cast_partial (tOf x) n

theorem old_interval_actual_log (x : Rat) (h1 : 1≤x) (h2 : x≤2) (n : ℕ) :
 ((interval x n).1:ℝ) ≤ Real.log (x:ℝ) ∧ Real.log (x:ℝ)≤((interval x n).2:ℝ) := by
 have lim:=true_log_sum x h1 h2
 constructor
 · apply ge_of_tendsto lim
   refine eventually_atTop.mpr ⟨n,?_⟩
   intro m hm
   exact_mod_cast (interval_contains_all x h1 h2 n m hm).1
 · apply le_of_tendsto lim
   refine eventually_atTop.mpr ⟨n,?_⟩
   intro m hm
   exact_mod_cast (interval_contains_all x h1 h2 n m hm).2

end
end RatioSeriesReal67
