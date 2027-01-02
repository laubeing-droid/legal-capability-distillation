import AllowedCone73
namespace RationalConsistency73
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {ι : Type} [Fintype ι] {E : Type} [AddCommGroup E] [Module ℚ E]

-- Factor the prescribed values through the span of the actual finite vertex
-- rows exactly when all dependencies are respected; extend to the full space.
theorem finite_fit_iff (v:ι→E) (y:ι→ℚ) :
 (∃L:E→ₗ[ℚ]ℚ,∀i,L (v i)=y i) ↔
 ∀ l:ι→ℚ, (∑ i,l i • v i)=0 → (∑ i,l i*y i)=0 := by
 constructor
 · rintro ⟨L,h⟩ l zero
   have e:=congrArg L zero
   rw [map_zero,map_sum] at e
   simpa only [map_smul,h,smul_eq_mul] using e
 · intro ok
   let A := Fintype.linearCombination ℚ v
   let B := Fintype.linearCombination ℚ y
   have ker : A.ker≤B.ker:=by
     intro l hl
     rw [LinearMap.mem_ker,Fintype.linearCombination_apply] at hl
     rw [LinearMap.mem_ker,Fintype.linearCombination_apply]
     simpa only [smul_eq_mul] using ok l hl
   obtain ⟨P,p⟩:=A.range.subtype.exists_leftInverse_of_injective A.range.ker_subtype
   let L : E→ₗ[ℚ]ℚ := (A.ker.liftQ B ker).comp (A.quotKerEquivRange.symm.toLinearMap.comp P)
   have comm : ∀l,L (A l)=B l := by
     intro l
     have r: P (A l)=A.rangeRestrict l:=by
       have e:=congrArg (fun f:A.range→ₗ[ℚ]A.range => f (A.rangeRestrict l)) p
       exact e
     have e:A.quotKerEquivRange (Submodule.Quotient.mk l)=A.rangeRestrict l:=by
       apply Subtype.ext;exact A.quotKerEquivRange_apply_mk l
     unfold L
     rw [LinearMap.comp_apply,LinearMap.comp_apply,r,←e]
     simp
   refine ⟨L,?_⟩
   intro i
   classical
   let l:ι→ℚ:=Pi.single i 1
   have a: A l=v i:=by
     change Fintype.linearCombination ℚ v l=v i
     rw [Fintype.linearCombination_apply,Finset.sum_eq_single i]
     · simp [l]
     · intro j jm ne;simp [l,Pi.single_apply,ne]
     · simp
   have b: B l=y i:=by
     change Fintype.linearCombination ℚ y l=y i
     rw [Fintype.linearCombination_apply,Finset.sum_eq_single i]
     · simp [l]
     · intro j jm ne;simp [l,Pi.single_apply,ne]
     · simp
   rw [←a,comm,b]

theorem finite_inconsistent_iff (v:ι→E) (y:ι→ℚ) :
 (¬∃L:E→ₗ[ℚ]ℚ,∀i,L (v i)=y i) ↔
 ∃l:ι→ℚ,(∑ i,l i • v i)=0 ∧ (∑ i,l i*y i)≠0 := by
 rw [finite_fit_iff]
 push_neg
 rfl

-- A nonzero dependence residual bounds the best error of every fit, not
-- only one particular proposed linear map.
theorem dependence_residual_lower (v:ι→E) (y:ι→ℚ) (l:ι→ℚ)
 (zero:(∑ i,l i • v i)=0) (L:E→ₗ[ℚ]ℚ) (m:ℚ)
 (h:∀i,|y i-L (v i)|≤m) :
 |∑ i,l i*y i|≤(∑ i,|l i|)*m := by
 have z:=congrArg L zero
 rw [map_zero,map_sum] at z
 simp only [map_smul,smul_eq_mul] at z
 have e : (∑ i,l i*y i)=(∑ i,l i*(y i-L (v i))) := by
   simp only [mul_sub,Finset.sum_sub_distrib,z,sub_zero]
 rw [e]
 calc
  _ ≤ ∑ i, |l i*(y i-L (v i))| := Finset.abs_sum_le_sum_abs _ _
  _ ≤ ∑ i, |l i| * m := by apply Finset.sum_le_sum;intro i hi;rw [abs_mul];exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
  _ = _ := by rw [Finset.sum_mul]

end
end RationalConsistency73
