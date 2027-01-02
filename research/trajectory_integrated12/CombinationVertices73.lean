import VertexTable73
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
namespace CombinationVertices73
open RationalVertices73 PolytopeVertices73
open Set Submodule
open scoped RealInnerProductSpace BigOperators Matrix
noncomputable section
variable {ι:Type} [Fintype ι] [LinearOrder ι]

def candidateSet {d:Nat} (a:ι→Fin d→ℚ) (b:ι→ℚ) (s:Finset ι):Option (Fin d→ℚ) :=
 if h:s.card=d then candidate a b (s.orderEmbOfFin h) else none

def enumerateCombo {d:Nat} (a:ι→Fin d→ℚ) (b:ι→ℚ):Multiset (Fin d→ℚ) :=
 (Finset.univ.powersetCard d).val.filterMap (candidateSet a b)

def attempts (d:Nat):Finset (Finset ι):=Finset.univ.powersetCard d

theorem exact_attempts (d:Nat):(attempts (ι:=ι) d).card=(Fintype.card ι).choose d := by
 rw [attempts,Finset.card_powersetCard,Finset.card_univ]

-- Sorting selected full-rank row identities cannot remove any independent face.
theorem full_sorted_rows {d:Nat} {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 (ar:ι→E) (br:ι→ℝ) (x:E) (pick:Fin d→ι)
 (active:∀i,⟪ar (pick i),x⟫=br (pick i)) (sp:span ℝ (range (ar∘pick))=⊤)
 (li:LinearIndependent ℝ (ar∘pick)) :
 ∃s:Finset ι, ∃h:s.card=d,
 (∀i,⟪ar (s.orderEmbOfFin h i),x⟫=br (s.orderEmbOfFin h i)) ∧
 span ℝ (range (ar∘s.orderEmbOfFin h))=⊤ ∧
 LinearIndependent ℝ (ar∘s.orderEmbOfFin h) := by
 classical
 let s:=Finset.univ.image pick
 have inj:Function.Injective pick:=by intro i j eq;apply li.injective;exact congrArg ar eq
 have sc:s.card=d:=by unfold s;rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
 let q:Fin d→ι:=s.orderEmbOfFin sc
 have rq:range q=(s:Set ι):=Finset.range_orderEmbOfFin s sc
 have rp:range pick=(s:Set ι):=by ext z;simp [s]
 have h:∀i,∃j,pick j=q i:=by
   intro i
   have z:q i∈range q:=mem_range_self i
   rw [rq,←rp] at z
   exact z
 choose f hf using h
 have fi:Function.Injective f:=by
   intro i j e
   apply (s.orderEmbOfFin sc).injective
   change q i=q j
   rw [←hf i,←hf j,e]
 have act:∀i,⟪ar (q i),x⟫=br (q i):=by intro i;rw [←hf i];exact active (f i)
 have spanEq:range (ar∘q)=range (ar∘pick):=by rw [Set.range_comp,Set.range_comp,rq,rp]
 have newLi:LinearIndependent ℝ (ar∘q):=by
   have a:=li.comp f fi
   have e:(ar∘pick)∘f=ar∘q:=by funext i;exact congrArg ar (hf i)
   rw [e] at a;exact a
 exact ⟨s,sc,act,by rw [spanEq];exact sp,newLi⟩

-- Actual distinct d-row subsets followed by canonical increasing order;
-- C(s,d), not s^d, candidate solves, with complete extremal coverage.
theorem combination_max {d:Nat} (a:ι→Fin d→ℚ) (b:ι→ℚ) (l:RationalVertices73.Vec d→L[ℝ]ℝ)
 (hc:IsCompact (feasible (fun i=>realVec (a i)) (fun i=>(b i:ℝ))))
 (hn:(feasible (fun i=>realVec (a i)) (fun i=>(b i:ℝ))).Nonempty) :
 ∃v∈enumerateCombo a b,validRat a b v ∧
 ∀x∈feasible (fun i=>realVec (a i)) (fun i=>(b i:ℝ)),l x≤l (realVec v) := by
 let ar : ι→RationalVertices73.Vec d:=fun i=>realVec (a i)
 let br : ι→ℝ:=fun i=>(b i:ℝ)
 obtain ⟨x,hx,max,full⟩:=maximum_full_active ar br l hc hn
 have h:=full_rows ar br x full
 rw [finrank_euclideanSpace_fin] at h
 obtain ⟨pick,active,spanFull,li⟩:=h
 obtain ⟨s,sc,act,sp,ind⟩:=full_sorted_rows ar br x pick active spanFull li
 let q:Fin d→ι:=s.orderEmbOfFin sc
 have nz:=det_nonzero_of_real_rows a q ind
 obtain ⟨v,sv,sol⟩:=cramer_solution (matrix a q) (fun i=>b (q i)) nz
 have same:∀i,⟪ar (q i),x⟫=⟪ar (q i),realVec v⟫:=by
   intro i;rw [act i]
   change (b (q i):ℝ)=⟪realVec (a (q i)),realVec v⟫
   rw [real_inner_rat]
   have e:=congrFun sol i
   change (∑ j,a (q i) j*v j)=b (q i) at e
   rw [e]
 have eq:x=realVec v:=selected_equal ar q x (realVec v) sp same
 have valid:validRat a b v:=(rational_feasible_iff a b v).mpr (eq ▸ hx)
 refine ⟨v,?_,valid,?_⟩
 · apply (Multiset.mem_filterMap _ _).mpr
   refine ⟨s,?_,?_⟩
   · change s∈(Finset.univ.powersetCard d).val
     exact (Finset.mem_val).mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,sc⟩)
   · simp only [candidateSet,dif_pos sc,candidate]
     change (match solve (matrix a q) (fun i=>b (q i)) with | none=>none | some v=>if validRatB a b v then some v else none)=some v
     rw [sv];simp [((validRatB_exact a b v).mpr valid)]
 · intro y hy;exact eq ▸ max y hy

end
end CombinationVertices73
