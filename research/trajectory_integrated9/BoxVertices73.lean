import RationalVertices73
import Mathlib.Data.Fintype.BigOperators
namespace BoxVertices73
open RationalVertices73 PolytopeVertices73
open Set Submodule
open scoped RealInnerProductSpace BigOperators Matrix
noncomputable section

-- The original common cone is enclosed by explicit paired coordinate rows.
def boxA {ι : Type} {d : ℕ} (a : ι→Fin d→ℚ) : Sum ι (Fin d × Bool)→Fin d→ℚ
 | .inl i => a i
 | .inr (i,s) => fun j=>if j=i then (if s then 1 else -1) else 0

def boxB {ι : Type} {d : ℕ} (b : ι→ℚ) : Sum ι (Fin d × Bool)→ℚ
 | .inl i => b i
 | .inr _ => 1

def boxFeasible {ι : Type} {d : ℕ} (a : ι→Fin d→ℚ) (b : ι→ℚ) : Set (Vec d) :=
 feasible (fun i : Sum ι (Fin d × Bool)=>realVec (boxA a i)) (fun i=>(boxB b i:ℝ))

theorem box_inner {ι : Type} {d : ℕ} (a : ι→Fin d→ℚ) (i : Fin d) (s : Bool) (x : Vec d) :
 ⟪realVec (boxA a (.inr (i,s))),x⟫ = if s then x i else -(x i) := by
 have e : realVec (boxA a (.inr (i,s)))=EuclideanSpace.single i (if s then (1:ℝ) else -1) := by
   ext j
   cases s <;> by_cases h : j=i <;> first | subst j; simp [realVec,boxA] | simp [realVec,boxA,h,Ne.symm h]
 rw [e,EuclideanSpace.inner_single_left]
 cases s <;> simp

theorem box_iff {ι : Type} {d : ℕ} (a : ι→Fin d→ℚ) (b : ι→ℚ) (x : Vec d) :
 x∈boxFeasible a b ↔ x∈feasible (fun i=>realVec (a i)) (fun i=>(b i:ℝ)) ∧ ∀i, |x i|≤1 := by
 constructor
 · intro h
   refine ⟨fun i=>h (.inl i),fun i=>abs_le.mpr ⟨?_,?_⟩⟩
   · have v:=h (.inr (i,false))
     change ⟪realVec (boxA a (.inr (i,false))),x⟫ ≤ ((1:ℚ):ℝ) at v
     rw [Rat.cast_one] at v
     rw [box_inner] at v;simp at v;linarith
   · have v:=h (.inr (i,true))
     change ⟪realVec (boxA a (.inr (i,true))),x⟫ ≤ ((1:ℚ):ℝ) at v
     rw [Rat.cast_one] at v
     rw [box_inner] at v;simpa using v
 · rintro ⟨h,bx⟩ i
   cases i with
   | inl i=>exact h i
   | inr p=>
     obtain ⟨i,s⟩:=p
     change ⟪realVec (boxA a (.inr (i,s))),x⟫ ≤ ((1:ℚ):ℝ)
     rw [Rat.cast_one]
     rw [box_inner]
     have h:=abs_le.mp (bx i)
     cases s <;> simp <;> linarith

theorem box_compact {ι : Type} [Fintype ι] {d : ℕ} (a : ι→Fin d→ℚ) (b : ι→ℚ) :
 IsCompact (boxFeasible a b) := by
 apply Metric.isCompact_iff_isClosed_bounded.mpr
 refine ⟨feasible_closed _ _,(Metric.isBounded_iff_subset_closedBall 0).mpr ⟨(d:ℝ)+1,?_⟩⟩
 intro x hx
 have h:∀i,|x i|≤1:=(box_iff a b x).mp hx |>.2
 have bound : ‖x‖^2 ≤ (d:ℝ) := by
   rw [EuclideanSpace.real_norm_sq_eq]
   calc
    _ ≤ ∑ _i : Fin d,(1:ℝ) := by apply Finset.sum_le_sum;intro i hi;have p:=abs_le.mp (h i);nlinarith
    _ = (d:ℝ) := by simp
 change dist x 0≤(d:ℝ)+1
 rw [dist_zero_right]
 have p : (0:ℝ)≤d:=by positivity
 nlinarith [norm_nonneg x]

theorem cone_box_nonempty {ι : Type} {d : ℕ} (a : ι→Fin d→ℚ) :
 (boxFeasible a (fun _=>0)).Nonempty := by
 refine ⟨0,(box_iff a _ 0).mpr ⟨?_,?_⟩⟩
 · intro i;simp
 · intro i;simp

-- Bounds are driven by actual candidate enumeration, not by an assumed LP oracle.
theorem box_max_reached {ι : Type} [Fintype ι] {d : ℕ} (a : ι→Fin d→ℚ)
 (l : Vec d→L[ℝ]ℝ) :
 ∃ v∈enumerate (boxA a) (boxB (d:=d) (fun _=>0)),
 validRat (boxA a) (boxB (d:=d) (fun _=>0)) v ∧
 ∀ x∈boxFeasible a (fun _=>0),l x≤l (realVec v) := by
 exact actual_finite_vertices (boxA a) (boxB _) l (box_compact _ _) (cone_box_nonempty a)

-- If a real linear error differs anywhere in the common unit box, a retained rational
-- direction and signed objective witness it. The converse is immediate by feasibility.
theorem rational_failure_iff {ι : Type} [Fintype ι] {d : ℕ} (a : ι→Fin d→ℚ)
 (l : Vec d→L[ℝ]ℝ) :
 (∃x∈boxFeasible a (fun _=>0),l x≠0) ↔
 (∃v∈enumerate (boxA a) (boxB (d:=d) (fun _=>0)),
  validRat (boxA a) (boxB (d:=d) (fun _=>0)) v ∧ l (realVec v)≠0) := by
 constructor
 · rintro ⟨x,hx,h⟩
   rcases lt_or_gt_of_ne h with neg|pos
   · obtain ⟨v,hv,ok,m⟩:=box_max_reached a (-l)
     refine ⟨v,hv,ok,?_⟩
     have p:=m x hx
     change -l x≤-l (realVec v) at p
     linarith
   · obtain ⟨v,hv,ok,m⟩:=box_max_reached a l
     exact ⟨v,hv,ok,ne_of_gt (lt_of_lt_of_le pos (m x hx))⟩
 · rintro ⟨v,hv,ok,h⟩
   exact ⟨realVec v,(rational_feasible_iff _ _ _).mp ok,h⟩

theorem all_rational_vertices_control {ι : Type} [Fintype ι] {d : ℕ} (a : ι→Fin d→ℚ)
 (l : Vec d→L[ℝ]ℝ) :
 (∀v∈enumerate (boxA a) (boxB (d:=d) (fun _=>0)),
    validRat (boxA a) (boxB (d:=d) (fun _=>0)) v → l (realVec v)=0) ↔
 ∀x∈boxFeasible a (fun _=>0),l x=0 := by
 constructor
 · intro h x hx
   by_contra n
   obtain ⟨v,hv,hq,hn⟩:=(rational_failure_iff a l).mp ⟨x,hx,n⟩
   exact hn (h v hv hq)
 · intro h v hv ok
   exact h _ ((rational_feasible_iff _ _ _).mp ok)

end
end BoxVertices73
