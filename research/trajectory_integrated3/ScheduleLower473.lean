import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped BigOperators
namespace ScheduleLower473

/-! Finite actual input-cache trace: only read can introduce a named parameter
into resident memory, compute requires every declared input resident. -/
inductive Event where
  | read (id : Nat)
  | evict (id : Nat)
  | compute (need : Finset Nat)
 deriving DecidableEq

def step (cache : Finset Nat) : Event → Option (Finset Nat)
  | .read x => some (insert x cache)
  | .evict x => some (cache.erase x)
  | .compute xs => if xs ⊆ cache then some cache else none

def replay (cache : Finset Nat) : List Event → Option (Finset Nat)
  | [] => some cache
  | e::es => (step cache e).bind (fun c => replay c es)

def fetched : List Event → Finset Nat
  | [] => ∅
  | .read x::es => insert x (fetched es)
  | _::es => fetched es

def readCount : List Event → Nat
  | [] => 0
  | .read _::es => 1+readCount es
  | _::es => readCount es

def demanded : List Event → Finset Nat
  | [] => ∅
  | .compute xs::es => xs∪demanded es
  | _::es => demanded es

theorem fetched_card_le_count (es : List Event) :
    (fetched es).card ≤ readCount es := by
  induction es with
  | nil => simp [fetched,readCount]
  | cons e es ih =>
    cases e with
    | read x =>
      simp only [fetched,readCount]
      exact (Finset.card_insert_le _ _).trans (by omega)
    | evict x => exact ih
    | compute s => exact ih

theorem trace_demands_warm_or_fetched (es : List Event) (warm out : Finset Nat)
    (h : replay warm es=some out) : demanded es ⊆ warm∪fetched es := by
  induction es generalizing warm with
  | nil => simp [demanded]
  | cons e es ih =>
    cases e with
    | read x =>
      have hh : replay (insert x warm) es=some out := by simpa [replay,step] using h
      have hi := ih (insert x warm) hh
      intro q hq
      have he := hi hq
      simp [demanded,fetched] at *
      tauto
    | evict x =>
      have hh : replay (warm.erase x) es=some out := by simpa [replay,step] using h
      have hi := ih (warm.erase x) hh
      intro q hq
      have he := hi hq
      simp [demanded,fetched] at *
      tauto
    | compute s =>
      by_cases hs : s⊆warm
      · have hh : replay warm es=some out := by simpa [replay,step,hs] using h
        have hi := ih warm hh
        intro q hq
        simp only [demanded,fetched,Finset.mem_union] at hq ⊢
        rcases hq with hs'|ht
        · exact Or.inl (hs hs')
        · exact Finset.mem_union.1 (hi ht)
      · simp [replay,step,hs] at h

theorem mandatory_reads_lower_bound (need warm out : Finset Nat) (es : List Event)
    (h : replay warm es=some out) (hreq : need⊆demanded es) :
    need.card - warm.card ≤ readCount es := by
  have hsub := hreq.trans (trace_demands_warm_or_fetched es warm out h)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le warm (fetched es)
  have h3 := fetched_card_le_count es
  omega

theorem independent_parameter_sets_can_add (a b : Finset Nat) (hd : Disjoint a b) :
    (a∪b).card = a.card+b.card := Finset.card_union_of_disjoint hd

theorem fused_two_kernels_one_read :
    let es := [Event.read 7,Event.compute {7},Event.compute {7}]
    replay ∅ es = some {7} ∧ demanded es = {7} ∧ readCount es=1 := by decide

-- Time slots: arithmetic and memory movement can lawfully coincide; charged
-- tool time only adds if certified disjoint from both local resources.
structure Slot where
  work : Nat
  traffic : Nat
  tool : Bool

def work : List Slot → Nat
  | [] => 0
  | x::xs => x.work+work xs
def traffic : List Slot → Nat
  | [] => 0
  | x::xs => x.traffic+traffic xs
def toolTicks : List Slot → Nat
  | [] => 0
  | x::xs => (if x.tool then 1 else 0)+toolTicks xs

def legalSlot (p b : Nat) (x : Slot) : Prop :=
  x.work ≤ p ∧ x.traffic ≤ b ∧ (x.tool=true → x.work=0 ∧ x.traffic=0)

theorem time_slot_capacity (xs : List Slot) (p b : Nat)
    (h : ∀ x∈xs, legalSlot p b x) :
    toolTicks xs ≤ xs.length ∧
    work xs ≤ (xs.length-toolTicks xs)*p ∧
    traffic xs ≤ (xs.length-toolTicks xs)*b := by
  induction xs with
  | nil => simp [work,traffic,toolTicks]
  | cons x xs ih =>
    obtain ⟨hw,hb,ht⟩ := h x (by simp)
    obtain ⟨hLen,hWork,hBW⟩ := ih (fun y hy => h y (by simp [hy]))
    cases hx : x.tool
    · simp only [work,traffic,toolTicks,hx, Bool.false_eq_true,if_false,Nat.zero_add,List.length_cons]
      have hdiff : xs.length+1-toolTicks xs = (xs.length-toolTicks xs)+1 := by omega
      rw [hdiff,Nat.add_mul,Nat.add_mul]
      simp only [Nat.one_mul]
      omega
    · obtain ⟨hz1,hz2⟩ := ht hx
      simp only [work,traffic,toolTicks,hx,if_true,List.length_cons,hz1,hz2,Nat.zero_add]
      have hdiff : xs.length+1-(1+toolTicks xs) = xs.length-toolTicks xs := by omega
      rw [hdiff]
      omega

theorem max_bottleneck_plus_disjoint_tool (xs : List Slot) (p b : Nat)
    (hp : 0<p) (hb : 0<b) (h : ∀ x∈xs, legalSlot p b x) :
    max ((work xs : ℝ)/(p : ℝ)) ((traffic xs : ℝ)/(b : ℝ)) +
      (toolTicks xs : ℝ) ≤ (xs.length : ℝ) := by
  obtain ⟨ht,hw,hb'⟩ := time_slot_capacity xs p b h
  have hP : 0 < (p : ℝ) := by exact_mod_cast hp
  have hB : 0 < (b : ℝ) := by exact_mod_cast hb
  have hwm : (work xs : ℝ) ≤ ((xs.length-toolTicks xs : Nat) : ℝ)*(p : ℝ) := by exact_mod_cast hw
  have htm : (traffic xs : ℝ) ≤ ((xs.length-toolTicks xs : Nat) : ℝ)*(b : ℝ) := by exact_mod_cast hb'
  have hWA := (div_le_iff₀ hP).2 hwm
  have hIA := (div_le_iff₀ hB).2 htm
  rw [Nat.cast_sub ht] at hWA hIA
  have hM := max_le hWA hIA
  linarith

theorem coincident_compute_io_not_additive :
    let xs := [Slot.mk 1 1 false]
    work xs+traffic xs=2 ∧ xs.length=1 := by decide

theorem overlapping_tool_cannot_add :
    let xs := [Slot.mk 1 1 true]
    work xs + toolTicks xs = 2 ∧ xs.length=1 := by decide

-- Finite Loomis–Whitney bound via two direct Cauchy-Schwarz applications.
section Matrix
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem matrix_projection_CS (a : I → K → ℝ) (b : K → J → ℝ) (c : I → J → ℝ) :
    (∑ i, ∑ j, c i j*(∑ k, a i k*b k j))^2 ≤
    (∑ i, ∑ j, (c i j)^2) * ((∑ i, ∑ k, (a i k)^2)*(∑ j, ∑ k, (b k j)^2)) := by
  let p : I → J → ℝ := fun i j => ∑ k, a i k*b k j
  have hpoint (i : I) (j : J) :
      (p i j)^2 ≤ (∑ k, (a i k)^2)*(∑ k, (b k j)^2) := by
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have htotal : (∑ i,∑ j,(p i j)^2) ≤
      (∑ i,∑ k,(a i k)^2)*(∑ j,∑ k,(b k j)^2) := by
    calc
      _ ≤ ∑ i, ∑ j, (∑ k,(a i k)^2)*(∑ k,(b k j)^2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpoint i j
      _ = _ := by
        simp only [←Finset.mul_sum,←Finset.sum_mul]
  have hCS : (∑ z : I×J, c z.1 z.2 * p z.1 z.2)^2 ≤
    (∑ z : I×J, (c z.1 z.2)^2) * (∑ z : I×J, (p z.1 z.2)^2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_prod_type] at hCS
  exact hCS.trans (mul_le_mul_of_nonneg_left htotal (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _))

noncomputable def indicator (b : Bool) : ℝ := if b then 1 else 0
theorem indicator_nonnegative (b : Bool) : 0 ≤ indicator b := by cases b <;> norm_num [indicator]
private theorem indicator_sq (b : Bool) : (indicator b)^2=indicator b := by cases b <;> norm_num [indicator]

noncomputable def tripCount (t : I → J → K → Bool) : ℝ := ∑ i, ∑ j, ∑ k, indicator (t i j k)
noncomputable def countA (a : I → K → Bool) : ℝ := ∑ i, ∑ k, indicator (a i k)
noncomputable def countB (b : K → J → Bool) : ℝ := ∑ j, ∑ k, indicator (b k j)
noncomputable def countC (c : I → J → Bool) : ℝ := ∑ i, ∑ j, indicator (c i j)

theorem loom_projection_bound (t : I → J → K → Bool)
    (a : I → K → Bool) (b : K → J → Bool) (c : I → J → Bool)
    (h : ∀ i j k, t i j k=true → a i k=true ∧ b k j=true ∧ c i j=true) :
    (tripCount t)^2 ≤ countC c * (countA a*countB b) := by
  have hdom : tripCount t ≤
      ∑ i,∑ j, indicator (c i j)*(∑ k, indicator (a i k)*indicator (b k j)) := by
    unfold tripCount
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    cases ht : t i j k
    · change indicator false ≤ _
      rw [show indicator false=0 by simp [indicator]]
      exact mul_nonneg (indicator_nonnegative _) (mul_nonneg (indicator_nonnegative _) (indicator_nonnegative _))
    · obtain ⟨ha,hb,hc⟩ := h i j k ht
      simp [indicator,ha,hb,hc]
  have hnon : 0 ≤ tripCount t := by
    unfold tripCount
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => indicator_nonnegative _
  have hs := pow_le_pow_left₀ hnon hdom 2
  have hCS := matrix_projection_CS (fun i k => indicator (a i k))
    (fun k j => indicator (b k j)) (fun i j => indicator (c i j))
  simp_rw [indicator_sq] at hCS
  exact hs.trans hCS

-- Every valid finite segment whose A,B,C projections fit within b words
-- each has <= b^(3/2) distinct classical multiplications. Bounds on exposure
-- per actual segment must be established by the memory schedule, not guessed.
theorem segment_square_bound (t : I → J → K → Bool)
    (a : I → K → Bool) (b : K → J → Bool) (c : I → J → Bool) (B : ℝ)
    (hB : 0≤B)
    (h : ∀ i j k, t i j k=true → a i k=true ∧ b k j=true ∧ c i j=true)
    (ha : countA a ≤ B) (hb : countB b ≤ B) (hc : countC c ≤ B) :
    (tripCount t)^2 ≤ B^3 := by
  have hs := loom_projection_bound t a b c h
  have han : 0≤countA a := by unfold countA; exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => indicator_nonnegative _
  have hbn : 0≤countB b := by unfold countB; exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => indicator_nonnegative _
  have hcn : 0≤countC c := by unfold countC; exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => indicator_nonnegative _
  have hab := mul_le_mul ha hb hbn hB
  have hmul := mul_le_mul hc hab (mul_nonneg han hbn) hB
  exact hs.trans (by convert hmul using 1; ring)

private theorem mask_count_le_pool {U : Type} [Fintype U]
    (mask : U → Bool) (code : U → Nat) (pool : Finset Nat)
    (hinj : Function.Injective code) (h : ∀ u, mask u=true → code u ∈ pool) :
    (∑ u, indicator (mask u)) ≤ (pool.card : ℝ) := by
  classical
  let s := (Finset.univ : Finset U).filter fun u => mask u=true
  have hsum : (∑ u, indicator (mask u)) = (s.card : ℝ) := by
    simpa only [indicator,s] using (Finset.sum_boole (R:=ℝ) (fun u => mask u=true) (Finset.univ : Finset U))
  have hsub : s.image code ⊆ pool := by
    intro x hx
    obtain ⟨u,hu,huEq⟩ := Finset.mem_image.1 hx
    rw [←huEq]
    exact h u (Finset.mem_filter.1 hu).2
  have hcard : s.card ≤ pool.card := by
    rw [←Finset.card_image_of_injective s hinj]
    exact Finset.card_le_card hsub
  rw [hsum]
  exact_mod_cast hcard

-- Actual valid phase cache trace supplies the three projections; no assumed
-- per-phase arithmetic bound enters the proof. The three exposure sets may
-- share storage, which only weakens this valid upper bound.
theorem valid_matrix_phase_bound (t : I → J → K → Bool)
    (a : I → K → Bool) (b : K → J → Bool) (c : I → J → Bool)
    (codeA : I×K → Nat) (codeB : J×K → Nat) (codeC : I×J → Nat)
    (hA : Function.Injective codeA) (hB : Function.Injective codeB) (hC : Function.Injective codeC)
    (warm out : Finset Nat) (es : List Event) (S : Nat)
    (htrace : replay warm es=some out) (hs : warm.card≤S) (hsread : readCount es≤S)
    (hAuse : ∀ i k, a i k=true → codeA (i,k) ∈ demanded es)
    (hBuse : ∀ j k, b k j=true → codeB (j,k) ∈ demanded es)
    (hCuse : ∀ i j, c i j=true → codeC (i,j) ∈ demanded es)
    (htrip : ∀ i j k, t i j k=true → a i k=true ∧ b k j=true ∧ c i j=true) :
    (tripCount t)^2 ≤ (2*(S : ℝ))^3 := by
  let pool := warm∪fetched es
  have hpool : pool.card≤2*S := by
    have h1 := Finset.card_union_le warm (fetched es)
    have h2 := fetched_card_le_count es
    dsimp [pool]; omega
  have hP : (pool.card : ℝ)≤2*(S : ℝ) := by exact_mod_cast hpool
  have hsub : demanded es⊆pool := trace_demands_warm_or_fetched es warm out htrace
  have hca := mask_count_le_pool (fun (p : I×K) => a p.1 p.2) codeA pool hA
    (fun p hp => hsub (hAuse p.1 p.2 hp))
  have hcb := mask_count_le_pool (fun (p : J×K) => b p.2 p.1) codeB pool hB
    (fun p hp => hsub (hBuse p.1 p.2 hp))
  have hcc := mask_count_le_pool (fun (p : I×J) => c p.1 p.2) codeC pool hC
    (fun p hp => hsub (hCuse p.1 p.2 hp))
  rw [Fintype.sum_prod_type] at hca hcb hcc
  exact segment_square_bound t a b c (2*(S : ℝ)) (by positivity) htrip
    (hca.trans hP) (hcb.trans hP) (hcc.trans hP)

end Matrix
-- For a partition of a verified execution into S-read full segments except
-- the last, distinct required multiplication count is bounded by phase sum.
-- A phase bound comes from valid_matrix_phase_bound, not from an assumed
-- communication lower bound. The final subtraction S is material.
theorem partition_communication_bound (P S Q : Nat) (hp : 0<P) (hs : 0<S)
    (W : ℝ) (F : Fin P → ℝ)
    (_hF0 : ∀ i, 0≤F i) (hF : ∀ i, (F i)^2≤(2*(S : ℝ))^3)
    (hWork : W≤∑ i, F i) (hFull : S*(P-1)≤Q) :
    W/(2*Real.sqrt (2*(S : ℝ))) - (S : ℝ) ≤ (Q : ℝ) := by
  have hS : 0 < (S : ℝ) := by exact_mod_cast hs
  let B := (2*(S : ℝ))*Real.sqrt (2*(S : ℝ))
  have hB : 0 < B := by dsimp [B]; positivity
  have hBsq : B^2=(2*(S : ℝ))^3 := by
    dsimp [B]
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  have h_each : ∀ i, F i≤B := by
    intro i
    have hFi := hF i
    rw [←hBsq] at hFi
    by_contra! hc
    have hh := pow_lt_pow_left₀ hc hB.le (by decide : (2:Nat)≠0)
    linarith
  have hsum : (∑ i, F i) ≤ (P:ℝ)*B := by
    calc
      _ ≤ ∑ _ : Fin P, B := Finset.sum_le_sum fun i _ => h_each i
      _ = _ := by simp
  have hW := hWork.trans hsum
  have hFullR : (S:ℝ)*((P:ℝ)-1)≤(Q:ℝ) := by
    have hsub : 1≤P := hp
    exact_mod_cast hFull
  have hWdiv : W/(2*Real.sqrt (2*(S:ℝ))) ≤ (P:ℝ)*(S:ℝ) := by
    apply (div_le_iff₀ (by positivity : 0<2*Real.sqrt (2*(S:ℝ)))).2
    dsimp [B] at hW
    convert hW using 1; ring
  nlinarith

end ScheduleLower473
