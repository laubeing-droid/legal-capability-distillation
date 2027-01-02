import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open scoped BigOperators Topology
open Filter
namespace BeliefDisclosure410

-- One full common behavioral profile at every perturbation index, not separate
-- free posterior guesses at each information set.
structure History (I A : Type) where
  chance : ℝ
  moves : List (I×A)

def pathMass {I A} (σ : I→A→ℝ) (h : History I A) : ℝ :=
  h.chance * (h.moves.map fun x=>σ x.1 x.2).prod

def normProfile {I A} [Fintype A] (σ : I→A→ℝ) : Prop :=
  (∀ i a, 0≤σ i a) ∧ ∀ i, ∑ a, σ i a=1

def fullProfile {I A} [Fintype A] (σ : I→A→ℝ) : Prop :=
  (∀ i a, 0<σ i a) ∧ ∀ i, ∑ a, σ i a=1

theorem path_mass_pos {I A} (σ : I→A→ℝ) (h : History I A)
    (hc : 0<h.chance) (hs : ∀ i a,0<σ i a) : 0<pathMass σ h := by
  unfold pathMass
  apply mul_pos hc
  induction h.moves with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.prod_cons]; exact mul_pos (hs _ _) ih

def mixed {I A} (σ τ : I→A→ℝ) (ε : ℝ) (i : I) (a : A) :=
  (1-ε)*σ i a+ε*τ i a

theorem common_profile_full {I A} [Fintype A] (σ τ : I→A→ℝ)
    (hσ : normProfile σ) (hτ : fullProfile τ) (ε : ℝ) (he : 0<ε) (he1 : ε≤1) :
    fullProfile (mixed σ τ ε) := by
  constructor
  · intro i a
    unfold mixed
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr he1) (hσ.1 _ _)) (mul_pos he (hτ.1 _ _))
  · intro i
    unfold mixed
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,hσ.2 i,hτ.2 i,mul_one]
    ring

theorem mixed_profile_limit {I A} (σ τ : I→A→ℝ) (ε : Nat→ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) (i : I) (a : A) :
    Tendsto (fun n=>mixed σ τ (ε n) i a) atTop (𝓝 (σ i a)) := by
  have h := (((tendsto_const_nhds : Tendsto (fun _ : Nat=> (1:ℝ)) atTop (𝓝 1)).sub hε).mul (tendsto_const_nhds : Tendsto (fun _ : Nat=>σ i a) atTop (𝓝 (σ i a)))).add
    (hε.mul (tendsto_const_nhds : Tendsto (fun _ : Nat=>τ i a) atTop (𝓝 (τ i a))))
  simpa [mixed] using h

def infoMass {I A N} [DecidableEq N] (σ : I→A→ℝ) (hist : N→History I A) (nodes : Finset N) :=
  ∑ x∈nodes, pathMass σ (hist x)

noncomputable def bayesBelief {I A N} [DecidableEq N] (σ : I→A→ℝ) (hist : N→History I A)
    (nodes : Finset N) (x : N) :=
  if x∈nodes then pathMass σ (hist x)/infoMass σ hist nodes else 0

theorem full_profile_info_mass_pos {I A N} [Fintype A] [DecidableEq N]
    (σ : I→A→ℝ) (hist : N→History I A) (nodes : Finset N)
    (hs : fullProfile σ) (hn : nodes.Nonempty) (hc : ∀ x∈nodes, 0<(hist x).chance) :
    0 < infoMass σ hist nodes := by
  unfold infoMass
  exact Finset.sum_pos (fun x hx=>path_mass_pos σ _ (hc x hx) hs.1) hn

theorem bayes_normalized {I A N} [DecidableEq N] (σ : I→A→ℝ) (hist : N→History I A)
    (nodes : Finset N) (h : infoMass σ hist nodes≠0) :
    (∑ x∈nodes, bayesBelief σ hist nodes x)=1 := by
  unfold bayesBelief
  rw [Finset.sum_congr rfl (fun x hx=>if_pos hx)]
  simp only [div_eq_mul_inv, ←Finset.sum_mul]
  exact mul_inv_cancel₀ h

-- KW consistency uses a single sequence of complete profiles, all information
-- sets' Bayes beliefs converge along that sequence. This is a certificate
-- predicate, not an assertion that an arbitrary belief assignment is attainable.
def Consistent {I A N : Type} [DecidableEq N] [Fintype A]
    (hist : N→History I A) (info : I→Finset N) (σ : I→A→ℝ) (μ : I→N→ℝ) : Prop :=
  ∃ τ : Nat→I→A→ℝ,
    (∀ n, fullProfile (τ n)) ∧
    (∀ i a, Tendsto (fun n=>τ n i a) atTop (𝓝 (σ i a))) ∧
    (∀ i, ∀ n, 0 < infoMass (τ n) hist (info i)) ∧
    (∀ i x, Tendsto (fun n=>bayesBelief (τ n) hist (info i) x) atTop (𝓝 (μ i x)))

theorem common_tremble_consistency {I A N : Type} [Fintype A] [DecidableEq N]
    (hist : N→History I A) (info : I→Finset N) (σ τ : I→A→ℝ) (μ : I→N→ℝ)
    (hσ : normProfile σ) (hτ : fullProfile τ)
    (ε : Nat→ℝ) (hε : Tendsto ε atTop (𝓝 0)) (he : ∀ n,0<ε n ∧ ε n≤1)
    (hinfo : ∀ i, (info i).Nonempty)
    (hc : ∀ i x, x∈info i→0<(hist x).chance)
    (hμ : ∀ i x, Tendsto (fun n=>bayesBelief (mixed σ τ (ε n)) hist (info i) x) atTop (𝓝 (μ i x))) :
    Consistent hist info σ μ := by
  refine ⟨fun n=>mixed σ τ (ε n),?_,?_,?_,hμ⟩
  · intro n
    exact common_profile_full σ τ hσ hτ _ (he n).1 (he n).2
  · exact mixed_profile_limit σ τ ε hε
  · intro i n
    exact full_profile_info_mass_pos _ _ _ (common_profile_full σ τ hσ hτ _ (he n).1 (he n).2) (hinfo i) (hc i)

theorem same_information_set_same_consistent_belief {I A N} [Fintype A] [DecidableEq N]
    (hist : N→History I A) (info : I→Finset N) (σ : I→A→ℝ) (μ : I→N→ℝ)
    (h : Consistent hist info σ μ) (i j : I) (x : N) (he : info i=info j) : μ i x=μ j x := by
  obtain ⟨τ,_,_,_,hl⟩ := h
  have h1 := hl i x
  rw [he] at h1
  exact tendsto_nhds_unique h1 (hl j x)

-- On a reached information set the shared limit is exactly Bayes. On an
-- unreached set the same ratio can remain determined by the common tremble.
theorem path_mass_limit {I A} (τ : Nat→I→A→ℝ) (σ : I→A→ℝ) (h : History I A)
    (hc : ∀ i a, Tendsto (fun n=>τ n i a) atTop (𝓝 (σ i a))) :
    Tendsto (fun n=>pathMass (τ n) h) atTop (𝓝 (pathMass σ h)) := by
  unfold pathMass
  exact (tendsto_const_nhds : Tendsto (fun _ : Nat=>h.chance) atTop (𝓝 h.chance)).mul
    (tendsto_list_prod h.moves (fun x _=>hc x.1 x.2))

theorem reached_information_set_bayes_pinned {I A N} [Fintype A] [DecidableEq N]
    (hist : N→History I A) (info : I→Finset N) (σ : I→A→ℝ) (μ : I→N→ℝ)
    (h : Consistent hist info σ μ) (i : I) (x : N) (hr : infoMass σ hist (info i)≠0) :
    μ i x = bayesBelief σ hist (info i) x := by
  obtain ⟨τ,hf,hσ,hmass,hμ⟩ := h
  have hd : Tendsto (fun n=>infoMass (τ n) hist (info i)) atTop (𝓝 (infoMass σ hist (info i))) :=
    tendsto_finsetSum _ (fun y _=>path_mass_limit τ σ (hist y) hσ)
  by_cases hx : x∈info i
  · have ht := (path_mass_limit τ σ (hist x) hσ).div hd hr
    have hy := hμ i x
    simp only [bayesBelief,if_pos hx] at hy ⊢
    exact tendsto_nhds_unique hy ht
  · have hy := hμ i x
    simp only [bayesBelief,if_neg hx] at hy ⊢
    exact tendsto_nhds_unique hy tendsto_const_nhds

noncomputable def offBase (_ : Unit) (a : Bool) : ℝ := if a then 0 else 1
noncomputable def offUniform (_ : Unit) (_ : Bool) : ℝ := 1/2
noncomputable def offHist (x : Bool) : History Unit Bool :=
  ⟨if x then 2/3 else 1/3,[((),true)]⟩
def offInfo (_ : Unit) : Finset Bool := {false,true}
noncomputable def offBelief (_ : Unit) (x : Bool) : ℝ := if x then 2/3 else 1/3
noncomputable def eps (n : Nat) : ℝ := 1/(n+1)

theorem explicit_off_path_consistency :
    Consistent offHist offInfo offBase offBelief ∧ infoMass offBase offHist (offInfo ())=0 := by
  have hb : normProfile offBase := by
    constructor
    · intro i a; cases a <;> norm_num [offBase]
    · intro i; norm_num [offBase,Fintype.sum_bool]
  have hu : fullProfile offUniform := by
    constructor
    · intro i a; norm_num [offUniform]
    · intro i; norm_num [offUniform,Fintype.sum_bool]
  have he : ∀ n, 0<eps n ∧ eps n≤1 := by
    intro n
    constructor
    · unfold eps; positivity
    · unfold eps
      exact (div_le_iff₀ (by positivity : 0<(n:ℝ)+1)).2 (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hc : ∀ i x, x∈offInfo i→0<(offHist x).chance := by
    intro i x _; cases x <;> norm_num [offHist]
  have hi : ∀ i, (offInfo i).Nonempty := by intro i; exact ⟨false,by simp [offInfo]⟩
  constructor
  · refine common_tremble_consistency offHist offInfo offBase offUniform offBelief hb hu eps ?_ he hi hc ?_
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
    · intro i x
      have hratio : ∀ n, bayesBelief (mixed offBase offUniform (eps n)) offHist (offInfo i) x = offBelief i x := by
        intro n
        have en := (he n).1.ne'
        cases x <;> norm_num [bayesBelief,infoMass,offInfo,pathMass,offHist,mixed,offBase,offUniform,offBelief] <;>
          field_simp [en] <;> ring
      simp only [hratio,tendsto_const_nhds]
  · norm_num [infoMass,offBase,offHist,offInfo,pathMass]

-- A finite evidence state stores each participant's observation event. Private
-- acquisition changes only the recipient; public evidence intersects everyone's
-- own event and the likelihood can thereby change the opponent's posterior.
structure EvidenceState (P Ω : Type) where
  known : P→Finset Ω

def privateAcquire {P Ω} [DecidableEq P] [DecidableEq Ω] (st : EvidenceState P Ω)
    (p : P) (e : Finset Ω) : EvidenceState P Ω :=
  ⟨fun j=>if j=p then st.known j ∩ e else st.known j⟩

def publicDisclose {P Ω} [DecidableEq Ω] (st : EvidenceState P Ω) (e : Finset Ω) : EvidenceState P Ω :=
  ⟨fun j=>st.known j ∩ e⟩

noncomputable def posterior {P Ω} [DecidableEq Ω] (prior : Ω→ℝ) (st : EvidenceState P Ω)
    (p : P) (event : Finset Ω) : ℝ :=
  (∑ w∈st.known p ∩ event, prior w) / (∑ w∈st.known p, prior w)

theorem private_observation_opponent_unchanged {P Ω} [DecidableEq P] [DecidableEq Ω]
    (prior : Ω→ℝ) (st : EvidenceState P Ω) (p q : P) (e h : Finset Ω) (hne : q≠p) :
    posterior prior (privateAcquire st p e) q h=posterior prior st q h := by simp [posterior,privateAcquire,hne]

theorem public_observation_bayes_update {P Ω} [DecidableEq Ω]
    (prior : Ω→ℝ) (st : EvidenceState P Ω) (p : P) (e h : Finset Ω)
    (h0 : (∑ w∈st.known p, prior w)≠0) (h1 : (∑ w∈st.known p ∩ e, prior w)≠0) :
    posterior prior (publicDisclose st e) p h = posterior prior st p (e∩h)/posterior prior st p e := by
  unfold posterior publicDisclose
  simp only [Finset.inter_assoc]
  field_simp

noncomputable def demoPrior (_ : Bool) : ℝ := 1/2
def demoState : EvidenceState Bool Bool := ⟨fun _=>{false,true}⟩

theorem private_public_posteriors_differ :
    posterior demoPrior (privateAcquire demoState false {true}) true {true}=1/2 ∧
    posterior demoPrior (publicDisclose demoState {true}) true {true}=1 := by
  norm_num [posterior,privateAcquire,publicDisclose,demoState,demoPrior]

-- Finite weighted continuation decisions: explicit information state includes
-- opponent beliefs. Different actions have different transition kernels after
-- disclosure. Expected future receipts, not mere information, are optimized.
structure StopTree (S : Type) where
  stop : Nat→S→ℝ
  branches : Nat→S→List (ℝ×S)
  nonnegative : ∀ n s, ∀ z∈branches n s, 0≤z.1
  normalized : ∀ n s, ((branches n s).map Prod.fst).sum=1
  cost : Nat→S→ℝ

noncomputable def expected {S} (bs : List (ℝ×S)) (f : S→ℝ) : ℝ :=
  (bs.map fun z=>z.1*f z.2).sum

theorem expected_monotone {S} (bs : List (ℝ×S)) (f g : S→ℝ)
    (hw : ∀ z∈bs,0≤z.1) (h : ∀ z∈bs, f z.2≤g z.2) :
    expected bs f≤expected bs g := by
  induction bs with
  | nil => simp [expected]
  | cons z zs ih =>
    simp only [expected,List.map_cons,List.sum_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (h z List.mem_cons_self) (hw z List.mem_cons_self))
      (ih (fun t ht=>hw t (List.mem_cons_of_mem _ ht)) (fun t ht=>h t (List.mem_cons_of_mem _ ht)))

noncomputable def snellDisclosure {S} (g : StopTree S) : Nat→S→ℝ
  | 0,s => g.stop 0 s
  | n+1,s => max (g.stop (n+1) s) (expected (g.branches n s) (snellDisclosure g n)-g.cost n s)

noncomputable def policyReturn {S} (g : StopTree S) (stopNow : Nat→S→Bool) : Nat→S→ℝ
  | 0,s => g.stop 0 s
  | n+1,s =>
    if stopNow (n+1) s then g.stop (n+1) s
    else expected (g.branches n s) (policyReturn g stopNow n)-g.cost n s

theorem stochastic_stop_upper {S} (g : StopTree S) (π : Nat→S→Bool) (n : Nat) (s : S) :
    policyReturn g π n s≤snellDisclosure g n s := by
  induction n generalizing s with
  | zero => simp [policyReturn,snellDisclosure]
  | succ n ih =>
    simp only [policyReturn,snellDisclosure]
    split
    · exact le_max_left _ _
    · exact le_trans (sub_le_sub_right (expected_monotone _ _ _ (g.nonnegative n s) (fun z _=>ih z.2)) _) (le_max_right _ _)

noncomputable def optimalStop {S} (g : StopTree S) (n : Nat) (s : S) : Bool :=
  match n with
  | 0=>true
  | k+1=> decide (expected (g.branches k s) (snellDisclosure g k)-g.cost k s ≤ g.stop (k+1) s)

theorem stochastic_stop_attained {S} (g : StopTree S) (n : Nat) (s : S) :
    policyReturn g (optimalStop g) n s=snellDisclosure g n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [policyReturn,snellDisclosure,optimalStop,decide_eq_true_eq]
    have he : policyReturn g (optimalStop g) n=snellDisclosure g n := funext ih
    rw [he]
    split
    next h => exact (max_eq_left h).symm
    next h => exact (max_eq_right (le_of_not_ge h)).symm

end BeliefDisclosure410
