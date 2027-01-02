import PageSchedule

namespace PageOptimality
open PageSchedule

theorem depth_predecessor (D : Dependencies) (x : Answers) (i : Nat)
    (h : 1<depth D x i) :
    ∃ p∈D i,p.1<i ∧ depth D x p.1+1=depth D x i := by
  rw [depth_unfold] at h
  split at h
  · rename_i he
    have hm : 0<maxList (depths D x i) := by omega
    obtain ⟨p,hp,heq⟩ := List.mem_map.mp (maxList_attained _ hm)
    obtain ⟨hlt,hx,hpos⟩ := (deps_positive_iff D x i).mp he p hp
    simp [hlt,hx] at heq
    rw [depth_unfold,if_pos he]
    exact ⟨p,hp,hlt,congrArg (·+1) heq⟩
  · omega

theorem chain_attains_depth (D : Dependencies) (x : Answers) (i : Nat)
    (ha : Applicable D x i) : Chain D x i (depth D x i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have hp := (depth_positive_iff D x i).mpr ha
    by_cases he : depth D x i=1
    · rw [he]; exact Chain.start i ha
    · obtain ⟨p,hp,hlt,heq⟩ := depth_predecessor D x i (by omega)
      have ha' := ((applicable_spec D x i).mp ha p hp).2.2
      rw [←heq]
      exact Chain.extend p.1 i _ ha ⟨p.2,by cases p; exact hp⟩ (ih p.1 hlt ha')

theorem level_exists (D : Dependencies) (x : Answers) (i l : Nat)
    (hl : 0<l) (h : l≤depth D x i) :
    ∃ j≤i,depth D x j=l := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases he : depth D x i=l
    · exact ⟨i,Nat.le_refl _,he⟩
    · obtain ⟨p,_,hlt,heq⟩ := depth_predecessor D x i (by omega)
      obtain ⟨j,hji,hdep⟩ := ih p.1 hlt (by omega)
      exact ⟨j,by omega,hdep⟩

def maxDepth (D : Dependencies) (x : Answers) (n : Nat) : Nat :=
  maxList ((List.range n).map (depth D x))

theorem depth_le_max (D : Dependencies) (x : Answers) (n i : Nat) (hi : i<n) :
    depth D x i≤maxDepth D x n := by
  have hmem : depth D x i ∈ (List.range n).map (depth D x) :=
    List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  exact (maxList_le_iff _ _).mp (Nat.le_refl _) _ hmem

theorem max_depth_attained (D : Dependencies) (x : Answers) (n : Nat)
    (h : 0<maxDepth D x n) :
    ∃ i<n, depth D x i=maxDepth D x n := by
  obtain ⟨i,hi,he⟩ := List.mem_map.mp (maxList_attained _ h)
  exact ⟨i,List.mem_range.mp hi,he⟩

theorem max_depth_is_longest_chain (D : Dependencies) (x : Answers) (n : Nat) :
    (∀ i<n,∀ l, Chain D x i l → l≤maxDepth D x n) ∧
    (0<maxDepth D x n → ∃ i<n,Chain D x i (maxDepth D x n)) := by
  constructor
  · intro i hi l hc
    exact Nat.le_trans (chain_length_le_depth D x i l hc) (depth_le_max D x n i hi)
  · intro hmax
    obtain ⟨i,hi,he⟩ := max_depth_attained D x n hmax
    have ha := (depth_positive_iff D x i).mp (by omega)
    exact ⟨i,hi,he ▸ chain_attains_depth D x i ha⟩

theorem greedy_page_exact_level (D : Dependencies) (x : Answers) (n k i : Nat)
    (ht : Topological D n) :
    i∈page D n (run D n x k) ↔ i<n ∧ depth D x i=k+1 := by
  rw [page_exact]
  constructor
  · rintro ⟨hi,hunknown,hpre⟩
    have h := (prerequisites_iff D n x k _ (greedy_exact D n x ht k) ht i hi).mp hpre
    obtain ⟨hpos,hbound⟩ := (depth_threshold D x i k).mpr h
    rw [greedy_exact D n x ht k i] at hunknown
    split at hunknown
    · cases hunknown
    · rename_i he
      exact ⟨hi,by omega⟩
  · rintro ⟨hi,he⟩
    have hpre := (depth_threshold D x i k).mp (by omega)
    refine ⟨hi,?_,(prerequisites_iff D n x k _ (greedy_exact D n x ht k) ht i hi).mpr hpre⟩
    rw [greedy_exact D n x ht k i,if_neg]
    intro h; omega

theorem greedy_pages_nonempty_iff (D : Dependencies) (x : Answers) (n k : Nat)
    (ht : Topological D n) :
    page D n (run D n x k) ≠ [] ↔ k<maxDepth D x n := by
  constructor
  · intro h
    cases he : page D n (run D n x k) with
    | nil => exact False.elim (h he)
    | cons i is =>
      have hi : i∈page D n (run D n x k) := by simp [he]
      obtain ⟨hi,hl⟩ := (greedy_page_exact_level D x n k i ht).mp hi
      have hh := depth_le_max D x n i hi
      omega
  · intro hk hnil
    obtain ⟨i,hi,he⟩ := max_depth_attained D x n (by omega)
    obtain ⟨j,hji,hdepth⟩ := level_exists D x i (k+1) (by omega) (by omega)
    have hm := (greedy_page_exact_level D x n k j ht).mpr ⟨by omega,hdepth⟩
    rw [hnil] at hm
    simp at hm

theorem greedy_exact_completion (D : Dependencies) (x : Answers) (n : Nat) (ht : Topological D n)
    (i : Nat) (hi : i<n) (ha : Applicable D x i) :
    run D n x (maxDepth D x n) i=some (x i) := by
  rw [greedy_exact D n x ht (maxDepth D x n) i,
      if_pos ⟨hi,(depth_positive_iff D x i).mpr ha,depth_le_max D x n i hi⟩]

/-- Any alternative policy chooses a nonempty subset of the currently
eligible fields. Its source code cannot read the current page's answers
until after the chosen list is fixed. -/
def legalPage (D : Dependencies) (n : Nat) (known : Known) (q : List Nat) : Prop :=
  q≠[] ∧ q.Nodup ∧ ∀ i∈q, i∈page D n known

def submitChosen (x : Answers) (known : Known) (q : List Nat) : Known :=
  fun i => if i∈q then some (x i) else known i

def chosenRun (x : Answers) : Known → List (List Nat) → Known
  | s,[] => s
  | s,q::qs => chosenRun x (submitChosen x s q) qs

def LegalSchedule (D : Dependencies) (n : Nat) (x : Answers) : Known → List (List Nat) → Prop
  | _,[] => True
  | s,q::qs => legalPage D n s q ∧ LegalSchedule D n x (submitChosen x s q) qs

def BoundedKnown (D : Dependencies) (n : Nat) (x : Answers) (k : Nat) (s : Known) : Prop :=
  ∀ i v,s i=some v → i<n ∧ 0<depth D x i ∧ depth D x i≤k ∧ v=x i

theorem submit_chosen_bound (D : Dependencies) (x : Answers) (n k : Nat)
    (s : Known) (q : List Nat) (hs : BoundedKnown D n x k s)
    (hq : legalPage D n s q) (ht : Topological D n) :
    BoundedKnown D n x (k+1) (submitChosen x s q) := by
  intro i v hv
  unfold submitChosen at hv
  split at hv
  · rename_i hi
    obtain ⟨hin,_,hpre⟩ := (page_exact D n s i).mp (hq.2.2 i hi)
    have hdepth := (depth_threshold D x i k).mpr (fun p hp => by
      obtain ⟨_,hpos,hb,hv⟩ := hs p.1 p.2 (hpre p hp)
      exact ⟨ht i hin p hp,hv.symm,hpos,hb⟩)
    exact ⟨hin,hdepth.1,hdepth.2,(Option.some.inj hv).symm⟩
  · obtain ⟨hi,hpos,hb,he⟩ := hs i v hv
    exact ⟨hi,hpos,by omega,he⟩

theorem chosen_run_bound (D : Dependencies) (x : Answers) (n k : Nat)
    (s : Known) (qs : List (List Nat)) (hs : BoundedKnown D n x k s)
    (hq : LegalSchedule D n x s qs) (ht : Topological D n) :
    BoundedKnown D n x (k+qs.length) (chosenRun x s qs) := by
  induction qs generalizing s k with
  | nil => exact hs
  | cons q qs ih =>
    obtain ⟨hq1,hq2⟩ := hq
    have ht1 := ih (k+1) (submitChosen x s q) (submit_chosen_bound D x n k s q hs hq1 ht) hq2
    have he : k+(q::qs).length = k+1+qs.length := by simp; omega
    rw [he]
    exact ht1

def Complete (D : Dependencies) (n : Nat) (x : Answers) (s : Known) : Prop :=
  ∀ i<n,Applicable D x i → s i=some (x i)

theorem alternative_page_lower_bound (D : Dependencies) (x : Answers) (n : Nat)
    (qs : List (List Nat)) (ht : Topological D n)
    (hq : LegalSchedule D n x (fun _=>none) qs)
    (hc : Complete D n x (chosenRun x (fun _=>none) qs)) :
    maxDepth D x n≤qs.length := by
  have hb := chosen_run_bound D x n 0 (fun _=>none) qs
      (by intro i v h; cases h) hq ht
  unfold maxDepth
  apply (maxList_le_iff _ _).mpr
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  by_cases hp : 0<depth D x i
  · have he := hc i (List.mem_range.mp hi) ((depth_positive_iff D x i).mp hp)
    have hh := hb i (x i) he
    omega
  · omega

/-- Binary submission constraints are active only when both fields apply.
A violation is returned false, never silently repaired or treated as success. -/
structure Constraint where
  a : Nat
  b : Nat
  permits : Bool → Bool → Bool

def checkOne (s : Known) (c : Constraint) : Bool :=
  match s c.a,s c.b with
  | some va,some vb => c.permits va vb
  | _,_ => true

def checkAll (s : Known) (cs : List Constraint) : Bool :=
  cs.all (checkOne s)

def originalCheck (D : Dependencies) (x : Answers) (cs : List Constraint) : Prop :=
  ∀ c∈cs, Applicable D x c.a → Applicable D x c.b → c.permits (x c.a) (x c.b)=true

theorem greedy_constraints_exact (D : Dependencies) (x : Answers) (n : Nat)
    (ht : Topological D n) (cs : List Constraint)
    (hidx : ∀ c∈cs,c.a<n ∧ c.b<n) :
    checkAll (run D n x (maxDepth D x n)) cs=true ↔ originalCheck D x cs := by
  simp only [checkAll,List.all_eq_true,originalCheck]
  constructor
  · intro h c hc ha hb
    have h := h c hc
    unfold checkOne at h
    rw [greedy_exact_completion D x n ht c.a (hidx c hc).1 ha,
      greedy_exact_completion D x n ht c.b (hidx c hc).2 hb] at h
    exact h
  · intro h c hc
    by_cases ha : Applicable D x c.a
    · by_cases hb : Applicable D x c.b
      · unfold checkOne
        rw [greedy_exact_completion D x n ht c.a (hidx c hc).1 ha,
          greedy_exact_completion D x n ht c.b (hidx c hc).2 hb]
        exact h c hc ha hb
      · have hnone : run D n x (maxDepth D x n) c.b=none := by
          rw [greedy_exact D n x ht (maxDepth D x n) c.b]
          exact if_neg (fun he=>hb ((depth_positive_iff D x c.b).mp he.2.1))
        unfold checkOne
        rw [hnone]
        cases run D n x (maxDepth D x n) c.a <;> rfl
    · have hnone : run D n x (maxDepth D x n) c.a=none := by
        rw [greedy_exact D n x ht (maxDepth D x n) c.a]
        exact if_neg (fun he=>ha ((depth_positive_iff D x c.a).mp he.2.1))
      unfold checkOne
      rw [hnone]

theorem greedy_violation_explicit (D : Dependencies) (x : Answers) (n : Nat)
    (ht : Topological D n) (cs : List Constraint)
    (hidx : ∀ c∈cs,c.a<n ∧ c.b<n)
    (hbad : ∃ c∈cs,Applicable D x c.a ∧ Applicable D x c.b ∧ c.permits (x c.a) (x c.b)=false) :
    checkAll (run D n x (maxDepth D x n)) cs=false := by
  obtain ⟨c,hc,ha,hb,hf⟩ := hbad
  cases he : checkAll (run D n x (maxDepth D x n)) cs
  · rfl
  · have hh := (greedy_constraints_exact D x n ht cs hidx).mp he c hc ha hb
    rw [hf] at hh
    cases hh

def independent : Dependencies := fun _ => []
def serial : Dependencies := fun i => if i=0 then [] else [(0,true)]
def yes : Answers := fun _=>true
def no : Answers := fun _=>false

theorem independent_one_page : maxDepth independent yes 2=1 := by
  change maxList [depth independent yes 0,depth independent yes 1]=1
  have h0 : depth independent yes 0=1 := by rw [depth_unfold]; rfl
  have h1 : depth independent yes 1=1 := by rw [depth_unfold]; rfl
  rw [h0,h1]
  decide

theorem serial_two_pages : maxDepth serial yes 2=2 := by
  change maxList [depth serial yes 0,depth serial yes 1]=2
  have h0 : depth serial yes 0=1 := by rw [depth_unfold]; rfl
  have h1 : depth serial yes 1=2 := by rw [depth_unfold]; simp [depths,serial,yes,h0,maxList]
  rw [h0,h1]
  decide

theorem closed_branch_one_page : maxDepth serial no 2=1 := by
  change maxList [depth serial no 0,depth serial no 1]=1
  have h0 : depth serial no 0=1 := by rw [depth_unfold]; rfl
  have h1 : depth serial no 1=0 := by rw [depth_unfold]; simp [depths,serial,no]
  rw [h0,h1]
  decide

theorem single_field_cap_counterexample :
    page independent 2 (run independent 2 yes 0)=[0,1] ∧
    (chosenRun yes (fun _=>none) [[0]]) 1=none := by decide

end PageOptimality
