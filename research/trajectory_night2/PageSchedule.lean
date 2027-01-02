import Std

namespace PageSchedule

abbrev Literal := Nat × Bool
abbrev Dependencies := Nat → List Literal
abbrev Answers := Nat → Bool
abbrev Known := Nat → Option Bool

/-- Independent logical applicability: no unknown answer can be read before
its field is itself applicable, nor may a later field be a prerequisite. -/
def Applicable (D : Dependencies) (x : Answers) (i : Nat) : Prop :=
  ∀ p ∈ D i, if h : p.1<i then x p.1=p.2 ∧ Applicable D x p.1 else False
termination_by i

theorem applicable_spec (D : Dependencies) (x : Answers) (i : Nat) :
    Applicable D x i ↔ ∀ p∈D i,p.1<i ∧ x p.1=p.2 ∧ Applicable D x p.1 := by
  rw [Applicable]
  constructor
  · intro h p hp
    have hh := h p hp
    split at hh
    · rename_i hlt
      exact ⟨hlt,hh.1,hh.2⟩
    · exact False.elim hh
  · intro h p hp
    obtain ⟨hlt,he,ha⟩ := h p hp
    simpa [hlt] using And.intro he ha

def maxList : List Nat → Nat
  | [] => 0
  | p::ps => max p (maxList ps)

theorem maxList_le_iff (rs : List Nat) (k : Nat) :
    maxList rs≤k ↔ ∀ r ∈ rs,r≤k := by
  induction rs with
  | nil => simp [maxList]
  | cons r rs ih => simp [maxList,Nat.max_le,ih]

theorem maxList_attained (rs : List Nat) (h : 0<maxList rs) :
    maxList rs ∈ rs := by
  induction rs with
  | nil => simp [maxList] at h
  | cons r rs ih =>
    by_cases hr : maxList rs≤r
    · simp [maxList,Nat.max_eq_left hr]
    · have hh : 0<maxList rs := by omega
      have he : maxList (r::rs)=maxList rs := by simp [maxList,Nat.max_eq_right (by omega : r≤maxList rs)]
      rw [he]; exact List.mem_cons_of_mem _ (ih hh)

/-- The independently defined topological dependency depth: zero denotes
inapplicable; otherwise 1 plus the longest prerequisite chain. -/
def depth (D : Dependencies) (x : Answers) (i : Nat) : Nat :=
  let rs := (D i).map (fun p =>
    if h : p.1<i then if x p.1=p.2 then depth D x p.1 else 0 else 0)
  if rs.all (fun r=>decide (0<r)) then maxList rs+1 else 0
termination_by i

def depths (D : Dependencies) (x : Answers) (i : Nat) : List Nat :=
  (D i).map (fun p =>
    if p.1<i then if x p.1=p.2 then depth D x p.1 else 0 else 0)

theorem depth_unfold (D : Dependencies) (x : Answers) (i : Nat) :
    depth D x i = if (depths D x i).all (fun r=>decide (0<r)) then maxList (depths D x i)+1 else 0 := by
  rw [depth]; rfl

theorem deps_positive_iff (D : Dependencies) (x : Answers) (i : Nat) :
    ((depths D x i).all (fun r=>decide (0<r)) = true) ↔
      ∀ p∈D i,p.1<i ∧ x p.1=p.2 ∧ 0<depth D x p.1 := by
  simp only [depths,List.all_eq_true,List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,decide_eq_true_eq]
  constructor
  · intro h p hp
    have ht := h p hp
    split at ht
    · rename_i hlt
      split at ht
      · rename_i he
        exact ⟨hlt,he,ht⟩
      · omega
    · omega
  · intro h p hp
    obtain ⟨hlt,he,hh⟩ := h p hp
    simpa [hlt,he] using hh

theorem depth_positive_iff (D : Dependencies) (x : Answers) (i : Nat) :
    0<depth D x i ↔ Applicable D x i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [depth_unfold D x i]
    split
    · rename_i h
      constructor
      · intro _
        apply (applicable_spec D x i).mpr
        intro p hp
        obtain ⟨hlt,he,hpos⟩ := (deps_positive_iff D x i).mp h p hp
        exact ⟨hlt,he,(ih p.1 hlt).mp hpos⟩
      · intro _; omega
    · rename_i h
      constructor
      · omega
      · intro ha
        exfalso
        apply h
        apply (deps_positive_iff D x i).mpr
        have hh := (applicable_spec D x i).mp ha
        intro p hp
        obtain ⟨hlt,he,happ⟩ := hh p hp
        exact ⟨hlt,he,(ih p.1 hlt).mpr happ⟩

theorem depth_threshold (D : Dependencies) (x : Answers) (i k : Nat) :
    (0<depth D x i ∧ depth D x i≤k+1) ↔
    ∀ p∈D i,p.1<i ∧ x p.1=p.2 ∧ 0<depth D x p.1 ∧ depth D x p.1≤k := by
  rw [depth_unfold D x i]
  split
  · rename_i h
    have hp := (deps_positive_iff D x i).mp h
    constructor
    · intro ht p hm
      obtain ⟨hlt,he,hpos⟩ := hp p hm
      have hmax : maxList (depths D x i)≤k := by omega
      have hmem : depth D x p.1∈depths D x i := by
        apply List.mem_map.mpr
        exact ⟨p,hm,by simp [hlt,he]⟩
      exact ⟨hlt,he,hpos,(maxList_le_iff _ _).mp hmax _ hmem⟩
    · intro hb
      have hmax : maxList (depths D x i)≤k := by
        apply (maxList_le_iff _ _).mpr
        intro r hr
        obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hr
        obtain ⟨hlt,he,_,hdep⟩ := hb p hp'
        simpa [hlt,he] using hdep
      exact ⟨by omega,by omega⟩
  · rename_i h
    constructor
    · omega
    · intro hb
      exfalso
      apply h
      exact (deps_positive_iff D x i).mpr (fun p hp => ⟨(hb p hp).1,(hb p hp).2.1,(hb p hp).2.2.1⟩)

def Topological (D : Dependencies) (n : Nat) : Prop :=
  ∀ i<n,∀ p∈D i,p.1<i

def eligible (D : Dependencies) (n : Nat) (known : Known) (i : Nat) : Bool :=
  decide (i<n ∧ known i = none) &&
    (D i).all (fun p => known p.1 == some p.2)

def page (D : Dependencies) (n : Nat) (known : Known) : List Nat :=
  (List.range n).filter (eligible D n known)

/-- Only once the full page is selected are its actual values read. -/
def submit (D : Dependencies) (n : Nat) (x : Answers) (known : Known) : Known :=
  fun i => if eligible D n known i then some (x i) else known i

def run (D : Dependencies) (n : Nat) (x : Answers) : Nat → Known
  | 0 => fun _=>none
  | k+1 => submit D n x (run D n x k)

theorem eligible_iff (D : Dependencies) (n : Nat) (known : Known) (i : Nat) :
    eligible D n known i = true ↔ i<n ∧ known i=none ∧ ∀ p∈D i,known p.1=some p.2 := by
  simp [eligible,List.all_eq_true,and_assoc]

theorem page_exact (D : Dependencies) (n : Nat) (known : Known) (i : Nat) :
    i∈page D n known ↔ i<n ∧ known i=none ∧ ∀ p∈D i,known p.1=some p.2 := by
  simp [page,eligible_iff,and_assoc]

def KnownAt (D : Dependencies) (n : Nat) (x : Answers) (k : Nat) (known : Known) : Prop :=
  ∀ i, known i=if i<n ∧ 0<depth D x i ∧ depth D x i≤k then some (x i) else none

theorem prerequisites_iff (D : Dependencies) (n : Nat) (x : Answers) (k : Nat)
    (known : Known) (hknown : KnownAt D n x k known)
    (ht : Topological D n) (i : Nat) (hi : i<n) :
    (∀ p∈D i,known p.1=some p.2) ↔
      ∀ p∈D i,p.1<i ∧ x p.1=p.2 ∧ 0<depth D x p.1 ∧ depth D x p.1≤k := by
  constructor
  · intro h p hp
    have hb := h p hp
    rw [hknown p.1] at hb
    split at hb
    · rename_i he
      exact ⟨ht i hi p hp,Option.some.inj hb,he.2.1,he.2.2⟩
    · cases hb
  · intro h p hp
    obtain ⟨hlt,he,hpos,hdep⟩ := h p hp
    rw [hknown p.1,if_pos ⟨by omega,hpos,hdep⟩,he]

theorem submit_invariant (D : Dependencies) (n : Nat) (x : Answers) (k : Nat)
    (known : Known) (hknown : KnownAt D n x k known) (ht : Topological D n) :
    KnownAt D n x (k+1) (submit D n x known) := by
  intro i
  unfold submit
  by_cases hi : i<n
  · have hpre := prerequisites_iff D n x k known hknown ht i hi
    have hdepth := depth_threshold D x i k
    by_cases hp : 0<depth D x i ∧ depth D x i≤k
    · have hval := hknown i
      rw [if_pos ⟨hi,hp⟩] at hval
      have hnot : eligible D n known i ≠ true := by
        intro he
        have h := (eligible_iff D n known i).mp he
        rw [hval] at h
        cases h.2.1
      rw [if_neg hnot, hval, if_pos ⟨hi,hp.1,by omega⟩]
    · have hval := hknown i
      rw [if_neg (fun h=>hp h.2)] at hval
      by_cases ha : 0<depth D x i ∧ depth D x i≤k+1
      · have he : eligible D n known i=true :=
          (eligible_iff D n known i).mpr ⟨hi,hval,hpre.mpr (hdepth.mp ha)⟩
        rw [if_pos he,if_pos ⟨hi,ha⟩]
      · have he : eligible D n known i≠true := by
          intro he'
          exact ha (hdepth.mpr (hpre.mp ((eligible_iff D n known i).mp he').2.2))
        rw [if_neg he,hval,if_neg (fun h=>ha h.2)]
  · have he : eligible D n known i ≠ true := fun h=>hi ((eligible_iff D n known i).mp h).1
    rw [if_neg he,hknown i,if_neg (fun h=>hi h.1),if_neg (fun h=>hi h.1)]

theorem greedy_exact (D : Dependencies) (n : Nat) (x : Answers) (ht : Topological D n) (k : Nat) :
    KnownAt D n x k (run D n x k) := by
  induction k with
  | zero =>
    intro i
    simp only [run]
    split <;> simp_all <;> omega
  | succ k ih => exact submit_invariant D n x k _ ih ht

theorem greedy_safety (D : Dependencies) (n : Nat) (x : Answers) (ht : Topological D n) (k i : Nat)
    (v : Bool) (h : run D n x k i = some v) : i<n ∧ Applicable D x i ∧ v=x i := by
  rw [greedy_exact D n x ht k i] at h
  split at h
  · rename_i hc
    exact ⟨hc.1,(depth_positive_iff D x i).mp hc.2.1,(Option.some.inj h).symm⟩
  · cases h

theorem depth_le_index (D : Dependencies) (x : Answers) (i : Nat) :
    depth D x i≤i+1 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [depth_unfold D x i]
    split
    · have hmax : maxList (depths D x i)≤i := by
        apply (maxList_le_iff _ _).mpr
        intro r hr
        obtain ⟨p,_,rfl⟩ := List.mem_map.mp hr
        split
        · rename_i hlt
          split
          · have h := ih p.1 hlt; omega
          · omega
        · omega
      omega
    · omega

theorem greedy_complete (D : Dependencies) (n : Nat) (x : Answers) (ht : Topological D n)
    (i : Nat) (hi : i<n) (ha : Applicable D x i) :
    run D n x n i=some (x i) := by
  have hp := (depth_positive_iff D x i).mpr ha
  have hb := depth_le_index D x i
  rw [greedy_exact D n x ht n i,if_pos ⟨hi,hp,by omega⟩]

/-- Longest finite chain in the applicable dependency graph. -/
inductive Chain (D : Dependencies) (x : Answers) : Nat → Nat → Prop
  | start (i : Nat) (h : Applicable D x i) : Chain D x i 1
  | extend (j i k : Nat) (hi : Applicable D x i)
      (hp : ∃ b,(j,b)∈D i) (hc : Chain D x j k) : Chain D x i (k+1)

theorem chain_length_le_depth (D : Dependencies) (x : Answers) (i k : Nat)
    (hc : Chain D x i k) : k≤depth D x i := by
  induction hc with
  | start i ha => have hh := (depth_positive_iff D x i).mpr ha; omega
  | extend j i k ha hp hc ih =>
    have hpos := (depth_positive_iff D x i).mpr ha
    obtain ⟨b,hb⟩ := hp
    have hdepth := depth_threshold D x i (depth D x i-1)
    have h := (hdepth.mp ⟨hpos,by omega⟩) (j,b) hb
    have hh := h.2.2.2
    change depth D x j≤depth D x i-1 at hh
    omega

end PageSchedule
