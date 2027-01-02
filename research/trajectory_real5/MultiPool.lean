import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace MultiPool
variable {C : Type} [Fintype C] [DecidableEq C]

abbrev Bal (C : Type) := C → ℚ

def total (r : Bal C) : ℚ := ∑ i, r i

def due (g : Finset C) (r : Bal C) : ℚ := ∑ i ∈ g, r i

/-- Actual group request and exact rational proportional rate. -/
def rate (g : Finset C) (r : Bal C) (cash : ℚ) : ℚ :=
  if due g r=0 then 0 else min cash (due g r) / due g r

def share (g : Finset C) (r : Bal C) (cash : ℚ) (i : C) : ℚ :=
  if i∈g then rate g r cash * r i else 0

def debit (g : Finset C) (r : Bal C) (cash : ℚ) : Bal C :=
  fun i => r i-share g r cash i

def left (g : Finset C) (r : Bal C) (cash : ℚ) : ℚ :=
  cash-min cash (due g r)

theorem due_nonneg (g : Finset C) (r : Bal C) (hr : ∀ i,0≤r i) : 0≤due g r :=
  Finset.sum_nonneg (fun i _ => hr i)

theorem rate_bounds (g : Finset C) (r : Bal C) (cash : ℚ)
    (hr : ∀ i,0≤r i) (hc : 0≤cash) : 0≤rate g r cash ∧ rate g r cash≤1 := by
  have hd := due_nonneg g r hr
  unfold rate
  by_cases h : due g r=0
  · simp [h]
  · rw [if_neg h]
    have hp : 0<due g r := lt_of_le_of_ne hd (Ne.symm h)
    exact ⟨div_nonneg (le_min hc hd) hd,(div_le_iff₀ hp).mpr (by simpa using min_le_right cash (due g r))⟩

theorem share_bounds (g : Finset C) (r : Bal C) (cash : ℚ) (hr : ∀ i,0≤r i)
    (hc : 0≤cash) (i : C) : 0≤share g r cash i ∧ share g r cash i≤r i := by
  obtain ⟨ha,hb⟩ := rate_bounds g r cash hr hc
  unfold share
  split
  · exact ⟨mul_nonneg ha (hr i),by simpa using mul_le_mul_of_nonneg_right hb (hr i)⟩
  · exact ⟨le_rfl,hr i⟩

theorem share_total (g : Finset C) (r : Bal C) (cash : ℚ) (hr : ∀ i,0≤r i)
    (hc : 0≤cash) : total (share g r cash)=min cash (due g r) := by
  have hsum : (∑ i ∈ g,share g r cash i)=(∑ i,share g r cash i) := by
    exact Finset.sum_subset (Finset.subset_univ g) (fun i _ hi => by simp [share,hi])
  unfold total
  rw [←hsum]
  have he : (∑ i ∈ g,share g r cash i)=∑ i ∈ g,rate g r cash*r i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [share,hi]
  rw [he,←Finset.mul_sum]
  change rate g r cash * due g r = min cash (due g r)
  unfold rate
  by_cases h : due g r=0
  · simp [h,hc]
  · rw [if_neg h]
    field_simp

theorem group_invariant (g : Finset C) (r : Bal C) (cash : ℚ) (hr : ∀ i,0≤r i)
    (hc : 0≤cash) :
    (∀ i,0≤debit g r cash i ∧ 0≤share g r cash i ∧ debit g r cash i+share g r cash i=r i)
    ∧ 0≤left g r cash ∧ left g r cash+total (share g r cash)=cash := by
  refine ⟨?_,?_,?_⟩
  · intro i
    obtain ⟨ha,hb⟩ := share_bounds g r cash hr hc i
    dsimp [debit]
    exact ⟨sub_nonneg.mpr hb,ha,sub_add_cancel _ _⟩
  · exact sub_nonneg.mpr (min_le_left _ _)
  · rw [share_total g r cash hr hc]
    exact sub_add_cancel _ _

theorem ineligible_zero (g : Finset C) (r : Bal C) (cash : ℚ) (i : C) (hi : i∉g) :
    share g r cash i=0 := by simp [share,hi]

theorem group_exhaustion (g : Finset C) (r : Bal C) (cash : ℚ)
    (h : cash≤due g r) : left g r cash=0 := by simp [left,min_eq_left h]

structure Allocation (C : Type) where
  remaining : Bal C
  paid : Bal C
  cash : ℚ

/-- Ordered groups from high to low. Each stage shares this one physical
pool's current cash and uses the global residual requests, not nominal requests. -/
def runGroups (r : Bal C) (cash : ℚ) : List (Finset C) → Allocation C
  | [] => ⟨r,fun _=>0,cash⟩
  | g::gs =>
    let next := runGroups (debit g r cash) (left g r cash) gs
    ⟨next.remaining,fun i => share g r cash i + next.paid i,next.cash⟩

theorem total_add (a b : Bal C) : total (fun i=>a i+b i)=total a+total b := by
  simp [total,Finset.sum_add_distrib]

theorem group_run_invariant (gs : List (Finset C)) (r : Bal C) (cash : ℚ)
    (hr : ∀ i,0≤r i) (hc : 0≤cash) :
    (∀ i,0≤(runGroups r cash gs).remaining i∧0≤(runGroups r cash gs).paid i∧
     (runGroups r cash gs).remaining i+(runGroups r cash gs).paid i=r i) ∧
     0≤(runGroups r cash gs).cash ∧
     (runGroups r cash gs).cash+total (runGroups r cash gs).paid=cash := by
  induction gs generalizing r cash with
  | nil => simp [runGroups,hr,hc,total]
  | cons g gs ih =>
    obtain ⟨hg,hleft,hcons⟩ := group_invariant g r cash hr hc
    obtain ⟨ht,hcash,heq⟩ := ih (debit g r cash) (left g r cash) (fun i=>(hg i).1) hleft
    refine ⟨?_,hcash,?_⟩
    · intro i
      obtain ⟨h1,h2,h3⟩ := hg i
      obtain ⟨h4,h5,h6⟩ := ht i
      simp only [runGroups]
      exact ⟨h4,add_nonneg h2 h5,by linarith⟩
    · simp only [runGroups,total_add]
      linarith

theorem group_run_zero (gs : List (Finset C)) (r : Bal C) (hr : ∀ i,0≤r i) :
    (runGroups r 0 gs).cash=0 ∧ ∀ i,(runGroups r 0 gs).paid i=0 := by
  obtain ⟨h,hcash,hall⟩ := group_run_invariant gs r 0 hr (by rfl)
  have hs : 0≤total (runGroups r 0 gs).paid := Finset.sum_nonneg (fun i _ => (h i).2.1)
  have hzero : total (runGroups r 0 gs).paid=0 := by linarith
  refine ⟨by linarith,?_⟩
  intro i
  have hi : (runGroups r 0 gs).paid i≤total (runGroups r 0 gs).paid :=
    Finset.single_le_sum (fun j _=>(h j).2.1) (Finset.mem_univ i)
  linarith [(h i).2.1]

theorem later_group_exhausted (g : Finset C) (gs : List (Finset C)) (r : Bal C) (cash : ℚ)
    (hr : ∀ i,0≤r i) (hc : 0≤cash) (h : cash≤due g r) :
    ∀ i,(runGroups (debit g r cash) (left g r cash) gs).paid i=0 := by
  rw [group_exhaustion g r cash h]
  exact (group_run_zero gs (debit g r cash)
    (fun i => (group_invariant g r cash hr hc).1 i |>.1)).2

theorem absent_not_paid (gs : List (Finset C)) (r : Bal C) (cash : ℚ) (i : C)
    (h : ∀ g∈gs,i∉g) : (runGroups r cash gs).paid i=0 := by
  induction gs generalizing r cash with
  | nil => rfl
  | cons g gs ih =>
    simp only [runGroups]
    rw [ineligible_zero g r cash i (h g (by simp)),
        ih _ _ (fun t ht=>h t (by simp [ht]))]
    simp

structure Pool (C : Type) where
  id : Nat
  amount : ℚ
  groups : List (Finset C)

structure PoolReceipt (C : Type) where
  id : Nat
  residue : ℚ
  paid : Bal C

structure Portfolio (C : Type) where
  remaining : Bal C
  paid : Bal C
  receipts : List (PoolReceipt C)

/-- Each physical pool is consumed exactly once. Qualifications and priority
groups are provided by the applicable rule; different pools may admit one debt. -/
def runPools (r : Bal C) : List (Pool C) → Portfolio C
  | [] => ⟨r,fun _=>0,[]⟩
  | p::ps =>
    let a := runGroups r p.amount p.groups
    let b := runPools a.remaining ps
    ⟨b.remaining,fun i=>a.paid i+b.paid i,⟨p.id,a.cash,a.paid⟩::b.receipts⟩

def checked (r : Bal C) (ps : List (Pool C)) : Option (Portfolio C) :=
  if (ps.map Pool.id).Nodup then some (runPools r ps) else none

def assets : List (Pool C) → ℚ
  | [] => 0
  | p::ps => p.amount+assets ps

def residues : List (PoolReceipt C) → ℚ
  | [] => 0
  | t::ts => t.residue+residues ts

def paidFor : List (PoolReceipt C) → Bal C
  | [] => fun _=>0
  | t::ts => fun i=>t.paid i+paidFor ts i

theorem portfolio_receipt_ids (ps : List (Pool C)) (r : Bal C) :
    (runPools r ps).receipts.map PoolReceipt.id=ps.map Pool.id := by
  induction ps generalizing r with
  | nil => rfl
  | cons p ps ih => simp [runPools,ih]

theorem portfolio_paid_trace (ps : List (Pool C)) (r : Bal C) :
    ∀ i,paidFor (runPools r ps).receipts i=(runPools r ps).paid i := by
  induction ps generalizing r with
  | nil => intro i; rfl
  | cons p ps ih => intro i; simp [runPools,paidFor,ih]

theorem portfolio_invariant (ps : List (Pool C)) (r : Bal C)
    (hr : ∀ i,0≤r i) (hp : ∀ p∈ps,0≤p.amount) :
    (∀ i,0≤(runPools r ps).remaining i ∧ 0≤(runPools r ps).paid i ∧
        (runPools r ps).remaining i+(runPools r ps).paid i=r i) ∧
     residues (runPools r ps).receipts+total (runPools r ps).paid=assets ps ∧
     (∀ t∈(runPools r ps).receipts,0≤t.residue ∧ ∀ i,0≤t.paid i) := by
  induction ps generalizing r with
  | nil => simp [runPools,hr,total,assets,residues]
  | cons p ps ih =>
    obtain ⟨ha,hcash,heq⟩ := group_run_invariant p.groups r p.amount hr (hp p (by simp))
    obtain ⟨hb,hcons,hrec⟩ := ih _ (fun i=>(ha i).1) (fun p hp'=>hp p (by simp [hp']))
    refine ⟨?_,?_,?_⟩
    · intro i
      obtain ⟨h1,h2,h3⟩ := ha i
      obtain ⟨h4,h5,h6⟩ := hb i
      simp only [runPools]
      exact ⟨h4,add_nonneg h2 h5,by linarith⟩
    · simp only [runPools,residues,total_add,assets]
      linarith
    · intro t ht
      simp only [runPools,List.mem_cons] at ht
      rcases ht with rfl|ht
      · exact ⟨hcash,fun i=>(ha i).2.1⟩
      · exact hrec t ht

theorem no_duplicate_pool (r : Bal C) (ps : List (Pool C)) (a : Portfolio C)
    (h : checked r ps=some a) :
    a.receipts.map PoolReceipt.id |>.Nodup := by
  unfold checked at h
  split at h
  · rename_i hn
    have he := Option.some.inj h
    subst a
    rw [portfolio_receipt_ids]
    exact hn
  · cases h

theorem repeated_pool_rejected (r : Bal C) (ps : List (Pool C))
    (h : ¬(ps.map Pool.id).Nodup) : checked r ps=none := by simp [checked,h]

theorem nominal_bound (ps : List (Pool C)) (r : Bal C)
    (hr : ∀ i,0≤r i) (hp : ∀ p∈ps,0≤p.amount) (i : C) :
    (runPools r ps).paid i≤r i := by
  obtain ⟨ha,_,_⟩ := portfolio_invariant ps r hr hp
  linarith [(ha i).1,(ha i).2.2]

end MultiPool
