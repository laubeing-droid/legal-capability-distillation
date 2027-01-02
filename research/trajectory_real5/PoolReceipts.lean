import MultiPool

namespace PoolReceipts
open MultiPool
variable {C : Type} [Fintype C] [DecidableEq C]

/-- Per-pool receipt is bound to its physical id, separate cash conservation,
nonnegative amounts and eligibility. Order of pools is fixed by the legal plan;
within a pool list order of groups is the applicable descending priority. -/
def matchedTrace : List (Pool C) → List (PoolReceipt C) → Prop
  | [],[] => True
  | p::ps,t::ts =>
    t.id=p.id ∧ 0≤t.residue ∧ (∀ i,0≤t.paid i) ∧
    t.residue+total t.paid=p.amount ∧
    (∀ i,(∀ g∈p.groups,i∉g) → t.paid i=0) ∧
    matchedTrace ps ts
  | _,_ => False

theorem trace_exact (ps : List (Pool C)) (r : Bal C) (hr : ∀ i,0≤r i)
    (hp : ∀ p∈ps,0≤p.amount) : matchedTrace ps (runPools r ps).receipts := by
  induction ps generalizing r with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨hbal,hcash,hcons⟩ := group_run_invariant p.groups r p.amount hr (hp p (by simp))
    simp only [runPools,matchedTrace]
    exact ⟨True.intro,hcash,fun i=>(hbal i).2.1,hcons,
      fun i hi=>absent_not_paid p.groups r p.amount i hi,
      ih _ (fun i=>(hbal i).1) (fun t ht=>hp t (by simp [ht]))⟩

/-- A verified plan supplies a unique qualified priority rank for every
admitted claim; within one tier group membership is a finite set. -/
def qualified (p : Pool C) (allowed : Nat → C → Prop) : Prop :=
  ∀ g∈p.groups,∀ i∈g,allowed p.id i

theorem qualified_pool_only (p : Pool C) (r : Bal C) (allowed : Nat→C→Prop)
    (hq : qualified p allowed) (i : C) (hi : ¬allowed p.id i) :
    (runGroups r p.amount p.groups).paid i=0 :=
  absent_not_paid p.groups r p.amount i (fun g hg hm=>hi (hq g hg i hm))

/-- Distinct legal pool order can change distribution: no false global order
independence claim. Owners must provide allocation/competition order. -/
theorem pool_order_can_change_distribution :
    let r : Bal Bool := fun _=>1
    let p : Pool Bool := ⟨0,1,[{false,true}]⟩
    let q : Pool Bool := ⟨1,1,[{false}]⟩
    (runPools r [p,q]).paid true = 1/2 ∧
    (runPools r [q,p]).paid true=1 := by decide +kernel

end PoolReceipts
