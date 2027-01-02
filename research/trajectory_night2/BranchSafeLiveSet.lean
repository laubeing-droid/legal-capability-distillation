import Std

namespace BranchSafeLiveSet

structure Key where
  id : Nat
  version : Nat
  deriving DecidableEq, Repr

abbrev Store := List (Key × Nat)

def read (s : Store) (k : Key) : Option Nat :=
  match s with
  | [] => none
  | (q,v)::rest => if q = k then some v else read rest k

def readAll (s : Store) : List Key → Option (List Nat)
  | [] => some []
  | k::ks => do
      let v ← read s k
      let vs ← readAll s ks
      return v::vs

def EquivOn (a b : Store) (keys : List Key) : Prop :=
  ∀ k ∈ keys, read a k = read b k

theorem readAll_agree (s t : Store) (keys : List Key)
    (h : EquivOn s t keys) : readAll s keys = readAll t keys := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
      simp only [readAll]
      rw [h k (by simp),ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

structure Action where
  eventId : Nat
  prerequisiteEvents : List Nat
  reads : List Key
  writes : Key
  -- Pure value function, with exactly the listed input positions.
  operation : List Nat → Nat

structure Machine where
  store : Store
  used : List Key
  completed : List Nat

def step (s : Machine) (a : Action) : Option Machine :=
  if (a.prerequisiteEvents.all s.completed.contains) ∧
     a.eventId ∉ s.completed ∧ a.writes ∉ s.used then
    match readAll s.store a.reads with
    | none => none
    | some vs => some ⟨(a.writes,a.operation vs)::s.store,
                         a.writes::s.used,a.eventId::s.completed⟩
  else none

def run (s : Machine) : List Action → Option Machine
  | [] => some s
  | a::as => do
      let next ← step s a
      run next as

def needed (roots : List Key) : List Action → List Key
  | [] => roots
  | a::as => a.reads ++ (needed roots as).filter (fun k => k != a.writes)

theorem needed_reads (roots : List Key) (a : Action) (as : List Action) :
    ∀ k ∈ a.reads, k ∈ needed roots (a::as) :=
  fun k h => List.mem_append_left _ h

theorem needed_future (roots : List Key) (a : Action) (as : List Action) :
    ∀ k ∈ needed roots as, k ≠ a.writes → k ∈ needed roots (a::as) := by
  intro k hk hn
  exact List.mem_append_right _ (List.mem_filter.mpr ⟨hk,by simp [hn]⟩)

theorem step_preserves_needed_correspondence (s t s' : Machine) (a : Action) (as : List Action)
    (roots : List Key) (hu : s.used = t.used) (hc : s.completed = t.completed)
    (h : EquivOn s.store t.store (needed roots (a::as)))
    (hs : step s a = some s') :
    ∃ t', step t a = some t' ∧ s'.used = t'.used ∧ s'.completed = t'.completed ∧
      EquivOn s'.store t'.store (needed roots as) := by
  have hread := readAll_agree s.store t.store a.reads
    (fun k hk => h k (needed_reads _ _ _ _ hk))
  unfold step at hs
  split at hs
  · rename_i hguard
    cases hv : readAll s.store a.reads with
    | none => simp [hv] at hs
    | some values =>
      simp [hv] at hs
      subst s'
      have hg : (a.prerequisiteEvents.all t.completed.contains) ∧ a.eventId ∉ t.completed ∧ a.writes ∉ t.used := by
        simpa [← hu,← hc] using hguard
      refine ⟨⟨(a.writes,a.operation values)::t.store,a.writes::t.used,a.eventId::t.completed⟩,?_,by simp [hu],by simp [hc],?_⟩
      · simp [step,hg,← hread,hv]
      · intro k hk
        by_cases he : a.writes = k
        · simp [read,he]
        · simp [read,he]
          exact h k (needed_future _ _ _ _ hk (Ne.symm he))
  · contradiction

theorem retained_run_sound (s t s' : Machine) (as : List Action) (roots : List Key)
    (hu : s.used = t.used) (hc : s.completed = t.completed)
    (h : EquivOn s.store t.store (needed roots as))
    (hs : run s as = some s') :
    ∃ t', run t as = some t' ∧ s'.used = t'.used ∧ s'.completed = t'.completed ∧
      EquivOn s'.store t'.store roots := by
  induction as generalizing s t with
  | nil =>
      simp [run] at hs
      subst s'
      exact ⟨t,rfl,hu,hc,h⟩
  | cons a as ih =>
      cases hstep : step s a with
      | none => simp [run,hstep] at hs
      | some mid =>
          obtain ⟨mid',ht',hu',hc',hnext⟩ := step_preserves_needed_correspondence s t mid a as roots hu hc h hstep
          have hrest : run mid as = some s' := by simpa [run,hstep] using hs
          obtain ⟨t',hr,hu'',hc'',hfinal⟩ := ih mid mid' hu' hc' hnext hrest
          exact ⟨t',by simpa [run,ht'] using hr,hu'',hc'',hfinal⟩

def retain (store : Store) (keys : List Key) : Store :=
  store.filter (fun x => keys.contains x.1)

theorem retained_read_exact (store : Store) (keys : List Key) (k : Key)
    (hk : k ∈ keys) : read (retain store keys) k = read store k := by
  induction store with
  | nil => rfl
  | cons x xs ih =>
      rcases x with ⟨q,v⟩
      simp [retain] at ih
      by_cases hq : q ∈ keys
      · simp [retain,hq,read,ih]
      · have hne : q ≠ k := fun h => hq (h ▸ hk)
        simp [retain,hq,read,hne,ih]

def allPossibleNeeds (current roots : List Key) (continuations : List (List Action)) : List Key :=
  current ++ roots ++ continuations.flatMap (needed roots)

def released (s : Machine) (current roots : List Key) (continuations : List (List Action)) : Machine :=
  {s with store := retain s.store (allPossibleNeeds current roots continuations)}

theorem current_protected_read_retained (s : Machine) (current roots : List Key)
    (continuations : List (List Action)) (k : Key)
    (h : k ∈ current ∨ k ∈ roots) :
    read (released s current roots continuations).store k = read s.store k := by
  apply retained_read_exact
  rcases h with h|h <;> simp [allPossibleNeeds,h]

theorem unknown_branch_retains_actual_read (s : Machine) (current roots : List Key)
    (continuations : List (List Action)) (chosen : List Action)
    (hchoice : chosen ∈ continuations) :
    EquivOn s.store (released s current roots continuations).store (needed roots chosen) := by
  intro k hk
  symm
  apply retained_read_exact
  have hf : k ∈ continuations.flatMap (needed roots) :=
    List.mem_flatMap.mpr ⟨chosen,hchoice,hk⟩
  simp [allPossibleNeeds,hf]

theorem unknown_branch_forward_safe (s : Machine) (current roots : List Key)
    (continuations : List (List Action)) (chosen : List Action) (target : Machine)
    (hchoice : chosen ∈ continuations) (hfull : run s chosen = some target) :
    ∃ target', run (released s current roots continuations) chosen = some target' ∧
      target'.used = target.used ∧ target'.completed = target.completed ∧
      EquivOn target.store target'.store roots := by
  obtain ⟨target',hr,hu,hc,he⟩ := retained_run_sound s (released s current roots continuations) target chosen roots rfl rfl
    (unknown_branch_retains_actual_read _ _ _ _ _ hchoice) hfull
  exact ⟨target',hr,hu.symm,hc.symm,he⟩

theorem exact_success_iff_after_release (s : Machine) (current roots : List Key)
    (continuations : List (List Action)) (chosen : List Action)
    (hchoice : chosen ∈ continuations) :
    (∃ target, run s chosen = some target) ↔
    (∃ target', run (released s current roots continuations) chosen = some target') := by
  constructor
  · rintro ⟨target,hfull⟩
    obtain ⟨target',h,_⟩ := unknown_branch_forward_safe _ _ _ _ _ _ hchoice hfull
    exact ⟨target',h⟩
  · rintro ⟨target',hretained⟩
    have heq := unknown_branch_retains_actual_read s current roots continuations chosen hchoice
    obtain ⟨other,hother,_,_,_⟩ := retained_run_sound (released s current roots continuations)
        s target' chosen roots rfl rfl (fun k hk => (heq k hk).symm) hretained
    exact ⟨other,hother⟩

def k1 : Key := ⟨1,1⟩
def k2 : Key := ⟨1,2⟩
def k3 : Key := ⟨3,1⟩
def initial : Machine := ⟨[(k1,8),(k2,19)], [k1,k2], [0]⟩
def branch1 : List Action := [⟨1,[0],[k1],k3,List.sum⟩]
def branch2 : List Action := [⟨2,[0],[k2],k3,List.sum⟩]

theorem unresolved_branch_keeps_both_versions :
    read (released initial [] [k3] [branch1,branch2]).store k1 = some 8 ∧
    read (released initial [] [k3] [branch1,branch2]).store k2 = some 19 ∧
    run (released initial [] [k3] [branch2]) branch1 = none := by decide

theorem resolved_branch_can_release_obsolete_version :
    read (released initial [] [k3] [branch1]).store k1 = some 8 ∧
    read (released initial [] [k3] [branch1]).store k2 = none ∧
    (run (released initial [] [k3] [branch1]) branch1).map (fun s => read s.store k3) = some (some 8) := by decide

end BranchSafeLiveSet
