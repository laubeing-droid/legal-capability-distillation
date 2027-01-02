import Std
import Route4DfsOrder116

namespace Route4ReverseRoots116
open Route4LinearSccCert116 Route4Kosaraju116 Route4DfsFuel116
open Route4DfsCoverage116 Route4DfsAncestors116 Route4DfsOrder116

private theorem unique_range (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ,List.nodup_cons]
    refine ⟨?_,List.Pairwise.map Fin.succ (fun a b h eq => h (Fin.succ_inj.mp eq)) ih⟩
    intro hm
    obtain ⟨a,_,eq⟩ := List.mem_map.mp hm
    exact Fin.succ_ne_zero a eq

private theorem subset_length [DecidableEq α] (xs ys : List α) (hnd : xs.Nodup)
    (hsub : ∀ x∈xs, x∈ys) : xs.length≤ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ha := hsub a List.mem_cons_self
    have hnd' := List.nodup_cons.mp hnd
    have hs : ∀ x∈xs, x∈ys.erase a := by
      intro x hx
      have hne : x≠a := fun eq => hnd'.1 (eq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have hle := ih (ys.erase a) hnd'.2 hs
    have hp := (List.perm_cons_erase ha).length_eq
    simp only [List.length_cons] at hp ⊢
    omega

private theorem subset_perm [DecidableEq α] (xs ys : List α) (hnd : xs.Nodup)
    (hsub : ∀ x∈xs, x∈ys) (hlen : ys.length≤xs.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    have h : ys=[] := List.length_eq_zero_iff.mp (by simpa using hlen)
    simp [h]
  | cons a xs ih =>
    have ha := hsub a List.mem_cons_self
    have hnd' := List.nodup_cons.mp hnd
    have hs : ∀ x∈xs, x∈ys.erase a := by
      intro x hx
      have hne : x≠a := fun eq => hnd'.1 (eq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have hp := (List.perm_cons_erase ha).length_eq
    have h' : (ys.erase a).length≤xs.length := by simp only [List.length_cons] at hp hlen;omega
    exact (List.Perm.cons a (ih _ hnd'.2 hs h')).trans (List.perm_cons_erase ha).symm

def firstOrder (g : Graph n m) : List (Fin n) :=
  (pass g (scatter g).1 false none (List.finRange n)).finish

theorem firstOrder_nodup (g : Graph n m) : (firstOrder g).Nodup := by
  have hsub : ∀ v∈List.finRange n, v ∈ firstOrder g := fun v _ => first_all_finish g v
  have hlen : (firstOrder g).length ≤ (List.finRange n).length := by
    simpa [firstOrder] using pass_finish_vertices g (scatter g).1 false none (List.finRange n)
  exact (subset_perm (List.finRange n) (firstOrder g) (unique_range n) hsub hlen).nodup (unique_range n)

theorem earlier_right {a b : α} {xs : List α} (h : Earlier a b xs) : b ∈ xs := by
  induction h with
  | head hm => exact List.mem_cons_of_mem _ hm
  | tail _ _ ih => exact List.mem_cons_of_mem _ ih

theorem earlier_prefix {a b : α} (pre post : List α)
    (hnd : (pre++b::post).Nodup) (h : Earlier a b (pre++b::post)) : a ∈ pre := by
  induction pre with
  | nil =>
    change (b::post).Nodup at hnd
    change Earlier a b (b::post) at h
    have hn := (List.nodup_cons.mp hnd).1
    cases h with
    | head hm => exact False.elim (hn hm)
    | tail x h => exact False.elim (hn (earlier_right h))
  | cons x pre ih =>
    change (x::(pre++b::post)).Nodup at hnd
    change Earlier a b (x::(pre++b::post)) at h
    cases h with
    | head hm => exact List.mem_cons_self
    | tail y h => exact List.mem_cons_of_mem _ (ih (List.nodup_cons.mp hnd).2 h)

def pendingRoots : List (Task n m) → List (Fin n)
  | [] => []
  | Task.enter v none _ _ :: rest => v::pendingRoots rest
  | _::rest => pendingRoots rest

def rootFence : List (Task n m) → Prop
  | [] => True
  | Task.enter _ none _ _ :: rest => scans rest=[] ∧ rootFence rest
  | _::rest => rootFence rest

def rootSuffix (original : List (Fin n)) (s : State n m) : Prop :=
  ∃ pre, original=pre++pendingRoots s.pending ∧ ∀ v∈pre, isSeen s v

theorem initial_pending_roots (roots : List (Fin n)) :
    pendingRoots (initial (m:=m) roots).pending=roots := by
  induction roots with
  | nil => rfl
  | cons u rest ih => change u::pendingRoots (initial (m:=m) rest).pending=u::rest;rw [ih]

theorem initial_fence (roots : List (Fin n)) : rootFence (initial (m:=m) roots).pending := by
  have hnil : scans (initial (m:=m) roots).pending=[] := by
    induction roots with
    | nil => rfl
    | cons u rest ih => exact ih
  induction roots with
  | nil => trivial
  | cons u rest ih =>
    change scans (initial (m:=m) rest).pending=[] ∧ rootFence (initial (m:=m) rest).pending
    change scans (initial (m:=m) rest).pending=[] at hnil
    exact ⟨hnil,ih hnil⟩

theorem initial_suffix (roots : List (Fin n)) :
    rootSuffix roots (initial (m:=m) roots) :=
  ⟨[],by simp [initial_pending_roots],by simp⟩

theorem no_scans_idle {s : State n m} {u : Fin n} {e : Option (Fin m)} {d : Nat}
    {rest : List (Task n m)}
    (hp : s.pending=Task.enter u none e d::rest) (hf : rootFence s.pending) :
    scans s.pending=[] := by
  rw [hp] at hf ⊢
  exact hf.1

theorem step_fence (g : Graph n m) (adj : Adj n m) (s : State n m)
    (hf : rootFence s.pending) : rootFence (step g adj true none s).pending := by
  unfold step
  split
  · exact hf
  · rename_i u r e d rest hp
    rw [hp] at hf
    cases r <;> split <;> first | exact hf.2 | exact hf
  · rename_i u rest hp
    rw [hp] at hf;exact hf
  · rename_i u e es rest hp
    rw [hp] at hf;exact hf

theorem step_suffix (g : Graph n m) (adj : Adj n m) (s : State n m)
    (original : List (Fin n)) (hf : rootSuffix original s) :
    rootSuffix original (step g adj true none s) := by
  obtain ⟨pre,heq,hseen⟩ := hf
  have keep : ∀ v∈pre, isSeen (step g adj true none s) v :=
    fun v hv => step_seen_mono g adj true none s v (hseen v hv)
  unfold step
  split
  · exact ⟨pre,heq,hseen⟩
  · rename_i u r e d rest hp
    cases r with
    | none =>
      have hu : isSeen (step g adj true none s) u :=
        step_top_seen g adj true s u (Or.inr ⟨none,e,d,rest,hp⟩)
      have hp' : original=(pre++[u])++pendingRoots rest := by
        rw [hp] at heq
        simpa [pendingRoots,List.append_assoc] using heq
      have hall : ∀ v∈pre++[u], isSeen (step g adj true none s) v := by
        intro v hv
        rcases List.mem_append.mp hv with hm | hm
        · exact keep v hm
        · have eq := List.mem_singleton.mp hm;subst v;exact hu
      split
      · rename_i hv
        refine ⟨pre++[u],hp',?_⟩
        simpa only [step,hp,if_pos hv] using hall
      · rename_i hv
        refine ⟨pre++[u],hp',?_⟩
        simpa only [step,hp,if_neg hv] using hall
    | some rr =>
      have hp' : original=pre++pendingRoots rest := by rw [hp] at heq;exact heq
      split
      · rename_i hv
        exact ⟨pre,hp',by simpa only [step,hp,if_pos hv] using keep⟩
      · rename_i hv
        exact ⟨pre,hp',by simpa only [step,hp,if_neg hv] using keep⟩
  · rename_i u rest hp
    exact ⟨pre,by simpa [hp,pendingRoots] using heq,by simpa [step,hp] using keep⟩
  · rename_i u e es rest hp
    exact ⟨pre,by simpa [hp,pendingRoots] using heq,by simpa [step,hp] using keep⟩

-- At a root boundary no scan frames remain, so visited vertices are
-- all finished; all their reverse outgoing edges have been scanned.
theorem idle_seen_closed (g : Graph n m) (adj : Adj n m) (ex : ArcExact g adj true)
    (s : State n m) (he : edgeInv g adj true s)
    (hl : ∀ v, isSeen s v → located s v)
    (idle : scans s.pending=[]) (u v : Fin n)
    (hr : Reach g u v) (hv : isSeen s v) : isSeen s u := by
  induction hr with
  | same => exact hv
  | @extend a b _ heArc ih =>
    have hf : b∈s.finish := by
      rcases hl b hv with h | ⟨es,hm⟩
      · exact h
      · have hm' := (scans_member s.pending b).mpr ⟨es,hm⟩
        rw [idle] at hm';simp at hm'
    obtain ⟨e,eq⟩ := heArc
    have hsrc : source g true e=b := congrArg Prod.snd eq
    have hdst : target g true e=a := congrArg Prod.fst eq
    have hseen := he.2 b hf e ((ex b e).mpr hsrc)
    rw [hdst] at hseen
    exact ih hseen

theorem new_root_predecessor_seen (g : Graph n m) (adj : Adj n m) (ex : ArcExact g adj true)
    (s : State n m) (r u : Fin n) (e : Option (Fin m)) (d : Nat) (rest : List (Task n m))
    (hp : s.pending=Task.enter r none e d::rest)
    (hf : rootFence s.pending) (hS : rootSuffix (firstOrder g) s)
    (he : edgeInv g adj true s) (hl : ∀ v, isSeen s v → located s v)
    (hu : Reach g u r) (hnot : ¬Reach g r u) : isSeen s u := by
  obtain ⟨a,hScc,hEarlier⟩ := first_finish_order g u r hu hnot
  obtain ⟨pre,heq,hPre⟩ := hS
  have eq : firstOrder g = pre++r::pendingRoots rest := by
    rw [hp] at heq
    exact heq
  have nd := firstOrder_nodup g
  change Earlier a r (firstOrder g) at hEarlier
  rw [eq] at nd hEarlier
  have ha := hPre a (earlier_prefix pre (pendingRoots rest) nd hEarlier)
  exact idle_seen_closed g adj ex s he hl (no_scans_idle hp hf) u a hScc.1 ha

theorem new_root_same_unseen (g : Graph n m) (adj : Adj n m) (ex : ArcExact g adj true)
    (s : State n m) (r u : Fin n) (e : Option (Fin m)) (d : Nat) (rest : List (Task n m))
    (hp : s.pending=Task.enter r none e d::rest)
    (hf : rootFence s.pending) (he : edgeInv g adj true s)
    (hl : ∀ v, isSeen s v → located s v) (hr : ¬isSeen s r) (h : sameScc g r u) :
    ¬isSeen s u := by
  intro hu
  exact hr (idle_seen_closed g adj ex s he hl (no_scans_idle hp hf) r u h.1 hu)

end Route4ReverseRoots116
