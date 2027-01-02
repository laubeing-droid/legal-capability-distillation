import Std
import Route4DfsAncestors116

namespace Route4DfsOrder116
open Route4LinearSccCert116 Route4Kosaraju116 Route4DfsFuel116
open Route4DfsCoverage116 Route4DfsAncestors116

inductive Earlier (a b : α) : List α → Prop
  | head {xs} : b ∈ xs → Earlier a b (a::xs)
  | tail {xs} (x : α) : Earlier a b xs → Earlier a b (x::xs)

def sameScc (g : Graph n m) (u v : Fin n) : Prop := Reach g u v ∧ Reach g v u

def componentFinished (g : Graph n m) (s : State n m) (u : Fin n) : Prop :=
  ∀ v, sameScc g u v → v∈s.finish

-- A wholly completed component has some member later than every
-- reachable vertex in a distinct component, in the actual postorder.
def orderInvariant (g : Graph n m) (s : State n m) : Prop :=
  ∀ u v, componentFinished g s u → Reach g u v → ¬ Reach g v u →
    ∃ a, sameScc g u a ∧ Earlier a v s.finish

theorem scans_member (pending : List (Task n m)) (v : Fin n) :
    v∈scans pending ↔ ∃ es, Task.scan v es ∈ pending := by
  induction pending with
  | nil => simp [scans]
  | cons t rest ih =>
    cases t with
    | enter u r e d => simp [scans,ih]
    | scan u es =>
      simp only [scans,List.mem_cons,ih]
      constructor
      · rintro (eq | ⟨xs,hm⟩)
        · subst u; exact ⟨es,Or.inl rfl⟩
        · exact ⟨xs,Or.inr hm⟩
      · rintro ⟨xs,eq | hm⟩
        · cases eq; exact Or.inl rfl
        · exact Or.inr ⟨xs,hm⟩

theorem componentFinished_transport {g : Graph n m} {s : State n m}
    {u x : Fin n} (h : componentFinished g s u) (hu : sameScc g u x) :
    componentFinished g s x := by
  intro w hw
  exact h w ⟨reach_trans hu.1 hw.1,reach_trans hw.2 hu.2⟩

-- At a finishing event, all still active ancestors reach the vertex
-- just completed. If its entire SCC has completed, every reachable
-- vertex is also completed: induction along a directed path.
theorem finished_reach_closed (g : Graph n m) (adj : Adj n m)
    (ex : ArcExact g adj false) (s : State n m) (x : Fin n)
    (hEdges : edgeInv g adj false s)
    (hLocation : ∀ v, isSeen s v → located s v)
    (hAncestor : ∀ v, active s v → Reach g v x)
    (hComponent : componentFinished g s x) (v : Fin n) (hr : Reach g x v) :
    v ∈ s.finish := by
  induction hr with
  | same => exact hComponent x ⟨Reach.same,Reach.same⟩
  | @extend u z r hArc ih =>
    obtain ⟨e,he⟩ := hArc
    have hs : source g false e = u := congrArg Prod.fst he
    have ht : target g false e = z := congrArg Prod.snd he
    have hmem : e∈adj[u] := (ex u e).mpr hs
    have hv := hEdges.2 u ih e hmem
    rw [ht] at hv
    rcases hLocation z hv with hf | ha
    · exact hf
    · exact hComponent z ⟨Reach.extend r ⟨e,he⟩,hAncestor z ha⟩

theorem finish_event_order (g : Graph n m) (adj : Adj n m)
    (ex : ArcExact g adj false) (s : State n m) (x : Fin n)
    (rest : List (Task n m)) (hp : s.pending=Task.scan x []::rest)
    (hw : wellStack g false s.pending)
    (he : edgeInv g adj false s)
    (hl : ∀ v, isSeen s v → located s v)
    (ho : orderInvariant g s) :
    orderInvariant g (step g adj false none s) := by
  classical
  let next := step g adj false none s
  have hf : next.finish=x::s.finish := by simp [next,step,hp]
  have ht : next.pending=rest := by simp [next,step,hp]
  have ha : ∀ v, active next v → Reach g v x := by
    intro v hv
    obtain ⟨es,hm⟩ := hv
    rw [ht] at hm
    rw [hp] at hw
    exact hw.1 v ((scans_member rest v).mpr ⟨es,hm⟩)
  change orderInvariant g next
  intro u v hC huv hnot
  by_cases hOld : componentFinished g s u
  · obtain ⟨a,hs,hr⟩ := ho u v hOld huv hnot
    exact ⟨a,hs,hf ▸ Earlier.tail x hr⟩
  · have hus : sameScc g u x := by
      apply Classical.byContradiction
      intro hbad
      apply hOld
      intro w hsw
      have hm := hC w hsw
      rw [hf,List.mem_cons] at hm
      rcases hm with eq | hm
      · subst w; exact False.elim (hbad hsw)
      · exact hm
    have hxv : Reach g x v := reach_trans hus.2 huv
    have hCx : componentFinished g next x := componentFinished_transport hC hus
    have hvr := finished_reach_closed g adj ex next x (step_edgeInv g adj false s he)
      (step_location g adj false none s hl) ha hCx v hxv
    rw [hf,List.mem_cons] at hvr
    have hvOld : v∈s.finish := by
      rcases hvr with eq | hm
      · subst v; exact False.elim (hnot hus.2)
      · exact hm
    exact ⟨x,hus,by rw [hf]; exact Earlier.head hvOld⟩

structure Invariants (g : Graph n m) (adj : Adj n m) (s : State n m) : Prop where
  frames : soundFrames adj s
  well : wellStack g false s.pending
  edges : edgeInv g adj false s
  location : ∀ v, isSeen s v → located s v
  order : orderInvariant g s

theorem initial_order (g : Graph n m) (roots : List (Fin n)) :
    orderInvariant g (initial (m:=m) roots) := by
  intro u v h
  have h0 := h u ⟨Reach.same,Reach.same⟩
  simp [initial] at h0

theorem init_inv (g : Graph n m) (adj : Adj n m) (roots : List (Fin n)) :
  Invariants g adj (initial roots) :=
  ⟨initial_frames adj roots,initial_well g false roots,initial_edgeInv g adj false roots,
   initial_location roots,initial_order g roots⟩

theorem step_order (g : Graph n m) (adj : Adj n m) (ex : ArcExact g adj false)
    (s : State n m) (h : Invariants g adj s) :
    orderInvariant g (step g adj false none s) := by
  cases hp : s.pending with
  | nil => simpa [step,hp] using h.order
  | cons t rest =>
    cases t with
    | enter u r e d =>
      have hf : (step g adj false none s).finish=s.finish := by
        simp only [step,hp]; split <;> rfl
      intro u v hC huv hnot
      have hC' : componentFinished g s u := by simpa [componentFinished,hf] using hC
      obtain ⟨a,hs,hr⟩ := h.order u v hC' huv hnot
      exact ⟨a,hs,by rw [hf]; exact hr⟩
    | scan u es =>
      cases es with
      | nil => exact finish_event_order g adj ex s u rest hp h.well h.edges h.location h.order
      | cons e es =>
        have hf : (step g adj false none s).finish=s.finish := by simp [step,hp]
        intro u v hC huv hnot
        have hC' : componentFinished g s u := by simpa [componentFinished,hf] using hC
        obtain ⟨a,hs,hr⟩ := h.order u v hC' huv hnot
        exact ⟨a,hs,by rw [hf];exact hr⟩

theorem step_inv (g : Graph n m) (adj : Adj n m) (ex : ArcExact g adj false)
    (s : State n m) (h : Invariants g adj s) :
    Invariants g adj (step g adj false none s) :=
  ⟨step_frames g adj false s h.frames,
   step_well g adj false ex s h.well h.frames,
   step_edgeInv g adj false s h.edges,
   step_location g adj false none s h.location,
   step_order g adj ex s h⟩

theorem run_inv (g : Graph n m) (adj : Adj n m) (ex : ArcExact g adj false)
    (fuel : Nat) (s : State n m) (h : Invariants g adj s) :
    Invariants g adj (run g adj false none fuel s) := by
  induction fuel generalizing s with
  | zero => exact h
  | succ fuel ih =>
    unfold run
    split
    · exact h
    · exact ih _ (step_inv g adj ex s h)

-- Standard SCC finish-order lemma on the *actual first pass*, for
-- arbitrary reachability and not merely single edges.
theorem first_finish_order (g : Graph n m) (u v : Fin n)
    (huv : Reach g u v) (hnot : ¬Reach g v u) :
    ∃ a, sameScc g u a ∧ Earlier a v
      (pass g (scatter g).1 false none (List.finRange n)).finish := by
  have ex := (scatter_exact g).1
  have hi := run_inv g (scatter g).1 ex (2*n+2*m)
    (initial (List.finRange n)) (init_inv g (scatter g).1 (List.finRange n))
  change Invariants g (scatter g).1 (pass g (scatter g).1 false none (List.finRange n)) at hi
  exact hi.order u v (fun a _ => first_all_finish g a) huv hnot

end Route4DfsOrder116
