import AsyncEdgeWorklist
namespace EdgeClosureBridge
open AsyncJoinClosure AsyncEdgeWorklist

/-- Compute precisely the combined contribution of every incoming registered edge,
including the old coordinate as initial join seed. -/
def combine {m n α} (L : RankedJoin α) (E : Edges m n α) (j : Fin n)
    (s : State n α) : α → List (Fin m) → α
  | a,[] => a
  | a,i::is =>
    if (E i).dst = j then
      combine L E j s (L.join a ((E i).transfer (s (E i).src))) is
    else combine L E j s a is

def aggregate {m n α} (L : RankedJoin α) (E : Edges m n α)
    (j : Fin n) (s : State n α) : α :=
  combine L E j s (s j) (List.finRange m)

theorem combine_bound_iff {m n α} (L : RankedJoin α) (E : Edges m n α)
    (j : Fin n) (s : State n α) (a z : α) (order : List (Fin m)) :
    L.le (combine L E j s a order) z ↔
      L.le a z ∧ ∀ i ∈ order, (E i).dst = j → L.le ((E i).transfer (s (E i).src)) z := by
  induction order generalizing a with
  | nil => simp [combine]
  | cons i is ih =>
    by_cases he : (E i).dst = j
    · simp only [combine,he,if_true]
      rw [ih]
      constructor
      · rintro ⟨hj,ht⟩
        refine ⟨L.trans (L.left_le _ _) hj,?_⟩
        intro u hu hud
        rcases List.mem_cons.mp hu with rfl | hmem
        · exact L.trans (L.right_le _ _) hj
        · exact ht u hmem hud
      · rintro ⟨ha,ht⟩
        exact ⟨L.least ha (ht i (by simp) he),fun u hu hud => ht u (List.mem_cons_of_mem _ hu) hud⟩
    · simp only [combine,he,if_false]
      rw [ih]
      constructor
      · rintro ⟨ha,ht⟩
        refine ⟨ha,?_⟩
        intro u hu hud
        rcases List.mem_cons.mp hu with rfl | hmem
        · exact False.elim (he hud)
        · exact ht u hmem hud
      · rintro ⟨ha,ht⟩
        exact ⟨ha,fun u hu hud => ht u (List.mem_cons_of_mem _ hu) hud⟩

theorem combine_mono {m n α} (L : RankedJoin α) (E : Edges m n α)
    (hm : MonoEdges L E) (j : Fin n) {s t : State n α} (hst : LeState L s t)
    {a b : α} (hab : L.le a b) (order : List (Fin m)) :
    L.le (combine L E j s a order) (combine L E j t b order) := by
  induction order generalizing a b with
  | nil => exact hab
  | cons i is ih =>
    by_cases he : (E i).dst = j
    · simp only [combine,he,if_true]
      exact ih (join_mono L hab (hm i _ _ (hst _)))
    · simp only [combine,he,if_false]
      exact ih hab

theorem aggregate_mono {m n α} (L : RankedJoin α) (E : Edges m n α)
    (hm : MonoEdges L E) : MonoUpdate L (aggregate L E) :=
  fun j s t h => combine_mono L E hm j h (h j) _

/-- Equivalence of the independent local equations, not an assumed equivalence
between the two algorithms. -/
theorem aggregate_fixed_iff_closed {m n α} (L : RankedJoin α) (E : Edges m n α)
    (s : State n α) : Fixed L (aggregate L E) s ↔ Closed L E s := by
  rw [fixed_iff_local_closed]
  constructor
  · intro h i
    have he := (combine_bound_iff L E (E i).dst s (s (E i).dst) (s (E i).dst) _).mp (h (E i).dst)
    exact he.2 i (List.mem_finRange i) rfl
  · intro h j
    apply (combine_bound_iff L E j s (s j) (s j) _).mpr
    refine ⟨L.refl _,?_⟩
    intro i _ hi
    rw [← hi]
    exact h i

/-- The edge worklist's actual output equals the prior independently verified
coordinate-wise complete-round least fixed point. -/
theorem worklist_refines_complete_rounds [DecidableEq α] {m n} (L : RankedJoin α)
    (E : Edges m n α) (hm : MonoEdges L E) (s : State n α)
    (q : List (Fin m)) (hq : ∀ i, i ∈ q) (sched : Schedule n) (hc : FullSchedule sched) :
    (AsyncEdgeWorklist.solve L E s q).values =
    AsyncJoinClosure.solve L (aggregate L E) sched s := by
  obtain ⟨_,h1,c1,l1⟩ := AsyncEdgeWorklist.solve_least L E hm s q hq
  obtain ⟨h2,c2,l2⟩ := AsyncJoinClosure.solve_least L (aggregate L E) (aggregate_mono L E hm) sched hc s
  exact state_antisymm L
    (l1 _ h2 ((aggregate_fixed_iff_closed L E _).mp c2))
    (l2 _ h1 ((aggregate_fixed_iff_closed L E _).mpr c1))

/-- If every edge preserves a bottom label, there is no creation from an empty
seed. This is a property of the actual worklist, not the existence of a guessed fixed point. -/
theorem no_spontaneous_bottom [DecidableEq α] {m n} (L : RankedJoin α)
    (E : Edges m n α) (hm : MonoEdges L E) (bottom : α)
    (hb : ∀ a, L.le bottom a) (ht : ∀ i, (E i).transfer bottom = bottom)
    (q : List (Fin m)) (hq : ∀ i, i ∈ q) :
    (AsyncEdgeWorklist.solve L E (fun _ => bottom) q).values = (fun _ => bottom) := by
  obtain ⟨_,hin,_,hle⟩ := AsyncEdgeWorklist.solve_least L E hm (fun _ => bottom) q hq
  have hc : Closed L E (fun _ => bottom) := by
    intro i
    change L.le ((E i).transfer bottom) bottom
    rw [ht i]
    exact L.refl _
  exact state_antisymm L (hle _ (state_refl L _) hc) hin

end EdgeClosureBridge
