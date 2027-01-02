import AsyncJoinClosure

namespace AsyncEdgeWorklist
open AsyncJoinClosure

structure Edge (n : Nat) (α : Type) where
  src : Fin n
  dst : Fin n
  transfer : α → α

abbrev Edges (m n : Nat) (α : Type) := Fin m → Edge n α

def MonoEdges {m n α} (L : RankedJoin α) (E : Edges m n α) : Prop :=
  ∀ i x y, L.le x y → L.le ((E i).transfer x) ((E i).transfer y)

def Satisfied {m n α} (L : RankedJoin α) (E : Edges m n α)
    (s : State n α) (i : Fin m) : Prop :=
  L.le ((E i).transfer (s (E i).src)) (s (E i).dst)

def Closed {m n α} (L : RankedJoin α) (E : Edges m n α) (s : State n α) : Prop :=
  ∀ i, Satisfied L E s i

def edgeStep {m n α} (L : RankedJoin α) (E : Edges m n α)
    (i : Fin m) (s : State n α) : State n α :=
  step L (fun _ t => (E i).transfer (t (E i).src)) (E i).dst s

theorem edge_inflation {m n α} (L : RankedJoin α) (E : Edges m n α)
    (i : Fin m) (s : State n α) : LeState L s (edgeStep L E i s) :=
  step_inflation L _ _ _

theorem edge_target {m n α} (L : RankedJoin α) (E : Edges m n α)
    (i : Fin m) (s : State n α) :
    edgeStep L E i s (E i).dst =
       L.join (s (E i).dst) ((E i).transfer (s (E i).src)) := by simp [edgeStep,step]

theorem edge_other {m n α} (L : RankedJoin α) (E : Edges m n α)
    (i : Fin m) (s : State n α) (j : Fin n) (h : j ≠ (E i).dst) :
    edgeStep L E i s j = s j := by simp [edgeStep,step,h]

theorem satisfied_iff_idle {m n α} (L : RankedJoin α) (E : Edges m n α)
    (s : State n α) (i : Fin m) : Satisfied L E s i ↔ edgeStep L E i s = s := by
  constructor
  · intro h
    funext j
    by_cases hj : j = (E i).dst
    · rw [hj,edge_target]
      exact L.antisymm (L.least (L.refl _) h) (L.left_le _ _)
    · exact edge_other L E i s j hj
  · intro h
    have he := edge_target L E i s
    rw [h] at he
    unfold Satisfied
    rw [he]
    exact L.right_le _ _

/-- A generated contribution is contained in the new target after processing. -/
theorem sent_contained {m n α} (L : RankedJoin α) (E : Edges m n α)
    (s : State n α) (i : Fin m) :
    L.le ((E i).transfer (s (E i).src)) (edgeStep L E i s (E i).dst) := by
  rw [edge_target]
  exact L.right_le _ _

/-- Other edges stay satisfied when their source is unchanged; increasing
their target is harmless. -/
theorem preserve_if_source_unchanged {m n α} (L : RankedJoin α) (E : Edges m n α)
    (s : State n α) (i j : Fin m)
    (h : Satisfied L E s j) (hn : (E j).src ≠ (E i).dst) :
    Satisfied L E (edgeStep L E i s) j := by
  unfold Satisfied
  rw [edge_other L E i s _ hn]
  exact L.trans h (edge_inflation L E i s (E j).dst)

def outgoing {m n α} (E : Edges m n α) (v : Fin n) : List (Fin m) :=
  (List.finRange m).filter (fun i => decide ((E i).src = v))

theorem outgoing_iff {m n α} (E : Edges m n α) (v : Fin n) (i : Fin m) :
    i ∈ outgoing E v ↔ (E i).src = v := by simp [outgoing]

theorem outgoing_bound {m n α} (E : Edges m n α) (v : Fin n) :
    (outgoing E v).length ≤ m := by
  have h := List.length_filter_le (fun i : Fin m => decide ((E i).src = v)) (List.finRange m)
  simpa [outgoing] using h

structure Work (m n : Nat) (α : Type) where
  values : State n α
  pending : List (Fin m)

def Inv {m n α} (L : RankedJoin α) (E : Edges m n α) (w : Work m n α) : Prop :=
  ∀ i, i ∉ w.pending → Satisfied L E w.values i

/-- Read the source, join into target iff the proposed label has not already
been subsumed. A strict change schedules all/only outgoing edges of that target.
The pending list is concrete; repeated tickets are allowed. -/
def fire [DecidableEq α] {m n} (L : RankedJoin α) (E : Edges m n α)
    (s : State n α) (i : Fin m) (rest : List (Fin m)) : Work m n α :=
  if L.join (s (E i).dst) ((E i).transfer (s (E i).src)) = s (E i).dst then
    ⟨s,rest⟩
  else ⟨edgeStep L E i s,rest ++ outgoing E (E i).dst⟩

theorem fire_idle_iff [DecidableEq α] {m n} (L : RankedJoin α) (E : Edges m n α)
    (s : State n α) (i : Fin m) (rest : List (Fin m)) :
    (fire L E s i rest).values = s ↔ Satisfied L E s i := by
  have hi := satisfied_iff_idle L E s i
  unfold fire
  split
  · rename_i h
    have he : edgeStep L E i s = s := by
      funext j
      by_cases hj : j = (E i).dst
      · rw [hj,edge_target,h]
      · exact edge_other L E i s j hj
    exact ⟨fun _ => hi.mpr he,fun _ => rfl⟩
  · rename_i h
    exact hi.symm

theorem fire_inflates [DecidableEq α] {m n} (L : RankedJoin α) (E : Edges m n α)
    (s : State n α) (i : Fin m) (rest : List (Fin m)) :
    LeState L s (fire L E s i rest).values := by
  unfold fire
  split
  · exact state_refl L s
  · exact edge_inflation L E i s

theorem fire_invariant [DecidableEq α] {m n} (L : RankedJoin α) (E : Edges m n α)
    (s : State n α) (i : Fin m) (rest : List (Fin m))
    (h : Inv L E ⟨s,i::rest⟩) : Inv L E (fire L E s i rest) := by
  unfold fire
  split
  · rename_i hi
    intro j hj
    by_cases he : j = i
    · subst j
      unfold Satisfied
      change L.le ((E i).transfer (s (E i).src)) (s (E i).dst)
      rw [← hi]
      exact L.right_le _ _
    · exact h j (by simpa [he] using hj)
  · intro j hj
    have hrest : j ∉ rest := by intro hm; exact hj (List.mem_append.mpr (Or.inl hm))
    have hn : (E j).src ≠ (E i).dst := by
      intro he
      exact hj (List.mem_append.mpr (Or.inr ((outgoing_iff E _ _).mpr he)))
    by_cases he : j = i
    · subst j
      unfold Satisfied
      change L.le ((E i).transfer (edgeStep L E i s (E i).src)) (edgeStep L E i s (E i).dst)
      rw [edge_other L E i s _ hn]
      exact sent_contained L E s i
    · exact preserve_if_source_unchanged L E s i j (h j (by simpa [he] using hrest)) hn

def potential {m n α} (L : RankedJoin α) (w : Work m n α) : Nat :=
  (n * L.height - stateRank L w.values) * (m+1) + w.pending.length

theorem potential_nonempty {m n α} (L : RankedJoin α) (s : State n α)
    (i : Fin m) (rest : List (Fin m)) : 0 < potential L ⟨s,i::rest⟩ := by
  simp [potential]
  omega

theorem fire_decreases [DecidableEq α] {m n} (L : RankedJoin α) (E : Edges m n α)
    (s : State n α) (i : Fin m) (rest : List (Fin m)) :
    potential L (fire L E s i rest) < potential L ⟨s,i::rest⟩ := by
  unfold fire
  split
  · simp [potential]
  · rename_i h
    have hne : s ≠ edgeStep L E i s := by
      intro he
      have ht := edge_target L E i s
      rw [← he] at ht
      exact h ht.symm
    have hr := stateRank_strict L (edge_inflation L E i s) hne
    have hb := stateRank_bound L (edgeStep L E i s)
    have hout := outgoing_bound E (E i).dst
    have hsl : n * L.height - stateRank L (edgeStep L E i s) + 1 ≤
        n * L.height - stateRank L s := by omega
    have hm := Nat.mul_le_mul_right (m+1) hsl
    rw [Nat.add_mul,Nat.one_mul] at hm
    simp only [potential,List.length_append,List.length_cons]
    omega

def run [DecidableEq α] {m n} (L : RankedJoin α) (E : Edges m n α) :
    Nat → Work m n α → Work m n α
  | 0,w => w
  | k+1,w => match w.pending with
    | [] => w
    | i::rest => run L E k (fire L E w.values i rest)

theorem run_inv [DecidableEq α] {m n} (L : RankedJoin α) (E : Edges m n α)
    (k : Nat) (w : Work m n α) (h : Inv L E w) : Inv L E (run L E k w) := by
  induction k generalizing w with
  | zero => exact h
  | succ k ih =>
    cases w with
    | mk s q =>
      cases q with
      | nil => exact h
      | cons i rest =>
        exact ih _ (fire_invariant L E s i rest h)

theorem run_terminates [DecidableEq α] {m n} (L : RankedJoin α) (E : Edges m n α)
    (k : Nat) (w : Work m n α) (h : potential L w ≤ k) :
    (run L E k w).pending = [] := by
  induction k generalizing w with
  | zero =>
    cases w with
    | mk s q =>
      cases q with
      | nil => rfl
      | cons i rest =>
        have hh := potential_nonempty L s i rest
        exact False.elim (by omega)
  | succ k ih =>
    cases w with
    | mk s q =>
      cases q with
      | nil => rfl
      | cons i rest =>
        have hd := fire_decreases L E s i rest
        apply ih
        change potential L (fire L E s i rest) ≤ k
        omega

theorem run_inflation [DecidableEq α] {m n} (L : RankedJoin α) (E : Edges m n α)
    (k : Nat) (w : Work m n α) : LeState L w.values (run L E k w).values := by
  induction k generalizing w with
  | zero => exact state_refl L w.values
  | succ k ih =>
    cases w with
    | mk s q =>
      cases q with
      | nil => exact state_refl L s
      | cons i rest =>
        exact state_trans L (fire_inflates L E s i rest) (ih _)

theorem fire_le_closed [DecidableEq α] {m n} (L : RankedJoin α) (E : Edges m n α)
    (hm : MonoEdges L E) {s z : State n α} (h : LeState L s z) (hc : Closed L E z)
    (i : Fin m) (rest : List (Fin m)) : LeState L (fire L E s i rest).values z := by
  unfold fire
  split
  · exact h
  · intro j
    change L.le (edgeStep L E i s j) (z j)
    by_cases hj : j = (E i).dst
    · rw [hj,edge_target]
      exact L.least (h _) (L.trans (hm i _ _ (h _)) (hc i))
    · rw [edge_other L E i s _ hj]
      exact h j

theorem run_le_closed [DecidableEq α] {m n} (L : RankedJoin α) (E : Edges m n α)
    (hm : MonoEdges L E) (z : State n α) (hc : Closed L E z) (k : Nat)
    (w : Work m n α) (h : LeState L w.values z) : LeState L (run L E k w).values z := by
  induction k generalizing w with
  | zero => exact h
  | succ k ih =>
    cases w with
    | mk s q =>
      cases q with
      | nil => exact h
      | cons i rest => exact ih _ (fire_le_closed L E hm h hc i rest)

def solve [DecidableEq α] {m n} (L : RankedJoin α) (E : Edges m n α)
    (s : State n α) (q : List (Fin m)) : Work m n α :=
  run L E (potential L ⟨s,q⟩) ⟨s,q⟩

theorem solve_least [DecidableEq α] {m n} (L : RankedJoin α) (E : Edges m n α)
    (hm : MonoEdges L E) (s : State n α) (q : List (Fin m)) (hq : ∀ i, i ∈ q) :
    (solve L E s q).pending = [] ∧
    LeState L s (solve L E s q).values ∧ Closed L E (solve L E s q).values ∧
    ∀ z, LeState L s z → Closed L E z → LeState L (solve L E s q).values z := by
  have hi : Inv L E ⟨s,q⟩ := fun i hn => False.elim (hn (hq i))
  have he := run_terminates L E _ ⟨s,q⟩ (Nat.le_refl _)
  have hnew := run_inv L E (potential L ⟨s,q⟩) ⟨s,q⟩ hi
  have hc : Closed L E (solve L E s q).values := by
    intro i
    apply hnew i
    rw [he]
    simp
  exact ⟨he,run_inflation L E (potential L ⟨s,q⟩) ⟨s,q⟩,hc,fun z h hz => run_le_closed L E hm z hz (potential L ⟨s,q⟩) ⟨s,q⟩ h⟩

theorem solve_order_independent [DecidableEq α] {m n} (L : RankedJoin α) (E : Edges m n α)
    (hm : MonoEdges L E) (s : State n α) (q r : List (Fin m))
    (hq : ∀ i, i ∈ q) (hr : ∀ i, i ∈ r) :
    (solve L E s q).values = (solve L E s r).values := by
  obtain ⟨_,h1,c1,l1⟩ := solve_least L E hm s q hq
  obtain ⟨_,h2,c2,l2⟩ := solve_least L E hm s r hr
  exact state_antisymm L (l1 _ h2 c2) (l2 _ h1 c1)

/-- Every edge entering a protected region has its source inside it. -/
def RegionClosedE {m n α} (E : Edges m n α) (region : Fin n → Prop) : Prop :=
  ∀ i, region (E i).dst → region (E i).src

def LeOn {n α} (L : RankedJoin α) (region : Fin n → Prop) (s t : State n α) : Prop :=
  ∀ j, region j → L.le (s j) (t j)

theorem fire_le_closed_on [DecidableEq α] {m n} (L : RankedJoin α) (E : Edges m n α)
    (hm : MonoEdges L E) (region : Fin n → Prop) (hr : RegionClosedE E region)
    {s z : State n α} (h : LeOn L region s z) (hc : Closed L E z)
    (i : Fin m) (rest : List (Fin m)) : LeOn L region (fire L E s i rest).values z := by
  unfold fire
  split
  · exact h
  · intro j hj
    change L.le (edgeStep L E i s j) (z j)
    by_cases he : j = (E i).dst
    · subst j
      rw [edge_target]
      exact L.least (h _ hj) (L.trans (hm i _ _ (h _ (hr i hj))) (hc i))
    · rw [edge_other L E i s _ he]
      exact h _ hj

theorem run_le_closed_on [DecidableEq α] {m n} (L : RankedJoin α) (E : Edges m n α)
    (hm : MonoEdges L E) (region : Fin n → Prop) (hr : RegionClosedE E region)
    (z : State n α) (hc : Closed L E z) (k : Nat)
    (w : Work m n α) (h : LeOn L region w.values z) : LeOn L region (run L E k w).values z := by
  induction k generalizing w with
  | zero => exact h
  | succ k ih =>
    cases w with
    | mk s q =>
      cases q with
      | nil => exact h
      | cons i rest => exact ih _ (fire_le_closed_on L E hm region hr h hc i rest)

theorem solve_locality [DecidableEq α] {m n} (L : RankedJoin α) (E : Edges m n α)
    (hm : MonoEdges L E) (region : Fin n → Prop) (hr : RegionClosedE E region)
    {s t : State n α} (h : SameOn region s t) (q r : List (Fin m))
    (hq : ∀ i, i ∈ q) (hr' : ∀ i, i ∈ r) :
    SameOn region (solve L E s q).values (solve L E t r).values := by
  obtain ⟨_,hs,cs,_⟩ := solve_least L E hm s q hq
  obtain ⟨_,ht,ct,_⟩ := solve_least L E hm t r hr'
  have hst : LeOn L region s (solve L E t r).values := by
    intro i hi
    rw [h i hi]
    exact ht i
  have hts : LeOn L region t (solve L E s q).values := by
    intro i hi
    rw [← h i hi]
    exact hs i
  have h1 := run_le_closed_on L E hm region hr _ ct (potential L ⟨s,q⟩) ⟨s,q⟩ hst
  have h2 := run_le_closed_on L E hm region hr _ cs (potential L ⟨t,r⟩) ⟨t,r⟩ hts
  intro i hi
  exact L.antisymm (h1 i hi) (h2 i hi)

end AsyncEdgeWorklist
