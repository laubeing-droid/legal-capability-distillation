import ChangeWalk127
import LocalQueue27

namespace ReplayRows127
open RuleEdges29 SignedQueue26
variable {n : Nat}

def boundaryRow (b : Rows n) (k : Fin n → Bool) (i : Fin n) := (b.ins i).filter k

def boundaryCredit (b : Rows n) (k : Fin n → Bool) (old : State n) (i : Fin n) :=
  LocalQueue27.credit old (boundaryRow b k i)

def localNet (b : Rows n) (k : Fin n → Bool) (old : State n) : Net n where
  need i := if k i then 1 else b.need i - boundaryCredit b k old i
  fan i := if k i then [] else (net b).fan i

def merge (k : Fin n → Bool) (old x : State n) : State n :=
  fun i => if k i then old i else x i

private theorem sumAdd (f g : Fin n → Nat) (xs : List (Fin n)) :
    sum (fun i => f i+g i) xs = sum f xs+sum g xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [sum] at ih ⊢; omega

private theorem sumFilter (f : Fin n → Nat) (k : Fin n → Bool) (xs : List (Fin n)) :
    sum f (xs.filter k) = sum (fun i => if k i then f i else 0) xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases t : k i <;> simp [sum,t] at ih ⊢ <;> omega

-- Reuse the old actual reverse-index theorem, retaining every occurrence.
theorem boundary_row_exact (b : Rows n) (k : Fin n → Bool) (i : Fin n) :
    (boundaryRow b k i).Perm (((List.finRange n).filter k).flatMap fun j =>
      List.replicate (((net b).fan j).count i) j) := savedRow b k i

theorem credit_exact (b : Rows n) (k : Fin n → Bool) (old : State n) (i : Fin n) :
    boundaryCredit b k old i = sum (fun j =>
      if k j then if old j=0 then ((net b).fan j).count i else 0 else 0) (List.finRange n) := by
  have e := (List.Perm.filter (fun j => decide (old j=0)) (boundary_row_exact b k i)).length_eq
  unfold boundaryCredit LocalQueue27.credit
  rw [e,← sumFilter]
  unfold sum
  induction (List.finRange n).filter k with
  | nil => rfl
  | cons j js ih =>
    rw [List.flatMap_cons,List.filter_append,List.length_append,List.map_cons,List.sum_cons,
      ih,List.filter_replicate]
    by_cases h : old j=0 <;> simp [h]

theorem vote_decompose (b : Rows n) (k : Fin n → Bool) (old x : State n) (i : Fin n) :
    votes (net b) (merge k old x) i = boundaryCredit b k old i + votes (localNet b k old) x i := by
  rw [credit_exact]
  unfold votes paid
  rw [← sumAdd]
  apply congrArg (fun f => sum f (List.finRange n))
  funext j
  cases e : k j <;> simp [localNet,merge,e]

theorem no_work_edge_to_saved (a b : Rows n) (k : Fin n → Bool)
    (h : Fence (net a) (net b) k) (i j : Fin n) (ki : k i=false)
    (m : j∈(net b).fan i) : k j=false := by
  cases kj : k j
  · rfl
  · obtain ⟨e,z⟩ := (h j kj).2 i
    rcases z with z|z
    · exact False.elim (List.count_eq_zero.mp (e.symm.trans z) m)
    · simp [ki] at z

theorem no_saved_votes (a b : Rows n) (k : Fin n → Bool) (old x : State n)
    (h : Fence (net a) (net b) k) (i : Fin n) (ki : k i=true) :
    votes (localNet b k old) x i=0 := by
  have noHit (j : Fin n) : ((localNet b k old).fan j).count i=0 := by
    apply List.count_eq_zero.mpr
    cases kj : k j
    · intro m
      have hit : i∈(net b).fan j := by simpa [localNet,kj] using m
      have bad := no_work_edge_to_saved a b k h j i kj hit
      simp [ki] at bad
    · simp [localNet,kj]
  unfold votes paid sum
  induction List.finRange n with
  | nil => rfl
  | cons j js ih => rw [List.map_cons,List.sum_cons,ih]; simp [noHit]

theorem retained_exact (a b : Rows n) (k : Fin n → Bool)
    (old : State n) (h : Fence (net a) (net b) k)
    (cache : ∀ i, k i=true → (old i=0 ↔ solve (net a) i=0))
    (i : Fin n) (ki : k i=true) : old i=0 ↔ solve (net b) i=0 := by
  have rev : Fence (net b) (net a) k := by
    intro j kj
    obtain ⟨u,v⟩ := h j kj
    refine ⟨u.symm,fun t => ?_⟩
    obtain ⟨e,z⟩ := v t
    exact ⟨e.symm,by rw [← e]; exact z⟩
  exact (cache i ki).trans ⟨boundary _ _ _ h i ki,boundary _ _ _ rev i ki⟩

-- Direct IDs permit localized replay without rebuilding a globally sorted compact numbering.
theorem merge_correct (a b : Rows n) (k : Fin n → Bool) (old : State n)
    (h : Fence (net a) (net b) k)
    (cache : ∀ i, k i=true → (old i=0 ↔ solve (net a) i=0)) :
    ∀ i, merge k old (solve (localNet b k old)) i=0 ↔ solve (net b) i=0 := by
  let t := localNet b k old
  let y : State n := fun j => if k j then 1 else solve (net b) j
  have liftBelow (x : State n) (u : Below x y) : Below (merge k old x) (solve (net b)) := by
    intro j hj
    cases kj : k j
    · have e : x j=0 := by simpa [merge,kj] using hj
      simpa [y,kj] using u j e
    · have e : old j=0 := by simpa [merge,kj] using hj
      exact (retained_exact a b k old h cache j kj).mp e
  have cl : Closed t y := by
    intro j hj
    cases kj : k j
    · have low := monotone (net b) _ _ (liftBelow y (fun _ e => e)) j
      rw [vote_decompose] at low
      have ne : t.need j = b.need j-boundaryCredit b k old j := by simp [t,localNet,kj]
      rw [ne] at hj
      change boundaryCredit b k old j + votes t y j ≤ _ at low
      have bnd : b.need j ≤ votes (net b) (solve (net b)) j := by omega
      have z := (fixed (net b) j).mpr bnd
      simp [y,kj,z]
    · have e := no_saved_votes a b k old y h j kj
      have ne : t.need j=1 := by simp [t,localNet,kj]
      change votes t y j=0 at e
      rw [ne,e] at hj
      omega
  have sub := liftBelow _ (least t _ cl)
  have back : Closed (net b) (merge k old (solve t)) := by
    intro j hj
    cases kj : k j
    · have e := vote_decompose b k old (solve t) j
      change _ = boundaryCredit b k old j + votes t (solve t) j at e
      have u : b.need j - boundaryCredit b k old j ≤ votes t (solve t) j := by
        change b.need j ≤ _ at hj
        rw [e] at hj
        omega
      have z : solve t j=0 := (fixed t j).mpr (by simpa [t,localNet,kj] using u)
      simp [merge,kj,z]
    · have z := (fixed (net b) j).mpr (Nat.le_trans hj (monotone (net b) _ _ sub j))
      simp [merge,kj,(retained_exact a b k old h cache j kj).mpr z]
  exact fun i => ⟨sub i,least (net b) _ back i⟩

end ReplayRows127
