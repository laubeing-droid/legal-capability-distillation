import Probe34

namespace Group17

-- r denotes a width bound. A hidden set is listed strictly
-- decreasingly, with one-based coordinates. A query zeroes (z,u].
def desc : Nat → List Nat → Prop
  | _,[] => True
  | u,i::is => 1 ≤ i ∧ i ≤ u ∧ desc (i-1) is

def fires (keys : List Nat) (u z : Nat) :=
  keys.all (fun i => decide (i ≤ z ∨ u < i))

private theorem range (u : Nat) (xs : List Nat) (h : desc u xs) :
    ∀ j ∈ xs, 1 ≤ j ∧ j ≤ u := by
  induction xs generalizing u with
  | nil => simp
  | cons i is ih =>
    simp only [desc] at h
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact ⟨h.1,h.2.1⟩
    · have := ih _ h.2.2 j hj
      omega

-- This is the input oracle used by the algorithm only in the proof.
-- A real run would require lawful, total, faithful access to these probes.
theorem frontier (u i : Nat) (is : List Nat) (h : desc u (i::is)) :
    fires (i::is) u = Probe34.threshold i := by
  funext z
  apply Bool.eq_iff_iff.mpr
  simp only [fires,List.all_eq_true,decide_eq_true_eq,Probe34.threshold]
  have e := range _ _ h
  constructor
  · intro a
    have := e i (by simp)
    have := a i (by simp)
    omega
  · intro a j hj
    left
    rcases List.mem_cons.mp hj with rfl|hj
    · exact a
    · have := range _ _ h.2.2 j hj
      have := h.1
      omega

-- Record actual (upper,cut) queries, including the empty-width sentinel
-- when needed. No access to the unknown descending list.
abbrev Answers := Nat → Nat → Bool
abbrev Result := List Nat × List (Nat × Nat)

def peel (ask : Answers) (k : Nat) : Nat → Nat → Nat → Result
  | 0,_,_ => ([],[])
  | r+1,a,u =>
    let q := Probe34.narrow (ask u) k a u
    let log := q.2.map (fun z => (u,z))
    match q.1 with
    | some (j+1) =>
      let out := peel ask k r 0 j
      ((j+1)::out.1,log ++ out.2)
    | _ => ([],log)

theorem recovery (ask : Answers) (xs : List Nat) (k r a u : Nat)
    (asc : a ≤ u) (width : u-a+1 ≤ 2^k) (ordered : desc u xs)
    (enough : xs.length ≤ r) (start : a = 0 ∨ (a = 1 ∧ xs ≠ []))
    (contract : ∀ v ≤ u, ask v = fires xs v) :
    (peel ask k r a u).1 = xs ∧ (peel ask k r a u).2.length ≤ r*k ∧
      ∀ p ∈ (peel ask k r a u).2, p.2 < p.1 ∧ p.1 ≤ u := by
  induction r generalizing xs a u with
  | zero => simp [peel,List.length_eq_zero_iff.mp (by omega : xs.length = 0)]
  | succ r ih =>
    cases xs with
    | nil =>
      have a0 : a = 0 := by simp at start; exact start
      subst a
      have eq : ask u = Probe34.threshold 0 := by
        rw [contract u (Nat.le_refl _)]
        funext z
        simp [fires,Probe34.threshold]
      obtain ⟨ans,_,cnt,valid⟩ := Probe34.narrowBound k 0 u 0 (by omega) (by omega) width
      simp only [peel,eq,ans,List.length_map,true_and,Nat.succ_mul]
      refine ⟨by omega,?_⟩
      intro p hp
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
      exact ⟨(valid _ hz).2,Nat.le_refl _⟩
    | cons i is =>
      have e := frontier u i is ordered
      have eq := (contract u (Nat.le_refl _)).trans e
      simp only [desc] at ordered
      obtain ⟨ans,_,cnt,valid⟩ := Probe34.narrowBound k a u i
        (by omega) ordered.2.1 width
      cases i with
      | zero => omega
      | succ j =>
        simp only [Nat.succ_sub_one] at ordered
        have sub : ∀ v ≤ j, ask v = fires is v := by
          intro v hv
          rw [contract v (by omega)]
          funext z
          simp [fires,show v < j+1 by omega]
        simp only [List.length_cons] at enough
        obtain ⟨back,len,scope⟩ := ih is 0 j (by omega) (by omega)
          ordered.2.2 (by omega) (.inl rfl) sub
        simp only [peel,eq,ans,back,List.length_append,List.length_map,true_and,Nat.succ_mul]
        refine ⟨by omega,?_⟩
        intro p hp
        rcases List.mem_append.mp hp with m|m
        · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
          exact ⟨(valid _ hz).2,Nat.le_refl _⟩
        · have := scope p m
          omega

-- Distinguish absence by an all-ones observation. The first interval
-- excludes zero. All subsequent intervals can afford to include it.
def identify (ask : Answers) (m r : Nat) : Result :=
  if ask m m then
    let z := peel ask (Probe34.bits m) r 1 m
    (z.1,(m,m)::z.2)
  else ([],[(m,m)])

theorem complexity (m r : Nat) (xs : List Nat) (h : desc m xs) (hr : xs.length ≤ r)
    (nonempty : xs ≠ []) :
    (identify (fires xs) m r).1 = xs ∧
    (identify (fires xs) m r).2.length ≤ 1 + r * Probe34.bits m ∧
    ∀ p ∈ (identify (fires xs) m r).2, p.2 ≤ p.1 ∧ p.1 ≤ m := by
  have hm : 1 ≤ m := by cases xs <;> simp [desc] at h nonempty <;> omega
  have b := (Probe34.bitsIff m (Probe34.bits m)).mp (Nat.le_refl _)
  have a : fires xs m m = true := by
    apply List.all_eq_true.mpr
    intro i _
    exact decide_eq_true (by omega : i ≤ m ∨ m < i)
  obtain ⟨eq,len,sc⟩ := recovery (fires xs) xs _ r 1 m hm
    (by omega : m - 1 + 1 ≤ 2 ^ Probe34.bits m) h hr (.inr ⟨rfl,nonempty⟩) (fun _ _ => rfl)
  simp only [identify,a,if_true,eq,true_and,List.length_cons]
  refine ⟨by omega,?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl|hp
  · exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  · have := sc _ hp
    omega

theorem absent (m r : Nat) : identify (fun _ _ => false) m r = ([],[(m,m)]) := by
  simp [identify]

theorem blind (h : List Nat) (enabled : Nat → Bool)
    (few : (h.filter enabled).length < h.length) : h.all enabled = false := by
  cases e : h.all enabled
  · rfl
  · have eq := List.length_filter_eq_length_iff.mpr (List.all_eq_true.mp e)
    omega

-- A covering array or all maximal legal cliques need not be queried.
-- Suppose the only legal masks are the three singleton sets and the
-- gate is known to be one of the three singleton gates.
theorem twoOfThree :
    let obs := fun i : Nat => (i == 1,i == 2)
    ∀ i j : Nat, 1 ≤ i → i ≤ 3 → 1 ≤ j → j ≤ 3 → obs i = obs j → i = j := by
  simp
  grind

private theorem cardinality (h w : List Nat) (nd : h.Nodup) (sub : h ⊆ w) :
    h.length ≤ w.length := by
  induction h generalizing w with
  | nil => simp
  | cons i xs ih =>
    have hi := sub (show i ∈ i::xs by simp)
    have hw : 0 < w.length := by cases w <;> simp_all
    obtain ⟨ne,t⟩ := List.nodup_cons.mp nd
    have b := ih (w.erase i) t fun j hj =>
      (List.mem_erase_of_ne (show j ≠ i by rintro rfl; exact ne hj)).mpr
        (sub (List.mem_cons_of_mem _ hj))
    rw [List.length_erase_of_mem hi] at b
    simp
    omega

theorem scarce (hidden enabled : List Nat) (nd : hidden.Nodup)
    (few : enabled.length < hidden.length) :
    hidden.all (fun i => decide (i ∈ enabled)) = false := by
  cases e : hidden.all (fun i => decide (i ∈ enabled))
  · rfl
  · have le := cardinality hidden enabled nd
      (fun i hi => of_decide_eq_true (List.all_eq_true.mp e i hi))
    omega

-- Include absence (0). If the maximal admissible sets are {1,2}
-- and {2,3}, all three singleton observations identify the gate
-- without querying either maximal set.
theorem nonmaximal :
    let obs := fun i : Nat => (i == 1,i == 2,i == 3)
    ∀ i j : Nat, i ≤ 3 → j ≤ 3 → obs i = obs j → i = j := by
  simp
  grind

end Group17
