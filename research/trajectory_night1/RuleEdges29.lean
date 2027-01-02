import SignedQueue26

namespace RuleEdges29

open SignedQueue26

variable {n : Nat}
abbrev Bins (n : Nat) := Vector (List (Fin n)) n

structure Rows (n : Nat) where
  need : Fin n → Nat
  ins : Fin n → List (Fin n)

def push (a : Bins n) (i j : Fin n) :=
  a.set i.val (j :: a[i.val]) i.isLt

theorem pushed (a : Bins n) (u j i : Fin n) :
    (push a u j)[i.val] = if u = i then j :: a[i.val] else a[i.val] := by
  unfold push
  rw [Vector.getElem_set]
  by_cases h : u = i
  · subst i
    simp
  · have e : u.val ≠ i.val := fun z => h (Fin.ext z)
    rw [if_neg e,if_neg h]

private theorem once (i : Fin n) : (List.finRange n).count i = 1 := by
  have h : (List.finRange n).Nodup := by
    simp [List.Nodup,List.pairwise_iff_getElem]
    grind
  rw [h.count,if_pos (List.mem_finRange i)]

def stored (a : Bins n) := sum (fun i : Fin n => a[i.val].length) (List.finRange n)

private theorem growth (a : Bins n) (u j : Fin n) :
    stored (push a u j) = stored a + 1 := by
  have aux (xs : List (Fin n)) :
      sum (fun i : Fin n => (push a u j)[i.val].length) xs =
        sum (fun i : Fin n => a[i.val].length) xs + xs.count u := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      simp only [sum,List.map_cons,List.sum_cons] at ih ⊢
      rw [pushed]
      by_cases e : u = i
      · subst i
        rw [if_pos rfl,List.length_cons,List.count_cons_self]
        omega
      · rw [if_neg e,List.count_cons_of_ne (Ne.symm e)]
        omega
  unfold stored
  rw [aux,once]

-- Each occurrence issues one vector update. Repetitions are not coalesced.
def insertRow (j : Fin n) : List (Fin n) → Bins n → Bins n × Nat
  | [],a => (a,0)
  | u::xs,a =>
    let t := insertRow j xs (push a u j)
    (t.1,t.2+1)

theorem oneRow (j : Fin n) (xs : List (Fin n)) (a : Bins n) :
    (insertRow j xs a).2 = xs.length ∧
    stored (insertRow j xs a).1 = stored a + xs.length ∧
    ∀ i k : Fin n, ((insertRow j xs a).1[i.val]).count k =
      (a[i.val]).count k + if j = k then xs.count i else 0 := by
  induction xs generalizing a with
  | nil => simp [insertRow]
  | cons u xs ih =>
    obtain ⟨cost,size,h⟩ := ih (push a u j)
    rw [growth] at size
    simp only [insertRow,List.length_cons]
    refine ⟨by omega,by omega,?_⟩
    intro i k
    rw [h,pushed]
    by_cases e : u = i
    · subst i
      rw [if_pos rfl]
      by_cases d : j = k
      · subst k
        simp [List.count_cons_self]
        omega
      · simp only [List.count_cons_of_ne d,if_neg d]
    · rw [if_neg e,List.count_cons_of_ne e]

-- Count one visit per row as well as the individual insertions.
def scatter (r : Rows n) : List (Fin n) → Bins n → Bins n × Nat
  | [],a => (a,0)
  | j::js,a =>
    let t := insertRow j (r.ins j) a
    let z := scatter r js t.1
    (z.1,z.2+t.2+1)

def volume (r : Rows n) (js : List (Fin n)) := sum (fun j => (r.ins j).length) js

theorem scatterSpec (r : Rows n) (js : List (Fin n)) (a : Bins n) :
    (scatter r js a).2 = js.length + volume r js ∧
    stored (scatter r js a).1 = stored a + volume r js ∧
    ∀ i k : Fin n, ((scatter r js a).1[i.val]).count k =
      (a[i.val]).count k + js.count k * (r.ins k).count i := by
  induction js generalizing a with
  | nil => simp [scatter,volume,sum]
  | cons j js ih =>
    obtain ⟨c,s,h⟩ := oneRow j (r.ins j) a
    obtain ⟨d,t,g⟩ := ih (insertRow j (r.ins j) a).1
    have v : volume r (j::js) = (r.ins j).length + volume r js := by
      simp only [volume,sum,List.map_cons,List.sum_cons]
    simp only [scatter,v,List.length_cons]
    refine ⟨by omega,by omega,?_⟩
    intro i k
    rw [g,h]
    by_cases e : j = k
    · subst k
      rw [if_pos rfl,List.count_cons_self,Nat.add_mul,Nat.one_mul]
      omega
    · rw [if_neg e,List.count_cons_of_ne e,Nat.add_zero]

def total (r : Rows n) := volume r (List.finRange n)

def assemble (r : Rows n) : Net n × Nat :=
  let t := scatter r (List.finRange n) (Vector.replicate n [])
  (⟨r.need,fun i => t.1[i.val]⟩,t.2)

def net (r : Rows n) := (assemble r).1

theorem incidence (r : Rows n) (i j : Fin n) :
    ((net r).fan i).count j = (r.ins j).count i := by
  have h := (scatterSpec r (List.finRange n) (Vector.replicate n [])).2.2 i j
  simp only [once,Vector.getElem_replicate,List.count_nil,Nat.one_mul,Nat.zero_add] at h
  exact h

theorem bill (r : Rows n) : (assemble r).2 = n + total r ∧
    edges (net r) = total r ∧ (eval (net r)).2 ≤ n + total r := by
  have zero : stored (Vector.replicate n [] : Bins n) = 0 := by
    unfold stored sum
    rw [List.sum_eq_zero_iff_forall_eq_nat,List.forall_mem_map]
    intro i _
    simp
  obtain ⟨c,s,_⟩ := scatterSpec r (List.finRange n) (Vector.replicate n [])
  rw [zero,Nat.zero_add] at s
  rw [List.length_finRange] at c
  have e : edges (net r) = total r := s
  exact ⟨c,e,by rw [← e]; exact (result _).2.2⟩

-- Any reference with the same input multiplicities has the same confirmed tags.
theorem sameTags (r : Rows n) (g : Net n) (threshold : g.need = r.need)
    (counts : ∀ i j, (g.fan i).count j = (r.ins j).count i) (j : Fin n) :
    solve (net r) j = 0 ↔ solve g j = 0 := by
  have eq (x : State n) (i) : votes (net r) x i = votes g x i := by
    unfold votes paid
    simp only [incidence,counts]
  have left : Closed (net r) (solve g) := by
    intro i h
    apply (fixed g i).mpr
    rw [threshold,← eq]
    exact h
  have right : Closed g (solve (net r)) := by
    intro i h
    apply (fixed (net r) i).mpr
    rw [eq]
    rw [threshold] at h
    exact h
  exact ⟨least _ _ left j,least _ _ right j⟩

-- A local filter is sufficient for the saved part of any input row.
theorem savedRow (r : Rows n) (k : Fin n → Bool) (j : Fin n) :
    ((r.ins j).filter k).Perm
      (((List.finRange n).filter k).flatMap fun i =>
        List.replicate (((net r).fan i).count j) i) := by
  apply List.perm_iff_count.mpr
  intro u
  have aux (xs : List (Fin n)) :
      (xs.flatMap fun i => List.replicate (((net r).fan i).count j) i).count u =
        xs.count u * (r.ins j).count u := by
    induction xs with
    | nil => simp
    | cons i ys ih =>
      rw [List.flatMap_cons,List.count_append,ih,List.count_replicate]
      by_cases h : i = u
      · subst i
        rw [List.count_cons_self,Nat.add_mul,Nat.one_mul,incidence]
        simp [Nat.add_comm]
      · rw [List.count_cons_of_ne h,if_neg (fun e => h (beq_iff_eq.mp e)),Nat.zero_add]
  rw [aux]
  cases e : k u with
  | true =>
    rw [List.count_filter (p := k) (a := u) e,List.count_filter (p := k) (a := u) e,
      once,Nat.one_mul]
  | false =>
    have z (xs : List (Fin n)) : (xs.filter k).count u = 0 :=
      List.count_eq_zero.mpr (by simp [e])
    rw [z,z,Nat.zero_mul]

-- Additional invalidations carry the caller's version or evidence changes.
def signal (a b : Rows n) (drop : Fin n → Bool) : Rows n where
  need i := if drop i = false ∧ a.need i = b.need i ∧ a.ins i = b.ins i then 1 else 0
  ins := b.ins

def keep (a b : Rows n) (drop : Fin n → Bool) : Fin n → Bool :=
  let x := solve (net (signal a b drop))
  fun i => decide (x i ≠ 0)

def Safe (a b : Rows n) (drop k : Fin n → Bool) :=
  ∀ i, k i = true → (drop i = false ∧ a.need i = b.need i ∧ a.ins i = b.ins i) ∧
    ∀ j ∈ b.ins i, k j = true

private theorem quiet (r : Rows n) (x : State n) (i : Fin n) :
    votes (net r) x i = 0 ↔ ∀ j ∈ r.ins i, x j ≠ 0 := by
  unfold votes paid sum
  rw [List.sum_eq_zero_iff_forall_eq_nat,List.forall_mem_map]
  constructor
  · intro h j m e
    have z := h j (List.mem_finRange j)
    rw [if_pos e] at z
    dsimp only at z
    rw [incidence] at z
    exact List.count_eq_zero.mp z m
  · intro h j _
    by_cases e : x j = 0
    · rw [if_pos e]
      dsimp only
      rw [incidence]
      exact List.count_eq_zero.mpr (fun m => h j m e)
    · exact if_neg e

theorem safe (a b : Rows n) (drop : Fin n → Bool) :
    Safe a b drop (keep a b drop) := by
  let r := signal a b drop
  intro i k
  change decide (solve (net r) i ≠ 0) = true at k
  have miss : solve (net r) i ≠ 0 := of_decide_eq_true k
  have low := Nat.lt_of_not_ge (mt (fixed (net r) i).mpr miss)
  change votes (net r) (solve (net r)) i <
    (if drop i = false ∧ a.need i = b.need i ∧ a.ins i = b.ins i then 1 else 0) at low
  split at low
  · rename_i e
    refine ⟨e,?_⟩
    intro j m
    change decide (solve (net r) j ≠ 0) = true
    apply decide_eq_true
    exact (quiet r (solve (net r)) i).mp (by omega) j m
  · omega

theorem largest (a b : Rows n) (drop k : Fin n → Bool) (h : Safe a b drop k)
    (i : Fin n) (u : k i = true) : keep a b drop i = true := by
  let r := signal a b drop
  let x : State n := fun j => if k j then 1 else 0
  have cl : Closed (net r) x := by
    intro j hj
    cases e : k j with
    | false => simp [x,e]
    | true =>
      obtain ⟨ok,pred⟩ := h j e
      have z : votes (net r) x j = 0 := by
        apply (quiet r x j).mpr
        intro t m
        simp [x,pred t m]
      have one : (net r).need j = 1 := by
        change (if drop j = false ∧ a.need j = b.need j ∧ a.ins j = b.ins j then 1 else 0) = 1
        exact if_pos ok
      omega
  change decide (solve (net r) i ≠ 0) = true
  apply decide_eq_true
  intro bad
  have t := least (net r) x cl i bad
  simp [x,u] at t

theorem fence (a b : Rows n) (drop : Fin n → Bool) :
    Fence (net a) (net b) (keep a b drop) := by
  intro i k
  obtain ⟨⟨_,h,e⟩,pred⟩ := safe a b drop i k
  refine ⟨h,fun j => ?_⟩
  rw [incidence,incidence,e]
  by_cases m : j ∈ b.ins i
  · exact ⟨rfl,Or.inr (pred j m)⟩
  · exact ⟨rfl,Or.inl (List.count_eq_zero.mpr m)⟩

theorem afterEdit (a b : Rows n) (drop : Fin n → Bool) (j : Fin n) :
    solve (reset (net b) (keep a b drop) (solve (net a))) j = 0 ↔ solve (net b) j = 0 :=
  replay _ _ _ (fence a b drop) j

-- Losing a priority edge changes a shield even with the same body statuses.
def shield (priority : Bool) : Rows 3 where
  need i := if i = 0 then 0 else 1
  ins i := if i = 1 then (if priority then [2,0] else [2]) else []

theorem lostPriority :
    (shield true).need 1 = (shield false).need 1 ∧
    0 ∉ (shield false).ins 1 ∧
    solve (net (shield true)) 1 = 0 ∧ solve (net (shield false)) 1 ≠ 0 ∧
    keep (shield true) (shield false) (fun _ => false) 1 = false ∧
    keep (shield true) (shield false) (fun _ => false) 0 = true ∧
    keep (shield true) (shield false) (fun _ => false) 2 = true := by
  decide

end RuleEdges29
