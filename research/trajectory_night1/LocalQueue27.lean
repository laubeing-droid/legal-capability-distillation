import SignedQueue26

namespace LocalQueue27

open SignedQueue26

variable {n m : Nat}

-- A compact numbering of precisely the ports under repair.
structure Panel (n m : Nat) where
  keep : Fin n → Bool
  label : Fin m → Fin n
  loc : Fin n → Option (Fin m)
  listed : (List.finRange m).map label = (List.finRange n).filter (fun i => !keep i)
  lookup : ∀ i j, loc i = some j ↔ i = label j

-- A direct reference builder; faster equivalent indices may be supplied.
def fromMask (keep : Fin n → Bool) :
    Panel n ((List.finRange n).filter (fun i => !keep i)).length := by
  let xs := (List.finRange n).filter (fun i => !keep i)
  let tag := fun j : Fin xs.length => xs[j.val]
  have nd : (List.finRange n).Nodup := by
    simp [List.Nodup,List.pairwise_iff_getElem]
    grind
  have unique : xs.Nodup := List.Pairwise.filter (fun i => !keep i) nd
  refine ⟨keep,tag,fun i => (List.finRange xs.length).find? (fun j => i == tag j),?_,?_⟩
  · change (List.ofFn fun j : Fin xs.length => j).map tag = xs
    rw [List.map_ofFn]
    exact List.ofFn_getElem (xs := xs)
  · intro i j
    constructor
    · intro h
      exact beq_iff_eq.mp (List.find?_some (p := fun k : Fin xs.length => i == tag k) h)
    · intro h
      cases z : (List.finRange xs.length).find? (fun k => i == tag k) with
      | none =>
        exact False.elim ((List.find?_eq_none.mp z) j (List.mem_finRange j)
          (beq_iff_eq.mpr h))
      | some k =>
        have a : i = tag k := beq_iff_eq.mp (List.find?_some (p := fun k : Fin xs.length => i == tag k) z)
        have b : k.val = j.val := (List.getElem_inj (i := k.val) (j := j.val)
          (h₀ := k.isLt) (h₁ := j.isLt) unique).mp (a.symm.trans h)
        change (List.finRange xs.length).find? (fun k => i == tag k) = some j
        rw [z]
        exact congrArg some (Fin.ext b)

theorem inWork (p : Panel n m) (j : Fin m) : p.keep (p.label j) = false := by
  have h : p.label j ∈ (List.finRange m).map p.label :=
    List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩
  rw [p.listed] at h
  simpa using (List.mem_filter.mp h).2

theorem covered (p : Panel n m) (i : Fin n) (h : p.keep i = false) :
    ∃ j, p.label j = i := by
  have z : i ∈ (List.finRange n).filter (fun t => !p.keep t) :=
    List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩
  rw [← p.listed] at z
  obtain ⟨j,_,e⟩ := List.mem_map.mp z
  exact ⟨j,e⟩

-- The reverse boundary index may already exist. Preserve multiplicities.
def incoming (b : Net n) (p : Panel n m) (j : Fin m) :=
  ((List.finRange n).filter p.keep).flatMap fun i =>
    List.replicate ((b.fan i).count (p.label j)) i

structure Pins (b : Net n) (p : Panel n m) where
  rows : Fin m → List (Fin n)
  valid : ∀ j, (rows j).Perm (incoming b p j)

def build (b : Net n) (p : Panel n m) : Pins b p :=
  ⟨incoming b p,fun _ => List.Perm.refl _⟩

def credit (old : State n) (xs : List (Fin n)) :=
  (xs.filter (fun i => decide (old i = 0))).length

def narrow (b : Net n) (p : Panel n m) (w : Pins b p) (old : State n) : Net m where
  need j := b.need (p.label j) - credit old (w.rows j)
  fan j := (b.fan (p.label j)).filterMap p.loc

def paste (p : Panel n m) (old : State n) (x : State m) : State n :=
  fun i => match p.loc i with
    | none => old i
    | some j => x j

theorem onWork (p : Panel n m) (old : State n) (x : State m) (j : Fin m) :
    paste p old x (p.label j) = x j := by
  simp [paste,(p.lookup (p.label j) j).mpr rfl]

theorem onSaved (p : Panel n m) (old : State n) (x : State m) (i : Fin n)
    (k : p.keep i = true) : paste p old x i = old i := by
  have z : p.loc i = none := by
    cases h : p.loc i with
    | none => rfl
    | some j =>
      rw [(p.lookup i j).mp h,inWork] at k
      contradiction
  simp [paste,z]

theorem mapped (p : Panel n m) (xs : List (Fin n)) (j : Fin m) :
    (xs.filterMap p.loc).count j = xs.count (p.label j) := by
  rw [List.count_filterMap,List.count_eq_countP]
  apply List.countP_congr
  intro i _
  simp only [beq_iff_eq,p.lookup]

theorem outside (b : Net n) (p : Panel n m) (w : Pins b p) (old : State n) (j : Fin m) :
    credit old (w.rows j) =
    sum (fun i => if old i = 0 then (b.fan i).count (p.label j) else 0)
      ((List.finRange n).filter p.keep) := by
  have e : credit old (w.rows j) = credit old (incoming b p j) :=
    (List.Perm.filter (fun i => decide (old i = 0)) (w.valid j)).length_eq
  rw [e]
  unfold incoming credit sum
  induction (List.finRange n).filter p.keep with
  | nil => rfl
  | cons i xs ih =>
    rw [List.flatMap_cons,List.filter_append,List.length_append,List.map_cons,List.sum_cons,
      ih,List.filter_replicate]
    by_cases h : old i = 0 <;> simp [h]

theorem divide (p : Panel n m) (f : Fin n → Nat) :
    sum f (List.finRange n) = sum f ((List.finRange n).filter p.keep) +
      sum (fun j => f (p.label j)) (List.finRange m) := by
  have aux (xs : List (Fin n)) : sum f xs = sum f (xs.filter p.keep) +
      sum f (xs.filter (fun i => !p.keep i)) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      cases k : p.keep i <;> simp [sum,k] at ih ⊢ <;> omega
  rw [aux (List.finRange n),← p.listed]
  simp only [sum,List.map_map,Function.comp_def]

theorem decompose (b : Net n) (p : Panel n m) (w : Pins b p) (old : State n)
    (x : State m) (j : Fin m) :
    votes b (paste p old x) (p.label j) =
      credit old (w.rows j) + votes (narrow b p w old) x j := by
  unfold votes paid
  rw [divide p,outside b p w old j]
  congr 1
  · unfold sum
    apply congrArg List.sum
    apply List.map_congr_left
    intro i h
    simp only [onSaved p old x i (List.mem_filter.mp h).2]
  · simp only [onWork,narrow,mapped]

-- The old state is data, not a call to the old solver.
def repaired (b : Net n) (p : Panel n m) (w : Pins b p) (old : State n) :=
  paste p old (solve (narrow b p w old))

theorem correct (a b : Net n) (p : Panel n m) (w : Pins b p) (old : State n)
    (h : Fence a b p.keep)
    (cache : ∀ i, p.keep i = true → (old i = 0 ↔ solve a i = 0)) :
    ∀ i, repaired b p w old i = 0 ↔ solve b i = 0 := by
  have rev : Fence b a p.keep := by
    intro i k
    obtain ⟨u,v⟩ := h i k
    refine ⟨u.symm,fun j => ?_⟩
    obtain ⟨e,z⟩ := v j
    exact ⟨e.symm,by rw [← e]; exact z⟩
  have safe (i) (k : p.keep i = true) : old i = 0 ↔ solve b i = 0 :=
    (cache i k).trans ⟨boundary a b p.keep h i k,boundary b a p.keep rev i k⟩
  let t := narrow b p w old
  let y : State m := fun j => solve b (p.label j)
  have liftBelow (x : State m) (u : Below x y) : Below (paste p old x) (solve b) := by
    intro i e
    cases k : p.keep i with
    | false =>
      obtain ⟨j,rfl⟩ := covered p i k
      rw [onWork] at e
      exact u j e
    | true =>
      rw [onSaved p old x i k] at e
      exact (safe i k).mp e
  have cl : Closed t y := by
    intro j hj
    change b.need (p.label j) - credit old (w.rows j) ≤ votes t y j at hj
    have z := monotone b _ _ (liftBelow y (fun _ e => e)) (p.label j)
    rw [decompose b p w old] at z
    apply (fixed b (p.label j)).mpr
    change credit old (w.rows j) + votes t y j ≤ _ at z
    omega
  have sub := liftBelow _ (least t y cl)
  have back : Closed b (paste p old (solve t)) := by
    intro i hi
    cases k : p.keep i with
    | true =>
      rw [onSaved p old (solve t) i k]
      exact (safe _ k).mpr ((fixed b i).mpr (Nat.le_trans hi (monotone b _ _ sub i)))
    | false =>
      obtain ⟨j,rfl⟩ := covered p i k
      rw [onWork]
      apply (fixed t j).mpr
      rw [decompose b p w old] at hi
      change b.need (p.label j) - credit old (w.rows j) ≤ votes t (solve t) j
      change _ ≤ credit old (w.rows j) + votes t (solve t) j at hi
      omega
  exact fun i => ⟨sub i,least b _ back i⟩

-- A source under repair has no edge back into the saved part.
theorem fullFan (a b : Net n) (p : Panel n m) (h : Fence a b p.keep) (j : Fin m) :
    ((b.fan (p.label j)).filterMap p.loc).length = (b.fan (p.label j)).length := by
  rw [List.length_filterMap_eq_countP,List.countP_eq_length]
  intro i hi
  cases k : p.keep i with
  | false =>
    obtain ⟨u,rfl⟩ := covered p i k
    simp only [(p.lookup (p.label u) u).mpr rfl,Option.isSome_some]
  | true =>
    obtain ⟨e,z⟩ := (h i k).2 (p.label j)
    rcases z with z | z
    · exact False.elim ((List.count_eq_zero.mp (e.symm.trans z)) hi)
    · rw [inWork] at z
      contradiction

def skipped (b : Net n) (p : Panel n m) (old : State n) :=
  sum (fun i => if old i = 0 then (b.fan i).length else 0)
    ((List.finRange n).filter p.keep)

-- Exact queue traffic. Index construction and boundary reads are separate.
theorem traffic (a b : Net n) (p : Panel n m) (w : Pins b p) (old : State n)
    (h : Fence a b p.keep)
    (cache : ∀ i, p.keep i = true → (old i = 0 ↔ solve a i = 0)) :
    (eval (narrow b p w old)).2 ≤ m + edges (narrow b p w old) ∧
    (eval (narrow b p w old)).2 + n + skipped b p old = (eval b).2 + m := by
  let t := narrow b p w old
  have agree := correct a b p w old h cache
  have eq : paid b (solve b) List.length = skipped b p old + paid t (solve t) List.length := by
    unfold paid skipped
    rw [divide p]
    congr 1
    · unfold sum
      apply congrArg List.sum
      apply List.map_congr_left
      intro i hi
      have e := agree i
      unfold repaired at e
      rw [onSaved p old _ i (List.mem_filter.mp hi).2] at e
      simp only [e]
    · apply congrArg (fun f => sum f (List.finRange m))
      funext j
      have e := agree (p.label j)
      unfold repaired at e
      rw [onWork] at e
      have len : (t.fan j).length = (b.fan (p.label j)).length := fullFan a b p h j
      change solve t j = 0 ↔ _ at e
      simp only [e,len]
  refine ⟨(result t).2.2,?_⟩
  change (eval t).2 + n + skipped b p old = _
  rw [(result t).2.1,(result b).2.1,eq]
  omega

private theorem tally (xs : List (Fin n)) :
    sum (fun j => xs.count j) (List.finRange n) = xs.length := by
  induction xs with
  | nil =>
    unfold sum
    induction List.finRange n with
    | nil => rfl
    | cons j js ih => rw [List.map_cons,List.sum_cons,ih] <;> simp
  | cons i xs ih =>
    have aux (ys : List (Fin n)) :
        sum (fun j => (i :: xs).count j) ys = sum (fun j => xs.count j) ys + ys.count i := by
      induction ys with
      | nil => rfl
      | cons j js step =>
        simp only [sum,List.map_cons,List.sum_cons] at step ⊢
        by_cases e : i = j
        · subst j
          rw [List.count_cons_self,List.count_cons_self]
          omega
        · rw [List.count_cons_of_ne e,List.count_cons_of_ne (Ne.symm e)]
          omega
    have nd : (List.finRange n).Nodup := by
      simp [List.Nodup,List.pairwise_iff_getElem]
      grind
    rw [aux,ih,nd.count,if_pos (List.mem_finRange i),List.length_cons]

-- Charge one pass through materialized boundary rows, including inactive inputs.
def reads (b : Net n) (p : Panel n m) (w : Pins b p) :=
  sum (fun j => (w.rows j).length) (List.finRange m)

theorem withBoundary (a b : Net n) (p : Panel n m) (w : Pins b p) (old : State n)
    (h : Fence a b p.keep) :
    reads b p w + (eval (narrow b p w old)).2 ≤ m + edges b := by
  let saved := (List.finRange n).filter p.keep
  let xs := saved.flatMap b.fan
  have rd : reads b p w = sum (fun j => xs.count (p.label j)) (List.finRange m) := by
    apply congrArg (fun f => sum f (List.finRange m))
    funext j
    dsimp only
    rw [(w.valid j).length_eq]
    simp only [incoming,xs,saved,List.count_flatMap,List.length_flatMap,
      List.length_replicate,Function.comp_def]
  have allHits := tally xs
  rw [divide p] at allHits
  have cut : edges b = xs.length + edges (narrow b p w old) := by
    unfold edges
    rw [divide p]
    simp only [xs,List.length_flatMap,saved,sum,narrow,fullFan a b p h]
  have bound := (result (narrow b p w old)).2.2
  omega

-- Deleting the only incoming support leaves an unsupported two-cycle.
def panel3 : Panel 3 2 := fromMask (n := 3) (fun i => i == 0)

def ring (link : Bool) : Net 3 where
  need i := if i = 0 then 0 else 1
  fan i := if i = 0 then (if link then [1] else []) else if i = 1 then [2] else [1]

def small (link : Bool) :=
  narrow (ring link) panel3 (build (ring link) panel3) (fun _ => 0)

theorem deletion :
    solve (ring true) 1 = 0 ∧ solve (ring true) 2 = 0 ∧
    (ring false).need 1 ≤ votes (ring false) (fun _ => 0) 1 ∧
    (ring false).need 2 ≤ votes (ring false) (fun _ => 0) 2 ∧
    solve (small false) 0 ≠ 0 ∧ solve (small false) 1 ≠ 0 ∧
    (eval (small false)).2 = 2 ∧ (eval (ring false)).2 = 3 ∧
    (small true).need 0 = 0 ∧ (eval (small true)).2 = 4 ∧ (eval (ring true)).2 = 6 := by
  decide

-- Inactive sources do not send. Reading their incidences can cost more.
def idle : Net 3 where
  need _ := 1
  fan i := if i = 0 then [1,1,1] else []

theorem inactive :
    (eval idle).2 = 3 ∧
    (eval (narrow idle panel3 (build idle panel3) (fun _ => 1))).2 = 2 ∧
    reads idle panel3 (build idle panel3) = 3 := by
  decide

end LocalQueue27
