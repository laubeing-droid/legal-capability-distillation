import Init

namespace Core20

abbrev Keys := List Nat
abbrev Solver := Keys → Bool

-- A successful assignment for a larger set also works on every subset.
def Down (q : Solver) := ∀ a b : Keys, a ⊆ b → q b = true → q a = true

structure Call where
  key : Nat
  checked : Keys
  sat : Bool

structure Result where
  kept : Keys
  log : List Call

-- One trial per pending key. Keep that key exactly when its removal
-- admits a solution. A trial records the actual constraints and reply.
def peel (q : Solver) (active : Keys) : Keys → Result
  | [] => ⟨active, []⟩
  | i::is =>
    let trial := active.erase i
    let reply := q trial
    let tail := peel q (if reply then active else trial) is
    ⟨tail.kept, ⟨i,trial,reply⟩ :: tail.log⟩

private theorem shrink (q : Solver) (a rest : Keys) :
    (peel q a rest).kept.Sublist a := by
  induction rest generalizing a with
  | nil => exact .refl a
  | cons i is ih =>
    have h : (if q (a.erase i) then a else a.erase i).Sublist a := by
      split
      · exact .refl a
      · exact List.erase_sublist
    exact (ih _).trans h

private theorem preserve (q : Solver) (a rest : Keys) (bad : q a = false) :
    q (peel q a rest).kept = false := by
  induction rest generalizing a with
  | nil => exact bad
  | cons i is ih =>
    cases h : q (a.erase i) with
    | true => simpa [peel,h] using ih a bad
    | false => simpa [peel,h] using ih (a.erase i) h

private theorem pivotal (q : Solver) (down : Down q) (a rest : Keys) (nd : a.Nodup)
    (i : Nat) (todo : i ∈ rest) (stays : i ∈ (peel q a rest).kept) :
    q ((peel q a rest).kept.erase i) = true := by
  induction rest generalizing a with
  | nil => contradiction
  | cons j js ih =>
    cases reply : q (a.erase j) with
    | true =>
      simp only [peel,reply,if_true] at stays ⊢
      rcases List.mem_cons.mp todo with rfl|later
      · have sub := shrink q a js
        refine down _ _ ?_ reply
        intro k hk
        rw [List.Nodup.mem_erase_iff nd]
        obtain ⟨ne,mem⟩ := (List.Nodup.mem_erase_iff (sub.nodup nd)).mp hk
        exact ⟨ne,sub.subset mem⟩
      · exact ih a nd later stays
    | false =>
      simp only [peel,reply,Bool.false_eq_true,if_false] at stays ⊢
      rcases List.mem_cons.mp todo with rfl|later
      · exact False.elim (nd.not_mem_erase ((shrink _ _ _).subset stays))
      · exact ih _ (nd.erase _) later stays

-- Proper subset is set inclusion with at least one member missing.
def Minimal (q : Solver) (core : Keys) :=
  q core = false ∧
    ∀ xs : Keys, xs ⊆ core → (∃ j ∈ core, j ∉ xs) → q xs = true

theorem deletion (q : Solver) (down : Down q) (ids : Keys) (nd : ids.Nodup)
    (bad : q ids = false) :
    let core := (peel q ids ids).kept
    core.Sublist ids ∧ core.Nodup ∧ Minimal q core ∧
      ∀ j ∈ core, q (core.erase j) = true := by
  have sub := shrink q ids ids
  have distinct := sub.nodup nd
  have every : ∀ j ∈ (peel q ids ids).kept,
      q ((peel q ids ids).kept.erase j) = true :=
    fun j hj => pivotal q down ids ids nd j (sub.subset hj) hj
  refine ⟨sub, distinct, ⟨preserve q ids ids bad, ?_⟩, every⟩
  rintro xs small ⟨j,hj,missing⟩
  apply down _ _ _ (every j hj)
  intro i hi
  exact (List.Nodup.mem_erase_iff distinct).mpr
    ⟨fun eq => missing (eq ▸ hi),small hi⟩

theorem trials (q : Solver) (a todo : Keys) :
    let calls := (peel q a todo).log
    calls.map Call.key = todo ∧ calls.length = todo.length ∧
      ∀ c ∈ calls, c.checked.Sublist a ∧ c.sat = q c.checked := by
  induction todo generalizing a with
  | nil => simp [peel]
  | cons i is ih =>
    let next := if q (a.erase i) then a else a.erase i
    have h : next.Sublist a := by
      unfold next
      split
      · exact .refl a
      · exact List.erase_sublist
    obtain ⟨order,count,sound⟩ := ih next
    simp only [peel,List.map_cons,List.length_cons]
    refine ⟨congrArg (List.cons i) order, congrArg Nat.succ count, ?_⟩
    intro c m
    rcases List.mem_cons.mp m with rfl|later
    · exact ⟨List.erase_sublist,rfl⟩
    · exact ⟨((sound c later).1.trans h),(sound c later).2⟩

-- Total number of constraint occurrences sent to the solver.
def volume (calls : List Call) := (calls.map fun c => c.checked.length).sum

theorem volumeBound (q : Solver) (a todo : Keys) (nd : todo.Nodup)
    (sub : todo ⊆ a) :
    volume (peel q a todo).log ≤ todo.length * (a.length - 1) := by
  induction todo generalizing a with
  | nil => simp [peel,volume]
  | cons i is ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp nd
    have mem := sub List.mem_cons_self
    have later : is ⊆ a := fun _ h => sub (List.mem_cons_of_mem _ h)
    let next := if q (a.erase i) then a else a.erase i
    have props : is ⊆ next ∧ next.length ≤ a.length := by
      unfold next
      split
      · exact ⟨later,Nat.le_refl _⟩
      · refine ⟨?_,List.erase_sublist.length_le⟩
        intro k m
        apply (List.mem_erase_of_ne (show k ≠ i by rintro rfl; exact fresh m)).mpr
        exact later m
    have bound := Nat.le_trans (ih next distinct props.1)
      (Nat.mul_le_mul_left is.length (Nat.sub_le_sub_right props.2 1))
    simp only [peel,volume,List.map_cons,List.sum_cons,List.length_cons,
      List.length_erase_of_mem mem,Nat.succ_mul]
    rw [Nat.add_comm]
    exact Nat.add_le_add_right bound _


-- Enumerate the admitted background assignments. One Boolean cell
-- records the projection test against a single keyed source. In this
-- version the entire Boolean matrix is materialized before reduction.
structure Table where
  rows : List Nat
  fits : Nat → Nat → Bool

def matrix (t : Table) (ids : Keys) :=
  t.rows.map fun w => ids.map (t.fits w)

def sat (t : Table) (ids : Keys) :=
  (matrix t ids).any fun bs => bs.all id

def answers (t : Table) (ids : Keys) :=
  t.rows.filter fun w => ids.all (t.fits w)

theorem exactTest (t : Table) (ids : Keys) :
    sat t ids = true ↔ ∃ w ∈ t.rows, ∀ j ∈ ids, t.fits w j = true := by
  simp [sat,matrix,List.any_eq_true,List.all_eq_true]

theorem downward (t : Table) : Down (sat t) := by
  intro a b sub ok
  obtain ⟨w,m,h⟩ := (exactTest _ _).mp ok
  exact (exactTest _ _).mpr ⟨w,m,fun j mem => h j (sub mem)⟩

def slots (t : Table) (ids : Keys) := ((matrix t ids).map List.length).sum

theorem shape (t : Table) (ids : Keys) :
    slots t ids = t.rows.length * ids.length := by
  rcases t with ⟨rows,fits⟩
  induction rows with
  | nil => simp [slots,matrix]
  | cons r rs ih =>
    simp only [slots,matrix,List.map_cons,List.length_map,List.sum_cons,
      List.length_cons,Nat.succ_mul] at *
    omega

-- Includes the initial feasibility test, separately from the deletion log.
def footprint (t : Table) (ids : Keys) (r : Result) :=
  slots t ids + (r.log.map fun c => slots t c.checked).sum

theorem total (t : Table) (ids : Keys) (r : Result) :
    footprint t ids r = t.rows.length * (ids.length + volume r.log) := by
  unfold footprint
  rw [shape,Nat.mul_add]
  congr 1
  generalize r.log = calls
  induction calls with
  | nil => simp [volume]
  | cons c cs ih =>
    simp only [volume,List.map_cons,List.sum_cons,Nat.mul_add,shape] at *
    exact congrArg (_ + ·) ih

inductive Outcome where
  | duplicate
  | consistent
  | conflict (r : Result)

def check (t : Table) (ids : Keys) : Outcome :=
  if ids.Nodup then
    if sat t ids then .consistent else .conflict (peel (sat t) ids ids)
  else .duplicate

theorem outcomes (t : Table) (ids : Keys) :
    (check t ids = .duplicate ↔ ¬ids.Nodup) ∧
    (check t ids = .consistent ↔
      ids.Nodup ∧ ∃ w ∈ t.rows, ∀ j ∈ ids, t.fits w j = true) ∧
    ((∃ r, check t ids = .conflict r) ↔ ids.Nodup ∧ ¬ ∃ w ∈ t.rows, ∀ j ∈ ids,
      t.fits w j = true) := by
  rw [← exactTest]
  by_cases nd : ids.Nodup <;> cases e : sat t ids <;> simp [check,nd,e]

theorem certificate (t : Table) (ids : Keys) (r : Result)
    (h : check t ids = .conflict r) :
    r.kept.Sublist ids ∧ r.kept.Nodup ∧ Minimal (sat t) r.kept ∧
      (∀ j ∈ r.kept, ∃ w ∈ t.rows, ∀ k ∈ r.kept.erase j, t.fits w k = true) ∧
      r.log.length = ids.length ∧
      footprint t ids r ≤ t.rows.length * (ids.length + ids.length * (ids.length - 1)) := by
  unfold check at h
  split at h
  · rename_i nd
    split at h
    · contradiction
    · rename_i unsat
      cases h
      obtain ⟨sub,d,core,every⟩ := deletion _ (downward t) ids nd (Bool.eq_false_iff.mpr unsat)
      refine ⟨sub,d,core,fun j m => (exactTest _ _).mp (every j m),
        (trials _ _ _).2.1,?_⟩
      rw [total]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_refl ids.length) (volumeBound (sat t) ids ids nd (fun _ h => h)))
  · contradiction

theorem empty (t : Table) (ids : Keys) (r : Result)
    (h : check t ids = .conflict r) :
    r.kept = [] ↔ t.rows = [] := by
  have c := (certificate _ _ _ h).2.2.1
  constructor
  · intro z
    have no := c.1
    rw [z] at no
    cases e : t.rows with
    | nil => rfl
    | cons w ws =>
      have y := (exactTest t []).mpr ⟨w,by simp [e],by simp⟩
      simp [y] at no
  · intro z
    cases e : r.kept with
    | nil => rfl
    | cons j js =>
      have hh := c.2 [] (by simp) ⟨j,by simp [e],by simp⟩
      simp [exactTest,z] at hh

-- The externally designated true row is not an argument of check or answers.
theorem uniqueHit (t : Table) (ids : Keys) (truth chosen : Nat)
    (one : answers t ids = [chosen]) :
    truth = chosen ↔ truth ∈ t.rows ∧ ∀ j ∈ ids, t.fits truth j = true := by
  have e : truth ∈ answers t ids ↔ truth = chosen := by rw [one,List.mem_singleton]
  rw [← e]
  simp [answers,List.all_eq_true]

-- Every source excludes exactly the row bearing its own key.
def diagonal (ids : Keys) : Table := ⟨ids,fun w j => w != j⟩

private theorem omission (ids ys : Keys) :
    sat (diagonal ids) ys = true ↔ ∃ j ∈ ids, j ∉ ys := by
  rw [exactTest]
  constructor
  · rintro ⟨j,m,h⟩
    exact ⟨j,m,fun hj => by have a := h j hj; simp [diagonal] at a⟩
  · rintro ⟨j,m,h⟩
    refine ⟨j,m,fun k hk => ?_⟩
    have ne : j ≠ k := fun e => h (e.symm ▸ hk)
    simp [diagonal,ne]

private theorem tight (ids todo : Keys) (nd : ids.Nodup) (sub : todo ⊆ ids) :
    let r := peel (sat (diagonal ids)) ids todo
    r.kept = ids ∧ volume r.log = todo.length * (ids.length - 1) := by
  induction todo with
  | nil => simp [volume,peel]
  | cons i is ih =>
    have mem := sub List.mem_cons_self
    have yes := (omission ids (ids.erase i)).mpr ⟨i,mem,nd.not_mem_erase⟩
    have later := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    simp only [peel,yes,if_true,volume,List.map_cons,List.sum_cons,
      List.length_erase_of_mem mem,List.length_cons,Nat.succ_mul] at *
    exact ⟨later.1,by rw [later.2,Nat.add_comm]⟩

-- Arbitrary rank, not just a single three-source configuration.
theorem allRanks (m : Nat) :
    let ids := List.range m
    let t := diagonal ids
    ∃ r, check t ids = .conflict r ∧ r.kept = ids ∧ Minimal (sat t) ids ∧
      r.log.length = m ∧ footprint t ids r = m * (m + m * (m - 1)) := by
  let ids := List.range m
  have nd : ids.Nodup := List.nodup_range
  have no : sat (diagonal ids) ids = false := by
    simp [Bool.eq_false_iff,omission]
  let r := peel (sat (diagonal ids)) ids ids
  have e : check (diagonal ids) ids = .conflict r := by simp [check,nd,no,r]
  obtain ⟨same,cost⟩ := tight ids ids nd (fun _ h => h)
  have core := (certificate _ _ _ e).2.2.1
  rw [same] at core
  have len : ids.length = m := List.length_range
  refine ⟨r,e,same,core,((trials _ _ _).2.1).trans len,?_⟩
  rw [total]
  change ids.length * (ids.length + volume (peel (sat (diagonal ids)) ids ids).log) = _
  rw [cost,len]

private def triangle : Table :=
  ⟨[1,2,3],fun w j => match j with
    | 1 => w == 1 || w == 2
    | 2 => w == 2 || w == 3
    | _ => w == 1 || w == 3⟩

theorem pairFails :
    answers triangle [1,2] = [2] ∧ answers triangle [2,3] = [3] ∧
    answers triangle [1,3] = [1] ∧ answers triangle [1,2,3] = [] ∧
    (peel (sat triangle) [1,2,3] [1,2,3]).kept = [1,2,3] := by
  decide +kernel

-- Rows 1,2,3 must each be excluded. A single extra key 0 excludes all.
private def uneven : Table := ⟨[1,2,3],fun w j => j != 0 && w != j⟩

theorem orderMatters :
    let q := sat uneven
    let a := [0,1,2,3]
    let b := [1,2,3,0]
    q a = false ∧ q b = false ∧ (peel q a a).kept = [1,2,3] ∧
      (peel q b b).kept = [0] ∧ q [0] = false ∧ q [] = true := by
  decide +kernel

theorem nonMonotone :
    let q : Solver := fun xs => xs == [2,3]
    let a := [1,2,3]
    q a = false ∧ (peel q a a).kept = [1] ∧ q [1] = false ∧ q [] = false := by
  decide +kernel

theorem sharedError :
    let t : Table := ⟨[1,2],fun w _ => w == 2⟩
    let u : Table := ⟨[1,2],fun w j => w == j⟩
    1 ∈ t.rows ∧ answers t [1,2,3] = [2] ∧
      1 ∈ u.rows ∧ answers u [1,2] = [] ∧
      answers u [1] = [1] ∧ answers u [2] = [2] := by
  decide +kernel

-- Finite equally weighted outcomes, fixed truth, and a covering list of
-- false candidates. Count units include repeated samples.
def n (p : Table → Bool) (xs : List Table) := (xs.filter p).length
def bill (keys : Keys) (event : Nat → Table → Bool) (xs : List Table) :=
  (keys.map fun k => n (event k) xs).sum

def absent (u : Nat) (t : Table) := decide (u ∉ t.rows)
def excluded (u i : Nat) (t : Table) := !t.fits u i
def rival (ids : Keys) (u v : Nat) (t : Table) :=
  v != u && decide (v ∈ answers t ids)
def right (ids : Keys) (u : Nat) (t : Table) := answers t ids == [u]

private theorem grow (keys : Keys) (event : Nat → Table → Bool) (t : Table)
    (xs : List Table) :
    bill keys event (t::xs) = bill keys event xs + (keys.filter fun k => event k t).length := by
  induction keys with
  | nil => simp [bill]
  | cons k keys ih =>
    cases e : event k t <;>
      simp only [bill,List.map_cons,List.sum_cons,n,List.filter_cons,e,if_true,
        Bool.false_eq_true,if_false,List.length_cons] at * <;> omega

private theorem certify (ids others : Keys) (u : Nat) (t : Table)
    (unique : t.rows.Nodup)
    (covers : ∀ v ∈ t.rows, v ≠ u → v ∈ others)
    (present : absent u t = false)
    (all : (ids.filter fun i => excluded u i t) = [])
    (no : (others.filter fun v => rival ids u v t) = []) :
    right ids u t = true := by
  have member : u ∈ answers t ids := by
    simp [excluded,List.filter_eq_nil_iff] at all
    simp [absent] at present
    simpa [answers,present,List.all_eq_true] using all
  have dist : (answers t ids).Nodup := List.filter_sublist.nodup unique
  have each : ∀ v ∈ answers t ids, v = u := by
    intro v m
    by_cases same : v = u
    · exact same
    · have k := covers v (List.mem_filter.mp m).1 same
      have ne := List.filter_eq_nil_iff.mp no v k
      simp [rival,same,m] at ne
  unfold right
  generalize answers t ids = ys at member dist each ⊢
  cases ys with
  | nil => contradiction
  | cons y ys =>
    have eq := each y List.mem_cons_self
    have rest : ys = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v m
      have h := (each v (List.mem_cons_of_mem y m)).trans eq.symm
      exact (List.nodup_cons.mp dist).1 (h ▸ m)
    simp [eq,rest]

theorem unionBound (ids others : Keys) (u : Nat) (xs : List Table)
    (unique : ∀ t ∈ xs, t.rows.Nodup)
    (covers : ∀ t ∈ xs, ∀ v ∈ t.rows, v ≠ u → v ∈ others) :
    xs.length ≤ n (right ids u) xs + n (absent u) xs +
      bill ids (excluded u) xs + bill others (rival ids u) xs := by
  induction xs with
  | nil => simp [n]
  | cons t ts ih =>
    have b := ih (fun y m => unique y (List.mem_cons_of_mem _ m))
      (fun y m => covers y (List.mem_cons_of_mem _ m))
    have h := certify ids others u t (unique t List.mem_cons_self)
      (covers t List.mem_cons_self)
    simp only [← List.length_eq_zero_iff] at h
    rw [grow,grow]
    cases a : absent u t <;> cases r : right ids u t <;>
      simp only [n,List.filter_cons,List.length_cons,a,r,if_true,
        Bool.false_eq_true,if_false] at * <;> try omega
    by_cases z : (ids.filter fun i => excluded u i t).length = 0
    · have block : (others.filter fun v => rival ids u v t).length ≠ 0 := h trivial z
      omega
    · omega

private def only (v : Nat) : Table := ⟨[1,2],fun w _ => w == v⟩
private def both : Table := ⟨[1,2],fun _ _ => true⟩

theorem dependence :
    let xs := [only 1, only 2]
    n (excluded 1 1) xs = 1 ∧ n (excluded 1 2) xs = 1 ∧
    n (fun t => excluded 1 1 t && excluded 1 2 t) xs = 1 ∧
    n (rival [1,2] 1 2) xs = 1 ∧ n (right [1,2] 1) xs = 1 := by
  decide +kernel

theorem selectedSubset :
    let xs := [only 1, both, both, only 2]
    n (excluded 1 1) xs = 1 ∧ n (fun t => (answers t [1]).length == 1) xs = 2 ∧
    n (right [1] 1) xs = 1 ∧ n (right [1] 2) xs = 1 := by
  decide +kernel

end Core20
