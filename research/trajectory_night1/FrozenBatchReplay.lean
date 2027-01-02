import BudgetedBatchPreference

namespace FrozenBatchReplay
open BudgetedBatchPreference

abbrev Store := Nat → Nat

-- Executable per-action value semantics must explicitly receive only the
-- declared reads, in their given order. A round writes only declared addresses.
structure Catalog where
  reads : Action → List Nat
  compute : Action → List Nat → Nat → Nat

def reading (c : Catalog) (a : Action) (s : Store) : List Nat :=
  (c.reads a).map s

def put (c : Catalog) (snap s : Store) (a : Action) : Store :=
  fun k => if a.writes.contains k then c.compute a (reading c a snap) k else s k

def freeze (c : Catalog) (snap : Store) : Batch → Store → Store
  | [], s => s
  | a::as, s => freeze c snap as (put c snap s a)

def live (c : Catalog) : Batch → Store → Store
  | [], s => s
  | a::as, s => live c as (put c s s a)

def readPair (c : Catalog) (a b : Action) : Bool :=
  disjoint a.writes (c.reads b) && disjoint b.writes (c.reads a)

def readOK (c : Catalog) : Batch → Bool
  | [] => true
  | a::as => as.all (readPair c a) && readOK c as

def agrees (c : Catalog) (b : Batch) (snap s : Store) : Prop :=
  ∀ a ∈ b, ∀ k ∈ c.reads a, snap k = s k

theorem disjoint_iff (xs ys : List Nat) :
    disjoint xs ys = true ↔ ∀ k ∈ xs, k ∉ ys := by
  simp [disjoint,List.all_eq_true]

theorem pairRead (c : Catalog) (a b : Action) :
    readPair c a b = true ↔
      (∀ k ∈ a.writes, k ∉ c.reads b) ∧ (∀ k ∈ b.writes, k ∉ c.reads a) := by
  simp [readPair,disjoint_iff]

theorem put_not_write (c : Catalog) (a : Action) (s snap : Store) (k : Nat)
    (h : k ∉ a.writes) : put c snap s a k = s k := by
  simp [put,h]

theorem put_at_write (c : Catalog) (a : Action) (s snap : Store) (k : Nat)
    (h : k ∈ a.writes) : put c snap s a k = c.compute a (reading c a snap) k := by
  simp [put,h]

theorem same_read (c : Catalog) (a : Action) (s snap : Store)
    (h : ∀ k ∈ c.reads a, snap k = s k) : reading c a snap = reading c a s := by
  unfold reading
  apply List.map_congr_left
  exact h

theorem equal_put (c : Catalog) (a : Action) (s snap : Store)
    (h : ∀ k ∈ c.reads a, snap k = s k) : put c snap s a = put c s s a := by
  funext k
  unfold put
  rw [same_read c a s snap h]

private theorem tailAgree (c : Catalog) (a : Action) (as : Batch) (snap s : Store)
    (h : agrees c (a::as) snap s) (ok : readOK c (a::as) = true) :
    agrees c as snap (put c snap s a) := by
  intro d md k mk
  have hr := (Bool.and_eq_true_iff.mp ok).1
  have hp : readPair c a d = true := (List.all_eq_true.mp hr) d md
  have no : k ∉ a.writes := fun w => (pairRead c a d).mp hp |>.1 k w mk
  rw [put_not_write c a s snap k no]
  exact h d (List.mem_cons_of_mem _ md) k mk

theorem live_agree (c : Catalog) (b : Batch) (snap s : Store)
    (ha : agrees c b snap s) (ok : readOK c b = true) :
    live c b s = freeze c snap b s := by
  induction b generalizing s with
  | nil => rfl
  | cons a as ih =>
    have h := equal_put c a s snap (ha a (by simp))
    simp only [live,freeze]
    rw [← h]
    exact ih (put c snap s a) (tailAgree c a as snap s ha ok) (Bool.and_eq_true_iff.mp ok).2

theorem live_same_snapshot (c : Catalog) (b : Batch) (s : Store)
    (ok : readOK c b = true) :
    live c b s = freeze c s b s := by
  exact live_agree c b s s (by intro a ma k mk; rfl) ok

theorem no_writer (c : Catalog) (b : Batch) (snap s : Store) (k : Nat)
    (h : ∀ a ∈ b, k ∉ a.writes) : freeze c snap b s k = s k := by
  induction b generalizing s with
  | nil => rfl
  | cons a as ih =>
    change freeze c snap as (put c snap s a) k = s k
    rw [ih _ (fun d m => h d (List.mem_cons_of_mem _ m))]
    exact put_not_write c a s snap k (h a (by simp))

private theorem head_disjoint {a : Action} {as : Batch}
    (ok : compat (a::as) = true) (d : Action) (h : d ∈ as) :
    ∀ k ∈ a.writes, k ∉ d.writes := by
  have p : pairOK a d = true := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 d h
  exact (disjoint_iff a.writes d.writes).mp (Bool.and_eq_true_iff.mp p).2

theorem writer_value (c : Catalog) (b : Batch) (snap s : Store) (a : Action) (k : Nat)
    (ok : compat b = true) (h : a ∈ b) (w : k ∈ a.writes) :
    freeze c snap b s k = c.compute a (reading c a snap) k := by
  induction b generalizing s with
  | nil => simp at h
  | cons d ds ih =>
    change freeze c snap ds (put c snap s d) k = _
    rcases List.mem_cons.mp h with rfl | tail
    · rw [no_writer c ds snap _ k (fun e me => head_disjoint ok e me k w)]
      exact put_at_write c a s snap k w
    · exact ih _ (Bool.and_eq_true_iff.mp ok).2 tail

theorem freeze_order_independent (c : Catalog) (b d : Batch) (snap s : Store)
    (hb : compat b = true) (hd : compat d = true)
    (same : ∀ a, a ∈ b ↔ a ∈ d) :
    freeze c snap b s = freeze c snap d s := by
  funext k
  by_cases h : ∃ a ∈ b, k ∈ a.writes
  · obtain ⟨a,ma,wa⟩ := h
    rw [writer_value c b snap s a k hb ma wa,
        writer_value c d snap s a k hd ((same a).mp ma) wa]
  · rw [no_writer c b snap s k (fun a ma w => h ⟨a,ma,w⟩),
        no_writer c d snap s k (fun a ma w => h ⟨a,(same a).mpr ma,w⟩)]

theorem live_order_independent (c : Catalog) (b d : Batch) (s : Store)
    (hb : compat b = true) (hd : compat d = true)
    (rb : readOK c b = true) (rd : readOK c d = true)
    (same : ∀ a, a ∈ b ↔ a ∈ d) :
    live c b s = live c d s := by
  rw [live_same_snapshot c b s rb,live_same_snapshot c d s rd]
  exact freeze_order_independent c b d s s hb hd same

theorem compat_filter (b : Batch) (p : Action → Bool) (ok : compat b = true) :
    compat (b.filter p) = true := by
  induction b with
  | nil => rfl
  | cons a as ih =>
    have t := Bool.and_eq_true_iff.mp ok
    have h := ih t.2
    cases e : p a
    · simpa [List.filter_cons,e] using h
    · simp only [List.filter_cons,e,if_true,compat, Bool.and_eq_true]
      exact ⟨List.all_eq_true.mpr (fun d m =>
        List.all_eq_true.mp t.1 d (List.mem_filter.mp m).1),h⟩

theorem readOK_filter (c : Catalog) (b : Batch) (p : Action → Bool) (ok : readOK c b = true) :
    readOK c (b.filter p) = true := by
  induction b with
  | nil => rfl
  | cons a as ih =>
    have t := Bool.and_eq_true_iff.mp ok
    have h := ih t.2
    cases e : p a
    · simpa [List.filter_cons,e] using h
    · simp only [List.filter_cons,e,if_true,readOK,Bool.and_eq_true]
      exact ⟨List.all_eq_true.mpr (fun d m =>
        List.all_eq_true.mp t.1 d (List.mem_filter.mp m).1),h⟩

def executable (c : Catalog) (acts : List Action) (f : Facts) (budget : Nat) : List Batch :=
  (candidates acts f budget).filter (readOK c)

theorem executable_iff (c : Catalog) (acts : List Action) (f : Facts) (budget : Nat) (b : Batch) :
    b ∈ executable c acts f budget ↔ b ∈ candidates acts f budget ∧ readOK c b = true := by
  simp [executable]

-- Failed actions still cost their actual attempted batch bill but cannot
-- publish writes or facts. Failure/retry policy is outside the nominal planner.
structure Runtime where
  mem : Store
  facts : Facts
  budget : Nat

structure Attempt where
  batch : Batch
  success : Action → Bool

def accepted (t : Attempt) : Batch := t.batch.filter t.success

def next (c : Catalog) (acts : List Action) (s : Runtime) (t : Attempt) : Option Runtime :=
  if (executable c acts s.facts s.budget).contains t.batch then
    some ⟨freeze c s.mem (accepted t) s.mem,applyBatch s.facts (accepted t),
      s.budget - cost t.batch⟩
  else none

theorem next_spec (c : Catalog) (acts : List Action) (s : Runtime) (t : Attempt) (z : Runtime) :
    next c acts s t = some z ↔
      (t.batch ∈ candidates acts s.facts s.budget ∧ readOK c t.batch = true) ∧
      z.mem = freeze c s.mem (accepted t) s.mem ∧
      z.facts = applyBatch s.facts (accepted t) ∧ z.budget = s.budget - cost t.batch := by
  unfold next
  by_cases h : t.batch ∈ executable c acts s.facts s.budget
  · have q : (executable c acts s.facts s.budget).contains t.batch = true := by simpa using h
    simp only [q,if_true,Option.some.injEq]
    rw [← executable_iff]
    cases z
    simp [h,eq_comm,and_left_comm,and_assoc]
  · have q : (executable c acts s.facts s.budget).contains t.batch = false := by simpa using h
    rw [q]
    simp [← executable_iff,h]

theorem next_budget (c : Catalog) (acts : List Action) (s : Runtime) (t : Attempt) (z : Runtime)
    (h : next c acts s t = some z) :
    z.budget + cost t.batch = s.budget := by
  have e := (next_spec c acts s t z).mp h
  have cap := ((cand_iff acts s.facts s.budget t.batch).mp e.1.1).2.2
  omega

theorem next_live (c : Catalog) (acts : List Action) (s : Runtime) (t : Attempt) (z : Runtime)
    (h : next c acts s t = some z) : z.mem = live c (accepted t) s.mem := by
  have e := (next_spec c acts s t z).mp h
  rw [e.2.1,live_same_snapshot c (accepted t) s.mem
      (readOK_filter c t.batch t.success e.1.2)]

theorem failure_no_write (c : Catalog) (acts : List Action) (s : Runtime) (t : Attempt) (z : Runtime)
    (h : next c acts s t = some z) (k : Nat)
    (nothing : ∀ a ∈ t.batch, k ∈ a.writes → t.success a = false) : z.mem k = s.mem k := by
  rw [((next_spec c acts s t z).mp h).2.1]
  apply no_writer
  intro a m w
  have e := List.mem_filter.mp m
  rw [nothing a e.1 w] at e
  simp at e

def replay (c : Catalog) (acts : List Action) : Runtime → List Attempt → Option Runtime
  | s, [] => some s
  | s, t::ts =>
    match next c acts s t with
    | none => none
    | some z => replay c acts z ts

def billed (ts : List Attempt) : Nat := (ts.map (fun t => cost t.batch)).sum

theorem replay_budget (c : Catalog) (acts : List Action) (s z : Runtime) (ts : List Attempt)
    (h : replay c acts s ts = some z) : z.budget + billed ts = s.budget := by
  induction ts generalizing s with
  | nil =>
    simp [replay] at h
    subst z
    simp [billed]
  | cons t ts ih =>
    cases e : next c acts s t with
    | none => simp [replay,e] at h
    | some m =>
      have r : replay c acts m ts = some z := by simpa [replay,e] using h
      have a := ih m r
      have b := next_budget c acts s t m e
      simp [billed] at *
      omega

-- A one-directional read/write conflict is not rescued by disjoint writes.
def a : Action := ⟨[],[0],[],[0],1⟩
def b : Action := ⟨[],[1],[],[1],1⟩
def ex : Catalog :=
  ⟨fun d => if d = a then [] else [0],fun _ rs _ => rs.sum + 1⟩

theorem old_admits_conflict :
    compat [a,b] = true ∧ readOK ex [a,b] = false ∧
    live ex [a,b] (fun _ => 0) 1 = 2 ∧ freeze ex (fun _ => 0) [a,b] (fun _ => 0) 1 = 1 := by
  decide

end FrozenBatchReplay
