import ManifestAudit37

namespace Cohort40
open ManifestAudit37 JointOutcomeAudit

-- The unit is an entire frozen, independently solvable batch.
-- Each coordinate has its own exact integer scale. The same scale must be
-- used across systems. Repetition assumes invariant bills and outcomes.
abbrev Axis := Fin 4
abbrev Vector4 := Axis → Nat

structure Ledger where
  key : Stamp
  extraction : Vector4
  tools : Vector4
  repair : Vector4
  kernel : Vector4
  evidenceIO : Vector4
  fallback : Vector4
  watchTokens : Nat

def spend (l : Ledger) (i : Axis) :=
  l.extraction i + l.tools i + l.repair i + l.kernel i + l.evidenceIO i + l.fallback i

structure Side where
  submissions : List Submission
  archive : Archive
  charges : List Ledger
  setup : Vector4
  maintain : Vector4

-- Even unsuccessful runs must have a matching ledger and final record.
def bound (i : Nat) (ss : List Spec) (s : Side) : Bool :=
  aligned ss s.submissions s.archive &&
  decide ((s.archive.finals.map Final.key).Perm (s.submissions.map Submission.key) ∧
          (s.charges.map Ledger.key).Perm (s.submissions.map Submission.key)) &&
  ss.all fun x => s.submissions.any fun u =>
    decide (u.key = ⟨i, x.ref.taskId, x.version, u.key.attempt⟩ ∧
      u.record.taskId = x.ref.taskId ∧ x.ref.referenceComplete = true ∧
      x.ref.referenceMissing = [] ∧ x.required ≠ [] ∧ (x.required.map Need.goal).Nodup)

theorem linked {i : Nat} {ss : List Spec} {s : Side} (h : bound i ss s = true) :
    ss ≠ [] ∧ (idsOf ss).Nodup ∧
    ((s.charges.map Ledger.key).map Stamp.task).Perm (idsOf ss) ∧
    ∀ x ∈ ss, ∃ u ∈ s.submissions, ∃ f ∈ s.archive.finals, ∃ b ∈ s.charges,
      u.key = ⟨i, x.ref.taskId, x.version, u.key.attempt⟩ ∧
      u.record.taskId = x.ref.taskId ∧ f.key = u.key ∧ b.key = u.key := by
  simp only [bound, aligned, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨ne, nd, ids, _⟩, hf, hb⟩, each⟩ := h
  have hp := hb.map Stamp.task
  refine ⟨ne, nd, ?_, ?_⟩
  · exact hp.trans (by simpa only [List.map_map, Function.comp_def] using ids)
  · intro x hx
    obtain ⟨u, hu, eq, same, _⟩ := each x hx
    have mem : u.key ∈ s.submissions.map Submission.key :=
      List.mem_map.mpr ⟨u, hu, rfl⟩
    obtain ⟨f, h1, e1⟩ := List.mem_map.mp (hf.mem_iff.mpr mem)
    obtain ⟨b, h2, e2⟩ := List.mem_map.mp (hb.mem_iff.mpr mem)
    exact ⟨u, hu, f, h1, b, h2, eq, same, e1, e2⟩

def ok (i : Nat) (s : Side) := hit i s.submissions s.archive
def wins (p q : Spec → Bool) (ss : List Spec) :=
  countWhere (fun x => p x && !q x) ss

theorem paired (p q : Spec → Bool) (ss : List Spec) :
    countWhere p ss + wins q p ss = countWhere q ss + wins p q ss := by
  unfold wins
  induction ss with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;> simp [countWhere, hp, hq] <;> omega

theorem retained (p q : Spec → Bool) (ss : List Spec) :
    wins p q ss = 0 ↔ ∀ x ∈ ss, p x = true → q x = true := by
  unfold wins
  induction ss with
  | nil => simp [countWhere]
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;> simp [countWhere, hp, hq, ih]

-- The budget is charged on every supplied bill, without filtering by success.
def runCost (s : Side) (i : Axis) :=
  s.maintain i + (s.charges.map fun b => spend b i).sum

def total (s : Side) (n : Nat) (i : Axis) := s.setup i + n * runCost s i

-- For one active coordinate, m includes any required strict margin.
def floorCount (a b c d m : Nat) :=
  if c < d ∧ b < a + m then (a + m - b - 1) / (d - c) + 1 else 1

theorem below (a b c d m n : Nat) (hn : 0 < n)
    (h : a + n * c + m ≤ b + n * d) : floorCount a b c d m ≤ n := by
  unfold floorCount
  split
  · rename_i hpos
    obtain ⟨faster, gap⟩ := hpos
    have mul : n * d = n * c + n * (d - c) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt faster)]
    have aux : (a + m - b - 1) / (d - c) < n := by
      rw [Nat.div_lt_iff_lt_mul (show 0 < d - c by omega)]
      omega
    omega
  · omega

-- When the slope is adverse, a smaller horizon helps. When favorable,
-- a lower bound is sufficient. No monotonicity of the whole vector is assumed.
theorem pull (a b c d m n q : Nat) (h : a + n * c + m ≤ b + n * d)
    (le : q ≤ n) (lo : floorCount a b c d m ≤ q) :
    a + q * c + m ≤ b + q * d := by
  by_cases hd : c < d
  · have mul : q * d = q * c + q * (d - c) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt hd)]
    by_cases ha : b < a + m
    · rw [floorCount, if_pos (And.intro hd ha)] at lo
      have aux : (a + m - b - 1) / (d - c) < q := by omega
      rw [Nat.div_lt_iff_lt_mul (show 0 < d - c by omega)] at aux
      omega
    · omega
  · have dec : (n - q) * d ≤ (n - q) * c :=
      Nat.mul_le_mul_left _ (Nat.le_of_not_gt hd)
    rw [Nat.sub_mul, Nat.sub_mul] at dec
    have step := Nat.mul_le_mul_right d le
    have stepC := Nat.mul_le_mul_right c le
    omega

def extra (δ : Vector4) (j i : Axis) := if i = j then δ i + 1 else 0
def least (s t : Side) (δ : Vector4) (j i : Axis) :=
  floorCount (s.setup i) (t.setup i) (runCost s i) (runCost t i) (extra δ j i)

def top (f : Axis → Nat) : List Axis → Nat
  | [] => 1
  | i :: is => max (f i) (top f is)

theorem top_iff (f : Axis → Nat) (is : List Axis) (n : Nat) :
    top f is ≤ n ↔ 0 < n ∧ ∀ i ∈ is, f i ≤ n := by
  induction is with
  | nil => simp [top] <;> omega
  | cons i is ih =>
    simp only [top, Nat.max_le, ih, List.forall_mem_cons]
    exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩

def start (s t : Side) (δ : Vector4) (j : Axis) :=
  top (least s t δ j) (List.finRange 4)

def fits (s t : Side) (δ : Vector4) (j : Axis) (n : Nat) : Prop :=
  ∀ i, total s n i + extra δ j i ≤ total t n i

theorem first_point (s t : Side) (δ : Vector4) (j : Axis) (n : Nat)
    (hn : 0 < n) (h : fits s t δ j n) :
    0 < start s t δ j ∧ start s t δ j ≤ n ∧ fits s t δ j (start s t δ j) := by
  have char (k : Nat) : start s t δ j ≤ k ↔
      0 < k ∧ ∀ i, least s t δ j i ≤ k := by
    simp only [start, top_iff, List.mem_finRange, true_implies]
  have le := (char n).mpr ⟨hn, fun i => below _ _ _ _ _ n hn (h i)⟩
  have lb := (char _).mp (Nat.le_refl (start s t δ j))
  exact ⟨lb.1, le, fun i => pull _ _ _ _ _ n _ (h i) le (lb.2 i)⟩

-- Four starts, each checked against every coordinate, even the adverse ones.
def affordable (s t : Side) (δ : Vector4) (H : Nat) :=
  (List.finRange 4).any fun j =>
    let n := start s t δ j
    decide (0 < n ∧ n ≤ H) &&
    (List.finRange 4).all fun i => decide (total s n i + extra δ j i ≤ total t n i)

theorem affordable_iff (s t : Side) (δ : Vector4) (H : Nat) :
    affordable s t δ H = true ↔
    ∃ n, 0 < n ∧ n ≤ H ∧ (∀ i, total s n i ≤ total t n i) ∧
      ∃ j, total s n j + δ j < total t n j := by
  simp only [affordable, List.any_eq_true, List.all_eq_true, List.mem_finRange,
    Bool.and_eq_true, decide_eq_true_eq, true_and, true_implies]
  constructor
  · rintro ⟨j, ⟨hn, lim⟩, h⟩
    refine ⟨_, hn, lim, fun i => Nat.le_trans (Nat.le_add_right _ _) (h i), j, ?_⟩
    have hj := h j
    simp [extra] at hj
    omega
  · rintro ⟨n, hn, lim, h, j, hj⟩
    have good : fits s t δ j n := by
      intro i
      by_cases e : i = j
      · subst i
        simp [extra]
        omega
      · simpa only [extra, if_neg e, Nat.add_zero] using h i
    obtain ⟨pos, le, okAt⟩ := first_point s t δ j n hn good
    exact ⟨j, ⟨pos, Nat.le_trans le lim⟩, okAt⟩

def ready (ss : List Spec) (s t d : Side) :=
  bound 0 ss s && bound 1 ss t && bound 2 ss d &&
  s.archive.vetoes.isEmpty &&
  s.archive.finals.all (fun f => f.faults.isEmpty && !f.processFault) &&
  (s.charges.all (fun b => b.watchTokens == 0) &&
    s.submissions.all (fun u => !u.record.violation))

-- 0 candidate, 1 teacher, 2 deterministic baseline. No joint perfect-score gate.
def quality (ss : List Spec) (s t d : Side) :=
  ready ss s t d && decide (wins (ok 1 t) (ok 0 s) ss < wins (ok 0 s) (ok 1 t) ss) &&
  decide (wins (ok 2 d) (ok 0 s) ss = 0)

def outcome (ss : List Spec) (s t d : Side) : Prop :=
  ready ss s t d = true ∧
  score 1 ss t.submissions t.archive < score 0 ss s.submissions s.archive ∧
  ∀ x ∈ ss, ok 2 d x = true → ok 0 s x = true

theorem quality_iff (ss : List Spec) (s t d : Side) :
    quality ss s t d = true ↔ outcome ss s t d := by
  by_cases h : ready ss s t d = true
  · have parts := h
    simp only [ready, Bool.and_eq_true] at parts
    have sc := parts.1.1.1.1.1
    have tc := parts.1.1.1.1.2
    simp only [bound, Bool.and_eq_true] at sc tc
    have hs := sc.1.1
    have ht := tc.1.1
    have eq := paired (ok 0 s) (ok 1 t) ss
    have better : wins (ok 1 t) (ok 0 s) ss < wins (ok 0 s) (ok 1 t) ss ↔
        score 1 ss t.submissions t.archive < score 0 ss s.submissions s.archive := by
      simp only [score, ht, hs, if_true]
      unfold ok at eq ⊢
      omega
    simp only [quality, outcome, Bool.and_eq_true, decide_eq_true_eq, better, retained, and_assoc]
  · simp [quality, outcome, h]

-- δ is an absolute margin for the entire horizon, not a per-batch margin.
def atCount (ss : List Spec) (s t d : Side) (δ : Vector4) (n : Nat) :=
  quality ss s t d && decide (0 < n) &&
  (List.finRange 4).all (fun i => decide (total s n i ≤ total t n i)) &&
  (List.finRange 4).any (fun i => decide (total s n i + δ i < total t n i))

theorem fixed_iff (ss : List Spec) (s t d : Side) (δ : Vector4) (n : Nat) :
    atCount ss s t d δ n = true ↔
      outcome ss s t d ∧ 0 < n ∧ (∀ i, total s n i ≤ total t n i) ∧
        ∃ j, total s n j + δ j < total t n j := by
  simp only [atCount, List.all_eq_true, List.any_eq_true, List.mem_finRange,
    Bool.and_eq_true, decide_eq_true_eq, quality_iff, true_and, true_implies, and_assoc]

-- Feasibility at some count in a range. It does not certify the actual count.
def test (ss : List Spec) (s t d : Side) (δ : Vector4) (H : Nat) :=
  quality ss s t d && affordable s t δ H

theorem comparison (ss : List Spec) (s t d : Side) (δ : Vector4) (H : Nat) :
    test ss s t d δ H = true ↔ ∃ n, n ≤ H ∧ atCount ss s t d δ n = true := by
  simp only [test, Bool.and_eq_true, quality_iff, affordable_iff, fixed_iff]
  constructor
  · rintro ⟨q, n, hn, lim, h, j, hj⟩
    exact ⟨n, lim, q, hn, h, j, hj⟩
  · rintro ⟨n, lim, q, hn, h, j, hj⟩
    exact ⟨q, n, hn, lim, h, j, hj⟩

-- Synthetic arithmetic witness only. An adverse second slope caps the window.
def two (a b : Nat) : Vector4 := fun i => if i = 0 then a else if i = 1 then b else 0
def nilCost : Vector4 := fun _ => 0
def exampleSide (k : Nat) (build price : Vector4) (passed : Bool) : Side :=
  ⟨[sample k], ⟨[{witness k with checkerPass := passed}], []⟩,
    [⟨stamp k, price, nilCost, nilCost, nilCost, nilCost, nilCost, 0⟩], build, nilCost⟩

theorem bounded_window :
    let s := exampleSide 0 (two 5 0) (two 0 2) true
    let t := exampleSide 1 (two 0 3) (two 2 1) false
    let d := exampleSide 2 nilCost nilCost true
    atCount [spec] s t d nilCost 2 = false ∧
    atCount [spec] s t d nilCost 3 = true ∧
    atCount [spec] s t d nilCost 4 = false ∧
    atCount [spec] s t d (two 1 0) 3 = false := by decide

end Cohort40
