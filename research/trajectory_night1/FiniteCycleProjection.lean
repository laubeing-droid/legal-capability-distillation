import Std
namespace FiniteCycleProjection

def assignments : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (assignments n).map (false :: ·) ++ (assignments n).map (true :: ·)

theorem assignments_exact (n : Nat) (v : List Bool) :
    v ∈ assignments n ↔ v.length = n := by
  induction n generalizing v with
  | zero => cases v <;> simp [assignments]
  | succ n ih =>
    cases v with
    | nil => simp [assignments]
    | cons b bs =>
      cases b <;> simp [assignments,ih]

theorem assignments_size (n : Nat) : (assignments n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [assignments,ih,Nat.pow_succ,Nat.mul_two]

abbrev Equation := Nat × (List Bool → Bool)
abbrev Boundary := Nat × Bool

/-- The actual finite Boolean equations and fixed boundary values.
No forced uniqueness or acyclicity is encoded into the solver. -/
def valid (n : Nat) (eqns : List Equation) (bd : List Boundary) (v : List Bool) : Bool :=
  eqns.all (fun e => decide (e.1 < n) && v.getD e.1 false == e.2 v) &&
  bd.all (fun x => decide (x.1 < n) && v.getD x.1 false == x.2)

def Satisfies (n : Nat) (eqns : List Equation) (bd : List Boundary) (v : List Bool) : Prop :=
  v.length = n ∧
  (∀ e ∈ eqns, e.1 < n ∧ v.getD e.1 false = e.2 v) ∧
  (∀ b ∈ bd, b.1 < n ∧ v.getD b.1 false = b.2)

theorem valid_iff (n : Nat) (eqns : List Equation) (bd : List Boundary) (v : List Bool) :
  valid n eqns bd v = true ↔
  (∀ e ∈ eqns, e.1 < n ∧ v.getD e.1 false = e.2 v) ∧
  (∀ b ∈ bd, b.1 < n ∧ v.getD b.1 false = b.2) := by
  simp [valid,List.all_eq_true]

def solutions (n : Nat) (eqns : List Equation) (bd : List Boundary) : List (List Bool) :=
  (assignments n).filter (valid n eqns bd)

theorem solutions_exact (n : Nat) (eqns : List Equation) (bd : List Boundary) (v : List Bool) :
    v ∈ solutions n eqns bd ↔ Satisfies n eqns bd v := by
  simp [solutions,assignments_exact,valid_iff,Satisfies]

theorem solutions_bound (n : Nat) (eqns : List Equation) (bd : List Boundary) :
    (solutions n eqns bd).length ≤ 2^n := by
  rw [←assignments_size n]
  exact List.length_filter_le _ _

def project (is : List Nat) (v : List Bool) : List Bool :=
  is.map (fun i => v.getD i false)

theorem project_length (is : List Nat) (v : List Bool) :
    (project is v).length = is.length := by simp [project]

theorem project_at (is : List Nat) (v : List Bool) (k : Nat) (hk : k < is.length) :
    (project is v).getD k false = v.getD (is[k]) false := by
  simp [project,List.getD_eq_getElem?_getD,hk]

def mismatch (is : List Nat) (r : List Bool) : List (List Bool) → Option (List Bool)
  | [] => none
  | v::vs => if project is v = r then mismatch is r vs else some v

theorem mismatch_none_iff (is : List Nat) (r : List Bool) (vs : List (List Bool)) :
    mismatch is r vs = none ↔ ∀ v ∈ vs, project is v = r := by
  induction vs with
  | nil => simp [mismatch]
  | cons v vs ih =>
    by_cases he : project is v = r
    · simp [mismatch,he,ih]
    · simp [mismatch,he]

theorem mismatch_some_sound (is : List Nat) (r : List Bool) (vs : List (List Bool)) (v : List Bool)
    (h : mismatch is r vs = some v) : v ∈ vs ∧ project is v ≠ r := by
  induction vs with
  | nil => simp [mismatch] at h
  | cons u us ih =>
    by_cases he : project is u = r
    · have hh := ih (by simpa [mismatch,he] using h)
      exact ⟨List.mem_cons_of_mem _ hh.1,hh.2⟩
    · simp [mismatch,he] at h
      subst v
      exact ⟨by simp,he⟩

inductive Result
  | malformed
  | unsat
  | unique (projection : List Bool)
  | ambiguous (a b : List Bool)
  deriving DecidableEq, Repr

def classify (n : Nat) (eqns : List Equation) (bd : List Boundary) (is : List Nat) : Result :=
  if is.all (fun i => decide (i<n)) then
    match solutions n eqns bd with
    | [] => .unsat
    | v::vs => match mismatch is (project is v) vs with
      | none => .unique (project is v)
      | some b => .ambiguous v b
  else .malformed

theorem malformed_iff (n : Nat) (eqns : List Equation) (bd : List Boundary) (is : List Nat) :
    classify n eqns bd is = .malformed ↔ ¬ (∀ i ∈ is, i < n) := by
  unfold classify
  split
  · rename_i h
    have hgood : ∀ i ∈ is, i < n := by simpa [List.all_eq_true] using h
    cases hs : solutions n eqns bd with
    | nil => simpa using hgood
    | cons v vs => cases hm : mismatch is (project is v) vs <;> simpa [hm] using hgood
  · rename_i h
    simp_all [List.all_eq_true]

theorem unsat_iff (n : Nat) (eqns : List Equation) (bd : List Boundary) (is : List Nat)
    (hi : ∀ i ∈ is, i < n) :
    classify n eqns bd is = .unsat ↔ ¬ ∃ v, Satisfies n eqns bd v := by
  have hgood : is.all (fun i => decide (i<n)) = true := by simpa [List.all_eq_true] using hi
  unfold classify
  rw [if_pos hgood]
  cases he : solutions n eqns bd with
  | nil =>
    constructor
    · intro _ h
      obtain ⟨v,hv⟩ := h
      have hm := (solutions_exact n eqns bd v).mpr hv
      simp [he] at hm
    · intro _; rfl
  | cons v vs =>
    have hv : Satisfies n eqns bd v := (solutions_exact n eqns bd v).mp (by simp [he])
    simp only [show (∃ v,Satisfies n eqns bd v) from ⟨v,hv⟩,not_true_eq_false,iff_false]
    split <;> simp

theorem unique_iff (n : Nat) (eqns : List Equation) (bd : List Boundary) (is : List Nat)
    (hi : ∀ i ∈ is, i < n) (r : List Bool) :
    classify n eqns bd is = .unique r ↔
      (∃ v, Satisfies n eqns bd v) ∧
      (∀ v, Satisfies n eqns bd v → project is v = r) := by
  have hgood : is.all (fun i => decide (i<n)) = true := by simpa [List.all_eq_true] using hi
  unfold classify
  rw [if_pos hgood]
  cases he : solutions n eqns bd with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨⟨v,hv⟩,_⟩
      have hm := (solutions_exact n eqns bd v).mpr hv
      simp [he] at hm
  | cons a as =>
    have ha : Satisfies n eqns bd a := (solutions_exact n eqns bd a).mp (by simp [he])
    cases hmis : mismatch is (project is a) as with
    | none =>
      simp only [hmis]
      have hh := (mismatch_none_iff is _ as).mp hmis
      constructor
      · intro h
        cases h
        refine ⟨⟨a,ha⟩,?_⟩
        intro v hv
        have hm := (solutions_exact n eqns bd v).mpr hv
        rw [he] at hm
        rcases List.mem_cons.mp hm with rfl | hmem
        · rfl
        · exact hh v hmem
      · intro h
        have hr := h.2 a ha
        simp [hr]
    | some b =>
      simp only [hmis]
      have hb := mismatch_some_sound is _ as b hmis
      constructor
      · intro h; cases h
      · intro h
        have hbs : Satisfies n eqns bd b := (solutions_exact n eqns bd b).mp (by rw [he]; exact List.mem_cons_of_mem _ hb.1)
        exact False.elim (hb.2 ((h.2 b hbs).trans (h.2 a ha).symm))

theorem ambiguous_sound (n : Nat) (eqns : List Equation) (bd : List Boundary)
    (is : List Nat) (a b : List Bool) (h : classify n eqns bd is = .ambiguous a b) :
    Satisfies n eqns bd a ∧ Satisfies n eqns bd b ∧ project is a ≠ project is b := by
  unfold classify at h
  split at h
  · cases he : solutions n eqns bd with
    | nil => simp [he] at h
    | cons v vs =>
      simp only [he] at h
      cases hm : mismatch is (project is v) vs with
      | none => simp [hm] at h
      | some u =>
        simp [hm] at h
        obtain ⟨rfl,rfl⟩ := h
        have hs := mismatch_some_sound is _ vs u hm
        refine ⟨(solutions_exact n eqns bd v).mp (by simp [he]), ?_,Ne.symm hs.2⟩
        exact (solutions_exact n eqns bd u).mp (by rw [he]; exact List.mem_cons_of_mem _ hs.1)
  · cases h

theorem distinct_projection_yields_ambiguity (n : Nat) (eqns : List Equation) (bd : List Boundary)
    (is : List Nat) (hi : ∀ i ∈ is, i < n) (v w : List Bool)
    (hv : Satisfies n eqns bd v) (hw : Satisfies n eqns bd w)
    (hne : project is v ≠ project is w) :
    ∃ a b, classify n eqns bd is = .ambiguous a b := by
  generalize hr : classify n eqns bd is = r
  cases r with
  | malformed => exact False.elim ((malformed_iff n eqns bd is).mp hr hi)
  | unsat => exact False.elim ((unsat_iff n eqns bd is hi).mp hr ⟨v,hv⟩)
  | unique p =>
    have hu := (unique_iff n eqns bd is hi p).mp hr
    exact False.elim (hne ((hu.2 v hv).trans (hu.2 w hw).symm))
  | ambiguous a b => exact ⟨a,b,rfl⟩

/-- Isolated self-loop equation has both Boolean solutions; the projection is
ambiguous unless a boundary value is specified. -/
def selfLoop : List Equation := [(0,fun v => v.getD 0 false)]

theorem loop_ambiguous : classify 1 selfLoop [] [0] = .ambiguous [false] [true] := by decide

theorem loop_fixed_boundary : classify 1 selfLoop [(0,true)] [0] = .unique [true] := by decide

theorem loop_conflicting_seed : classify 1 selfLoop [(0,true),(0,false)] [0] = .unsat := by decide

end FiniteCycleProjection
