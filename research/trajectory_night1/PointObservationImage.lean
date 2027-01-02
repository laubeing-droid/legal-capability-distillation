import EvidenceMinimumChecklist

namespace PointObservationImage
open SignedPremiseQuestions

inductive Result (α : Type) where
  | conflict
  | unique (v : α)
  | ambiguous
  deriving DecidableEq, Repr

def classify [DecidableEq α] (read : Completion → α) (worlds : List Completion) : Result α :=
  match worlds with
  | [] => .conflict
  | w :: ws =>
    if ws.all (fun z => decide (read z = read w)) then .unique (read w) else .ambiguous

def query [DecidableEq α] (allowed : List Completion) (ev : Evidence)
    (read : Completion → α) : Result α :=
  classify read (compatibleWithEvidence allowed ev)

def image (worlds : List Completion) (read : Completion → α) (v : α) : Prop :=
  ∃ w ∈ worlds, read w = v

theorem unique_iff [DecidableEq α] (read : Completion → α)
    (worlds : List Completion) (v : α) :
    classify read worlds = .unique v ↔
      image worlds read v ∧ ∀ u, image worlds read u → u = v := by
  cases worlds with
  | nil => simp [classify,image]
  | cons w ws =>
    unfold classify
    by_cases h : ws.all (fun z => decide (read z = read w)) = true
    · simp only [h,if_true,Result.unique.injEq]
      have every : ∀ z ∈ ws, read z = read w :=
        fun z m => of_decide_eq_true (List.all_eq_true.mp h z m)
      constructor
      · intro eq
        refine ⟨⟨w,by simp,eq⟩,?_⟩
        rintro u ⟨z,m,eqz⟩
        rcases List.mem_cons.mp m with rfl | m
        · exact eqz.symm.trans eq
        · exact eqz.symm.trans ((every z m).trans eq)
      · rintro ⟨_,all⟩
        exact all (read w) ⟨w,by simp,rfl⟩
    · have f : ws.all (fun z => decide (read z = read w)) = false := by
        cases e : ws.all (fun z => decide (read z = read w)) <;> simp_all
      simp only [f,Bool.false_eq_true,if_false]
      constructor
      · intro no; cases no
      intro hbad
      exfalso
      apply h
      apply List.all_eq_true.mpr
      intro z m
      have u := hbad.2 (read z) ⟨z,List.mem_cons_of_mem w m,rfl⟩
      have v' := hbad.2 (read w) ⟨w,by simp,rfl⟩
      exact decide_eq_true (u.trans v'.symm)

theorem observed_unique [DecidableEq α] (allowed : List Completion) (ev : Evidence)
    (read : Completion → α) (v : α) :
    query allowed ev read = .unique v ↔
      (compatibleWithEvidence allowed ev ≠ []) ∧
      ∀ w ∈ compatibleWithEvidence allowed ev, read w = v := by
  rw [query,unique_iff]
  constructor
  · rintro ⟨⟨w,m,_⟩,all⟩
    refine ⟨?_,?_⟩
    · intro h
      rw [h] at m
      cases m
    · intro z mz
      exact all _ ⟨z,mz,rfl⟩
  · rintro ⟨ne,all⟩
    have ex : ∃ w, w ∈ compatibleWithEvidence allowed ev := by
      cases e : compatibleWithEvidence allowed ev with
      | nil => contradiction
      | cons w ws => exact ⟨w,by simp⟩
    obtain ⟨w,m⟩ := ex
    exact ⟨⟨w,m,all w m⟩,fun u hu => by obtain ⟨z,mz,rfl⟩ := hu; exact all z mz⟩

theorem observed_no_world [DecidableEq α] (allowed : List Completion) (ev : Evidence)
    (read : Completion → α) :
    query allowed ev read = .conflict ↔ compatibleWithEvidence allowed ev = [] := by
  unfold query
  cases compatibleWithEvidence allowed ev with
  | nil => simp [classify]
  | cons w ws => simp [classify]; split <;> simp

-- Two candidates are behaviorally distinct as whole functions but they still
-- give the same answer to the first protected point.
def w0 : Completion := fun _ => false
def w1 : Completion := fun k => k == 1

theorem point_unique_not_full :
    w0 1 ≠ w1 1 ∧
    query [w0,w1] [(0,false)] (fun w => w 0) = .unique false ∧
    query [w0,w1] [(0,false)] (fun w => w 1) = .ambiguous := by
  decide

inductive Expr where
  | atom (k : Fact)
  | neg (e : Expr)
  deriving DecidableEq, Repr

def eval (w : Completion) : Expr → Bool
  | .atom k => w k
  | .neg e => !eval w e

theorem syntax_distinct_behaviour_equal (k : Fact) :
    Expr.atom k ≠ Expr.neg (.neg (.atom k)) ∧
    ∀ w : Completion, eval w (.atom k) = eval w (.neg (.neg (.atom k))) := by
  constructor
  · intro h; cases h
  · intro w; simp [eval]

theorem observations_cannot_distinguish_double_neg (k : Fact) (inputs : List Completion) :
    inputs.map (fun w => eval w (.atom k)) =
      inputs.map (fun w => eval w (.neg (.neg (.atom k)))) := by
  apply List.map_congr_left
  intro w m
  exact (syntax_distinct_behaviour_equal k).2 w

end PointObservationImage
