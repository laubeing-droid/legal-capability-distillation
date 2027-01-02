import Std
import JointCells

namespace JointCellsWitness
open JointCells

-- Reuse the exact joint representatives from the verified original check.
-- The first failing representative is returned as its actual environment;
-- no search over the original full input domain, and no proof erasure issue.
def counterexample? (fields : List Field) (t1 t2 : Tree) : Option (Nat → Int) :=
  (allRepEnvs fields t1 t2).find? (fun env => !checkOne t1 t2 env)

theorem none_iff_pass (fields : List Field) (t1 t2 : Tree) :
    counterexample? fields t1 t2 = none ↔ check fields t1 t2 = true := by
  unfold counterexample? check
  rw [List.find?_eq_none, allCheck_true_iff]
  simp

theorem some_sound (fields : List Field) (hne : FieldsNonempty fields)
    (t1 t2 : Tree) (env : Nat → Int)
    (h : counterexample? fields t1 t2 = some env) :
    env ∈ allRepEnvs fields t1 t2 ∧ EnvValid fields env ∧
      ¬ Outcome.same (Tree.eval env t1) (Tree.eval env t2) := by
  unfold counterexample? at h
  rcases List.find?_eq_some_iff_append.mp h with ⟨hbad, as, bs, heq, _⟩
  have hmem : env ∈ allRepEnvs fields t1 t2 := by
    rw [heq]
    simp
  have hmem' : env ∈ buildEnvs 0 (makeChoices (fieldTests t1 t2) 0 fields) := by
    simpa [allRepEnvs] using hmem
  have hvalid : EnvValid fields env := by
    intro i f hf
    have hv := buildEnvs_valid_fields (fieldTests t1 t2) 0 fields env
      hne hmem' i f hf
    simpa using hv
  have hfalse : checkOne t1 t2 env = false := by simpa using hbad
  refine ⟨hmem, hvalid, ?_⟩
  intro he
  have htrue : checkOne t1 t2 env = true :=
    (Outcome.sameB_true_iff _ _).mpr he
  rw [hfalse] at htrue
  cases htrue

end JointCellsWitness
