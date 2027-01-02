import EvidenceMinimumChecklist
import DecisionImage

namespace LegalWorld421
open SignedPremiseQuestions

-- The frozen finite domain is supplied externally; a world ID is not a
-- probability assertion, and completion/rules are the actual old semantics.
structure Domain where
  legalIds : List Nat
  completion : Nat → Completion
  score : Nat → Nat
  rules : List Rule

def outcome (c : Domain) (i : Nat) : Option Concl :=
  decisionOf c.rules (c.completion i)

def compatibleIds (c : Domain) (ev : Evidence) : List Nat :=
  c.legalIds.filter (fun i=>consistentBool (c.completion i) ev)

theorem compatible_id_exact (c : Domain) (ev : Evidence) (i : Nat) :
  i∈compatibleIds c ev ↔ i∈c.legalIds ∧ ∀e∈ev,c.completion i e.1=e.2 := by
  rw [compatibleIds,List.mem_filter,consistentBool_eq_true_iff]

theorem compatible_old_worlds (c : Domain) (ev : Evidence) :
  (compatibleIds c ev).map c.completion =
    compatibleWithEvidence (c.legalIds.map c.completion) ev := by
  unfold compatibleIds compatibleWithEvidence
  induction c.legalIds with
  | nil=>rfl
  | cons i is ih=>
    unfold keepWhere
    cases e:consistentBool (c.completion i) ev <;> simp [List.filter_cons,e,List.map_cons,keepWhere,ih]

-- 0.05 priority in thousandths. Low-ranked legal candidates are restored
-- from the FULL domain before an output or a query plan, not from a hop guess.
def ranked (c : Domain) (ev : Evidence) : List Nat :=
  (compatibleIds c ev).filter (fun i=>decide (50≤c.score i)) ++
  (compatibleIds c ev).filter (fun i=>decide (c.score i<50))

theorem ranked_exact (c : Domain) (ev : Evidence) (i : Nat) :
  i∈ranked c ev ↔ i∈compatibleIds c ev := by
  simp only [ranked,List.mem_append,List.mem_filter,decide_eq_true_eq]
  constructor
  · intro h;rcases h with h|h <;> exact h.1
  · intro h;by_cases q:50≤c.score i
    · exact Or.inl ⟨h,q⟩
    · exact Or.inr ⟨h,Nat.lt_of_not_ge q⟩

theorem low_rank_preserved (c : Domain) (ev : Evidence) (i : Nat)
  (legal:i∈c.legalIds) (consistent:∀e∈ev,c.completion i e.1=e.2):
  i∈ranked c ev :=
  (ranked_exact _ _ _).mpr ((compatible_id_exact _ _ _).mpr ⟨legal,consistent⟩)

theorem ranked_nonempty (c : Domain) (ev : Evidence) :
  ranked c ev ≠ [] ↔ compatibleIds c ev ≠ [] := by
  constructor
  · intro h nil
    obtain ⟨i,mi⟩:=List.exists_mem_of_ne_nil _ h
    have e:=(ranked_exact c ev i).mp mi
    rw [nil] at e;cases e
  · intro h nil
    obtain ⟨i,mi⟩:=List.exists_mem_of_ne_nil _ h
    have e:=(ranked_exact c ev i).mpr mi
    rw [nil] at e;cases e

theorem rank_image_complete (c : Domain) (ev : Evidence) :
  DecisionImage.covered (outcome c) (compatibleIds c ev) (ranked c ev) = true :=
  DecisionImage.complete _ _ _ (fun _ h=>(ranked_exact c ev _).mpr h)

theorem image_point_exact (c : Domain) (ev : Evidence) (r : Option Concl) :
  DecisionImage.answer (outcome c) (compatibleIds c ev) (ranked c ev)=some r ↔
  compatibleIds c ev≠[] ∧ ∀i∈compatibleIds c ev,outcome c i=r := by
  rw [DecisionImage.sharp _ _ _ _ (fun _ h=>(ranked_exact c ev _).mp h),ranked_nonempty]

theorem no_point_disagreement (c : Domain) (ev : Evidence) (hn:compatibleIds c ev≠[]) :
  DecisionImage.answer (outcome c) (compatibleIds c ev) (ranked c ev)=none ↔
  ∃a∈compatibleIds c ev, ∃b∈compatibleIds c ev,outcome c a≠outcome c b := by
  constructor
  · intro he
    apply Classical.byContradiction
    intro bad
    obtain ⟨a,ma⟩:=List.exists_mem_of_ne_nil _ hn
    have uniform:∀i∈compatibleIds c ev,outcome c i=outcome c a:=by
      intro i mi
      apply Classical.byContradiction
      intro q
      exact bad ⟨i,mi,a,ma,q⟩
    have x:=(image_point_exact c ev (outcome c a)).mpr ⟨hn,uniform⟩
    rw [he] at x;cases x
  · rintro ⟨a,ha,b,hb,ab⟩
    exact DecisionImage.disagree _ _ _ _ _ ha hb ab

def allDecided (c : Domain) (ev : Evidence) : Bool :=
  (ranked c ev).all (fun i=>(outcome c i).isSome)

theorem all_decided_exact (c : Domain) (ev : Evidence) :
  allDecided c ev = true ↔ ∀i∈compatibleIds c ev,∃r,outcome c i=some r := by
  unfold allDecided
  rw [List.all_eq_true]
  constructor
  · intro h i m
    exact Option.isSome_iff_exists.mp (h i ((ranked_exact c ev i).mpr m))
  · intro h i m
    exact Option.isSome_iff_exists.mpr (h i ((ranked_exact c ev i).mp m))

def branchPairs (c : Domain) (ev : Evidence) : List (Nat×Concl) :=
  (ranked c ev).filterMap (fun i=>(outcome c i).map (fun r=>(i,r)))

theorem branch_pair_exact (c : Domain) (ev : Evidence) (i : Nat) (r : Concl) :
  (i,r)∈branchPairs c ev ↔ i∈compatibleIds c ev ∧ outcome c i=some r := by
  unfold branchPairs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨j,jm,h⟩
    cases e:outcome c j with
    | none=>simp [e] at h
    | some r' =>
      simp [e] at h
      obtain ⟨eq1,eq2⟩:=h
      subst j;subst r'
      exact ⟨(ranked_exact c ev i).mp jm,e⟩
  · rintro ⟨m,h⟩
    exact ⟨i,(ranked_exact c ev i).mpr m,by simp [h]⟩

inductive Resolution where
  | conflict
  | insufficient
  | single (r : Concl)
  | branches (rs : List (Nat×Concl))
  deriving DecidableEq, Repr

-- Empty legal domain is inconsistent evidence; any undecided legal world
-- blocks a legal conclusion. Otherwise report a unique decision or EVERY
-- tagged legal condition that has a distinct outcome; no guessed conclusion.
def resolve (c : Domain) (ev : Evidence) : Resolution :=
  if (compatibleIds c ev).isEmpty then .conflict
  else if allDecided c ev then
    match DecisionImage.answer (outcome c) (compatibleIds c ev) (ranked c ev) with
    | some (some r)=>.single r
    | some none=>.insufficient
    | none=>.branches (branchPairs c ev)
  else .insufficient

theorem resolve_conflict_exact (c : Domain) (ev : Evidence) :
  resolve c ev=.conflict ↔ compatibleIds c ev=[] := by
  unfold resolve
  cases h:compatibleIds c ev with
  | nil=>simp [h]
  | cons i is=>
    cases a:allDecided c ev <;> simp [h,a]
    cases p:DecisionImage.answer (outcome c) (i::is) (ranked c ev) with
    | none=>simp
    | some x=>cases x <;> simp

theorem resolve_single_exact (c : Domain) (ev : Evidence) (r : Concl):
  resolve c ev=.single r ↔ compatibleIds c ev≠[] ∧ ∀i∈compatibleIds c ev,outcome c i=some r := by
  constructor
  · intro h
    unfold resolve at h
    split at h
    · contradiction
    · split at h
      · split at h
        next r' e =>
          cases h
          exact (image_point_exact c ev (some r)).mp e
        · contradiction
        · contradiction
      · contradiction
  · rintro ⟨hn,h⟩
    have a:allDecided c ev=true:=(all_decided_exact c ev).mpr (fun i m=>⟨r,h i m⟩)
    have b:DecisionImage.answer (outcome c) (compatibleIds c ev) (ranked c ev)=some (some r):=
      (image_point_exact c ev (some r)).mpr ⟨hn,h⟩
    have e:(compatibleIds c ev).isEmpty=false:=by simpa using hn
    simp [resolve,e,a,b]

theorem resolve_branches_exact (c : Domain) (ev : Evidence) (rs : List (Nat×Concl)):
  resolve c ev=.branches rs ↔
  compatibleIds c ev≠[] ∧ (∀i∈compatibleIds c ev,∃r,outcome c i=some r) ∧
  (∃a∈compatibleIds c ev,∃b∈compatibleIds c ev,outcome c a≠outcome c b) ∧
  rs=branchPairs c ev := by
  constructor
  · intro h
    unfold resolve at h
    split at h
    · contradiction
    · next n =>
      split at h
      · next a =>
        split at h
        · contradiction
        · contradiction
        · next e =>
          cases h
          have hn:compatibleIds c ev≠[]:=by simpa using n
          exact ⟨hn,(all_decided_exact c ev).mp a,(no_point_disagreement c ev hn).mp e,rfl⟩
      · contradiction
  · rintro ⟨hn,hv,hd,rfl⟩
    have a:allDecided c ev=true:=(all_decided_exact c ev).mpr hv
    have b:DecisionImage.answer (outcome c) (compatibleIds c ev) (ranked c ev)=none:=
      (no_point_disagreement c ev hn).mpr hd
    have e:(compatibleIds c ev).isEmpty=false:=by simpa using hn
    simp [resolve,e,a,b]

theorem unresolved_world_refuses (c : Domain) (ev : Evidence) (i : Nat)
  (mi:i∈compatibleIds c ev) (h:outcome c i=none) : resolve c ev=.insufficient := by
  have ne:compatibleIds c ev≠[]:=by intro e;rw [e] at mi;cases mi
  have empty:(compatibleIds c ev).isEmpty=false:=by simpa using ne
  have no:allDecided c ev=false:=by
    cases e:allDecided c ev with
    | false=>rfl
    | true=>
      obtain ⟨r,hr⟩:=(all_decided_exact c ev).mp e i mi
      rw [h] at hr;cases hr
  simp [resolve,empty,no]

end LegalWorld421
