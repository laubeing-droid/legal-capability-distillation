import Std
import RetrospectiveRuleScope

namespace Route4Proceeding209
open RetrospectiveRuleScope

structure Path where
  matter : Nat
  procedure : Nat
  remedy : Nat
  deriving DecidableEq, Repr

structure Rule where
  record : RuleRecord
  path : Path
  motherId : Nat
  verifiedAuthority : Bool
  excludedDays : List Nat
  deriving DecidableEq

def applicable (r : Rule) (p : Path) (version act cutoff : Nat) : Bool :=
  decide (r.path = p) && r.verifiedAuthority &&
  admitted r.record version act cutoff &&
  !(r.excludedDays.contains act)

def mother (r : Rule) (p : Path) (version act cutoff : Nat) (lawId : Nat) : Bool :=
  applicable r p version act cutoff &&
  decide (r.record.kind = RecordKind.norm version) &&
  decide (r.record.id = lawId)

def eligible (table : List Rule) (r : Rule) (p : Path) (version act cutoff : Nat) : Bool :=
  applicable r p version act cutoff &&
    match r.record.kind with
    | .norm _ => true
    | .interpretation _ => table.any (fun law => mother law p version act cutoff r.motherId)

def basis (table : List Rule) (p : Path) (version act cutoff : Nat) : List Rule :=
  table.filter (fun r => eligible table r p version act cutoff)

theorem admitted_old_filter (r : Rule) (p : Path) (version act cutoff : Nat)
    (h : applicable r p version act cutoff = true) :
    admitted r.record version act cutoff = true := by simp [applicable] at h; exact h.1.2

theorem selected_iff (table : List Rule) (r : Rule) (p : Path) (version act cutoff : Nat) :
    r ∈ basis table p version act cutoff ↔ r ∈ table ∧ eligible table r p version act cutoff = true := by
  simp [basis]

theorem selected_path (table : List Rule) (r : Rule) (p : Path) (version act cutoff : Nat)
    (h : r ∈ basis table p version act cutoff) : r.path = p := by
  have a := ((selected_iff table r p version act cutoff).mp h).2
  simp only [eligible,Bool.and_eq_true,applicable,decide_eq_true_eq] at a
  exact a.1.1.1.1

theorem interpretation_requires_mother (table : List Rule) (r : Rule) (p : Path)
    (version act cutoff w : Nat) (kind : r.record.kind = .interpretation w)
    (h : r ∈ basis table p version act cutoff) :
    ∃ law ∈ table, applicable law p version act cutoff = true ∧
      law.record.kind = .norm version ∧ law.record.id = r.motherId := by
  have a := ((selected_iff table r p version act cutoff).mp h).2
  simp [eligible,kind,List.any_eq_true,mother] at a
  obtain ⟨law,mem,⟨ap,kn⟩,idm⟩ := a.2
  exact ⟨law,mem,ap,kn,idm⟩

theorem exclusion_overrides_transition (table : List Rule) (r : Rule) (p : Path)
    (version act cutoff : Nat) (h : act ∈ r.excludedDays) :
    r ∉ basis table p version act cutoff := by
  simp [basis,eligible,applicable,h]

structure Snapshot where
  path : Path
  snapshotVersion : Nat
  lawVersion : Nat
  act : Nat
  decision : Nat
  knownCutoff : Nat
  asOf : Nat
  locked : Bool
  frozenTable : List Rule

def capture (table : List Rule) (p : Path) (sysVer version act decision knownCutoff asOf : Nat)
    (locked : Bool) : Snapshot := ⟨p,sysVer,version,act,decision,knownCutoff,asOf,locked,table⟩

def replay (s : Snapshot) : List Rule :=
  basis s.frozenTable s.path s.lawVersion s.act (min s.decision (min s.knownCutoff s.asOf))

def historical (s : Snapshot) (_current : List Rule) (_newSystemVersion : Nat) : List Rule :=
  replay s

theorem capture_replay (table : List Rule) (p : Path) (sysVer version act decision knownCutoff asOf : Nat)
    (locked : Bool) :
    replay (capture table p sysVer version act decision knownCutoff asOf locked) =
      basis table p version act (min decision (min knownCutoff asOf)) := rfl

theorem old_replay_invariant (s : Snapshot) (oldTable replacement : List Rule) (u v : Nat) :
    historical s oldTable u = historical s replacement v := rfl

theorem late_history_append_no_replay_change (s : Snapshot) (oldTable additions : List Rule) (u v : Nat) :
    historical s (oldTable ++ additions) v = historical s oldTable u := rfl

structure ReviewOrder where
  path : Path
  specifiedVersion : Nat
  reviewAt : Nat
  acquiredCutoff : Nat
  asOf : Nat
  permitted : Bool
  specificallyReopensLocked : Bool
  transitionAllows : Bool
  transitionExcludes : Bool

def authorized (s : Snapshot) (o : ReviewOrder) : Bool :=
  decide (s.path = o.path) && decide (s.decision ≤ o.reviewAt) &&
    o.permitted && (!s.locked || o.specificallyReopensLocked) &&
    o.transitionAllows && !o.transitionExcludes

inductive ReviewResult where
  | original (rows : List Rule)
  | rereview (rows : List Rule)
  deriving DecidableEq

def review (s : Snapshot) (current : List Rule) (o : ReviewOrder) : ReviewResult :=
  if authorized s o then
    .rereview (basis current s.path o.specifiedVersion s.act (min o.reviewAt (min o.acquiredCutoff o.asOf)))
  else .original (replay s)

theorem wrong_path_review_blocked (s : Snapshot) (current : List Rule) (o : ReviewOrder)
    (h : s.path ≠ o.path) :
    review s current o = .original (replay s) := by simp [review,authorized,h]

theorem locked_without_specific_reopen (s : Snapshot) (current : List Rule) (o : ReviewOrder)
    (h : s.locked = true) (no : o.specificallyReopensLocked = false) :
    review s current o = .original (replay s) := by simp [review,authorized,h,no]

theorem negative_transition_blocks_review (s : Snapshot) (current : List Rule) (o : ReviewOrder)
    (h : o.transitionExcludes = true) :
    review s current o = .original (replay s) := by simp [review,authorized,h]

theorem review_authorized_iff (s : Snapshot) (o : ReviewOrder) :
    authorized s o = true ↔
      s.path = o.path ∧ s.decision ≤ o.reviewAt ∧ o.permitted = true ∧
      (s.locked = false ∨ o.specificallyReopensLocked = true) ∧
      o.transitionAllows = true ∧ o.transitionExcludes = false := by
  simp [authorized,and_assoc]

theorem review_exact_basis (s : Snapshot) (current : List Rule) (o : ReviewOrder) (rows : List Rule)
    (h : review s current o = .rereview rows) :
    authorized s o = true ∧
    rows = basis current s.path o.specifiedVersion s.act (min o.reviewAt (min o.acquiredCutoff o.asOf)) := by
  unfold review at h; split at h <;> simp_all

-- The later same-mother explanation is a candidate only in its own
-- permitted review; supply a reliance note, not a fabricated result.
def relianceNote (act : Nat) (r : Rule) : Bool :=
  match r.record.kind with
  | .norm _ => false
  | .interpretation _ => decide (act < r.record.publishedOn)

theorem later_interpretation_reliance (act w : Nat) (r : Rule)
    (k : r.record.kind = .interpretation w) (h : act < r.record.publishedOn) :
    relianceNote act r = true := by simp [relianceNote,k,h]

def examplePath : Path := ⟨1,2,3⟩
def law : Rule := ⟨⟨1,.norm 7,⟨0,90⟩,0,0,none⟩,examplePath,1,true,[]⟩
def gloss : Rule := ⟨⟨2,.interpretation 7,⟨0,90⟩,4,4,none⟩,examplePath,1,true,[]⟩
def locked : Snapshot := capture [law] examplePath 1 7 1 2 2 2 true
def order : ReviewOrder := ⟨examplePath,7,5,5,5,true,true,true,false⟩

theorem example_frozen_and_revision :
    historical locked [law,gloss] 2 = [law] ∧
    review locked [law,gloss] order = .rereview [law,gloss] ∧
    review locked [gloss] order = .rereview [] ∧
    review locked [law,gloss] {order with specificallyReopensLocked := false} = .original [law] ∧
    review locked [law,gloss] {order with transitionExcludes := true} = .original [law] := by decide

end Route4Proceeding209
