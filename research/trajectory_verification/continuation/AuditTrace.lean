import ReadSupport
import SeriesWatch

namespace AuditTrace
open Watch19 ReadSupport SeriesWatch

def age (t : Nat) (f : Frame) : Frame := { f with value := clip t f.value }

theorem consumed (t : Nat) (s : Env) (p : Tree) :
    record s (settle t s p) = age t (record s p) := by
  induction p with
  | leaf => rfl
  | test k v y n iy iz =>
    by_cases b : s k = v
    · simp only [settle,record,if_pos b,iy]
      rfl
    · simp only [settle,record,if_neg b,iz]
      rfl

structure Journal where
  memo : Memo
  subs : Index

def Correct (d : Domain) (s : Source) (j : Journal) :=
  valid d.ids j.memo s.rules s.facts ∧ subscribed d.ids j.memo j.subs

def start (d : Domain) (s : Source) : Journal :=
  let c := fun i => compute s.facts (s.rules i)
  ⟨c,collect d.ids c⟩

def advance (d : Domain) (s : Source) (j : Journal) (f : Input) : Journal × List Nat :=
  if f.time < s.floor then (j,[]) else
    let n := intake d s f
    let edits' := edits d.ids s.rules n.rules
    let ks := poll d.ids j.memo s.facts n.facts
    let hits := schedule j.subs edits' ks
    let c := commit j.memo (writes s.rules n.rules n.facts j.memo hits)
    let m := fun i => (c i).map fun e => {e with frame := age f.time e.frame}
    (⟨m,redirect j.subs hits c⟩,hits)

theorem preserved (d : Domain) (s : Source) (j : Journal) (f : Input) (ok : Correct d s j) :
    let r := advance d s j f
    r.2.Nodup ∧ r.2 ⊆ d.ids ∧ Correct d (fullStep d s f).1 r.1 := by
  simp only [advance,fullStep]
  split
  · exact ⟨List.nodup_nil,List.nil_subset _,ok⟩
  · let n := intake d s f
    let rows := edits d.ids s.rules n.rules
    let ks := poll d.ids j.memo s.facts n.facts
    let hits := schedule j.subs rows ks
    let c := commit j.memo (writes s.rules n.rules n.facts j.memo hits)
    obtain ⟨nd,sub,_,v,u,_⟩ := rebuild ok.1 ok.2 (changedRows d.ids s.rules n.rules)
      (completePoll d.ids rows j.memo s.facts n.facts)
    change valid d.ids c n.rules n.facts at v
    refine ⟨nd,sub,?_,?_⟩
    · intro i m
      change (c i).map _ = compute n.facts (rollover f.time n.rules n.facts i)
      rw [v i m]
      cases h : n.rules i <;> simp [compute,rollover,h,consumed]
    · intro k i
      rw [u k i]
      have eq : topics ((c i).map fun e => {e with frame := age f.time e.frame}) =
          topics (c i) := by cases c i <;> rfl
      rw [← eq]

-- Along a single online stream retain the source, changed slot IDs and
-- the dynamic records. The reference rebuild below is only a proof object.
def journal (d : Domain) (s : Source) (j : Journal) :
    List Input → List (Source × Journal × List Nat)
  | [] => []
  | f::fs =>
    let q := advance d s j f
    let n := if f.time < s.floor then s else residual (intake d s f) f.time
    (n,q)::journal d n q.1 fs

def agree (d : Domain) (a : Source × Journal × List Nat) (b : Note) :=
  Correct d a.1 a.2.1 ∧ a.2.2.Nodup ∧ a.2.2 ⊆ d.ids ∧
  b.snapshot = photo d (project a.2.1.memo)

inductive Walk (d : Domain) : List (Source × Journal × List Nat) → List Note → Prop where
  | nil : Walk d [] []
  | cons {a b as' bs} : agree d a b → Walk d as' bs → Walk d (a::as') (b::bs)

theorem chain (d : Domain) (s : Source) (j : Journal) (x : Running)
    (v : Correct d s j) (h : Inv d x s) (fs : List Input) :
    Walk d (journal d s j fs) (drive (incremental d) x fs).1 := by
  induction fs generalizing s j x with
  | nil => exact .nil
  | cons f fs ih =>
    let n := (fullStep d s f).1
    let q := advance d s j f
    have src : (if f.time < s.floor then s else residual (intake d s f) f.time) = n := by
      unfold n fullStep
      split <;> rfl
    obtain ⟨nd,sub,next⟩ := preserved d s j f v
    obtain ⟨inv,step⟩ := synchronise d x s f h
    have a : (fullStep d s f).2.snapshot = photo d (full n.rules n.facts) := by
      unfold n fullStep
      split <;> rfl
    simp only [journal,src,drive,headNote]
    refine .cons ⟨next,nd,sub,?_⟩ (ih n q.1 _ next inv)
    rw [step.2.2.2.1,a]
    exact List.map_congr_left fun i m => congrArg (Prod.mk i) (compatible next.1 i m).1.symm

-- Rebuild the index after import. A valid leaf and read log alone
-- do not authenticate a version or a family.
def slot (s : Source) (i : Nat) (c : Memo) :=
  match s.rules i, c i with
  | none, none => true
  | some r, some e => decide (e.version = r.version ∧ e.family = r.family) &&
      check s.facts e.frame.value r.body e.frame.log
  | _, _ => false

theorem bound (s : Source) (i : Nat) (c : Memo) :
    slot s i c = true ↔ c i = compute s.facts (s.rules i) := by
  unfold slot
  cases s.rules i <;> cases c i <;> simp [compute,checked]
  rename_i r e
  cases e with
  | mk version family frame =>
    cases frame
    simp [and_assoc,eq_comm]

def restore (d : Domain) (s : Source) (c : Memo) : Option Journal :=
  if d.ids.all (fun i => slot s i c) then some ⟨c,collect d.ids c⟩ else none

theorem accepted (d : Domain) (s : Source) (c : Memo) :
    ((restore d s c).isSome = true ↔ valid d.ids c s.rules s.facts) ∧
    ∀ j, restore d s c = some j → Correct d s j := by
  simp only [restore]
  have test : d.ids.all (fun i => slot s i c) = true ↔ valid d.ids c s.rules s.facts := by
    simp only [List.all_eq_true,bound,valid]
  split
  · rename_i h
    exact ⟨iff_of_true rfl (test.mp h), fun j e => by
      cases e
      exact ⟨test.mp h,subscriptions _ _⟩⟩
  · rename_i h
    exact ⟨iff_of_false (by decide) (mt test.mpr h),fun j e => by contradiction⟩

end AuditTrace
