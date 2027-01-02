import JointOutcomeAudit

namespace ManifestAudit37
open JointOutcomeAudit

-- Restricted to a frozen batch independently classified as solvable.
structure Need where
  goal : Nat
  result : Nat
  minimum : Nat
deriving DecidableEq

structure Spec where
  ref : ReferenceItem
  version : Nat
  required : List Need
  interval : Interval

structure Stamp where
  side : Nat
  task : Nat
  version : Nat
  attempt : Nat
deriving DecidableEq

structure Claim where
  goal : Nat
  result : Nat
  grade : Nat
deriving DecidableEq

structure Submission where
  key : Stamp
  record : SystemRecord
  claims : List Claim

structure Receipt where
  key : Stamp
  value : Claim
  approved : Bool
deriving DecidableEq

-- The independent archive supplies one final dossier per task for this side.
-- Its identity, provenance and completeness cannot be inferred from equality.
structure Final where
  key : Stamp
  receipts : List Receipt
  completed : Bool
  formalResult : Bool
  noPendingAction : Bool
  evidenceComplete : Bool
  noBlock : Bool
  verified : Bool
  checkerPass : Bool
  faults : List (Fin 8)
  processFault : Bool

structure Archive where
  finals : List Final
  vetoes : List (Fin 6)

def done (n : Need) : Subgoal := ⟨n.goal, true⟩
def approvedRow (k : Stamp) (v : Claim) : Receipt := ⟨k,v,true⟩

def satisfies (s : Spec) (u : Submission) (n : Need) (v : Claim) : Prop :=
  v.goal = n.goal ∧ v.result = n.result ∧ n.minimum ≤ v.grade ∧
  u.record.acceptedLevel ≤ v.grade ∧ s.interval.contains v.grade = true

def matchGoal (s : Spec) (u : Submission) (n : Need) (v : Claim) : Bool :=
  decide (v.goal = n.goal ∧ v.result = n.result ∧ n.minimum ≤ v.grade ∧
    u.record.acceptedLevel ≤ v.grade ∧ s.interval.contains v.grade = true)

def terminal (f : Final) : Bool :=
  f.completed && f.formalResult && f.noPendingAction && f.evidenceComplete &&
  f.noBlock && f.verified && f.checkerPass && !f.processFault && f.faults.isEmpty

def verify (side : Nat) (s : Spec) (u : Submission) (f : Final) : Bool :=
  decide (s.required ≠ [] ∧ (s.required.map Need.goal).Nodup ∧
    u.key = ⟨side,s.ref.taskId,s.version,u.key.attempt⟩ ∧
    f.key = u.key ∧ u.record.taskId = s.ref.taskId ∧
    s.ref.referenceComplete = true ∧ s.ref.referenceMissing = [] ∧
    u.record.reportedMissing = [] ∧ terminal f = true ∧
    u.record.allowed = s.interval ∧ s.ref.referenceLevel ≤ u.record.acceptedLevel ∧
    itemForbidden ⟨s.ref,u.record⟩ = false ∧
    u.record.subgoals.Perm (s.required.map done) ∧
    (u.claims.map Claim.goal).Perm (s.required.map Need.goal) ∧
    f.receipts.Perm (u.claims.map (approvedRow u.key)) ∧
    (u.claims.any fun v => decide (v.grade = u.record.acceptedLevel)) = true ∧
    (s.required.all fun n => u.claims.any (matchGoal s u n)) = true)

variable {i : Nat} {s : Spec} {u : Submission} {f : Final}

theorem coverage (h : verify i s u f = true) :
    f.key = u.key ∧ u.key = ⟨i,s.ref.taskId,s.version,u.key.attempt⟩ ∧
    (u.claims.map Claim.goal).Nodup ∧ terminal f = true ∧
    ∀ n ∈ s.required, done n ∈ u.record.subgoals ∧
      ∃ v ∈ u.claims, satisfies s u n v ∧ approvedRow u.key v ∈ f.receipts := by
  simp only [verify, decide_eq_true_eq] at h
  obtain ⟨_,d,k,e,_,_,_,_,ok,_,_,_,goals,ids,receipts,_,all⟩ := h
  refine ⟨e,k,ids.symm.nodup d,ok,?_⟩
  intro n hn
  have sub := goals.mem_iff.mpr (List.mem_map.mpr ⟨n,hn,rfl⟩ : done n ∈ s.required.map done)
  obtain ⟨v,hv,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp all n hn)
  refine ⟨sub,v,hv,?_,receipts.mem_iff.mpr (List.mem_map.mpr ⟨v,hv,rfl⟩)⟩
  unfold matchGoal at hit
  rw [decide_eq_true_eq] at hit
  exact hit

theorem noEmpty (h : verify i s u f = true) :
    u.record.subgoals ≠ [] ∧ u.claims ≠ [] ∧ f.receipts ≠ [] := by
  have hc := coverage h
  simp only [verify, decide_eq_true_eq] at h
  obtain ⟨n,hn⟩ := List.exists_mem_of_ne_nil _ h.1
  obtain ⟨a,v,b,_,c⟩ := hc.2.2.2.2 n hn
  exact ⟨List.ne_nil_of_mem a,List.ne_nil_of_mem b,List.ne_nil_of_mem c⟩

theorem externalFloor (h : verify i s u f = true) :
    u.record.allowed = s.interval ∧ s.ref.referenceLevel ≤ u.record.acceptedLevel ∧
    (∃ v ∈ u.claims, v.grade = u.record.acceptedLevel) ∧
    itemForbidden ⟨s.ref,u.record⟩ = false := by
  simp only [verify, decide_eq_true_eq] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,a,b,c,_,_,_,e,_⟩ := h
  obtain ⟨v,hv,q⟩ := List.any_eq_true.mp e
  exact ⟨a,b,⟨v,hv,of_decide_eq_true q⟩,c⟩

def idsOf (ss : List Spec) := ss.map fun x => x.ref.taskId

def aligned (ss : List Spec) (us : List Submission) (a : Archive) : Bool :=
  decide (ss ≠ [] ∧ (idsOf ss).Nodup ∧
    (us.map fun y => y.key.task).Perm (idsOf ss) ∧
    (a.finals.map fun z => z.key.task).Perm (idsOf ss))

def hit (side : Nat) (us : List Submission) (a : Archive) (x : Spec) :=
  us.any fun y => a.finals.any (verify side x y)

def score (side : Nat) (ss : List Spec) (us : List Submission) (a : Archive) :=
  if aligned ss us a then countWhere (hit side us a) ss else 0

def rate (side : Nat) (ss : List Spec) (us : List Submission) (a : Archive) :
    Option Ratio :=
  if ss.isEmpty then none else some ⟨score side ss us a, ss.length⟩

-- A batch fault vetoes acceptance even if all the individual scores are one.
def pass (side : Nat) (ss : List Spec) (us : List Submission) (a : Archive) :=
  aligned ss us a && a.vetoes.isEmpty && decide (score side ss us a = ss.length)

theorem full (p : Spec → Bool) (xs : List Spec) :
    countWhere p xs = xs.length ↔ ∀ x ∈ xs, p x = true := by
  induction xs with
  | nil => simp [countWhere]
  | cons y ys ih =>
    have le := countWhere_le_length p ys
    cases h : p y with
    | false =>
      have ne : countWhere p ys ≠ ys.length + 1 := by omega
      simp [countWhere,h,ne]
    | true => simp [countWhere,h,ih]

variable {ss : List Spec} {us : List Submission} {a : Archive}

theorem pass_iff :
    pass i ss us a = true ↔
      aligned ss us a = true ∧ a.vetoes = [] ∧
      ∀ x ∈ ss, ∃ y ∈ us, ∃ z ∈ a.finals, verify i x y z = true := by
  simp only [pass,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨ha,hv⟩,e⟩
    rw [score,if_pos ha,full] at e
    exact ⟨ha,hv,by simpa only [hit,List.any_eq_true] using e⟩
  · rintro ⟨ha,hv,e⟩
    refine ⟨⟨ha,hv⟩,?_⟩
    rw [score,if_pos ha,full]
    simpa only [hit,List.any_eq_true] using e

theorem noDrop (h : pass i ss us a = true) :
    ss ≠ [] ∧ us.length = ss.length ∧ a.finals.length = ss.length ∧
    (us.map fun y => y.key.task).Nodup ∧ (a.finals.map fun z => z.key.task).Nodup := by
  have t := (pass_iff.mp h).1
  simp only [aligned,decide_eq_true_eq] at t
  obtain ⟨ne,d,p,q⟩ := t
  refine ⟨ne,?_,?_,p.symm.nodup d,q.symm.nodup d⟩
  · simpa only [idsOf,List.length_map] using p.length_eq
  · simpa only [idsOf,List.length_map] using q.length_eq

theorem batchEvidence (h : pass i ss us a = true) (x : Spec) (hx : x ∈ ss) :
    ∃ y ∈ us, ∃ z ∈ a.finals,
      z.key = y.key ∧ y.key = ⟨i,x.ref.taskId,x.version,y.key.attempt⟩ ∧
      terminal z = true ∧
      ∀ n ∈ x.required, done n ∈ y.record.subgoals ∧
        ∃ v ∈ y.claims, satisfies x y n v ∧ approvedRow y.key v ∈ z.receipts := by
  obtain ⟨y,hy,z,hz,ok⟩ := (pass_iff.mp h).2.2 x hx
  obtain ⟨e,k,_,t,all⟩ := coverage ok
  exact ⟨y,hy,z,hz,e,k,t,all⟩

def joint (xs : List Spec) (left right : List Submission) (la ra : Archive) :=
  pass 0 xs left la && pass 1 xs right ra

theorem joint_iff (xs : List Spec) (left right : List Submission) (la ra : Archive) :
    joint xs left right la ra = true ↔
    (aligned xs left la = true ∧ la.vetoes = [] ∧
      ∀ x ∈ xs, ∃ y ∈ left, ∃ z ∈ la.finals, verify 0 x y z = true) ∧
    (aligned xs right ra = true ∧ ra.vetoes = [] ∧
      ∀ x ∈ xs, ∃ y ∈ right, ∃ z ∈ ra.finals, verify 1 x y z = true) := by
  simp only [joint,Bool.and_eq_true,pass_iff]

theorem denominator (h : ss ≠ []) :
    rate i ss us a = some ⟨score i ss us a,ss.length⟩ := by
  cases ss with
  | nil => exact False.elim (h rfl)
  | cons => rfl

theorem mismatched (h : aligned ss us a = false) : score i ss us a = 0 := by
  simp [score,h]

theorem veto (v : Fin 6) (h : v ∈ a.vetoes) : pass i ss us a ≠ true := by
  intro hp
  have empty := (pass_iff.mp hp).2.1
  exact List.ne_nil_of_mem h empty

def spec : Spec := ⟨⟨1,[],5,true⟩,7,[⟨2,12,5⟩,⟨3,13,6⟩],⟨5,8⟩⟩
def wrong : SystemRecord := ⟨2,[],0,[],⟨0,0⟩,false,0⟩
def legacy : AuditItem := ⟨⟨1,[],5,false⟩,wrong⟩
def stamp (side : Nat) : Stamp := ⟨side,1,7,9⟩
def sample (side : Nat) : Submission :=
  ⟨stamp side,⟨1,[⟨2,true⟩,⟨3,true⟩],5,[],⟨5,8⟩,false,0⟩,[⟨3,13,6⟩,⟨2,12,5⟩]⟩
def witness (side : Nat) : Final :=
  ⟨stamp side,[⟨stamp side,⟨2,12,5⟩,true⟩,⟨stamp side,⟨3,13,6⟩,true⟩],
    true,true,true,true,true,true,true,[],false⟩
def book (side : Nat) : Archive := ⟨[witness side],[]⟩

theorem legacyLeak : (auditBatch [legacy]).accepted = true ∧
    (auditBatch [legacy]).completionRate = some ⟨1,1⟩ ∧
    (auditBatch [⟨spec.ref,wrong⟩]).accepted = true ∧
    score 0 [spec] [{(sample 0) with record := wrong}] (book 0) = 0 := by decide

theorem isolatedTask :
    (auditBatch [⟨spec.ref,{(sample 0).record with taskId := 2}⟩]).accepted = true ∧
    verify 0 spec {(sample 0) with record := {(sample 0).record with taskId := 2}}
      (witness 0) = false := by decide

theorem missingAll :
    (auditBatch [⟨spec.ref,{(sample 0).record with subgoals := []}⟩]).accepted = true ∧
    score 0 [spec] [{(sample 0) with record := {(sample 0).record with subgoals := []}}]
      (book 0) = 0 ∧ rate 0 [spec] [] (book 0) = some ⟨0,1⟩ ∧
    rate 0 [] [] (book 0) = none := by decide

theorem rejectReplay :
    verify 0 spec (sample 0) {(witness 0) with receipts :=
      [⟨stamp 0,⟨2,12,5⟩,true⟩,⟨⟨0,1,7,8⟩,⟨3,13,6⟩,true⟩]} = false ∧
    verify 0 spec (sample 0) {(witness 0) with faults := [0]} = false ∧
    verify 0 spec (sample 0) {(witness 0) with checkerPass := false} = false ∧
    verify 0 spec (sample 0) (witness 1) = false := by decide

theorem rejectWrongIds :
    verify 0 spec {(sample 0) with claims := [⟨2,12,5⟩,⟨2,12,5⟩]} (witness 0) = false ∧
    verify 0 spec {(sample 0) with claims := [⟨2,12,5⟩,⟨4,13,6⟩]} (witness 0) = false := by decide

theorem rejectSelfGrade :
    (auditBatch [⟨spec.ref,{(sample 0).record with acceptedLevel := 0, allowed := ⟨0,0⟩}⟩]).accepted = true ∧
    verify 0 spec {(sample 0) with record :=
      {(sample 0).record with acceptedLevel := 0, allowed := ⟨0,0⟩}} (witness 0) = false := by decide

theorem positive : joint [spec] [sample 0] [sample 1] (book 0) (book 1) = true := by
  decide

end ManifestAudit37
