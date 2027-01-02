import Std
import TwinDockets

namespace Route4Dockets569

inductive Procedure where
  | review | litigation
  deriving DecidableEq, Repr

structure Docket where
  matter : Nat
  procedure : Procedure
  id : Nat
  deriving DecidableEq, Repr

structure Notice where
  docket : Docket
  receiptId : Nat
  receivedAt : Nat
  validReceipt : Bool
  deriving DecidableEq, Repr

def qualified (d : Docket) (r : Notice) : Bool :=
  decide (r.docket = d) && r.validReceipt

def times (d : Docket) (rs : List Notice) : List Nat :=
  ((rs.filter (qualified d)).map Notice.receivedAt)

def origin (d : Docket) (rs : List Notice) : Option Nat := (times d rs).min?

theorem times_exact (d : Docket) (rs : List Notice) (t : Nat) :
    t ∈ times d rs ↔ ∃ r ∈ rs, r.docket = d ∧ r.validReceipt = true ∧ r.receivedAt = t := by
  simp [times,qualified,and_assoc]

theorem origin_exact (d : Docket) (rs : List Notice) (t : Nat) :
    origin d rs = some t ↔
      (∃ r ∈ rs, r.docket = d ∧ r.validReceipt = true ∧ r.receivedAt = t) ∧
      ∀ r ∈ rs, r.docket = d → r.validReceipt = true → t ≤ r.receivedAt := by
  rw [origin,List.min?_eq_some_iff,times_exact]
  constructor
  · rintro ⟨found,least⟩
    exact ⟨found,fun r mem hd hv => least _ ((times_exact d rs _).mpr ⟨r,mem,hd,hv,rfl⟩)⟩
  · rintro ⟨found,least⟩
    refine ⟨found,?_⟩
    intro n hm
    obtain ⟨r,mem,hd,hv,he⟩ := (times_exact d rs n).mp hm
    exact he ▸ least r mem hd hv

theorem none_iff_no_qualified (d : Docket) (rs : List Notice) :
    origin d rs = none ↔ ¬ ∃ r ∈ rs, r.docket = d ∧ r.validReceipt = true := by
  rw [origin,List.min?_eq_none_iff]
  constructor
  · intro empty ⟨r,m,dh,hv⟩
    have h := (times_exact d rs r.receivedAt).mpr ⟨r,m,dh,hv,rfl⟩
    simp [empty] at h
  · intro no
    cases he : times d rs with
    | nil => rfl
    | cons t tail =>
      have h : t ∈ times d rs := by simp [he]
      obtain ⟨r,mem,dh,hv,_⟩ := (times_exact d rs t).mp h
      exact False.elim (no ⟨r,mem,dh,hv⟩)

theorem origin_permutation (d : Docket) (rs ss : List Notice) (h : rs.Perm ss) :
    origin d rs = origin d ss := by
  cases he : origin d rs with
  | none =>
    symm
    apply (none_iff_no_qualified d ss).mpr
    intro ⟨r,m,hd,hv⟩
    exact ((none_iff_no_qualified d rs).mp he) ⟨r,h.mem_iff.mpr m,hd,hv⟩
  | some t =>
    symm
    apply (origin_exact d ss t).mpr
    obtain ⟨⟨r,m,hd,hv,e⟩,least⟩ := (origin_exact d rs t).mp he
    exact ⟨⟨r,h.mem_iff.mp m,hd,hv,e⟩,fun q qm qd qv => least q (h.mem_iff.mpr qm) qd qv⟩

def deadline (d : Docket) (limit : Nat) (rs : List Notice) : Option Nat :=
  TwinDockets.addLimit limit (origin d rs)

theorem deadline_permutation (d : Docket) (limit : Nat) (rs ss : List Notice)
    (h : rs.Perm ss) : deadline d limit rs = deadline d limit ss := by simp [deadline,origin_permutation d rs ss h]

inductive Timeliness where | unknown | timely | late deriving DecidableEq, Repr

def whenReceived (d : Docket) (limit : Nat) (rs : List Notice) (t : Nat) : Timeliness :=
  match deadline d limit rs with
  | none => .unknown
  | some endDay => if t ≤ endDay then .timely else .late

theorem timeliness_permutation (d : Docket) (limit : Nat) (rs ss : List Notice) (t : Nat)
    (h : rs.Perm ss) : whenReceived d limit rs t = whenReceived d limit ss t := by
  simp [whenReceived,deadline_permutation d limit rs ss h]

theorem precise_deadline (d : Docket) (limit t : Nat) (rs : List Notice)
    (h : origin d rs = some t) :
    deadline d limit rs = some (t+limit) := by simp [deadline,h,TwinDockets.addLimit]

theorem late_after_real_deadline (d : Docket) (limit t recv : Nat) (rs : List Notice)
    (h : origin d rs = some t) (late : t+limit < recv) :
    whenReceived d limit rs recv = .late := by
  simp [whenReceived,precise_deadline d limit t rs h,show ¬recv ≤ t+limit by omega]

inductive Kind where | evidence | authority deriving DecidableEq, Repr

structure Key where
  docket : Docket
  decisionId : Nat
  materialId : Nat
  kind : Kind
  deriving DecidableEq, Repr

structure Document where
  key : Key
  fingerprint : Nat
  acquiredAt : Nat
  verifiedOriginal : Bool
  validFrom : Nat
  validUntil : Nat
  referenced : Bool
  deriving DecidableEq, Repr

structure Frozen where
  docket : Docket
  decisionId : Nat
  decidedAt : Nat
  needs : List Key
  documents : List Document
  deriving DecidableEq, Repr

def keyScoped (s : Frozen) (k : Key) : Prop := k.docket = s.docket ∧ k.decisionId = s.decisionId
instance (s : Frozen) (k : Key) : Decidable (keyScoped s k) := by unfold keyScoped; infer_instance

def docGood (s : Frozen) (k : Key) (r : Document) : Prop :=
  keyScoped s k ∧ r.key = k ∧ r.verifiedOriginal = true ∧ r.acquiredAt ≤ s.decidedAt ∧
  (r.key.kind = .evidence ∨ (r.referenced = true ∧ r.validFrom ≤ s.decidedAt ∧ s.decidedAt < r.validUntil))
instance (s : Frozen) (k : Key) (r : Document) : Decidable (docGood s k r) := by unfold docGood; infer_instance

def selected (s : Frozen) (kind : Kind) : List Document :=
  s.documents.filter (fun r => decide (r.key.kind = kind ∧ r.key ∈ s.needs ∧ docGood s r.key r))

structure Submission where
  key : Key
  documentFingerprint : Nat
  receiptId : Nat
  submittedAt : Nat
  signedAt : Nat
  verifiedReceipt : Bool
  deriving DecidableEq, Repr

def binds (s : Frozen) (endDay : Nat) (k : Key) (r : Document) (p : Submission) : Prop :=
  docGood s k r ∧ p.key = k ∧ p.documentFingerprint = r.fingerprint ∧
    p.verifiedReceipt = true ∧ p.submittedAt ≤ p.signedAt ∧ p.signedAt ≤ endDay
instance (s : Frozen) (endDay : Nat) (k : Key) (r : Document) (p : Submission) : Decidable (binds s endDay k r p) :=
  by unfold binds; infer_instance

structure Bundle where
  evidence : List Document
  authority : List Document
  deriving DecidableEq, Repr

def generate (s : Frozen) : Bundle := ⟨selected s .evidence,selected s .authority⟩

def complete (s : Frozen) (endDay : Nat) (sent : Bundle) (receipts : List Submission) : Bool :=
  decide (sent = generate s) &&
  s.needs.any (fun k => decide (k.kind = .evidence)) &&
  s.needs.any (fun k => decide (k.kind = .authority)) &&
  s.needs.all (fun k => (sent.evidence ++ sent.authority).any (fun r =>
    receipts.any (fun p => decide (binds s endDay k r p))))

theorem select_iff (s : Frozen) (kind : Kind) (r : Document) :
    r ∈ selected s kind ↔ r ∈ s.documents ∧ r.key.kind = kind ∧
      r.key ∈ s.needs ∧ docGood s r.key r := by simp [selected]

theorem complete_exact (s : Frozen) (endDay : Nat) (sent : Bundle) (rs : List Submission) :
    complete s endDay sent rs = true ↔ sent = generate s ∧
      (∃ k ∈ s.needs, k.kind = .evidence) ∧ (∃ k ∈ s.needs, k.kind = .authority) ∧
      ∀ k ∈ s.needs, ∃ r ∈ sent.evidence ++ sent.authority, ∃ p ∈ rs, binds s endDay k r p := by
  simp only [complete,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.all_eq_true,and_assoc]

theorem missing_sheet_refused (s : Frozen) (endDay : Nat) (sent : Bundle) (rs : List Submission)
    (k : Key) (needed : k ∈ s.needs)
    (missing : ∀ r ∈ sent.evidence ++ sent.authority, ∀ p ∈ rs, ¬ binds s endDay k r p) :
    complete s endDay sent rs = false := by
  cases h : complete s endDay sent rs with
  | false => rfl
  | true =>
    obtain ⟨r,m,p,pm,b⟩ := ((complete_exact s endDay sent rs).mp h).2.2.2 k needed
    exact False.elim (missing r m p pm b)

theorem late_original_refused (s : Frozen) (endDay : Nat) (k : Key) (r : Document) (p : Submission)
    (h : s.decidedAt < r.acquiredAt) : ¬ binds s endDay k r p := by
  intro b
  have a := b.1.2.2.2.1
  omega

theorem wrong_key_refused (s : Frozen) (endDay : Nat) (k : Key) (r : Document) (p : Submission)
    (h : p.key ≠ k) : ¬ binds s endDay k r p := by intro b; exact h b.2.1

theorem wrong_fingerprint_refused (s : Frozen) (endDay : Nat) (k : Key) (r : Document) (p : Submission)
    (h : p.documentFingerprint ≠ r.fingerprint) : ¬ binds s endDay k r p := by intro b; exact h b.2.2.1

theorem late_submission_refused (s : Frozen) (endDay : Nat) (k : Key) (r : Document) (p : Submission)
    (h : endDay < p.signedAt) : ¬ binds s endDay k r p := by intro b; have hh := b.2.2.2.2.2; omega

theorem single_receipt_row_cannot_substitute (s : Frozen) (endDay : Nat)
    (k k' : Key) (r r' : Document) (p : Submission)
    (h : binds s endDay k r p) (h' : binds s endDay k' r' p) : k = k' :=
  h.2.1.symm.trans h'.2.1

theorem receipt_id_preserved (s : Frozen) (endDay : Nat) (sent : Bundle) (rs : List Submission)
    (h : complete s endDay sent rs = true) (k : Key) (needed : k ∈ s.needs) :
    ∃ r ∈ sent.evidence ++ sent.authority, ∃ id, ∃ p ∈ rs,
      p.receiptId = id ∧ binds s endDay k r p := by
  obtain ⟨r,rm,p,pm,b⟩ := ((complete_exact s endDay sent rs).mp h).2.2.2 k needed
  exact ⟨r,rm,p.receiptId,p,pm,rfl,b⟩

def docketOK (s : Frozen) (limit : Nat) (notices : List Notice) (sent : Bundle) (rs : List Submission) : Bool :=
  match deadline s.docket limit notices with
  | none => false
  | some endDay => complete s endDay sent rs

def bothOK (a b : Frozen) (limitA limitB : Nat) (notices : List Notice)
    (sentA sentB : Bundle) (rs : List Submission) : Bool :=
  decide (a.docket ≠ b.docket ∧ a.docket.matter = b.docket.matter ∧
    a.docket.procedure = .review ∧ b.docket.procedure = .litigation) &&
    docketOK a limitA notices sentA rs && docketOK b limitB notices sentB rs

theorem both_independent (a b : Frozen) (la lb : Nat) (ns : List Notice)
    (sa sb : Bundle) (rs : List Submission) (h : bothOK a b la lb ns sa sb rs = true) :
    a.docket ≠ b.docket ∧ a.docket.matter = b.docket.matter ∧
    a.docket.procedure = .review ∧ b.docket.procedure = .litigation ∧
    docketOK a la ns sa rs = true ∧ docketOK b lb ns sb rs = true := by
  simpa [bothOK,and_assoc] using h

def a : Docket := ⟨1,.review,1⟩
def b : Docket := ⟨1,.litigation,2⟩
def notices : List Notice := [⟨a,1,10,true⟩,⟨b,2,5,true⟩,⟨a,3,3,true⟩,⟨a,4,1,false⟩]
theorem example_no_list_order_clock :
    origin a notices = some 3 ∧ deadline a 10 notices = some 13 ∧
    deadline b 15 notices = some 20 ∧ whenReceived a 10 notices 14 = .late ∧
    whenReceived b 15 notices 14 = .timely := by decide

def k1 : Key := ⟨a,2,4,.evidence⟩
def k2 : Key := ⟨a,2,5,.authority⟩
def d1 : Document := ⟨k1,10,2,true,0,0,false⟩
def d2 : Document := ⟨k2,11,3,true,1,20,true⟩
def snap : Frozen := ⟨a,2,3,[k1,k2],[d1,d2]⟩
def p1 : Submission := ⟨k1,10,1,10,10,true⟩
def p2 : Submission := ⟨k2,11,2,10,10,true⟩

theorem example_same_time_missing_not_complete :
    complete snap 13 (generate snap) [p1,p2] = true ∧
    complete snap 13 (generate snap) [p1,{p2 with documentFingerprint := 10}] = false ∧
    complete snap 13 (generate snap) [p1,{p2 with key := {k2 with docket := b}}] = false ∧
    complete snap 13 (generate snap) [p1] = false := by decide

end Route4Dockets569
