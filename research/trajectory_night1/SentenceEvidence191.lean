import LiteralSpan191

namespace SentenceEvidence191
open ClaimEvidenceInverse LiteralSpan191

structure Sentence where
  claim : Claim
  branch : Nat
  fact : FactStatus
deriving DecidableEq

structure Evidence where
  eid : Nat
  sids : List Nat
deriving DecidableEq

def sid (s : Sentence) := s.claim.sid
def hasEdge (ss : List Sentence) (s e : Nat) : Bool :=
  ss.any (fun r => decide (sid r = s ∧ e ∈ r.claim.evs))

def hasBack (es : List Evidence) (s e : Nat) : Bool :=
  es.any (fun r => decide (r.eid = e ∧ s ∈ r.sids))

def graphOK (ss : List Sentence) (es : List Evidence) : Bool :=
  decide ((ss.map sid).Nodup ∧ (es.map Evidence.eid).Nodup) &&
  ss.all (fun s => decide (s.claim.evs.Nodup) &&
    (!requiresEvidence s.fact || !s.claim.evs.isEmpty) &&
    s.claim.evs.all (hasBack es (sid s))) &&
  es.all (fun e => decide (e.sids.Nodup ∧ e.sids ≠ []) &&
    e.sids.all (fun s => hasEdge ss s e.eid))

theorem graph_forward (ss : List Sentence) (es : List Evidence) (h : graphOK ss es = true)
    (r : Sentence) (hr : r ∈ ss) (e : Nat) (he : e ∈ r.claim.evs) :
    ∃ x ∈ es, x.eid = e ∧ sid r ∈ x.sids := by
  simp only [graphOK,Bool.and_eq_true,List.all_eq_true] at h
  have hx := (h.1.2 r hr).2 e he
  simpa [hasBack,List.any_eq_true] using hx

theorem graph_reverse (ss : List Sentence) (es : List Evidence) (h : graphOK ss es = true)
    (x : Evidence) (hx : x ∈ es) (s : Nat) (hs : s ∈ x.sids) :
    ∃ r ∈ ss, sid r = s ∧ x.eid ∈ r.claim.evs := by
  simp only [graphOK,Bool.and_eq_true,List.all_eq_true] at h
  have hr := (h.2 x hx).2 s hs
  simpa [hasEdge,List.any_eq_true] using hr

theorem required_sentence_has_evidence (ss : List Sentence) (es : List Evidence)
    (h : graphOK ss es = true) (s : Sentence) (hs : s ∈ ss)
    (req : requiresEvidence s.fact = true) : s.claim.evs ≠ [] := by
  simp only [graphOK,Bool.and_eq_true,List.all_eq_true] at h
  have p := (h.1.2 s hs).1.2
  simpa [req] using p

theorem shared_evidence_has_both_claim_edges (ss : List Sentence) (es : List Evidence)
    (h : graphOK ss es = true) (e : Evidence) (he : e ∈ es)
    (a b : Nat) (ha : a ∈ e.sids) (hb : b ∈ e.sids) :
    (∃ u ∈ ss, sid u = a ∧ e.eid ∈ u.claim.evs) ∧
    (∃ v ∈ ss, sid v = b ∧ e.eid ∈ v.claim.evs) :=
  ⟨graph_reverse ss es h e he a ha,graph_reverse ss es h e he b hb⟩

-- Rules in different columns are not interchangeable just because both
-- citations are known. Authorization comes from the external signed catalog.
inductive Column where
  | formal | reasoning
deriving DecidableEq

structure Source where
  id : Nat
  formalAllowed : Bool
  reasoningAllowed : Bool
deriving DecidableEq

structure Citation where
  sentence : Nat
  source : Nat
  column : Column
deriving DecidableEq

def allowed (c : Citation) (s : Source) : Bool :=
  decide (c.source = s.id) && (match c.column with
    | .formal => s.formalAllowed
    | .reasoning => s.reasoningAllowed)

def citationOK (ss : List Sentence) (src : List Source) (cs : List Citation) : Bool :=
  decide ((src.map Source.id).Nodup ∧ cs.Nodup) &&
  cs.all (fun c => decide (c.sentence ∈ ss.map sid) && src.any (allowed c))

theorem formal_source_witness (ss : List Sentence) (src : List Source) (cs : List Citation)
    (h : citationOK ss src cs = true) (c : Citation) (hc : c ∈ cs) (hf : c.column = .formal) :
    (∃ s ∈ ss, sid s = c.sentence) ∧
    ∃ u ∈ src, u.id = c.source ∧ u.formalAllowed = true := by
  simp only [citationOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true] at h
  obtain ⟨hs,u,hu,ha⟩ := h.2 c hc
  refine ⟨List.mem_map.mp hs, u,hu,?_⟩
  simp [allowed,hf] at ha
  exact ⟨ha.1.symm,ha.2⟩

-- Candidate reference labels must resolve to actual typed targets in the
-- supplied frozen catalog; an ambiguous source slot cannot be used twice.
inductive TargetKind where
  | sentence | party | payment | evidence
deriving DecidableEq

structure Target where
  id : Nat
  kind : TargetKind
deriving DecidableEq

structure CrossRef where
  sentence : Nat
  slot : Nat
  target : Nat
  kind : TargetKind
deriving DecidableEq

def refKey (r : CrossRef) := (r.sentence,r.slot)

def referenceOK (ss : List Sentence) (targets : List Target) (rs : List CrossRef) : Bool :=
  decide ((targets.map Target.id).Nodup ∧ (rs.map refKey).Nodup) &&
  rs.all (fun r => decide (r.sentence ∈ ss.map sid) &&
    targets.any (fun t => decide (r.target = t.id ∧ r.kind = t.kind)))

theorem reference_resolves (ss : List Sentence) (targets : List Target) (rs : List CrossRef)
    (h : referenceOK ss targets rs = true) (r : CrossRef) (hr : r ∈ rs) :
    (∃ s ∈ ss, sid s = r.sentence) ∧
    ∃ t ∈ targets, r.target = t.id ∧ r.kind = t.kind := by
  simp only [referenceOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true] at h
  exact ⟨List.mem_map.mp (h.2 r hr).1,(h.2 r hr).2⟩

-- Monetary rows are explicitly typed, never inferred from "and" punctuation.
-- A subtotal is a check on payment rows and never a second payment.
inductive RowKind where
  | payment | confirm | subtotal
deriving DecidableEq

structure Monetary where
  id : Nat
  sentence : Nat
  branch : Nat
  currency : Currency
  kind : RowKind
  amount : Nat
deriving DecidableEq

def paymentFor (branch : Nat) (currency : Currency) (r : Monetary) : Bool :=
  decide (r.branch = branch ∧ r.currency = currency ∧ r.kind = .payment)

def payTotal (rs : List Monetary) (branch : Nat) (currency : Currency) : Nat :=
  ((rs.filter (paymentFor branch currency)).map Monetary.amount).sum

def subtotalKey (r : Monetary) := (r.branch,r.currency)
def monetaryOK (ss : List Sentence) (rs : List Monetary) : Bool :=
  decide ((rs.map Monetary.id).Nodup ∧
    ((rs.filter (fun r => decide (r.kind = .subtotal))).map subtotalKey).Nodup) &&
  rs.all (fun r => ss.any (fun s => decide (sid s = r.sentence ∧ s.branch = r.branch)) &&
    (match r.kind with
    | .payment => true
    | .confirm => decide (r.amount = 0)
    | .subtotal => decide (r.amount = payTotal rs r.branch r.currency)))

theorem payment_filter_iff (branch : Nat) (currency : Currency) (rs : List Monetary) (r : Monetary) :
    r ∈ rs.filter (paymentFor branch currency) ↔
    r ∈ rs ∧ r.branch = branch ∧ r.currency = currency ∧ r.kind = .payment := by
  simp [paymentFor]

theorem other_branch_not_counted (rs : List Monetary) (branch : Nat) (currency : Currency)
    (r : Monetary) (h : r.branch ≠ branch) :
    payTotal (r::rs) branch currency = payTotal rs branch currency := by
  simp [payTotal,paymentFor,h]

theorem other_currency_not_counted (rs : List Monetary) (branch : Nat) (currency : Currency)
    (r : Monetary) (h : r.currency ≠ currency) :
    payTotal (r::rs) branch currency = payTotal rs branch currency := by
  simp [payTotal,paymentFor,h]

theorem nonpayment_not_counted (rs : List Monetary) (branch : Nat) (currency : Currency)
    (r : Monetary) (h : r.kind ≠ .payment) :
    payTotal (r::rs) branch currency = payTotal rs branch currency := by
  simp [payTotal,paymentFor,h]

theorem subtotal_exact (ss : List Sentence) (rs : List Monetary)
    (h : monetaryOK ss rs = true) (r : Monetary) (hr : r ∈ rs)
    (hs : r.kind = .subtotal) :
    r.amount = payTotal rs r.branch r.currency := by
  simp only [monetaryOK,Bool.and_eq_true,List.all_eq_true] at h
  have p := (h.2 r hr).2
  simpa [hs] using p

structure Manifest where
  sentences : List Sentence
  evidence : List Evidence
  citations : List Citation
  references : List CrossRef
  monetary : List Monetary
deriving DecidableEq

-- The reference manifest is independent and frozen. Candidate must cover every
-- independently given sentence/edge/column/reference/subtotal. This is a
-- controlled structural comparison, not a natural-language entailment test.
def exactManifest (expected proposed : Manifest) : Bool :=
  decide (proposed.sentences.Perm expected.sentences ∧ proposed.evidence.Perm expected.evidence ∧
    proposed.citations.Perm expected.citations ∧ proposed.references.Perm expected.references ∧
    proposed.monetary.Perm expected.monetary)

def verify (body : Body) (fs : List Fragment) (as_ : List Anchor)
    (src : List Source) (targets : List Target) (expected proposed : Manifest) : Bool :=
  anchored body (proposed.sentences.map Sentence.claim) fs as_ &&
  graphOK proposed.sentences proposed.evidence &&
  citationOK proposed.sentences src proposed.citations &&
  referenceOK proposed.sentences targets proposed.references &&
  monetaryOK proposed.sentences proposed.monetary &&
  exactManifest expected proposed

theorem verify_manifest (body : Body) (fs : List Fragment) (as_ : List Anchor)
    (src : List Source) (targets : List Target) (expected proposed : Manifest)
    (h : verify body fs as_ src targets expected proposed = true) :
    proposed.sentences.Perm expected.sentences ∧ proposed.evidence.Perm expected.evidence ∧
    proposed.citations.Perm expected.citations ∧ proposed.references.Perm expected.references ∧
    proposed.monetary.Perm expected.monetary ∧
    anchored body (proposed.sentences.map Sentence.claim) fs as_ = true ∧
    graphOK proposed.sentences proposed.evidence = true ∧
    citationOK proposed.sentences src proposed.citations = true ∧
    referenceOK proposed.sentences targets proposed.references = true ∧
    monetaryOK proposed.sentences proposed.monetary = true := by
  simp only [verify,Bool.and_eq_true,exactManifest,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f,g,i,j,k⟩ := h
  exact ⟨f,g,i,j,k,a,b,c,d,e⟩

def s1 : Sentence := ⟨⟨1,⟨0,1⟩,[9]⟩,1,.proved⟩
def s2 : Sentence := ⟨⟨2,⟨1,2⟩,[9]⟩,1,.proved⟩
def s3 : Sentence := ⟨⟨3,⟨2,3⟩,[]⟩,2,.exempt .commonKnowledge⟩
def sBad : Sentence := {s2 with claim := { s2.claim with evs := [] }}
def frozenSentences := [s1,s2,s3]

theorem many_to_many_and_local_exemption :
    graphOK frozenSentences [⟨9,[1,2]⟩] = true ∧
    graphOK [s1,sBad,s3] [⟨9,[1]⟩] = false ∧
    graphOK frozenSentences [⟨9,[1]⟩] = false := by decide

def monies : List Monetary := [
  ⟨1,1,1,.cny,.payment,10⟩,⟨2,2,1,.cny,.payment,20⟩,
  ⟨3,2,1,.usd,.payment,100⟩,⟨4,3,2,.cny,.payment,50⟩,
  ⟨5,2,1,.cny,.subtotal,30⟩,⟨6,1,1,.cny,.confirm,0⟩]

theorem alternatives_and_subtotal_are_not_added :
    monetaryOK frozenSentences monies = true ∧ payTotal monies 1 .cny = 30 ∧
    payTotal monies 1 .usd = 100 ∧ payTotal monies 2 .cny = 50 := by decide

theorem wrong_authority_and_ambiguous_ref_rejected :
    citationOK frozenSentences [⟨4,false,true⟩] [⟨1,4,.formal⟩] = false ∧
    referenceOK frozenSentences [⟨1,.sentence⟩,⟨2,.sentence⟩]
      [⟨2,7,1,.sentence⟩,⟨2,7,2,.sentence⟩] = false := by decide

def demoManifest : Manifest :=
  ⟨frozenSentences,[⟨9,[1,2]⟩],[⟨1,4,.reasoning⟩],[⟨2,7,1,.sentence⟩],monies⟩

theorem whole_manifest_verification :
    verify [10,20,30] [⟨1,0,[10,20,30]⟩]
      [⟨1,1,0,1,[10]⟩,⟨2,1,1,2,[20]⟩,⟨3,1,2,3,[30]⟩] [⟨4,false,true⟩]
      [⟨1,.sentence⟩] demoManifest demoManifest = true := by decide

end SentenceEvidence191
