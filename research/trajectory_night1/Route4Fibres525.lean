import Std
namespace Route4Fibres525

namespace TypedTransfer

inductive Kind where
  | claim | duty | liberty | power | immunity | prohibition
  | evidence | adjudication | prediction | quantity
  deriving DecidableEq, Repr

def Kind.legal : Kind → Bool
  | .claim | .duty | .liberty | .power | .immunity | .prohibition | .adjudication => true
  | _ => false

structure Key where
  jurisdiction : Nat
  owner : Nat
  version : Nat
  field : Nat
  kind : Kind
  deriving DecidableEq, Repr

structure Value where
  kind : Kind
  payload : Nat
  deriving DecidableEq, Repr

inductive Mode where
  | copy | legalChange
  deriving DecidableEq, Repr

structure Bridge where
  id : Nat
  issuer : Nat
  independentlyVerified : Bool
  source : Key
  target : Key
  before : Value
  after : Value
  mode : Mode
  authorizedTransitions : List (Kind × Kind)
  deriving DecidableEq, Repr

structure Cell where
  originKey : Key
  originValue : Value
  key : Key
  value : Value
  trail : List Bridge
  deriving DecidableEq, Repr

def WellTyped (c : Cell) : Prop := c.key.kind = c.value.kind ∧ c.originKey.kind = c.originValue.kind

def ModeAllowed (b : Bridge) : Prop :=
  match b.mode with
  | .copy => b.before = b.after
  | .legalChange =>
    b.before.kind.legal = true ∧ b.after.kind.legal = true ∧
    (b.before.kind,b.after.kind) ∈ b.authorizedTransitions

instance (b : Bridge) : Decidable (ModeAllowed b) := by
  cases h : b.mode <;> unfold ModeAllowed <;> rw [h] <;> infer_instance

def Allowed (c : Cell) (b : Bridge) : Prop :=
  c.originKey.kind = c.originValue.kind ∧
  b.independentlyVerified = true ∧
  b.source = c.key ∧ b.before = c.value ∧
  b.source.kind = b.before.kind ∧ b.target.kind = b.after.kind ∧
  ModeAllowed b

instance (c : Cell) (b : Bridge) : Decidable (Allowed c b) := by
  unfold Allowed; infer_instance

def applyBridge (c : Cell) (b : Bridge) : Option Cell :=
  if Allowed c b then
    some {c with key := b.target,value := b.after,trail := c.trail ++ [b]}
  else none

theorem bridge_iff (c d : Cell) (b : Bridge) :
    applyBridge c b = some d ↔ Allowed c b ∧
      d = {c with key := b.target,value := b.after,trail := c.trail ++ [b]} := by
  by_cases h : Allowed c b <;> simp [applyBridge,h,eq_comm]

theorem bridge_requires_auth (c d : Cell) (b : Bridge) (h : applyBridge c b = some d) :
    b.independentlyVerified = true ∧ b.source = c.key ∧ b.before = c.value ∧
      b.source.kind = b.before.kind ∧ b.target.kind = b.after.kind := by
  have a := (bridge_iff c d b).mp h |>.1
  exact ⟨a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2.1⟩

theorem bridge_preserves_type_origin (c d : Cell) (b : Bridge) (h : applyBridge c b = some d) :
    WellTyped d ∧ d.originKey = c.originKey ∧ d.originValue = c.originValue ∧
    d.trail = c.trail ++ [b] := by
  obtain ⟨a,rfl⟩ := (bridge_iff c d b).mp h
  exact ⟨⟨a.2.2.2.2.2.1,a.1⟩,rfl,rfl,rfl⟩

theorem copy_preserves_value_and_kind (c d : Cell) (b : Bridge)
    (h : applyBridge c b = some d) (mode : b.mode = .copy) :
    d.value = c.value ∧ d.key.kind = c.key.kind := by
  obtain ⟨a,rfl⟩ := (bridge_iff c d b).mp h
  have e : b.before = b.after := by simpa [ModeAllowed,mode] using a.2.2.2.2.2.2
  have src : b.source = c.key := a.2.2.1
  have before : b.before = c.value := a.2.2.2.1
  have sk : b.source.kind = b.before.kind := a.2.2.2.2.1
  have tk : b.target.kind = b.after.kind := a.2.2.2.2.2.1
  exact ⟨e.symm.trans before,tk.trans ((congrArg Value.kind e.symm).trans (sk.symm.trans (congrArg Key.kind src)))⟩

theorem prediction_no_legal (c d : Cell) (b : Bridge) (h : applyBridge c b = some d)
    (pred : c.value.kind = .prediction) : d.key.kind.legal = false := by
  obtain ⟨a,rfl⟩ := (bridge_iff c d b).mp h
  have bv : b.before.kind = .prediction := (congrArg Value.kind a.2.2.2.1).trans pred
  have tk := a.2.2.2.2.2.1
  have m := a.2.2.2.2.2.2
  cases hm : b.mode with
  | copy =>
    have e : b.before = b.after := by simpa [ModeAllowed,hm] using m
    rw [tk,← e,bv]; rfl
  | legalChange =>
    simp [ModeAllowed,hm,bv,Kind.legal] at m

theorem rejected_unauthorized (c : Cell) (b : Bridge) (h : b.independentlyVerified = false) :
    applyBridge c b = none := by simp [applyBridge,Allowed,h]

theorem rejected_wrong_source (c : Cell) (b : Bridge) (h : b.source ≠ c.key) :
    applyBridge c b = none := by simp [applyBridge,Allowed,h]

inductive Trace : Cell → List Bridge → Cell → Prop
  | empty (c) : Trace c [] c
  | cons {c d e : Cell} {b : Bridge} {bs : List Bridge} :
      applyBridge c b = some d → Trace d bs e → Trace c (b::bs) e

def run : Cell → List Bridge → Option Cell
  | c,[] => some c
  | c,b::bs => (applyBridge c b).bind (fun d => run d bs)

theorem run_trace_iff (c : Cell) (bs : List Bridge) (d : Cell) :
    run c bs = some d ↔ Trace c bs d := by
  induction bs generalizing c with
  | nil =>
    simp [run]
    constructor
    · intro h; subst d; exact Trace.empty c
    · intro h; cases h; rfl
  | cons b bs ih =>
    constructor
    · intro h
      obtain ⟨e,he,hr⟩ := Option.bind_eq_some_iff.mp h
      exact Trace.cons he ((ih e).mp hr)
    · intro h
      cases h with
      | cons he ht => exact Option.bind_eq_some_iff.mpr ⟨_,he,ih _ |>.mpr ht⟩

theorem trace_origin {c d : Cell} {bs : List Bridge} (h : Trace c bs d) :
    d.originKey = c.originKey ∧ d.originValue = c.originValue ∧ d.trail = c.trail ++ bs := by
  induction h with
  | empty => simp
  | cons hstep _ ih =>
    have q := bridge_preserves_type_origin _ _ _ hstep
    exact ⟨ih.1.trans q.2.1,ih.2.1.trans q.2.2.1,
      by rw [ih.2.2,q.2.2.2,List.append_assoc,List.singleton_append]⟩

theorem trace_typed {c d : Cell} {bs : List Bridge} (h : Trace c bs d) (hc : WellTyped c) :
    WellTyped d := by
  induction h with
  | empty => exact hc
  | cons hstep _ ih => exact ih (bridge_preserves_type_origin _ _ _ hstep).1

theorem run_preserves_origin_and_type (c d : Cell) (bs : List Bridge) (h : run c bs = some d)
    (hc : WellTyped c) :
    WellTyped d ∧ d.originKey = c.originKey ∧ d.originValue = c.originValue ∧ d.trail = c.trail ++ bs := by
  have tr := (run_trace_iff c bs d).mp h
  exact ⟨trace_typed tr hc,trace_origin tr⟩

theorem run_no_write_on_reject (c : Cell) (bs : List Bridge) (h : run c bs = none) :
    (run c bs).getD c = c := by simp [h]

def startKey : Key := ⟨1,3,1,7,.prediction⟩
def pred : Value := ⟨.prediction,12⟩
def target : Key := ⟨2,3,9,8,.prediction⟩
def start : Cell := ⟨startKey,pred,startKey,pred,[]⟩
def copy : Bridge := ⟨1,2,true,startKey,target,pred,pred,.copy,[]⟩

theorem typed_examples :
    (applyBridge start copy).isSome = true ∧
    applyBridge start {copy with independentlyVerified := false} = none ∧
    applyBridge start {copy with source := {startKey with version := 2}} = none ∧
    applyBridge start {copy with target := {target with kind := .claim}, after := ⟨.claim,12⟩, mode := .legalChange, authorizedTransitions := [(.prediction,.claim)]} = none := by decide

-- A supplied independent signed register must match the whole permitted
-- record; a true Boolean on an arbitrary candidate does not authorize it.
def admitted (registry : List Bridge) (c : Cell) (b : Bridge) : Option Cell :=
  if b ∈ registry then applyBridge c b else none

theorem admitted_iff (registry : List Bridge) (c d : Cell) (b : Bridge) :
    admitted registry c b = some d ↔ b ∈ registry ∧ Allowed c b ∧
      d = {c with key := b.target,value := b.after,trail := c.trail ++ [b]} := by
  by_cases h : b ∈ registry <;> simp [admitted,h,bridge_iff]

inductive RegisteredTrace (registry : List Bridge) : Cell → List Bridge → Cell → Prop
  | empty (c) : RegisteredTrace registry c [] c
  | cons {c d e : Cell} {b : Bridge} {bs : List Bridge} :
      b ∈ registry → Allowed c b →
      d = {c with key := b.target,value := b.after,trail := c.trail ++ [b]} →
      RegisteredTrace registry d bs e → RegisteredTrace registry c (b::bs) e

def runRegistered (registry : List Bridge) : Cell → List Bridge → Option Cell
  | c,[] => some c
  | c,b::bs => (admitted registry c b).bind (fun d => runRegistered registry d bs)

theorem registered_iff (registry : List Bridge) (c d : Cell) (bs : List Bridge) :
    runRegistered registry c bs = some d ↔ RegisteredTrace registry c bs d := by
  induction bs generalizing c with
  | nil =>
    simp [runRegistered]
    constructor
    · intro h; subst d; exact RegisteredTrace.empty c
    · intro h; cases h; rfl
  | cons b bs ih =>
    constructor
    · intro h
      obtain ⟨mid,hm,ht⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨listed,auth,e⟩ := (admitted_iff registry c mid b).mp hm
      exact RegisteredTrace.cons listed auth e ((ih mid).mp ht)
    · intro h
      cases h with
      | cons listed auth eq tail =>
        exact Option.bind_eq_some_iff.mpr ⟨_,(admitted_iff registry _ _ _).mpr ⟨listed,auth,eq⟩,(ih _).mpr tail⟩

theorem registered_trace_subtrace {registry : List Bridge} {c d : Cell} {bs : List Bridge}
    (h : RegisteredTrace registry c bs d) : Trace c bs d ∧ ∀ b ∈ bs, b ∈ registry := by
  induction h with
  | empty c => exact ⟨Trace.empty c,by simp⟩
  | cons listed auth eq _ ih =>
    exact ⟨Trace.cons ((bridge_iff _ _ _).mpr ⟨auth,eq⟩) ih.1,
      fun b hb => (List.mem_cons.mp hb).elim (fun e => e ▸ listed) (ih.2 b)⟩

theorem registered_run_sound (registry : List Bridge) (c d : Cell) (bs : List Bridge)
    (h : runRegistered registry c bs = some d) (hc : WellTyped c) :
    WellTyped d ∧ d.originKey = c.originKey ∧ d.originValue = c.originValue ∧
    d.trail = c.trail ++ bs ∧ (∀ b ∈ bs, b ∈ registry) := by
  have q := registered_trace_subtrace ((registered_iff registry c d bs).mp h)
  exact ⟨trace_typed q.1 hc,(trace_origin q.1).1,(trace_origin q.1).2.1,
    (trace_origin q.1).2.2,q.2⟩

theorem prediction_stays_prediction (c d : Cell) (b : Bridge)
    (h : applyBridge c b = some d) (pred : c.value.kind = .prediction) :
    d.value.kind = .prediction := by
  obtain ⟨a,rfl⟩ := (bridge_iff c d b).mp h
  have bv : b.before.kind = .prediction := (congrArg Value.kind a.2.2.2.1).trans pred
  have m := a.2.2.2.2.2.2
  cases hm : b.mode with
  | copy =>
    have e : b.before = b.after := by simpa [ModeAllowed,hm] using m
    exact (congrArg Value.kind e.symm).trans bv
  | legalChange => simp [ModeAllowed,hm,bv,Kind.legal] at m

theorem trace_prediction {c d : Cell} {bs : List Bridge} (h : Trace c bs d)
    (p : c.value.kind = .prediction) : d.value.kind = .prediction := by
  induction h with
  | empty => exact p
  | cons he _ ih => exact ih (prediction_stays_prediction _ _ _ he p)

theorem registered_prediction_not_legal (registry : List Bridge) (c d : Cell) (bs : List Bridge)
    (h : runRegistered registry c bs = some d) (p : c.value.kind = .prediction) (hc : WellTyped c) :
    d.key.kind.legal = false := by
  have tr := (registered_trace_subtrace ((registered_iff registry c d bs).mp h)).1
  have wt := (trace_typed tr hc).1
  rw [wt,trace_prediction tr p]; rfl

theorem registry_exact_record_examples :
    (admitted [copy] start copy).isSome = true ∧
    admitted [] start copy = none ∧
    admitted [copy] start {copy with issuer := 99} = none ∧
    admitted [copy] start {copy with target := {target with version := 10}} = none := by decide

end TypedTransfer

namespace BalancedTransfer

structure AccountKey where
  jurisdiction : Nat
  owner : Nat
  currency : Nat
  asset : Nat
  version : Nat
  deriving DecidableEq, Repr

structure Ledger where
  debitKey : AccountKey
  creditKey : AccountKey
  debitBalance : Nat
  creditBalance : Nat
  posted : List Nat
  deriving DecidableEq, Repr

structure Conversion where
  fromCurrency : Nat
  toCurrency : Nat
  numerator : Nat
  denominator : Nat
  verified : Bool
  deriving DecidableEq, Repr

structure Transfer where
  id : Nat
  source : AccountKey
  target : AccountKey
  debit : Nat
  credit : Nat
  rate : Option Conversion
  authorized : Bool
  deriving DecidableEq, Repr

def RateAccepted (t : Transfer) : Prop :=
  match t.rate with
  | none => t.source.currency = t.target.currency ∧ t.debit = t.credit
  | some r =>
    r.verified = true ∧ r.fromCurrency = t.source.currency ∧ r.toCurrency = t.target.currency ∧
    0 < r.numerator ∧ 0 < r.denominator ∧
    (t.source.currency = t.target.currency → r.numerator = r.denominator) ∧
    t.debit*r.numerator = t.credit*r.denominator

instance (t : Transfer) : Decidable (RateAccepted t) := by
  cases h : t.rate <;> unfold RateAccepted <;> rw [h] <;> infer_instance

def Authorized (s : Ledger) (t : Transfer) : Prop :=
  t.authorized = true ∧ t.source = s.debitKey ∧ t.target = s.creditKey ∧
  s.debitKey ≠ s.creditKey ∧ s.debitKey.asset = s.creditKey.asset ∧
  t.id ∉ s.posted ∧ t.debit ≤ s.debitBalance ∧ RateAccepted t

instance (s : Ledger) (t : Transfer) : Decidable (Authorized s t) := by
  unfold Authorized; infer_instance

def post (s : Ledger) (t : Transfer) : Option Ledger :=
  if Authorized s t then
    some {s with debitBalance := s.debitBalance-t.debit, creditBalance := s.creditBalance+t.credit,posted := s.posted ++ [t.id]}
  else none

theorem post_iff (s d : Ledger) (t : Transfer) :
    post s t = some d ↔ Authorized s t ∧
      d = {s with debitBalance := s.debitBalance-t.debit,creditBalance := s.creditBalance+t.credit, posted := s.posted ++ [t.id]} := by
  by_cases h : Authorized s t <;> simp [post,h,eq_comm]

theorem accounting (s d : Ledger) (t : Transfer) (h : post s t = some d) :
    d.debitKey = s.debitKey ∧ d.creditKey = s.creditKey ∧
    s.debitBalance = d.debitBalance+t.debit ∧
    d.creditBalance = s.creditBalance+t.credit ∧ d.posted = s.posted ++ [t.id] := by
  obtain ⟨a,rfl⟩ := (post_iff s d t).mp h
  have le := a.2.2.2.2.2.2.1
  exact ⟨rfl,rfl,(Nat.sub_add_cancel le).symm,rfl,rfl⟩

theorem same_currency_conserves (s d : Ledger) (t : Transfer) (h : post s t = some d)
    (r : t.rate = none) : d.debitBalance + d.creditBalance = s.debitBalance + s.creditBalance := by
  have a := (post_iff s d t).mp h |>.1
  have re : t.debit = t.credit := by
    have v := a.2.2.2.2.2.2.2
    simp [RateAccepted,r] at v
    exact v.2
  have q := accounting s d t h
  omega

theorem explicit_rate_conserves (s d : Ledger) (t : Transfer) (r : Conversion)
    (h : post s t = some d) (hr : t.rate = some r) :
    d.debitBalance*r.numerator + d.creditBalance*r.denominator =
      s.debitBalance*r.numerator + s.creditBalance*r.denominator := by
  have a := (post_iff s d t).mp h |>.1
  have eq : t.debit*r.numerator = t.credit*r.denominator := by
    have v := a.2.2.2.2.2.2.2
    rw [RateAccepted,hr] at v
    exact v.2.2.2.2.2.2
  obtain ⟨_,_,de,cr,_⟩ := accounting s d t h
  rw [de,cr,Nat.add_mul,Nat.add_mul,eq]
  omega

theorem no_rate_cross_currency (s : Ledger) (t : Transfer)
    (hr : t.rate = none) (h : t.source.currency ≠ t.target.currency) :
    post s t = none := by simp [post,Authorized,RateAccepted,hr,h]

theorem unauthorized_no_post (s : Ledger) (t : Transfer) (h : t.authorized = false) :
    post s t = none ∧ (post s t).getD s = s := by simp [post,Authorized,h]

theorem duplicate_no_post (s : Ledger) (t : Transfer) (h : t.id ∈ s.posted) :
    post s t = none := by simp [post,Authorized,h]

def execute : Ledger → List Transfer → Option Ledger
  | s,[] => some s
  | s,t::ts => (post s t).bind (fun d => execute d ts)

def FixedScale (num den : Nat) (ts : List Transfer) : Prop :=
  ∀ t ∈ ts, ∃ r, t.rate = some r ∧ r.numerator = num ∧ r.denominator = den

theorem execute_fixed_scale (s d : Ledger) (ts : List Transfer) (num den : Nat)
    (h : execute s ts = some d) (scale : FixedScale num den ts) :
    d.debitBalance*num + d.creditBalance*den = s.debitBalance*num + s.creditBalance*den := by
  induction ts generalizing s with
  | nil => simp [execute] at h; subst d; rfl
  | cons t ts ih =>
    obtain ⟨mid,hm,ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r,hr,hn,hd⟩ := scale t List.mem_cons_self
    have e := explicit_rate_conserves s mid t r hm hr
    rw [hn,hd] at e
    exact (ih mid ht (fun a ha => scale a (List.mem_cons_of_mem _ ha))).trans e

def src : AccountKey := ⟨1,7,1,5,3⟩
def dst : AccountKey := ⟨2,7,2,5,8⟩
def book : Ledger := ⟨src,dst,100,20,[]⟩
def payment : Transfer := ⟨9,src,dst,8,12,some ⟨1,2,3,2,true⟩,true⟩

theorem ledger_examples :
    post book payment = some {book with debitBalance := 92,creditBalance := 32,posted := [9]} ∧
    post book {payment with rate := none} = none ∧
    post book {payment with authorized := false} = none ∧
    post book {payment with credit := 8} = none ∧
    post {book with posted := [9]} payment = none := by decide

def authorizedPost (registry : List Transfer) (s : Ledger) (t : Transfer) : Option Ledger :=
  if t ∈ registry then post s t else none

theorem authorized_post_iff (registry : List Transfer) (s d : Ledger) (t : Transfer) :
    authorizedPost registry s t = some d ↔ t ∈ registry ∧ post s t = some d := by
  by_cases h : t ∈ registry <;> simp [authorizedPost,h]

theorem denied_post_preserves (registry : List Transfer) (s : Ledger) (t : Transfer)
    (h : t ∉ registry) : authorizedPost registry s t = none ∧ (authorizedPost registry s t).getD s = s := by
  simp [authorizedPost,h]

def executeAuthorized (registry : List Transfer) : Ledger → List Transfer → Option Ledger
  | s,[] => some s
  | s,t::ts => (authorizedPost registry s t).bind (fun d => executeAuthorized registry d ts)

theorem authorized_run (registry : List Transfer) (s d : Ledger) (ts : List Transfer)
    (h : executeAuthorized registry s ts = some d) :
    execute s ts = some d ∧ ∀ t ∈ ts, t ∈ registry := by
  induction ts generalizing s with
  | nil => exact ⟨h,by simp⟩
  | cons t ts ih =>
    obtain ⟨mid,hm,ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨listed,posted⟩ := (authorized_post_iff registry s mid t).mp hm
    obtain ⟨exec,all⟩ := ih mid ht
    exact ⟨Option.bind_eq_some_iff.mpr ⟨mid,posted,exec⟩,
      fun a ha => (List.mem_cons.mp ha).elim (fun e => e ▸ listed) (all a)⟩

theorem authorized_fixed_scale (registry : List Transfer) (s d : Ledger)
    (ts : List Transfer) (num den : Nat) (h : executeAuthorized registry s ts = some d)
    (scale : FixedScale num den ts) :
    d.debitBalance*num + d.creditBalance*den = s.debitBalance*num + s.creditBalance*den :=
  execute_fixed_scale s d ts num den (authorized_run registry s d ts h).1 scale

theorem exact_payment_registry :
    (authorizedPost [payment] book payment).isSome = true ∧
    authorizedPost [] book payment = none ∧
    authorizedPost [payment] book
      {payment with debit := 4,credit := 6} = none := by decide

end BalancedTransfer
end Route4Fibres525
