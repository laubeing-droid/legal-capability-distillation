import BookClosure

namespace RawReply
open ActionBank
open Protocol11 (Key Msg State)
open BookClosure (Packet)

-- Independent full per-attempt transcript. UID/generation bind the
-- envelope, since Protocol11.Msg alone carries just the logical key.
structure Proof where
  uid : Nat
  key : Key
  gen : Nat
  received : Nat
  msgs : List Msg

def first (m : Msg) := match m.body with
  | .dispatch n => decide (n = 0)
  | _ => false

def later (m : Msg) := match m.body with
  | .dispatch _ => false
  | _ => true

def uniqueCall (p : Proof) :=
  match p.msgs with
  | [] => false
  | m::ms => first m && ms.all later

def raw (p : Proof) := Protocol11.run .quiet p.key p.msgs

-- Old store/expiry primitives are total even on an empty queue.
-- Reject such transcripts rather than silently dropping the event.
def possible (x : State) (m : Msg) :=
  match m.body with
  | .dispatch _ => decide (x.q = Protocol11.Phase.draft)
  | .expire | .arrive => decide (x.pending = 1)
  | .cleared => decide (x.q = Protocol11.Phase.sent ∧ x.pending = 0 ∧ x.writes = 0)
  | _ => true

def physical (k : Key) : State → List Msg → Bool
  | _, [] => true
  | x, m::ms => possible x m && physical k (Protocol11.step .quiet k x m) ms

theorem orderedRaw (k : Key) (x : State) (ms : List Msg) :
    physical k x ms = true ↔ ∀ a m b, ms = a ++ m::b →
      possible (a.foldl (Protocol11.step .quiet k) x) m = true := by
  induction ms generalizing x with
  | nil => simp [physical]
  | cons e es ih =>
    rw [physical,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨p,q⟩ (_|⟨z,a⟩) m b eq
      · obtain ⟨rfl,_⟩ := List.cons.inj eq
        exact p
      · obtain ⟨rfl,t⟩ := List.cons.inj eq
        exact q a m b t
    · intro h
      exact ⟨h [] e es rfl,fun a m b t => h (e::a) m b (by rw [t];rfl)⟩

def verified (p : Proof) (hit : Bool) :=
  physical p.key {} p.msgs && uniqueCall p && Scope17.closed [p.key] p.msgs &&
    Scope17.ordered .quiet p.key {} p.msgs &&
    if hit then Scope17.release .quiet .effect [p.key] p.msgs
    else decide ((raw p).q = .draft)

def matchProof (e : Event) (p : Proof) :=
  decide (p.key = e.key ∧ p.gen = e.gen ∧ p.uid < p.received ∧ p.received ≤ e.serial) &&
    match e.op with
    | .clear u => decide (p.uid = u) && verified p false
    | .confirm u => decide (p.uid = u) && verified p true
    | _ => false

def req (e : Event) :=
  match e.op with
  | .clear _ | .confirm _ => true
  | _ => false

-- One proof per settled send; echoes can cite the same proof.
def attest (xs : List Event) (ps : List Proof) :=
  decide (ps.map Proof.uid).Nodup &&
    (xs.all fun e => !req e || ps.any (matchProof e)) &&
    (ps.all fun p => xs.any (fun e => matchProof e p))

def Evidence (p : Proof) (hit : Bool) :=
  physical p.key {} p.msgs = true ∧
  (∃ m ms, p.msgs = m::ms ∧ m.body = .dispatch 0 ∧ ∀ z ∈ ms, later z = true) ∧
  (∀ m ∈ p.msgs, m.key = p.key ∧ m.permit = true) ∧
  Scope17.ordered .quiet p.key {} p.msgs = true ∧ (raw p).pending = 0 ∧
  (if hit then (raw p).q = .effective ∧ (raw p).writes = 1 ∧
      (p.key,.effective) ∈ (raw p).reports
    else (raw p).q = .draft ∧ (raw p).writes = 0)

theorem sound (p : Proof) (hit : Bool) (pass : verified p hit = true) : Evidence p hit := by
  simp only [verified,Bool.and_eq_true] at pass
  obtain ⟨⟨⟨⟨phys,start⟩,d⟩,ord⟩,ok⟩ := pass
  have keys : ∀ m ∈ p.msgs, m.key = p.key ∧ m.permit = true := by
    simpa [Scope17.closed,List.all_eq_true] using d
  have safe : Protocol11.Safe .quiet p.key (raw p) := Protocol11.singleEffect _ _ _
  refine ⟨phys,?_,keys,ord,?_⟩
  · cases y : p.msgs with
    | nil => simp [uniqueCall,y] at start
    | cons m ms =>
      simp only [uniqueCall,y,Bool.and_eq_true,List.all_eq_true] at start
      refine ⟨m,ms,rfl,?_,start.2⟩
      have s := start.1
      cases j : m.body <;> simp [first,j] at s ⊢
      exact s
  · cases hit with
    | false =>
      have a : (raw p).q = .draft := of_decide_eq_true ok
      exact ⟨(safe.2.2.1 a).1,a,(safe.2.2.1 a).2⟩
    | true =>
      change Scope17.release .quiet .effect [p.key] p.msgs = true at ok
      have r := Protocol11.batchAudit _ _ _ _ (Bool.and_eq_true_iff.mp ok).2 p.key (by simp)
      have q : (raw p).q = .effective := r.2.2.elim id (fun bad => by cases bad.1)
      have w : (raw p).writes = 1 := r.1
      have u := safe.2.1 rfl
      refine ⟨by omega,q,w,?_⟩
      rw [← q]
      exact r.2.1

theorem binding (xs : List Event) (ps : List Proof) (checked : attest xs ps = true)
    (inspect : ReceiptGate.inspect [] xs = true)
    (pre : List Event) (e : Event) (post : List Event) (eq : xs = pre ++ e::post)
    (receipt : req e = true) :
    ∃ a ∈ picks e.key .send {} pre, ∃ p ∈ ps,
      a.serial = p.uid ∧ a.key = e.key ∧ a.gen = e.gen ∧
      p.key = e.key ∧ p.gen = e.gen ∧ p.uid < p.received ∧ p.received ≤ e.serial ∧
      ((e.op = .clear a.serial ∧ Evidence p false) ∨
       (e.op = .confirm a.serial ∧ Evidence p true)) := by
  have op : ∃ u, e.op = .clear u ∨ e.op = .confirm u := by
    cases v : e.op <;> simp [req,v] at receipt ⊢
  obtain ⟨_,a,h,k,g,status⟩ := ReceiptGate.linked _ inspect _ _ _ eq op
  have asks := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
  have f := List.all_eq_true.mp asks e (by rw [eq];simp)
  simp only [receipt,Bool.not_true,Bool.false_or,List.any_eq_true,matchProof,
    Bool.and_eq_true,decide_eq_true_eq] at f
  obtain ⟨p,m,⟨ke,ge,l,t⟩,proof⟩ := f
  refine ⟨a,h,p,m,?_,k,g,ke,ge,l,t,?_⟩
  · rcases status with j|j <;> simp [j] at proof <;> exact proof.1.symm
  · rcases status with j|j
    · simp [j] at proof
      exact .inl ⟨j,sound _ _ proof.2⟩
    · simp [j] at proof
      exact .inr ⟨j,sound _ _ proof.2⟩

end RawReply
