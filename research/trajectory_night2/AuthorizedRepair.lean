import RepairJournal

namespace AuthorizedRepair

structure Scope where
  matter : Nat
  procedure : Nat
  version : Nat
  deriving DecidableEq, Repr

inductive Kind where
  | submit | prerequisite | supplement
  deriving DecidableEq, Repr

structure Stamp where
  scope : Scope
  actor : Nat
  kind : Kind
  start : Nat
  expiry : Nat
  deriving DecidableEq, Repr

structure ProcedureFact where
  scope : Scope
  message : Nat
  actor : Nat
  need : Nat
  deriving DecidableEq, Repr

structure MeritFact where
  scope : Scope
  submission : Nat
  item : Nat
  deriving DecidableEq, Repr

structure Book where
  permits : List Stamp
  procedures : List ProcedureFact
  merits : List MeritFact
  required : Scope → List Nat

inductive Body where
  | prerequisite (need : Nat)
  | submission (id need window : Nat)
  | supplement (target need : Nat)
  deriving DecidableEq, Repr

structure Message where
  messageId : Nat
  scope : Scope
  actor : Nat
  time : Nat
  body : Body
  deriving DecidableEq, Repr

def permit (book : Book) (m : Message) (k : Kind) : Bool :=
  book.permits.any fun s =>
    decide (s.scope = m.scope ∧ s.actor = m.actor ∧ s.kind = k ∧
      s.start ≤ m.time ∧ m.time ≤ s.expiry)

def certifiedProcedure (book : Book) (m : Message) (need : Nat) : Bool :=
  book.procedures.contains ⟨m.scope,m.messageId,m.actor,need⟩

def meritOK (book : Book) (scope : Scope) (submission : Nat) : Bool :=
  (book.required scope).all (fun i => book.merits.contains ⟨scope,submission,i⟩)

structure Original where
  message : Message
  sub : RepairJournal.Event
  need : Nat
  authorized : Bool
  merits : Bool
  deriving DecidableEq, Repr

structure State where
  scope : Scope
  seen : List Nat
  lastTime : Nat
  physical : List Message
  original : List Original
  proc : RepairJournal.State

def pending (st : State) (r : Original) : Bool :=
  st.proc.pending.contains r.sub

def effective (st : State) (r : Original) : Bool :=
  st.original.contains r && r.authorized && r.merits && !(pending st r)

def warns (st : State) (r : Original) : Bool :=
  !st.original.contains r || !r.authorized || !r.merits || pending st r

-- Event IDs and submission IDs are separate: a supplement has its own
-- unique message ID and points to an existing exact submission.
def admissible (st : State) (m : Message) : Prop :=
  m.scope = st.scope ∧ m.messageId ∉ st.seen ∧ st.lastTime ≤ m.time ∧
    match m.body with
    | .submission id _ _ => !(st.original.any fun r => r.sub.id == id) = true
    | _ => True
instance (st : State) (m : Message) : Decidable (admissible st m) := by
  unfold admissible
  cases m.body <;> infer_instance

def supplementGate (book : Book) (st : State) (m : Message) (target need : Nat) : Bool :=
  permit book m .supplement && certifiedProcedure book m need &&
    st.original.any (fun r => decide (r.sub.id = target ∧ r.need = need ∧ r.message.scope = m.scope ∧
      r.sub.time ≤ m.time) &&
        RepairJournal.validSupplementFor r.sub ⟨target,.supplement,m.time⟩)

def recordPhysical (st : State) (m : Message) : State :=
  {st with seen := m.messageId::st.seen, lastTime := m.time, physical := m::st.physical}

def bodyStep (book : Book) (st : State) (m : Message) : State :=
  let base := recordPhysical st m
  match m.body with
  | .prerequisite need =>
      if permit book m .prerequisite && certifiedProcedure book m need then
        {base with proc := RepairJournal.step st.proc ⟨need,.prerequisite,m.time⟩}
      else base
  | .submission id need win =>
      let sub : RepairJournal.Event := ⟨id,.submission need win,m.time⟩
      let origin : Original := ⟨m,sub,need,permit book m .submit,meritOK book m.scope id⟩
      { base with original := origin::st.original, proc := RepairJournal.step st.proc sub }
  | .supplement target need =>
      if supplementGate book st m target need then
        {base with proc := RepairJournal.step st.proc ⟨target,.supplement,m.time⟩}
      else base

def step (book : Book) (st : State) (m : Message) : Option State :=
  if admissible st m then some (bodyStep book st m) else none

def run (book : Book) (st : State) : List Message → Option State
  | [] => some st
  | m::ms => do
      let next ← step book st m
      run book next ms

theorem permit_exact (book : Book) (m : Message) (k : Kind) :
    permit book m k = true ↔ ∃ s ∈ book.permits,
      s.scope = m.scope ∧ s.actor = m.actor ∧ s.kind = k ∧ s.start ≤ m.time ∧ m.time ≤ s.expiry := by
  simp [permit,List.any_eq_true]

theorem supplement_gate_exact (book : Book) (st : State) (m : Message) (target need : Nat) :
    supplementGate book st m target need = true ↔
    permit book m .supplement = true ∧ certifiedProcedure book m need = true ∧
      ∃ r ∈ st.original, r.sub.id = target ∧ r.need = need ∧ r.message.scope = m.scope ∧
      r.sub.time ≤ m.time ∧ RepairJournal.validSupplementFor r.sub ⟨target,.supplement,m.time⟩ = true := by
  simp [supplementGate,List.any_eq_true,and_assoc]

theorem rejects_bad_identity_or_clock (book : Book) (st : State) (m : Message)
    (h : m.scope ≠ st.scope ∨ m.messageId ∈ st.seen ∨ m.time < st.lastTime) :
    step book st m = none := by
  have hn : ¬ admissible st m := by
    intro ha
    rcases h with h|h|h
    · exact h ha.1
    · exact ha.2.1 h
    · exact (Nat.not_le_of_gt h) ha.2.2.1
  simp [step,hn]

theorem accepted_message_is_physical (book : Book) (st out : State) (m : Message)
    (h : step book st m = some out) :
    out.physical = m::st.physical ∧ out.seen = m.messageId::st.seen ∧ out.lastTime = m.time := by
  unfold step at h
  split at h
  · cases h
    cases hm : m.body
    · simp [bodyStep,hm,recordPhysical]; split <;> simp
    · simp [bodyStep,hm,recordPhysical]
    · simp [bodyStep,hm,recordPhysical]; split <;> simp
  · contradiction

theorem original_retained_step (book : Book) (st out : State) (m : Message)
    (r : Original) (hr : r ∈ st.original) (h : step book st m = some out) :
    r ∈ out.original := by
  unfold step at h
  split at h
  · cases h
    cases hm : m.body
    · simp [bodyStep,hm,recordPhysical]; split <;> exact hr
    · simp [bodyStep,hm,recordPhysical,hr]
    · simp [bodyStep,hm,recordPhysical]; split <;> exact hr
  · contradiction

theorem original_retained_run (book : Book) (st out : State) (ms : List Message)
    (r : Original) (hr : r ∈ st.original) (h : run book st ms = some out) :
    r ∈ out.original := by
  induction ms generalizing st with
  | nil => simp [run] at h; subst out; exact hr
  | cons m ms ih =>
      cases hv : step book st m with
      | none => simp [run,hv] at h
      | some mid =>
          have hrest : run book mid ms = some out := by simpa [run,hv] using h
          exact ih _ (original_retained_step _ _ _ _ _ hr hv) hrest

theorem effective_exact (st : State) (r : Original) :
    effective st r = true ↔ r ∈ st.original ∧ r.authorized = true ∧
      r.merits = true ∧ r.sub ∉ st.proc.pending := by
  simp [effective,pending,and_assoc]

theorem nonphysical_cannot_be_effective (st : State) (r : Original)
    (h : r ∉ st.original) : effective st r = false := by simp [effective,h]

theorem physical_retained_step (book : Book) (st out : State) (m prior : Message)
    (hp : prior ∈ st.physical) (h : step book st m = some out) :
    prior ∈ out.physical := by
  rw [(accepted_message_is_physical _ _ _ _ h).1]
  exact List.mem_cons_of_mem _ hp

theorem submission_id_reuse_rejected (book : Book) (st : State) (m : Message)
    (id need win : Nat) (hb : m.body = .submission id need win)
    (h : ∃ r ∈ st.original, r.sub.id = id) :
    step book st m = none := by
  have hn : ¬ admissible st m := by
    intro ha
    have hex : (st.original.any fun r => r.sub.id == id) = true := by simpa [List.any_eq_true] using h
    simp [admissible,hb,hex] at ha
  simp [step,hn]

theorem authority_merits_frozen (st : State) (r : Original)
    (h : r.authorized = false ∨ r.merits = false) :
    effective st r = false ∧ warns st r = true := by
  rcases h with h|h <;> simp [effective,warns,h]

theorem no_later_repair_launders_original_defect (book : Book) (st out : State)
    (ms : List Message) (r : Original) (hr : r ∈ st.original)
    (hdef : r.authorized = false ∨ r.merits = false)
    (h : run book st ms = some out) :
    r ∈ out.original ∧ effective out r = false ∧ warns out r = true :=
  ⟨original_retained_run _ _ _ _ _ hr h,(authority_merits_frozen _ _ hdef).1,(authority_merits_frozen _ _ hdef).2⟩

theorem valid_supplement_only_cures_procedure (book : Book) (st : State)
    (m : Message) (target need : Nat) (hb : m.body = .supplement target need)
    (hg : supplementGate book st m target need = true) :
    (bodyStep book st m).original = st.original ∧
      (bodyStep book st m).proc.pending = RepairJournal.pendingAfter ⟨target,.supplement,m.time⟩ st.proc.pending := by
  simp [bodyStep,hb,hg,recordPhysical,RepairJournal.step]

theorem exact_pending_after_scoped_supplement (book : Book) (st : State)
    (m : Message) (target need : Nat) (hb : m.body = .supplement target need)
    (hg : supplementGate book st m target need = true) (p : RepairJournal.Event) :
    p ∈ (bodyStep book st m).proc.pending ↔
      p ∈ st.proc.pending ∧ RepairJournal.validSupplementFor p ⟨target,.supplement,m.time⟩ = false := by
  rw [(valid_supplement_only_cures_procedure _ _ _ _ _ hb hg).2]
  exact RepairJournal.mem_pendingAfter _ _ _

theorem unauthorized_or_unproved_supplement_no_cure (book : Book) (st : State)
    (m : Message) (target need : Nat) (hb : m.body = .supplement target need)
    (h : permit book m .supplement = false ∨ certifiedProcedure book m need = false) :
    (bodyStep book st m).proc.pending = st.proc.pending := by
  rcases h with h|h <;> simp [bodyStep,hb,supplementGate,h,recordPhysical]

def demoScope : Scope := ⟨1,2,1⟩
def demoBook (auth : Bool) (merits : Bool) : Book :=
  ⟨(if auth then [⟨demoScope,7,.submit,0,5⟩] else []) ++
    [⟨demoScope,7,.supplement,0,5⟩],
   [⟨demoScope,102,7,9⟩],
   if merits then [⟨demoScope,10,1⟩] else [],fun _ => [1]⟩
def init : State := ⟨demoScope,[],0,[],[],RepairJournal.initialState⟩
def sub : Message := ⟨101,demoScope,7,2,.submission 10 9 3⟩
def sup : Message := ⟨102,demoScope,7,3,.supplement 10 9⟩
def invTimeSup : Message := {sup with time := 1}
def dupSubmit : Message := {sub with messageId := 103, time := 3}

def evaluateDemo (book : Book) : Option (Bool × Bool × Nat) :=
  (run book init [sub,sup]).bind fun s =>
    s.original.head?.map fun r => (effective s r,warns s r,s.proc.pending.length)

theorem good_procedure_cure_and_substantive_failures :
    evaluateDemo (demoBook true true) = some (true,false,0) ∧
    evaluateDemo (demoBook false true) = some (false,true,0) ∧
    evaluateDemo (demoBook true false) = some (false,true,0) := by decide

theorem repeat_and_reverse_time_rejected :
    (run (demoBook true true) init [sub,invTimeSup]).isNone = true ∧
    (run (demoBook true true) init [sub,dupSubmit]).isNone = true ∧
    (run (demoBook true true) init [sub,sup,sup]).isNone = true := by decide

end AuthorizedRepair
