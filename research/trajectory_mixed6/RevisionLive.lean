import Std
namespace RevisionLive

abbrev Key := Nat × Nat

inductive Kind where
  | definition | condition | exception | explanation | replacement
  deriving DecidableEq, BEq, Repr

structure Span where
  first : Nat
  last : Nat
  deriving DecidableEq, BEq, Repr

def active (t : Nat) (s : Span) : Bool := decide (s.first≤t ∧ t<s.last)

structure Node where
  key : Key
  span : Span
  expectsException : Bool
  deriving DecidableEq, BEq, Repr

structure Edge where
  src : Key
  dst : Key
  kind : Kind
  span : Span
  deriving DecidableEq, BEq, Repr

def registered (ns : List Node) (k : Key) : Bool :=
  ns.any (fun n=>n.key==k)

def live (ns : List Node) (t : Nat) (k : Key) : Bool :=
  ns.any (fun n=>n.key==k && active t n.span)

def liveEdge (ns : List Node) (t : Nat) (e : Edge) : Bool :=
  live ns t e.src && active t e.span && live ns t e.dst

def Registered (ns : List Node) (k : Key) : Prop := ∃ n∈ns,n.key=k
def Live (ns : List Node) (t : Nat) (k : Key) : Prop :=
  ∃ n∈ns,n.key=k ∧ n.span.first≤t ∧ t<n.span.last

theorem active_iff (t : Nat) (s : Span) :
    active t s=true ↔ s.first≤t∧t<s.last := by simp [active]
theorem registered_iff (ns : List Node) (k : Key) :
    registered ns k=true ↔ Registered ns k := by
  simp [registered,Registered,List.any_eq_true]
theorem live_iff (ns : List Node) (t : Nat) (k : Key) :
    live ns t k=true ↔ Live ns t k := by
  simp [live,Live,List.any_eq_true,active_iff,and_assoc]
theorem live_registered (ns : List Node) (t : Nat) (k : Key) :
    Live ns t k → Registered ns k := by
  rintro ⟨n,hn,hk,_,_⟩
  exact ⟨n,hn,hk⟩
theorem live_edge_exact (ns : List Node) (t : Nat) (e : Edge) :
    liveEdge ns t e=true ↔ Live ns t e.src ∧ e.span.first≤t ∧ t<e.span.last ∧ Live ns t e.dst := by
  simp [liveEdge,live_iff,active_iff,and_assoc]

inductive Fault where
  | missingTarget | inactiveTarget | replacementOldStatus
  deriving DecidableEq, BEq, Repr

/-- A replacement pointing to an obsolete version is status, not error. -/
def diagnose (ns : List Node) (t : Nat) (e : Edge) : Option Fault :=
  if live ns t e.src && active t e.span then
    if registered ns e.dst then
      if live ns t e.dst then none
      else if decide (e.kind=Kind.replacement) then some .replacementOldStatus else some .inactiveTarget
    else some .missingTarget
  else none

def activeSource (ns : List Node) (t : Nat) (e : Edge) : Prop :=
  Live ns t e.src ∧ e.span.first≤t ∧ t<e.span.last

theorem missing_exact (ns : List Node) (t : Nat) (e : Edge) :
    diagnose ns t e=some .missingTarget ↔ activeSource ns t e ∧ ¬Registered ns e.dst := by
  simp only [diagnose,activeSource]
  cases he : live ns t e.src <;> cases ht : active t e.span <;>
    cases hr : registered ns e.dst <;> cases hl : live ns t e.dst <;> cases hk : e.kind <;>
    simp [he,ht,hr,hl,hk,←live_iff,←registered_iff,←active_iff]

theorem inactive_exact (ns : List Node) (t : Nat) (e : Edge) :
    diagnose ns t e=some .inactiveTarget ↔ activeSource ns t e ∧ Registered ns e.dst ∧
      ¬Live ns t e.dst ∧ e.kind≠.replacement := by
  have hsource : ((live ns t e.src && active t e.span)=true) ↔ activeSource ns t e := by
    simp [activeSource,live_iff,active_iff]
  rw [←hsource,←registered_iff,←live_iff]
  unfold diagnose
  cases he : live ns t e.src && active t e.span <;>
    cases hr : registered ns e.dst <;> cases hl : live ns t e.dst <;> cases hk : e.kind <;>
    simp [he,hr,hl,hk]

theorem replacement_old_exact (ns : List Node) (t : Nat) (e : Edge) :
    diagnose ns t e=some .replacementOldStatus ↔ activeSource ns t e ∧ Registered ns e.dst ∧
      ¬Live ns t e.dst ∧ e.kind=.replacement := by
  have hsource : ((live ns t e.src && active t e.span)=true) ↔ activeSource ns t e := by
    simp [activeSource,live_iff,active_iff]
  rw [←hsource,←registered_iff,←live_iff]
  unfold diagnose
  cases he : live ns t e.src && active t e.span <;>
    cases hr : registered ns e.dst <;> cases hl : live ns t e.dst <;> cases hk : e.kind <;>
    simp [he,hr,hl,hk]

def reports (ns : List Node) (es : List Edge) (t : Nat) : List (Edge×Fault) :=
  es.filterMap (fun e => (diagnose ns t e).map (fun f=>(e,f)))

theorem reports_exact (ns : List Node) (es : List Edge) (t : Nat) (e : Edge) (f : Fault) :
    (e,f)∈reports ns es t ↔ e∈es ∧ diagnose ns t e=some f := by
  unfold reports
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a,ha,h⟩
    cases hf : diagnose ns t a with
    | none => simp [hf] at h
    | some fa => simp [hf] at h; obtain ⟨rfl,rfl⟩ := h; exact ⟨ha,hf⟩
  · rintro ⟨he,h⟩
    exact ⟨e,he,by simp [h]⟩

def incomingException (ns : List Node) (es : List Edge) (t : Nat) (k : Key) : Bool :=
  es.any (fun e=>e.dst==k && decide (e.kind=Kind.exception) && liveEdge ns t e)

def suspect (ns : List Node) (es : List Edge) (t : Nat) (n : Node) : Bool :=
  active t n.span && n.expectsException && !(incomingException ns es t n.key)

def IncomingException (ns : List Node) (es : List Edge) (t : Nat) (k : Key) : Prop :=
  ∃ e∈es,e.dst=k∧e.kind=.exception∧Live ns t e.src ∧
    e.span.first≤t∧t<e.span.last∧Live ns t e.dst

theorem incoming_exact (ns : List Node) (es : List Edge) (t : Nat) (k : Key) :
    incomingException ns es t k=true ↔ IncomingException ns es t k := by
  simp [incomingException,IncomingException,List.any_eq_true,live_edge_exact,and_assoc]

def suspects (ns : List Node) (es : List Edge) (t : Nat) : List Node :=
  ns.filter (suspect ns es t)

theorem suspect_exact (ns : List Node) (es : List Edge) (t : Nat) (n : Node) :
    n∈suspects ns es t ↔ n∈ns ∧ n.span.first≤t ∧ t<n.span.last ∧
      n.expectsException=true ∧ ¬IncomingException ns es t n.key := by
  simp [suspects,suspect,active_iff,←incoming_exact,and_assoc]

def edgeGraph (ns : List Node) (es : List Edge) (t : Nat) (kinds : List Kind) (x y : Key) : Bool :=
  es.any (fun e=>e.src==x && e.dst==y && (kinds.any (fun k=>decide (k=e.kind))) && liveEdge ns t e)

theorem edgeGraph_exact (ns : List Node) (es : List Edge) (t : Nat) (kinds : List Kind) (x y : Key) :
    edgeGraph ns es t kinds x y=true ↔
      ∃ e∈es,e.src=x ∧ e.dst=y ∧ e.kind∈kinds ∧ Live ns t e.src ∧
        e.span.first≤t ∧ t<e.span.last ∧ Live ns t e.dst := by
  simp [edgeGraph,List.any_eq_true,live_edge_exact,and_assoc]

def oldNode : Node := ⟨(1,1),⟨0,1⟩,false⟩
def newNode : Node := ⟨(1,2),⟨1,3⟩,true⟩
def sourceNode : Node := ⟨(2,1),⟨0,3⟩,false⟩
def sameVersionRef : Edge := ⟨sourceNode.key,oldNode.key,.condition,⟨0,3⟩⟩
def replacementRef : Edge := ⟨newNode.key,oldNode.key,.replacement,⟨1,3⟩⟩

theorem version_example :
    diagnose [newNode,sourceNode] 1 sameVersionRef=some .missingTarget ∧
    diagnose [oldNode,newNode,sourceNode] 1 sameVersionRef=some .inactiveTarget ∧
    diagnose [oldNode,newNode,sourceNode] 1 replacementRef=some .replacementOldStatus := by decide

theorem old_source_inactive :
    diagnose [oldNode,newNode] 1 ⟨oldNode.key,(5,1),.definition,⟨0,3⟩⟩=none := by decide

theorem boundary_example : active 0 oldNode.span=true ∧ active 1 oldNode.span=false := by decide

theorem exception_suspect_example :
    suspects [oldNode,newNode,sourceNode] [] 1=[newNode] ∧
    suspects [oldNode,newNode,sourceNode]
      [⟨oldNode.key,newNode.key,.exception,⟨0,3⟩⟩] 1=[newNode] ∧
    suspects [oldNode,newNode,sourceNode]
      [⟨sourceNode.key,newNode.key,.exception,⟨0,3⟩⟩] 1=[] := by decide

end RevisionLive
