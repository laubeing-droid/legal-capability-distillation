import VersionedSharing

namespace TraceShareComposition
open VersionedSharing

structure Action where
  actor : Nat
  op : Nat
  parameters : List Nat
  authVersion : Nat
  deriving DecidableEq

structure Reply where
  issuer : Nat
  version : Nat
  payload : Nat
  deriving DecidableEq

abbrev Event := Action × Reply
abbrev History := List Event

structure Terminal where
  observation : List Nat
  issuer : Nat
  evidence : List Nat
  deriving DecidableEq

structure Program where
  block : History → List Row
  input : History → Nat → Nat
  opEval : Nat → Nat → List Nat → Nat
  choose : History → List Nat → Option Action
  finish : History → List Nat → Terminal
  receives : History → Action → Reply → Prop

def originalValues (p : Program) (h : History) : List Nat :=
  (List.range (p.block h).length).map
    (runRows (p.input h) p.opEval 0 zeroEnv (p.block h))

def sharedValues (p : Program) (h : History) : Option (List Nat) :=
  (build (p.block h)).map (fun st =>
    (List.range (p.block h).length).map (fun i =>
      runRows (p.input h) p.opEval 0 zeroEnv st.rows (nthD st.oldToNew i)))

/-- Map over actual old row indices, not merely chosen outputs. The old
compiled table theorem is used verbatim, without rebuilding it. -/
theorem block_readout_exact (p : Program) (h : History) (st : BuildState)
    (hv : ValidFrom 0 (p.block h)) (hb : build (p.block h) = some st) :
    sharedValues p h = some (originalValues p h) := by
  simp only [sharedValues,hb,Option.map_some,originalValues]
  apply congrArg some
  apply map_congr_pointwise
  intro i hi
  exact build_value_preserved (p.input h) p.opEval hv hb i (List.mem_range.mp hi)

theorem build_exists (table : List Row) (hv : ValidFrom 0 table) :
    ∃ st, build table = some st := by
  let inp : Nat → Nat := fun _ => 0
  let opEval : Nat → Nat → List Nat → Nat := fun _ _ _ => 0
  have hinit : Inv inp opEval 0 zeroEnv zeroEnv emptyState := by
    refine ⟨rfl,rfl,rfl,?_,?_,?_,?_,?_,rfl⟩
    · intro j hj
      change j < 0 at hj
      exact absurd hj (Nat.not_lt_zero j)
    · intro j hj
      change j < 0 at hj
      exact absurd hj (Nat.not_lt_zero j)
    · intro i hi
      change i < 0 at hi
      exact absurd hi (Nat.not_lt_zero i)
    · intro i hi
      change i < 0 at hi
      exact absurd hi (Nat.not_lt_zero i)
    · intro j hj
      change j < 0 at hj
      exact absurd hj (Nat.not_lt_zero j)
  obtain ⟨st,_,hb,_⟩ := buildAux_spec inp opEval table emptyState 0 zeroEnv zeroEnv hinit hv
  exact ⟨st,hb⟩

theorem valid_block_readout (p : Program) (h : History) (hv : ValidFrom 0 (p.block h)) :
    sharedValues p h = some (originalValues p h) := by
  obtain ⟨st,hb⟩ := build_exists _ hv
  exact block_readout_exact p h st hv hb

abbrev Readout := History → Option (List Nat)

def original (p : Program) : Readout := fun h => some (originalValues p h)
def optimized (p : Program) : Readout := sharedValues p

theorem readout_same (p : Program) (hv : ∀ h, ValidFrom 0 (p.block h)) :
    optimized p = original p := funext (fun h => valid_block_readout p h (hv h))

/-- The next actual operation (actor, parameters, credential version) is chosen
using the preserved readout and exactly the same already-observed history. -/
def next (p : Program) (obs : Readout) (h : History) : Option Action :=
  (obs h).bind (p.choose h)

/-- One labeled transition checks that the observed external reply belongs
to the common external transition relation, and appends it, rather than
caching or predicting it. -/
def Allowed (p : Program) (obs : Readout) (h : History) (e : Event) : Prop :=
  next p obs h = some e.1 ∧ p.receives h e.1 e.2

/-- Every finite candidate external prefix is accepted iff each successive
actual operation matches and each reply is admitted at the immediately preceding history. -/
def Prefix (p : Program) (obs : Readout) : History → List Event → Prop
  | _,[] => True
  | h,e::es => Allowed p obs h e ∧ Prefix p obs (h++[e]) es

def TerminalAt (p : Program) (obs : Readout) (h : History) (t : Terminal) : Prop :=
  ∃ v, obs h = some v ∧ p.choose h v=none ∧ t=p.finish h v

def Completed (p : Program) (obs : Readout) (h : History) (es : List Event) (t : Terminal) : Prop :=
  Prefix p obs h es ∧ TerminalAt p obs (h++es) t

theorem next_same (p : Program) (hv : ∀ h, ValidFrom 0 (p.block h)) (h : History) :
    next p (optimized p) h = next p (original p) h := by
  rw [readout_same p hv]

theorem allowed_same (p : Program) (hv : ∀ h, ValidFrom 0 (p.block h)) (h : History) (e : Event) :
    Allowed p (optimized p) h e ↔ Allowed p (original p) h e := by rw [readout_same p hv]

theorem prefix_same (p : Program) (hv : ∀ h, ValidFrom 0 (p.block h)) (h : History) (es : List Event) :
    Prefix p (optimized p) h es ↔ Prefix p (original p) h es := by rw [readout_same p hv]

theorem terminal_same (p : Program) (hv : ∀ h, ValidFrom 0 (p.block h)) (h : History) (t : Terminal) :
    TerminalAt p (optimized p) h t ↔ TerminalAt p (original p) h t := by rw [readout_same p hv]

theorem complete_trace_same (p : Program) (hv : ∀ h, ValidFrom 0 (p.block h)) (h : History)
    (es : List Event) (t : Terminal) :
    Completed p (optimized p) h es t ↔ Completed p (original p) h es t := by rw [readout_same p hv]

/-- A trace-equivalent optimized complete execution has the same terminal
observation, issuer, and evidence list, not just an equal numerical value. -/
theorem terminal_payload_determined (p : Program) (hv : ∀ h, ValidFrom 0 (p.block h))
    (h : History) (t u : Terminal)
    (ht : TerminalAt p (optimized p) h t) (hu : TerminalAt p (original p) h u) :
    t=u := by
  obtain ⟨v,hv',_,he⟩ := (terminal_same p hv h t).mp ht
  obtain ⟨w,hw,_,hf⟩ := hu
  have hval : v=w := by
    rw [hv'] at hw
    exact Option.some.inj hw
  rw [he,hf,hval]

/-- A state-changing non-pure action cannot be silently replaced by its
earlier result: a two-read counterexample. -/
def counterRead (counter : Nat) : Nat × Nat := (counter+1,counter+1)
theorem cached_reply_not_equal :
    let first := counterRead 0
    let second := counterRead first.2
    (first.1,second.1,second.2) ≠ (first.1,first.1,first.2) := by decide

end TraceShareComposition
