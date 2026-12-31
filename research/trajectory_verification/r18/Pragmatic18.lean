import Protocol11

namespace Pragmatic18

-- One instance of a recorded proposal. The key binds the operation,
-- object, version and payload. Authority epoch is fixed across one trace.
structure Binding where
  dialogue : Nat
  principal : Nat
  speaker : Nat
  key : Protocol11.Key
  epoch : Nat
  deriving DecidableEq

structure Window where
  bound : Binding
  start : Nat
  stop : Nat

inductive Tag where
  | proposal | assent | dissent | withdraw | conditional | ambiguous | unknown | note
  deriving DecidableEq

structure Turn where
  who : Binding
  time : Nat
  signed : Bool
  authorized : Bool
  tag : Tag
  deriving DecidableEq

inductive Stage where
  | initial | waiting | agreed | declined | withdrawn | qualified | clarify | unparsed | invalid
  deriving DecidableEq

-- For one fixed window, the control has at most 9 * (stop+1) states.
-- Raw input fields need not come from a finite language.
structure Control (w : Window) where
  stage : Stage
  next : Fin (w.stop+1)

def enabled : Stage → Bool
  | .initial | .waiting | .agreed => true
  | _ => false

def advance (s : Stage) : Tag → Stage
  | .proposal => if s = .initial then .waiting else .invalid
  | .assent => if s = .waiting then .agreed else .invalid
  | .dissent => .declined
  | .withdraw => .withdrawn
  | .conditional => .qualified
  | .ambiguous => .clarify
  | .unknown => .unparsed
  | .note => s

-- No renewed consent in the same instance after a terminal hold.
-- An authenticated withdrawal need not confer permission to send.
def step (w : Window) (s : Control w) (e : Turn) : Control w :=
  if enabled s.stage then
    if h : e.time < w.stop ∧ w.start ≤ e.time ∧ s.next.val ≤ e.time ∧
        e.who = w.bound ∧ e.signed = true ∧ (e.authorized = true ∨ e.tag = .withdraw) then
      ⟨advance s.stage e.tag, ⟨e.time+1,Nat.succ_lt_succ h.1⟩⟩
    else ⟨.invalid,s.next⟩
  else s

def run (w : Window) (xs : List Turn) : Control w :=
  xs.foldl (step w) ⟨.initial,0⟩

def token : Tag → List Tag
  | .note => []
  | t => [t]

def marks : Stage → List Tag
  | .agreed => [.proposal,.assent]
  | .waiting => [.proposal]
  | _ => []

def benign (t : Tag) := t = .note ∨ t = .proposal ∨ t = .assent

def boundTurn (w : Window) (e : Turn) :=
  e.who = w.bound ∧ e.signed = true ∧ e.authorized = true ∧
    w.start ≤ e.time ∧ e.time < w.stop ∧ benign e.tag

def increasing (x y : Turn) := x.time < y.time

private theorem markStep (q : Stage) (t : Tag)
    (old : enabled q = true) (live : enabled (advance q t) = true) :
    benign t ∧ marks (advance q t) = marks q ++ token t := by
  cases q <;> cases t <;> simp [enabled,advance] at old live <;> unfold benign <;> decide

private def valid (w : Window) (s : Control w) (xs : List Turn) :=
  enabled s.stage = true →
    xs.Pairwise increasing ∧ xs.flatMap (fun e => token e.tag) = marks s.stage ∧
      ∀ e ∈ xs, boundTurn w e ∧ e.time < s.next.val

private theorem one (w : Window) (s : Control w) (xs : List Turn) (prior : valid w s xs)
    (y : Turn) : valid w (step w s y) (xs ++ [y]) := by
  unfold valid step
  split
  · rename_i old
    split
    · rename_i guard
      intro good
      obtain ⟨ordered,seen,early⟩ := prior old
      obtain ⟨safe,marksEq⟩ := markStep _ _ old good
      obtain ⟨hi,lo,later,eq,auth,permission⟩ := guard
      have yes : y.authorized = true := by unfold benign at safe; grind
      refine ⟨List.pairwise_append.mpr ⟨ordered,by simp,?_⟩,?_,?_⟩
      · intro x m z h
        rw [List.mem_singleton.mp h]
        exact Nat.lt_of_lt_of_le (early x m).2 later
      · simp [seen,marksEq]
      · intro e he
        rcases List.mem_append.mp he with a|a
        · exact ⟨(early _ a).1,Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (early _ a).2 later)⟩
        · rw [List.mem_singleton.mp a]
          exact ⟨⟨eq,auth,yes,lo,hi,safe⟩,Nat.lt_succ_self _⟩
    · simp [enabled]
  · rename_i bad
    exact fun h => False.elim (bad h)

private theorem allSteps (w : Window) (xs : List Turn) : valid w (run w xs) xs := by
  have h : ∀ (ys pre : List Turn) (s : Control w), valid w s pre →
      valid w (ys.foldl (step w) s) (pre ++ ys) := by
    intro ys
    induction ys with
    | nil => simp
    | cons y ys ih =>
      intro pre s v
      simpa using ih (pre ++ [y]) (step w s y) (one w s pre v y)
  exact h xs [] ⟨.initial,0⟩ (by simp [valid,marks])

theorem provenance (w : Window) (xs : List Turn) (ok : (run w xs).stage = .agreed) :
    xs.Pairwise increasing ∧ xs.flatMap (fun e => token e.tag) = [.proposal,.assent] ∧
    ∀ e ∈ xs, boundTurn w e ∧ e.time < (run w xs).next.val := by
  obtain ⟨a,b,c⟩ := allSteps w xs (by rw [ok]; rfl)
  exact ⟨a,by rw [b,ok]; rfl,c⟩

-- This socket consumes an independent current snapshot, not a language
-- classifier's confidence. A dispatch attempt has no receipt semantics.
structure Check where
  bound : Binding
  now : Nat
  current : Bool
  grant : Protocol11.Grant

def send (w : Window) (xs : List Turn) (c : Check) (s : Protocol11.Service)
    (x : Protocol11.State) : Protocol11.State :=
  let ctl := run w xs
  if ctl.stage = .agreed ∧ ctl.next.val ≤ c.now+1 ∧ c.now < w.stop ∧ w.start ≤ c.now ∧
      c.bound = w.bound ∧ c.current = true then
    Protocol11.submit s w.bound.key w.bound.epoch 0 x c.grant
  else x

theorem conditions (w : Window) (xs : List Turn) (c : Check) (s : Protocol11.Service)
    (x : Protocol11.State) (ok : send w xs c s x ≠ x) :
    c.bound = w.bound ∧ c.current = true ∧ c.grant.key = w.bound.key ∧
    c.grant.valid = true ∧ c.grant.epoch = w.bound.epoch ∧ x.q = .draft ∧
    w.start ≤ c.now ∧ c.now < w.stop ∧ xs.Pairwise increasing ∧
    xs.flatMap (fun e => token e.tag) = [.proposal,.assent] ∧
    ∀ e ∈ xs, boundTurn w e ∧ e.time ≤ c.now := by
  simp only [send] at ok
  split at ok
  · rename_i guard
    obtain ⟨agreed,latest,hi,lo,eq,current⟩ := guard
    obtain ⟨key,yes,epoch,draft⟩ := Protocol11.liveGrant _ _ _ _ _ _ ok
    obtain ⟨ordered,seen,validTurns⟩ := provenance w xs agreed
    refine ⟨eq,current,key,yes,epoch,draft,lo,hi,ordered,seen,?_⟩
    intro e he
    have a := validTurns _ he
    exact ⟨a.1,Nat.le_of_lt_succ (Nat.lt_of_lt_of_le a.2 latest)⟩
  · contradiction

theorem halt (w : Window) (xs ys : List Turn) (e : Turn) (c : Check)
    (s : Protocol11.Service) (x : Protocol11.State)
    (problem : ¬boundTurn w e) :
    send w (xs ++ e::ys) c s x = x := by
  apply Classical.byContradiction
  intro bad
  have h := conditions w _ c s x bad
  exact problem (h.2.2.2.2.2.2.2.2.2.2 e (by simp)).1

theorem cannotReopen (w : Window) (xs ys : List Turn) (e : Turn) (c : Check)
    (s : Protocol11.Service) (x : Protocol11.State)
    (hold : e.tag = .withdraw ∨ e.tag = .dissent ∨ e.tag = .conditional ∨
      e.tag = .ambiguous ∨ e.tag = .unknown) :
    send w (xs ++ e::ys) c s x = x := by
  apply halt
  unfold boundTurn benign
  grind


def index : Stage → Fin 9
  | .initial => 0
  | .waiting => 1
  | .agreed => 2
  | .declined => 3
  | .withdrawn => 4
  | .qualified => 5
  | .clarify => 6
  | .unparsed => 7
  | .invalid => 8

def encode {w : Window} (s : Control w) : Fin 9 × Fin (w.stop+1) := (index s.stage,s.next)

theorem bounded {w : Window} (s t : Control w) (eq : encode s = encode t) : s = t := by
  have inject (a b : Stage) : index a = index b → a = b := by
    cases a <;> cases b <;> decide
  have a := inject s.stage t.stage (congrArg Prod.fst eq)
  have b : s.next = t.next := congrArg Prod.snd eq
  cases s
  cases t
  simp_all

-- Sticky terminal outcomes are about the same instance, not an
-- automatic denial of a new, separately authenticated request.
theorem sealedTrace (w : Window) (xs ys : List Turn)
    (closed : enabled (run w xs).stage = false) :
    run w (xs ++ ys) = run w xs := by
  have stable (z : Control w) (e : enabled z.stage = false) :
      ys.foldl (step w) z = z := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      have fix : step w z y = z := by simp [step,e]
      rw [List.foldl_cons,fix]
      exact ih
  unfold run
  rw [List.foldl_append]
  exact stable _ closed

-- A nonvacuous family of permitted two-turn submissions.
theorem sentInWindow (w : Window) (a b t : Nat) (lo : w.start ≤ a)
    (lt : a < b) (byNow : b ≤ t) (hi : t < w.stop) (s : Protocol11.Service) :
    let es : List Turn := [⟨w.bound,a,true,true,.proposal⟩, ⟨w.bound,b,true,true,.assent⟩]
    let c : Check := ⟨w.bound,t,true,⟨w.bound.key,w.bound.epoch,true⟩⟩
    (send w es c s {}).q = .sent := by
  have p : a < w.stop := by omega
  have q : b < w.stop := by omega
  have r : w.start ≤ b := by omega
  have u : a+1 ≤ b := by omega
  have v : w.start ≤ t := by omega
  simp [send,run,step,enabled,advance,lo,p,q,r,u,v,hi,byNow,
    Protocol11.submit,Protocol11.step,Protocol11.enabled,Protocol11.act]

private def bind : Binding := ⟨4,12,17,⟨5,3,1,2,9⟩,8⟩
private def exampleWindow : Window := ⟨bind,10,20⟩
private def now : Check := ⟨bind,15,true,⟨bind.key,8,true⟩⟩
private def request : Turn := ⟨bind,10,true,true,.proposal⟩
private def answer (tag : Tag) : Turn := ⟨bind,14,true,true,tag⟩
private def yes := answer .assent
private def assess (t : Tag) := (run exampleWindow [request,answer t]).stage
private def result (es : List Turn) (c : Check) :=
  (send exampleWindow es c .atomic {}).q

theorem moreThanTwo :
    assess .assent = .agreed ∧ assess .dissent = .declined ∧
    assess .conditional = .qualified ∧ assess .ambiguous = .clarify ∧
    assess .unknown = .unparsed ∧ assess .withdraw = .withdrawn ∧
    assess .note = .waiting ∧ assess .proposal = .invalid ∧
    result [request,yes] now = .sent ∧
    ¬Protocol11.reached .accept (result [request,yes] now) := by
  decide +kernel

theorem bindingErrors :
    let bad := fun b => result [request,{yes with who := b}] now
    bad {bind with dialogue := 7} = .draft ∧
    bad {bind with principal := 0} = .draft ∧
    bad {bind with speaker := 4} = .draft ∧
    bad {bind with key := {bind.key with item := 2}} = .draft ∧
    bad {bind with key := {bind.key with payload := 5}} = .draft ∧
    result [request,{yes with signed := false}] now = .draft ∧
    result [request,{yes with authorized := false}] now = .draft ∧
    result [request,yes] {now with current := false} = .draft ∧
    result [request,yes] {now with grant := {now.grant with epoch := 9}} = .draft ∧
    result [request,yes] {now with grant := {now.grant with valid := false}} = .draft := by
  decide +kernel

theorem timeErrors :
    result [request,yes] {now with now := 14} = .sent ∧
    result [request,yes] {now with now := 13} = .draft ∧
    result [request,yes] {now with now := 20} = .draft ∧
    result [{request with time := 9},yes] now = .draft ∧
    result [request,{yes with time := 10}] now = .draft ∧
    result [yes,request] now = .draft ∧
    result [request,yes,yes] now = .draft ∧
    (run exampleWindow [request,yes,⟨bind,15,true,false,.withdraw⟩]).stage = .withdrawn ∧
    result [request,yes,⟨bind,15,true,false,.withdraw⟩] now = .draft := by
  decide +kernel

-- Two semantic situations with indistinguishable input cannot both
-- be decoded without error by the same deterministic classifier.
theorem indistinguishable {A B : Type} (view : A → B) (intent : A → Tag)
    (a b : A) (same : view a = view b) (diff : intent a ≠ intent b) :
    ¬ ∃ decode : B → Tag, ∀ x, decode (view x) = intent x := by
  rintro ⟨decode,ok⟩
  exact diff ((ok a).symm.trans ((congrArg decode same).trans (ok b)))

theorem quotation :
    let shown := fun _ : Bool => "同意"
    let meaning := fun quoted : Bool => if quoted then Tag.note else Tag.assent
    ¬ ∃ decode : String → Tag, ∀ x, decode (shown x) = meaning x := by
  intro shown meaning
  exact indistinguishable shown meaning true false rfl (by decide)

-- The old grant contains no dialogue, principal or speaker.
private def swap : Binding := {bind with principal := 19}
private def moved : Window := {exampleWindow with bound := swap}
private def translated : List Turn := [{request with who := swap},{yes with who := swap}]
private def reused : Check := {now with bound := swap}

theorem borrowed :
    swap.principal ≠ bind.principal ∧ reused.grant = now.grant ∧
    result [request,yes] now = .sent ∧
    (send moved translated reused .atomic {}).q = .sent := by
  exact ⟨by decide,rfl,rfl,rfl⟩

-- An independently authenticated capability binds its scope, interval
-- and earliest withdrawal to one current authority snapshot.
structure Capability where
  owner : Binding
  issued : Nat
  expires : Nat
  revoked : Option Nat
  authentic : Bool

def currentAt (a : Capability) (t : Nat) :=
  decide (a.issued ≤ t ∧ t < a.expires) &&
    match a.revoked with
    | none => true
    | some u => decide (t < u)

def during (a : Capability) (t : Nat) :=
  a.issued ≤ t ∧ t < a.expires ∧ ∀ u, a.revoked = some u → t < u

private theorem interval (a : Capability) (t : Nat) :
    currentAt a t = true ↔ during a t := by
  cases h : a.revoked <;> simp [currentAt,during,h,and_assoc]

def gated (a : Capability) (w : Window) (xs : List Turn) (c : Check)
    (s : Protocol11.Service) (x : Protocol11.State) : Protocol11.State :=
  if a.authentic = true ∧ a.owner = w.bound ∧ currentAt a c.now = true ∧
      xs.all (fun e => decide (a.issued ≤ e.time)) = true then
    send w xs c s x
  else x

theorem stronger (a : Capability) (w : Window) (xs : List Turn) (c : Check)
    (s : Protocol11.Service) (x : Protocol11.State) (ok : gated a w xs c s x ≠ x) :
    send w xs c s x ≠ x ∧ a.authentic = true ∧ a.owner = w.bound ∧ c.bound = a.owner ∧
    c.grant.key = a.owner.key ∧ c.grant.epoch = a.owner.epoch ∧ c.grant.valid = true ∧
    c.current = true ∧ during a c.now ∧
    ∀ e ∈ xs, e.who = a.owner ∧ during a e.time ∧ e.time ≤ c.now := by
  unfold gated at ok
  split at ok
  · rename_i guard
    obtain ⟨att,eq,clock,starts⟩ := guard
    obtain ⟨owner,current,key,yes,epoch,_,_,_,_,_,all⟩ := conditions w xs c s x ok
    have d := (interval _ _).mp clock
    refine ⟨ok,att,eq,owner.trans eq.symm,by rw [eq,key],by rw [eq,epoch],yes,current,d,?_⟩
    intro e h
    obtain ⟨valid,before⟩ := all e h
    have first := of_decide_eq_true (List.all_eq_true.mp starts e h)
    refine ⟨valid.1.trans eq.symm,⟨first,Nat.lt_of_le_of_lt before d.2.1,?_⟩,before⟩
    exact fun u hu => Nat.lt_of_le_of_lt before (d.2.2 u hu)
  · contradiction

theorem scopeMismatch (a : Capability) (w : Window) (xs : List Turn) (c : Check)
    (s : Protocol11.Service) (x : Protocol11.State) (diff : a.owner ≠ w.bound) :
    gated a w xs c s x = x := by simp [gated,diff]

theorem withdrawnAt (a : Capability) (w : Window) (xs : List Turn) (c : Check)
    (s : Protocol11.Service) (x : Protocol11.State) (u : Nat)
    (gone : a.revoked = some u) (passed : u ≤ c.now) :
    gated a w xs c s x = x := by
  simp [gated,currentAt,gone,Nat.not_lt.mpr passed]

private def actual : Capability := ⟨bind,10,18,none,true⟩

theorem crossScope :
    let good := fun a => (gated a exampleWindow [request,yes] now .atomic {}).q
    good actual = .sent ∧
    (gated actual moved translated reused .atomic {}).q = .draft ∧
    good {actual with owner := {bind with dialogue := 7}} = .draft ∧
    good {actual with owner := {bind with speaker := 5}} = .draft ∧
    good {actual with owner := {bind with epoch := 7}} = .draft ∧
    good {actual with issued := 11} = .draft ∧
    good {actual with expires := 15} = .draft ∧
    good {actual with revoked := some 15} = .draft ∧
    good {actual with revoked := some 16} = .sent ∧
    good {actual with authentic := false} = .draft := by
  decide +kernel

end Pragmatic18
