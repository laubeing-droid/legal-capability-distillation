import JointScope

namespace CurrentRead
open SeriesWatch Watch19 ReadSupport

structure Permit where
  epoch : Nat
  clock : Nat
  last : Nat
  slots : List Nat
  facts : List Nat
  deriving DecidableEq

structure Token where
  epoch : Nat
  clock : Nat
  slot : Nat
  rule : Rule
  frame : Frame
  deriving DecidableEq

def Token.bit (r : Token) : Bool := r.frame.value.verdict == 1

inductive Attempt where
  | ok (frame : Frame)
  | stop (log : List Visit) (blocked : Nat)
  deriving DecidableEq

def Attempt.before (v : Visit) : Attempt → Attempt
  | .ok r => .ok (prepend v r)
  | .stop xs k => .stop (v::xs) k

-- The read occurs only inside the authorized arm. No speculative
-- lookup of the next key or of the unchosen subtree.
def walk (allow : List Nat) (s : Env) : Tree → Attempt
  | .leaf value => .ok ⟨value,[]⟩
  | .test i v y n =>
    if i ∈ allow then
      let z := s i
      Attempt.before ⟨i,v,z⟩ (if z = v then walk allow s y else walk allow s n)
    else .stop [] i

def view (d : Domain) (s : Source) (a : Permit) (t k : Nat) : Option Token :=
  if t ≤ a.last ∧ k ∈ d.ids ∧ k ∈ a.slots then
    match s.rules k with
    | none => none
    | some p =>
      match walk a.facts s.facts p.body with
      | .stop .. => none
      | .ok f =>
        if f.value.verdict ≤ 1 then some ⟨a.epoch,a.clock,k,p,f⟩ else none
  else none

private theorem step (allow : List Nat) (z : Visit) (member : z.key ∈ allow)
    (a : Attempt) (x : Frame)
    (ih : ∀ f, a = .ok f ↔ f = x ∧ ∀ i ∈ keys f, i ∈ allow) (f : Frame) :
    Attempt.before z a = .ok f ↔ f = prepend z x ∧ ∀ i ∈ keys f, i ∈ allow := by
  constructor
  · cases a with
    | stop => simp [Attempt.before]
    | ok u =>
      intro h
      obtain ⟨e,permitted⟩ := (ih u).mp rfl
      obtain rfl := Attempt.ok.inj h
      refine ⟨by rw [e],?_⟩
      simpa [keys,prepend,member] using permitted
  · rintro ⟨rfl,h⟩
    have ok := (ih x).mpr ⟨rfl,fun i m => h i (List.mem_cons_of_mem _ m)⟩
    rw [ok]; rfl

theorem passed (allow : List Nat) (s : Env) (p : Tree) (f : Frame) :
    walk allow s p = .ok f ↔ f = record s p ∧ ∀ i ∈ keys f, i ∈ allow := by
  induction p generalizing f with
  | leaf v =>
    simp only [walk,record,Attempt.ok.injEq]
    constructor
    · rintro rfl; exact ⟨rfl,by simp [keys]⟩
    · exact fun h => h.1.symm
  | test i v y n iy ino =>
    by_cases m : i ∈ allow
    · simp only [walk,record,if_pos m]
      split
      · exact step _ _ m _ _ iy f
      · exact step _ _ m _ _ ino f
    · simp only [walk,if_neg m]
      exact iff_of_false (fun h => by contradiction)
        (fun h => m (h.2 i (by rw [h.1]; simp [keys,record,prepend])))

variable {d : Domain} {s : Source} {a : Permit} {t k : Nat} {r : Token}

theorem valid (h : view d s a t k = some r) :
    r.slot = k ∧ r.epoch = a.epoch ∧ r.clock = a.clock ∧ t ≤ a.last ∧
    k ∈ d.ids ∧ k ∈ a.slots ∧ s.rules k = some r.rule ∧
    r.frame = ReadSupport.record s.facts r.rule.body ∧ r.frame.value.verdict ≤ 1 ∧
    ∀ i ∈ ReadSupport.keys r.frame, i ∈ a.facts := by
  unfold view at h
  split at h
  · rename_i gate
    split at h
    · contradiction
    · rename_i p e
      split at h
      · contradiction
      · rename_i f w
        split at h
        · rename_i bit
          obtain rfl := Option.some.inj h
          have z := (passed _ _ _ _).mp w
          exact ⟨rfl,rfl,rfl,gate.1,gate.2.1,gate.2.2,e,z.1,bit,z.2⟩
        · contradiction
  · contradiction


theorem issued :
    view d s a t k = some r ↔
      r.slot = k ∧ r.epoch = a.epoch ∧ r.clock = a.clock ∧ t ≤ a.last ∧
      k ∈ d.ids ∧ k ∈ a.slots ∧ s.rules k = some r.rule ∧
      r.frame = ReadSupport.record s.facts r.rule.body ∧ r.frame.value.verdict ≤ 1 ∧
      ∀ i ∈ ReadSupport.keys r.frame, i ∈ a.facts := by
  refine ⟨valid,?_⟩
  rcases r with ⟨u,v,i,p,f⟩
  simp only
  rintro ⟨rfl,rfl,rfl,time,mem,grant,rule,recorded,bit,permitted⟩
  have h := (passed _ _ _ _).mpr ⟨recorded,permitted⟩
  simp [view,time,mem,grant,rule,h,bit]

-- A second call rechecks every active grant, even on token equality.
-- The time is intentionally outside the token.
theorem again (h : view d s a t k = some r)
    (e : Domain) (u : Source) (b : Permit) (now j : Nat) :
    view e u b now j = some r ↔
      j = k ∧ b.epoch = a.epoch ∧ b.clock = a.clock ∧ now ≤ b.last ∧
      j ∈ e.ids ∧ j ∈ b.slots ∧ u.rules j = some r.rule ∧
      (∀ i ∈ keys r.frame, s.facts i = u.facts i) ∧
      ∀ i ∈ keys r.frame, i ∈ b.facts := by
  obtain ⟨slot,era,clk,_,_,_,_,f,v,_⟩ := valid h
  rw [issued,slot,era,clk,and_iff_right v]
  simp only [f,exactLog,eq_comm (a := k),eq_comm (a := a.epoch),eq_comm (a := a.clock)]

def Attempt.reads : Attempt → List Visit
  | .ok f => f.log
  | .stop xs _ => xs

def Attempt.denied : Attempt → Option Nat
  | .ok _ => none
  | .stop _ i => some i

private theorem beforeReads (z : Visit) (u : Attempt) :
    (Attempt.before z u).reads = z :: u.reads := by cases u <;> rfl

private theorem beforeDenied (z : Visit) (u : Attempt) :
    (Attempt.before z u).denied = u.denied := by cases u <;> rfl

theorem access (allow : List Nat) (s : Env) (p : Tree) :
    let w := walk allow s p
    (∀ z ∈ w.reads, z.key ∈ allow ∧ z.seen = s z.key) ∧
    (∀ i, w.denied = some i → i ∉ allow) := by
  induction p with
  | leaf => simp [walk,Attempt.reads,Attempt.denied]
  | test i v y n iy ino =>
    by_cases m : i ∈ allow
    · simp only [walk,if_pos m,beforeReads,beforeDenied,List.forall_mem_cons]
      split
      · exact ⟨⟨⟨m,trivial⟩,iy.1⟩,iy.2⟩
      · exact ⟨⟨⟨m,trivial⟩,ino.1⟩,ino.2⟩
    · simp [walk,m,Attempt.reads,Attempt.denied]


-- The compared run need only agree on the actually reached questions.
-- A denied tail adds exactly one negative authorization check.
theorem sameAttempt (allow other : List Nat) (s u : Env) (p : Tree) :
    walk allow s p = walk other u p ↔
    (∀ z ∈ (walk allow s p).reads, z.key ∈ other ∧ s z.key = u z.key) ∧
    (∀ i, (walk allow s p).denied = some i → i ∉ other) := by
  constructor
  · intro h
    have a := access allow s p
    have b := access other u p
    rw [← h] at b
    exact ⟨fun z m => ⟨(b.1 z m).1, (a.1 z m).2.symm.trans (b.1 z m).2⟩,b.2⟩
  · induction p with
    | leaf => exact fun _ => rfl
    | test i v y n iy ino =>
      by_cases m : i ∈ allow
      · simp only [walk,if_pos m,beforeReads,beforeDenied,List.forall_mem_cons]
        rintro ⟨⟨⟨k,e⟩,h⟩,g⟩
        rw [if_pos k,← e]
        split
        · rename_i yes
          rw [if_pos yes] at h g
          rw [iy ⟨h,g⟩]
        · rename_i no
          rw [if_neg no] at h g
          rw [ino ⟨h,g⟩]
      · intro h
        have no := h.2 i (by simp [walk,m,Attempt.denied])
        simp [walk,m,no]

theorem hidden (d : Domain) (s u : Source) (a : Permit) (t k : Nat)
    (slots : ∀ j ∈ d.ids, j ∈ a.slots → s.rules j = u.rules j)
    (facts : ∀ i ∈ a.facts, s.facts i = u.facts i) :
    view d s a t k = view d u a t k := by
  unfold view
  split
  · rename_i m
    rw [slots _ m.2.1 m.2.2]
    cases u.rules k with
    | none => rfl
    | some p =>
      have read := access a.facts s.facts p.body
      have h := (sameAttempt a.facts a.facts s.facts u.facts p.body).mpr
        ⟨fun z h => ⟨(read.1 z h).1, facts _ (read.1 z h).1⟩,read.2⟩
      simp only [h]
  · rfl


-- This is a description of the counterfactual full log, not a second
-- read by the evaluator. The blocked value is absent from the attempt.
theorem boundary {allow : List Nat} {env : Env} {p : Tree} {i : Nat}
    (h : (walk allow env p).denied = some i) :
    ∃ z zs, (record env p).log = (walk allow env p).reads ++ z :: zs ∧ z.key = i := by
  induction p with
  | leaf => contradiction
  | test j v y n iy ino =>
    by_cases m : j ∈ allow
    · simp only [walk,if_pos m,record,beforeReads,beforeDenied,prepend,
        List.cons_append,List.cons.injEq,true_and] at h ⊢
      split at h
      · rename_i yes
        simp only [if_pos yes]
        exact iy h
      · rename_i no
        simp only [if_neg no]
        exact ino h
    · simp only [walk,if_neg m,Attempt.denied,Option.some.injEq] at h
      refine ⟨⟨j,v,env j⟩,(if env j = v then record env y else record env n).log,?_,h⟩
      simp [walk,m,Attempt.reads,record,prepend]


theorem stored (h : view d s a t k = some r) (x : Running) (j : AuditTrace.Journal)
    (inv : Inv d x s) (trace : AuditTrace.Correct d s j) :
    x.values k = some (r.rule.version,r.frame.value) ∧
    j.memo k = some ⟨r.rule.version,r.rule.family,r.frame⟩ ∧
    ReadSupport.check s.facts r.frame.value r.rule.body r.frame.log = true := by
  obtain ⟨_,_,_,_,mem,_,eq,f,_,_⟩ := valid h
  rw [inv.2.2.1 k mem,trace.1 k mem,ReadSupport.checked]
  simp [full,compute,eq,f,(ReadSupport.fidelity _ _).1]
  rw [← (ReadSupport.fidelity _ _).1]

def Token.consume (r : Token) (s : Source) (t : Nat) : Token :=
  {r with rule := {r.rule with body := settle t s.facts r.rule.body},
          frame := AuditTrace.age t r.frame}

theorem tickView (h : view d s a t k = some r) :
    view d (residual s t) a t k = some (r.consume s t) ∧
    (r.consume s t).bit = r.bit ∧ (r.consume s t).frame.log = r.frame.log := by
  obtain ⟨slot,era,clk,time,mem,grant,eq,f,v,perm⟩ := valid h
  refine ⟨issued.mpr ⟨slot,era,clk,time,mem,grant,?_,?_,v,perm⟩,rfl,rfl⟩
  · simp [residual,rollover,eq,Token.consume]
  · simp only [residual,Token.consume,AuditTrace.consumed,f]


private def bench : Domain := ⟨[3],by decide,0,0,.atomic,fun _ => none,fun _ => none⟩
private def yes := Tree.leaf ⟨1,[5,8]⟩
private def no := Tree.leaf ⟨0,[]⟩
private def tree := Tree.test 4 none (.test 4 (some 7) no yes) (.test 9 none yes no)
private def src : Source :=
  ⟨fun _ => some ⟨1,4,tree⟩,fun _ => none,0⟩
private def allow : Permit := ⟨7,2,5,[3],[4]⟩
private def fetch (s : Source) (a : Permit) (t : Nat) := view bench s a t 3

theorem dormant :
    9 ∈ refs tree ∧ 9 ∉ allow.facts ∧
    walk allow.facts src.facts tree =
      .ok ⟨⟨1,[5,8]⟩,[⟨4,none,none⟩,⟨4,some 7,none⟩]⟩ ∧
    (fetch src allow 5).map Token.bit = some true ∧
    (fetch (residual src 5) allow 5).map Token.bit = some true ∧
    (fetch (residual src 5) allow 5).map (fun r => r.frame.value.deadlines) = some [8] ∧
    fetch src allow 5 ≠ fetch (residual src 5) allow 5 := by
  decide +kernel

theorem stopped :
    let s := {src with facts := put src.facts 4 (some 0)}
    let u := {s with facts := put s.facts 9 (some 1)}
    Watch19.read s.facts tree = Watch19.read src.facts tree ∧
    Watch19.read s.facts tree ≠ Watch19.read u.facts tree ∧
    walk allow.facts s.facts tree = .stop [⟨4,none,some 0⟩] 9 ∧
    walk allow.facts u.facts tree = .stop [⟨4,none,some 0⟩] 9 ∧
    fetch s allow 5 = none ∧ fetch u allow 5 = none ∧
    (fetch s {allow with facts := [4,9]} 5).map Token.bit = some true ∧
    (fetch u {allow with facts := [4,9]} 5).map Token.bit = some false := by
  decide +kernel

theorem expiry :
    let v := fetch src allow 5
    let many := {src with rules := fun _ => some ⟨1,4,.leaf ⟨2,[]⟩⟩}
    v.isSome = true ∧ v = fetch src allow 1 ∧
    v = fetch src {allow with facts := [9,4],last := 6} 5 ∧
    v ≠ fetch src {allow with epoch := 8} 5 ∧
    v ≠ fetch src {allow with clock := 3} 5 ∧
    fetch src allow 6 = none ∧ fetch src {allow with facts := []} 5 = none ∧
    fetch src {allow with slots := []} 5 = none ∧
    view bench src {allow with slots := [6]} 5 6 = none ∧ fetch many allow 5 = none := by
  decide +kernel

theorem changedRule :
    let p := Tree.test 4 none (.test 4 (some 7) no yes) no
    let b := {src with rules := fun _ => some ⟨1,4,p⟩}
    fetch src allow 5 ≠ fetch b allow 5 ∧
    (fetch src allow 5).map Token.frame = (fetch b allow 5).map Token.frame ∧
    (fetch b allow 5).isSome = true := by
  decide +kernel

end CurrentRead
