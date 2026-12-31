import TransferA

namespace RunA
open TraceA TransferA Closure19 GroupF19

variable {S : Type} {f : Origin.Image}

-- Only read/inventory operations. The latest reply is a locator, never a grant.
structure Call where
  matter : Nat
  version : Nat
  runId : Nat
  scope : Panel.Stamp
  history : Log
  serial : Nat
  gap : Nat
  tool : Nat
  locator : Option Int
  deriving DecidableEq

structure Reply where
  echo : Call
  envelope : IncomingReceipt19
  deriving DecidableEq

inductive Phase where
  | dispatch | commit | receive
  deriving DecidableEq

-- Snapshot at the indicated phase, absence means revoked. Commit guard and effect are atomic.
structure World where
  current : Phase → Log → Call → Option Panel.Stamp
  exchange : Log → Call → Option Reply

def fresh (w : World) (k : Phase) (xs : Log) (c : Call) :=
  decide (w.current k xs c = some c.scope)

def authorized (w : World) (xs : Log) (c : Call) :=
  fresh w .dispatch xs c && fresh w .commit xs c

theorem revoked (w : World) (xs : Log) (c : Call)
    (h : w.current .commit xs c ≠ some c.scope) :
    authorized w xs c = false := by simp [authorized,fresh,h]

structure Policy (f : Origin.Image) (S : Type) where
  frame : Spine19.State19 f
  expiry : Int
  gap : S → Nat
  task : TraceA.Task S
  bank : List (Row S)
  rel : S → S → Bool
  predict : Log → Option Nat

variable (p : Policy f S)

def bindCall (s : S) (xs : Log) (a : Nat) : Call :=
  ⟨p.frame.2.matterId,p.frame.2.matterVersion,p.frame.2.runId,p.frame.2.stamp,
    xs,xs.length,p.gap s,a,xs.getLast?.map Prod.snd⟩

def bindOK (c : Call) (r : Reply) : Bool :=
  decide (r.echo = c) && receiptBindingValid19 p.frame p.expiry r.envelope &&
  decide (r.envelope.payload ∈ p.task.spec.admissibleReceipts)

theorem bound {c : Call} {r : Reply} (h : bindOK p c r = true) :
    r.echo = c ∧ r.envelope.stamp = p.frame.2.stamp ∧ r.envelope.authActive = true ∧
    r.envelope.obsTime ≤ p.expiry ∧ r.envelope.payload ∈ p.task.spec.admissibleReceipts := by
  simp only [bindOK,receiptBindingValid19,Bool.and_eq_true,decide_eq_true_eq,Panel.fresh] at h
  exact ⟨h.1.1,h.1.2.2.1,h.1.2.2.2,h.1.2.1.2.2.2,h.2⟩

-- Explicit branch before invoking the score provider (strict evaluation).
def decideAt (n : Nat) (s : S) (xs : Log) : Option (Route × Nat) :=
  match hits p.bank p.rel n s with
  | a::_ => some (.rule,a)
  | [] => choose p.task [] p.rel n s (p.predict xs)

theorem decisionEq (n : Nat) (s : S) (xs : Log) :
    decideAt p n s xs = choose p.task p.bank p.rel n s (p.predict xs) := by
  unfold decideAt
  cases h : hits p.bank p.rel n s <;> simp only [choose,h] <;> rfl

structure Ready : Prop where
  sim : Simulation p.task p.rel
  valid : Valid p.task p.bank

theorem selected (ok : Ready p) {n : Nat} {s : S} {xs : Log} {src : Route} {a : Nat}
    (h : decideAt p n s xs = some (src,a)) :
    a ∈ p.task.menu ∧ safe p.task n s a = true := by
  have v := choice ok.sim ok.valid n s (p.predict xs)
  rw [← decisionEq,h] at v
  exact v

-- The success type is not supplied by the caller. It is derived by inspecting the entire journal.
inductive Journal where
  | done
  | exhausted
  | uncovered
  | denied (src : Route) (c : Call)
  | pending (src : Route) (c : Call) (untrusted : Option Reply)
  | step (src : Route) (c : Call) (r : Reply) (tail : Journal)
  deriving DecidableEq

def Journal.passed : Journal → Bool
  | .done => true
  | .step _ _ _ t => t.passed
  | _ => false

def Journal.calls : Journal → Nat
  | .step _ _ _ t => t.calls + 1
  | .pending .. => 1
  | _ => 0

def Journal.log : Journal → Log
  | .step _ c r t => (c.tool,r.envelope.payload)::t.log
  | _ => []

def run (w : World) : Nat → S → Log → Journal
  | 0, s, _ => if p.task.spec.terminalGoal s then .done else .exhausted
  | n+1, s, xs =>
    if p.task.spec.terminalGoal s then .done else
    match decideAt p n s xs with
    | none => .uncovered
    | some (src,a) =>
      let c := bindCall p s xs a
      if authorized w xs c then
        match w.exchange xs c with
        | none => .pending src c none
        | some r =>
          if fresh w .receive xs c && bindOK p c r then
            .step src c r (run w n (p.task.spec.transition s a r.envelope.payload)
              (xs ++ [(a,r.envelope.payload)]))
          else .pending src c (some r)
      else .denied src c

theorem bounded (w : World) (n : Nat) (s : S) (xs : Log) :
    (run p w n s xs).calls ≤ n := by
  induction n generalizing s xs with
  | zero => simp only [run]; split <;> exact Nat.le_refl _
  | succ n ih =>
    simp only [run]
    split
    · exact Nat.zero_le _
    split
    · exact Nat.zero_le _
    split
    · split
      · exact Nat.succ_le_succ (Nat.zero_le _)
      · split
        · exact Nat.succ_le_succ (ih _ _)
        · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.zero_le _

theorem success (ok : Ready p) (w : World) (n : Nat) (s : S) (xs : Log)
    (pass : (run p w n s xs).passed = true) :
    accepted p.task s (run p w n s xs).log = true := by
  induction n generalizing s xs with
  | zero =>
    simp only [run] at *
    split at pass <;> simp_all [Journal.passed,Journal.log,accepted]
  | succ n ih =>
    simp only [run] at pass ⊢
    split
    · assumption
    · rename_i no
      rw [if_neg no] at pass
      split
      · rename_i e
        rw [e] at pass
        contradiction
      · rename_i src a e
        rw [e] at pass
        dsimp only at pass ⊢
        obtain ⟨m,v⟩ := selected p ok e
        obtain ⟨⟨au,l⟩,_⟩ := (localStep p.task n s a).mp v
        split
        · rename_i yes
          rw [if_pos yes] at pass
          split
          · rename_i io
            rw [io] at pass
            contradiction
          · rename_i r io
            rw [io] at pass
            dsimp only at pass
            split
            · rename_i b
              rw [if_pos b] at pass
              simp only [Bool.and_eq_true] at b
              rw [Journal.log,accepted]
              simp only [bindCall,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
              exact ⟨⟨⟨⟨⟨Bool.eq_false_iff.mpr no,m⟩,au.1⟩,l⟩,(bound p b.2).2.2.2.2⟩,
                ih _ _ pass⟩
            · rename_i b
              rw [if_neg b] at pass
              contradiction
        · rename_i denied
          rw [if_neg denied] at pass
          contradiction

-- Conditional progress requires service on legal open-state calls (a conservative uniform premise).
def Service (w : World) : Prop :=
  ∀ (s : S) (xs : Log) (a : Nat), a ∈ p.task.menu → a ∈ p.task.auth →
    p.task.spec.stepLegal s a = true → p.task.spec.terminalGoal s ≠ true →
    authorized w xs (bindCall p s xs a) = true ∧
    ∃ r, w.exchange xs (bindCall p s xs a) = some r ∧
      fresh w .receive xs (bindCall p s xs a) = true ∧ bindOK p (bindCall p s xs a) r = true

theorem progress (ok : Ready p) (w : World) (live : Service p w)
    (n : Nat) (s : S) (xs : Log) (h : win p.task n s = true) :
    (run p w n s xs).passed = true := by
  induction n generalizing s xs with
  | zero =>
    change p.task.spec.terminalGoal s = true at h
    simp [run,h,Journal.passed]
  | succ n ih =>
    rw [run]
    split
    · rfl
    · rename_i no
      have v := choice ok.sim ok.valid n s (p.predict xs)
      rw [← decisionEq] at v
      cases e : decideAt p n s xs with
      | none =>
        rw [e] at v
        exact False.elim (v no h)
      | some pr =>
        obtain ⟨src,a⟩ := pr
        obtain ⟨m,u⟩ := selected p ok e
        obtain ⟨⟨au,l⟩,next⟩ := (localStep p.task n s a).mp u
        obtain ⟨yes,r,io,now,b⟩ := live s xs a m au.1 l no
        simp only [yes,↓reduceIte,io,now,b,Bool.true_and,Journal.passed]
        exact ih _ _ (next _ (bound p b).2.2.2.2)

end RunA

namespace RunA
open TraceA TransferA

variable {S : Type} {f : Origin.Image} (p : Policy f S)

-- Recompute action, parameters and permission even on prefixes that ultimately fail.
def lawfulCall (w : World) (n : Nat) (s : S) (xs : Log) (src : Route) (c : Call) : Prop :=
  decideAt p n s xs = some (src,c.tool) ∧ c = bindCall p s xs c.tool ∧
  c.tool ∈ p.task.menu ∧ c.tool ∈ p.task.auth ∧ p.task.spec.stepLegal s c.tool = true ∧
  w.current .dispatch xs c = some c.scope ∧ w.current .commit xs c = some c.scope

def inspect (w : World) : Nat → S → Log → Journal → Prop
  | n+1,s,xs,.step src c r t =>
    lawfulCall p w n s xs src c ∧ w.exchange xs c = some r ∧
    w.current .receive xs c = some c.scope ∧ bindOK p c r = true ∧
    inspect w n (p.task.spec.transition s c.tool r.envelope.payload)
      (xs ++ [(c.tool,r.envelope.payload)]) t
  | n+1,s,xs,.pending src c obs => lawfulCall p w n s xs src c ∧ w.exchange xs c = obs
  | 0,_,_,.pending .. | 0,_,_,.step .. => False
  | _,s,_,.done => p.task.spec.terminalGoal s = true
  | _,s,_,_ => p.task.spec.terminalGoal s ≠ true

theorem inspectAll (ok : Ready p) (w : World) (n : Nat) (s : S) (xs : Log) :
    inspect p w n s xs (run p w n s xs) := by
  induction n generalizing s xs with
  | zero => rw [run]; split <;> simp_all [inspect]
  | succ n ih =>
    rw [run]
    split
    · assumption
    · rename_i no
      split
      · exact no
      · rename_i src a d
        dsimp only
        split
        · rename_i yes
          obtain ⟨m,v⟩ := selected p ok d
          have l := ((localStep p.task n s a).mp v).1
          simp only [authorized,fresh,Bool.and_eq_true,decide_eq_true_eq] at yes
          have good : lawfulCall p w n s xs src (bindCall p s xs a) :=
            ⟨d,rfl,m,l.1.1,l.2,yes⟩
          split
          · rename_i io
            exact ⟨good,io⟩
          · rename_i r io
            split
            · rename_i chk
              simp only [fresh,Bool.and_eq_true,decide_eq_true_eq] at chk
              exact ⟨good,io,chk.1,chk.2,ih _ _⟩
            · exact ⟨good,io⟩
        · exact no

theorem noCommit (w : World) (n : Nat) (s : S) (xs : Log) (src : Route) (a : Nat)
    (openGoal : p.task.spec.terminalGoal s ≠ true)
    (d : decideAt p n s xs = some (src,a))
    (off : w.current .commit xs (bindCall p s xs a) ≠ some (bindCall p s xs a).scope) :
    run p w (n+1) s xs = .denied src (bindCall p s xs a) := by
  simp [run,openGoal,d,revoked w _ _ off]

theorem noRetry (w : World) (n : Nat) (s : S) (xs : Log) (src : Route) (a : Nat)
    (openGoal : p.task.spec.terminalGoal s ≠ true)
    (d : decideAt p n s xs = some (src,a))
    (yes : authorized w xs (bindCall p s xs a) = true)
    (lost : w.exchange xs (bindCall p s xs a) = none) :
    run p w (n+1) s xs = .pending src (bindCall p s xs a) none := by
  simp [run,openGoal,d,yes,lost]

theorem nextParam (s : S) (xs : Log) (a b : Nat) (r : Int) :
    let c := bindCall p (p.task.spec.transition s a r) (xs ++ [(a,r)]) b
    c.serial = (bindCall p s xs a).serial + 1 ∧ c.locator = some r ∧
    c.gap = p.gap (p.task.spec.transition s a r) := by
  simp [bindCall]

-- Intervening on the unseen suffix cannot alter this run.
theorem replay (w v : World) (n : Nat) (s : S) (xs : Log)
    (same : ∀ ys : Log, ys.length < n →
      ∀ c, (∀ k, w.current k (xs ++ ys) c = v.current k (xs ++ ys) c) ∧
        w.exchange (xs ++ ys) c = v.exchange (xs ++ ys) c) :
    run p w n s xs = run p v n s xs := by
  induction n generalizing s xs with
  | zero => simp [run]
  | succ n ih =>
    have now := same [] (Nat.zero_lt_succ n)
    simp only [List.append_nil] at now
    have au : ∀ c, authorized w xs c = authorized v xs c := by
      intro c
      simp only [authorized,fresh,(now c).1]
    have recNow : ∀ c, fresh w .receive xs c = fresh v .receive xs c := by
      intro c
      simp only [fresh,(now c).1]
    simp only [run,au,recNow,show ∀ c, w.exchange xs c = v.exchange xs c from fun c => (now c).2]
    split
    · rfl
    split
    · rfl
    split
    · split
      · rfl
      · split
        · congr 1
          apply ih
          intro ys hy c
          rw [List.append_assoc]
          exact same _ (by simp; omega) c
        · rfl
    · rfl

end RunA
