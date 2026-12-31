import Register19
import Watch19

namespace Seal19
open Register19 Watch19 Protocol11

-- An authenticated snapshot is supplied externally. No proposal body
-- or destination address is accepted from the caller.
structure Renewal where
  tenant : Nat
  slot : Nat
  before : Rule
  after : Rule
  deriving DecidableEq

abbrev Registry := Key → Option Renewal

def installAt (registry : Registry) (org action : Nat) (s : Service)
    (k : Key) (ms : List Msg) (b : Watch19.Book) : Watch19.Book :=
  match registry k with
  | none => b
  | some a =>
    if k.tenant = org ∧ a.tenant = org ∧ k.action = action ∧ k.item = a.slot ∧
       b a.slot = some a.before ∧ a.before.version < a.after.version then
      fun i => if i = a.slot then some (renew s k ms a.before a.after) else b i
    else b

theorem bound (registry : Registry) (org action : Nat) (s : Service)
    (k : Key) (ms : List Msg) (b : Watch19.Book) (i : Nat)
    (changed : installAt registry org action s k ms b i ≠ b i) :
    ∃ a, registry k = some a ∧ k.tenant = org ∧ a.tenant = org ∧ k.action = action ∧
      k.item = i ∧ a.slot = i ∧ b i = some a.before ∧ a.before.version < a.after.version ∧
      installAt registry org action s k ms b i = some a.after ∧
      (run s k ms).q = .effective ∧ (k,.effective) ∈ (run s k ms).reports ∧
      ∀ j, j ≠ i → installAt registry org action s k ms b j = b j := by
  unfold installAt at *
  cases h : registry k with
  | none => simp [h] at changed
  | some a =>
    rw [h] at changed
    simp only at changed
    split at changed
    · rename_i c
      obtain ⟨t,u,v,r,old,lt⟩ := c
      by_cases e : i = a.slot
      · subst i
        simp only [if_true,old,ne_eq,Option.some.injEq] at changed
        obtain ⟨eff,_,rep,_⟩ := authorizedReset _ _ _ _ _ changed
        have new : renew s k ms a.before a.after = a.after := by
          unfold renew at *
          split at changed <;> simp_all
        refine ⟨a,rfl,t,u,v,r,rfl,old,lt,?_,eff,rep,?_⟩ <;>
          simp [t,u,v,r,old,lt,new]
        grind
      · simp [e] at changed
    · contradiction

structure Payment where
  instanceData : Deal
  accepted : Cell
  principal : Nat
  proof : Credit

-- A single authorized payment record is selected by the host for
-- this review. Both the transaction and the exact accepted terms matter.
def settleAt (d : Deal) (xs : List Packet) (base now : Nat) (r : Payment) :=
  if d = r.instanceData ∧ base = r.principal ∧
     localRun d (addressed d (visible now xs)) = r.accepted
    then Register19.close d xs base now r.proof else none

theorem paid (d : Deal) (xs : List Packet) (base now : Nat) (r : Payment)
    (out : Balance12.Account) (ok : settleAt d xs base now r = some out) :
    d = r.instanceData ∧ base = r.principal ∧
    localRun d (addressed d (visible now xs)) = r.accepted ∧
    r.accepted.q = .assent ∧ r.accepted.basis = 14 ∧ r.proof.status = .effective ∧
    (r.proof.paid < r.accepted.price → Balance12.debt out = base-r.proof.paid) ∧
    (r.accepted.price ≤ r.proof.paid → Balance12.debt out = 0) := by
  unfold settleAt at ok
  split at ok
  · rename_i h
    have w := creditCheck d xs base now r.proof out ok
    dsimp only at w
    rw [h.2.2] at w
    exact ⟨h.1,h.2.1,h.2.2,w.1,w.2.1,w.2.2.1,
      fun e => (w.2.2.2.2.2.2.1 e).1,fun e => (w.2.2.2.2.2.2.2 e).1⟩
  · contradiction

theorem replay :
    let d := sample 0
    let e := {d with epoch := d.epoch+1}
    let msgs := fun x => [specimen x 1 0 80 true 14,specimen x 2 1 80 false 20]
    let p : Credit := ⟨d.id,1,28,50,.effective,true⟩
    let voucher : Payment := ⟨d,localRun d (msgs d),100,p⟩
    Register19.close e (msgs e) 100 30 p = some ⟨50,0,0,0,0⟩ ∧
    settleAt d (msgs d) 100 30 voucher = some ⟨50,0,0,0,0⟩ ∧
    settleAt e (msgs e) 100 30 voucher = none ∧
    settleAt d (msgs d) 90 30 voucher = none := by decide +kernel

end Seal19
