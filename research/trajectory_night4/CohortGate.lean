import Bridges3
namespace CohortGate
open Bridges3

-- For each case the entry tick is the left endpoint, the expiry tick is
-- included. Only holders strictly in flight at the cut may use a bridge.
inductive Band where
  | prior | unresolved | later
  deriving DecidableEq

def band (entry cut notice : Nat) : Band :=
  if entry < cut then .prior else
  if cut + notice < entry then .later else .unresolved

theorem gap (e a d : Nat) :
    band e a d = .unresolved ↔ a ≤ e ∧ e ≤ a + d := by
  unfold band
  split
  · simp_all; omega
  · split <;> simp_all <;> omega

theorem branches (e a d : Nat) :
    (band e a d = .prior ↔ e < a) ∧
    (band e a d = .later ↔ a + d < e) := by
  unfold band
  split
  · simp_all; omega
  · split <;> simp_all <;> omega

-- Chronological credits, including distinct non-fungible records in order.
def plus (a b : Account) : Account :=
  ⟨a.amount + b.amount, a.rights ++ b.rights⟩

def span (r : Nat → Account) (start : Nat) : Nat → Account
  | 0 => ⟨0, []⟩
  | n+1 => plus (span r start n) (r (start+n+1))

theorem splitAt (r : Nat → Account) (a m n : Nat) :
    span r a (m+n) = plus (span r a m) (span r (a+m) n) := by
  induction n with
  | zero => simp [span, plus]
  | succ n ih =>
    rw [← Nat.add_assoc, span, ih, span]
    simp [plus, List.append_assoc, Nat.add_assoc]

theorem withinSpan (r s : Nat → Account) (a n : Nat)
    (eq : ∀ t, a < t → t ≤ a+n → r t = s t) :
    span r a n = span s a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [span, span, ih (by intros; apply eq <;> omega), eq (a+n+1) (by omega) (by omega)]

structure Period where
  entry : Nat
  cut : Nat
  expires : Nat
  notice : Nat
  requiredLead : Nat
  floor : Nat
  exitAllowed : Bool

inductive Choice where
  | keep
  | seal
  | leave (amount : Nat) (rights : List Nat)

def snapshot (w : Period) (old : Nat → Account) : Case :=
  ⟨span old w.entry (w.cut-w.entry), w.floor, w.exitAllowed, w.notice, w.requiredLead⟩

def plan (w : Period) (old new : Nat → Account) (t : Nat) : Choice → Bridge
  | .keep => .split (span old w.cut (t-w.cut))
  | .seal => .split (span new w.cut (t-w.cut))
  | .leave x rs => .exit x rs

-- One settlement snapshot at t, not a stream of repeated payments.
def quote (w : Period) (old new : Nat → Account) (t : Nat) (k : Choice) : Option Account :=
  let c := snapshot w old
  let b := plan w old new t k
  if band w.entry w.cut w.notice = .prior ∧ w.cut < w.expires ∧
      w.cut ≤ t ∧ t ≤ w.expires ∧ c.old.amount ≤ c.minimum ∧ usable c b = true
  then some (transfer c.old b) else none

theorem accepted (w : Period) (r s : Nat → Account) (t : Nat) (k : Choice) (z : Account)
    (ok : quote w r s t k = some z) :
    w.entry < w.cut ∧ w.cut < w.expires ∧ w.cut ≤ t ∧ t ≤ w.expires ∧
    w.requiredLead ≤ w.notice ∧ above (span r w.entry (w.cut-w.entry)) z ∧
    transfer (snapshot w r).old (plan w r s t k) = z := by
  unfold quote at ok
  dsimp only at ok
  split at ok
  next h =>
    obtain ⟨f,g,i,j,u,v⟩ := h
    have q := noDisplacement _ _ u v
    have e := Option.some.inj ok
    subst z
    exact ⟨(branches _ _ _).1.mp f,g,i,j,q.1,q.2,rfl⟩
  next => contradiction

theorem priorCycle (w : Period) (r s : Nat → Account) (t : Nat) (z : Account)
    (ok : quote w r s t .keep = some z) :
    z = span r w.entry (t-w.entry) := by
  obtain ⟨e,_,f,_,_,_,eq⟩ := accepted _ _ _ _ _ _ ok
  have a : t-w.entry = w.cut-w.entry+(t-w.cut) := by omega
  have b : w.entry + (w.cut-w.entry) = w.cut := by omega
  rw [a, splitAt, b]
  exact eq.symm

theorem sealedCycle (w : Period) (r s : Nat → Account) (t : Nat) (z : Account)
    (ok : quote w r s t .seal = some z) :
    z = span (fun i => if i ≤ w.cut then r i else s i) w.entry (t-w.entry) := by
  obtain ⟨e,_,f,_,_,_,eq⟩ := accepted _ _ _ _ _ _ ok
  have a : t-w.entry = w.cut-w.entry+(t-w.cut) := by omega
  have b : w.entry + (w.cut-w.entry) = w.cut := by omega
  rw [a, splitAt, b, withinSpan _ r _ _ (by intros; rw [if_pos (by omega)]),
    withinSpan (fun i => if i ≤ w.cut then r i else s i) s w.cut (t-w.cut) (by intros; dsimp only; rw [if_neg (by omega)])]
  exact eq.symm

theorem outside (w : Period) (r s : Nat → Account) (t : Nat) (k : Choice)
    (h : w.cut ≤ w.entry ∨ w.expires ≤ w.cut ∨ t < w.cut ∨ w.expires < t ∨
      w.notice < w.requiredLead) : quote w r s t k = none := by
  cases ok : quote w r s t k with
  | none => rfl
  | some z =>
    obtain ⟨a,b,c,d,e,_⟩ := accepted _ _ _ _ _ _ ok
    omega

-- An unchanged floor at the cut cannot certify the future old-policy rate.
theorem sameCut :
    let w : Period := ⟨0,1,2,0,0,4,false⟩
    let r : Nat → Account := fun _ => ⟨4,[17]⟩
    let s : Nat → Account := fun _ => ⟨0,[]⟩
    quote w r s 1 .keep = quote w r s 1 .seal ∧
    quote w r s 2 .keep = some ⟨8,[17,17]⟩ ∧
    quote w r s 2 .seal = some ⟨4,[17]⟩ := by
  decide
-- Independent availability test, with no demand to supply an output witness.
def exitGuard (w : Period) (r : Nat → Account) : Choice → Prop
  | .leave x rs => w.exitAllowed = true ∧ w.floor ≤ x ∧
        ∀ i ∈ (span r w.entry (w.cut-w.entry)).rights, i ∈ rs
  | _ => True

theorem available (w : Period) (r s : Nat → Account) (t : Nat) (k : Choice) :
    (∃ z, quote w r s t k = some z) ↔
      w.entry < w.cut ∧ w.cut < w.expires ∧ w.cut ≤ t ∧ t ≤ w.expires ∧
      (span r w.entry (w.cut-w.entry)).amount ≤ w.floor ∧
      w.requiredLead ≤ w.notice ∧ exitGuard w r k := by
  have guardTest : usable (snapshot w r) (plan w r s t k) = true ↔
      w.requiredLead ≤ w.notice ∧ exitGuard w r k := by
    cases k <;> simp [snapshot,plan,usable,feasible,exitGuard,List.all_eq_true,
      and_assoc]
  unfold quote
  dsimp only
  split
  · rename_i ok
    rw [(branches _ _ _).1,guardTest] at ok
    exact iff_of_true ⟨_,rfl⟩ ok
  · rename_i bad
    rw [(branches _ _ _).1,guardTest] at bad
    exact iff_of_false (by simp) bad

-- Two snapshots may agree on the complete Boolean rule book. This alone
-- cannot make an arbitrary replacement preserve an outstanding balance.
theorem independentBook {B : Type} (safe : B → B → Prop) (a b : B)
    (h : safe a b) (qty : Nat) (positive : 0 < qty) :
    ∃ old revised : Account, safe a b ∧ old.rights = revised.rights ∧
        ¬ above old revised := by
  exact ⟨⟨qty,[]⟩, ⟨0,[]⟩, h,rfl, fun bad => Nat.not_le_of_lt positive bad.1⟩

end CohortGate
