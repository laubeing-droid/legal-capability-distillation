import Transfer10

namespace Dock20

-- An adapter proposes only an address into an admitted store.
inductive Slot where
  | principal | penalty | sendDay | receiveDay | rate
  deriving DecidableEq
inductive UnitTag where
  | cny | usd | day | cnyPerUsd
  deriving DecidableEq

structure Port where
  matter : Nat
  jurisdiction : Nat
  payer : Nat × Nat
  payee : Nat × Nat
  meaning : Slot
  unit : UnitTag
  anchor : Nat
  deriving DecidableEq

structure Datum where
  port : Port
  value : Nat
  fromTime : Nat
  expires : Nat
  source : Nat
  level : Nat
  effect : Bool
  deriving DecidableEq

structure Book where
  store : Nat → Option Datum
  authorized : List Nat
  proven : List Nat
  now : Nat
  floor : Nat

def qualifies (b : Book) (p : Port) (i : Nat) (v : Datum) : Prop :=
  i ∈ b.authorized ∧ v.source ∈ b.proven ∧ v.port = p ∧
  v.fromTime ≤ b.now ∧ b.now < v.expires ∧ b.floor ≤ v.level ∧ v.effect = true

instance (b : Book) (p : Port) (i : Nat) (v : Datum) : Decidable (qualifies b p i v) := by
  unfold qualifies; infer_instance

def read (b : Book) (p : Port) (i : Nat) : Option Datum := do
  let v ← b.store i
  if qualifies b p i v then some v else none

theorem address (b : Book) (p : Port) (i : Nat) (v : Datum) :
    read b p i = some v ↔ b.store i = some v ∧ qualifies b p i v := by
  cases e : b.store i with
  | none => simp [read,e]
  | some w =>
    simp only [read,e,Option.bind_eq_bind,Option.bind_some]
    split <;> simp_all <;> grind

def fits (b : Book) (p : Port) (n : Nat) :=
  ∃ i v, b.store i = some v ∧ qualifies b p i v ∧ v.value = n

-- Reject conflicting authorized live witnesses even if the proposal omits them.
def bindValue (b : Book) (p : Port) (i : Nat) : Option Nat := do
  let v ← read b p i
  if b.authorized.all (fun j => ((read b p j).map Datum.value).getD v.value == v.value)
    then some v.value else none

theorem unambiguous (b : Book) (p : Port) (i n : Nat)
    (ok : bindValue b p i = some n) :
    fits b p n ∧ ∀ m, fits b p m → m = n := by
  cases e : read b p i with
  | none => simp [bindValue,e] at ok
  | some v =>
    simp only [bindValue,e,Option.bind_eq_bind,Option.bind_some] at ok
    split at ok
    · rename_i h
      cases Option.some.inj ok
      obtain ⟨s,q⟩ := (address _ _ _ _).mp e
      refine ⟨⟨i,v,s,q,rfl⟩,?_⟩
      rintro _ ⟨j,w,sj,qj,rfl⟩
      have a := List.all_eq_true.mp h j qj.1
      simpa [(address _ _ _ _).mpr ⟨sj,qj⟩] using a
    · contradiction

structure Wiring where
  domestic : Nat
  foreign : Nat
  rate : Nat
  arrival : Nat
  deriving DecidableEq

def need (p : Port) (s : Slot) (u : UnitTag) := {p with meaning := s, unit := u}

structure Parts where
  localAmount : Option Nat
  foreignAmount : Option Nat
  convertedOnly : Option Nat
  receiptDay : Option Nat
  deriving DecidableEq

-- Unit rate here means an exact integer multiple, never a guessed market quote.
def compose (b : Book) (p : Port) (w : Wiring) : Parts :=
  let x := bindValue b (need p .principal .cny) w.domestic
  let y := bindValue b (need p .principal .usd) w.foreign
  let r := bindValue b (need p .rate .cnyPerUsd) w.rate
  let d := bindValue b (need p .receiveDay .day) w.arrival
  ⟨x,y,(do let a ← y; let k ← r; if 0 < k then some (a*k) else none),d⟩

theorem derived (b : Book) (p : Port) (w : Wiring) (n : Nat)
    (h : (compose b p w).convertedOnly = some n) :
    ∃ a k, fits b (need p .principal .usd) a ∧ fits b (need p .rate .cnyPerUsd) k ∧
      0 < k ∧ n = a*k ∧
      ∀ w' m, (compose b p w').convertedOnly = some m → m = n := by
  simp only [compose,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨a,ha,k,hk,eq⟩ := h
  split at eq
  · rename_i pos
    cases Option.some.inj eq
    obtain ⟨ua,va⟩ := unambiguous _ _ _ _ ha
    obtain ⟨uk,vk⟩ := unambiguous _ _ _ _ hk
    refine ⟨a,k,ua,uk,pos,rfl,?_⟩
    intro w' m he
    simp only [compose,Option.bind_eq_bind,Option.bind_eq_some_iff] at he
    obtain ⟨c,hc,d,hd,g⟩ := he
    have e := va _ (unambiguous _ _ _ _ hc).1
    have f := vk _ (unambiguous _ _ _ _ hd).1
    split at g <;> grind
  · contradiction

theorem separate (b : Book) (p : Port) (w : Wiring) (u r : Nat) :
    let a := compose b p w
    let d := compose b p {w with foreign := u, rate := r}
    a.localAmount = d.localAmount ∧ a.receiptDay = d.receiptDay ∧
    (∀ n, a.localAmount = some n → fits b (need p .principal .cny) n) ∧
    (∀ n, a.receiptDay = some n → fits b (need p .receiveDay .day) n) :=
  ⟨rfl,rfl,fun _ h => (unambiguous _ _ _ _ h).1,fun _ h => (unambiguous _ _ _ _ h).1⟩

-- Sealed independent task result used only by the scorer.
def credit (wanted : Nat) (fixed : List (Option Nat)) (proposed : Option Nat) :=
  if fixed.all Option.isNone && proposed == some wanted then 1 else 0

theorem net (target : Nat) (b : Book) (p : Port) (ids : List Nat) (i : Nat) :
    credit target (ids.map (bindValue b p)) (bindValue b p i) = 1 →
    i ∉ ids ∧ fits b p target ∧ ∀ j ∈ ids, bindValue b p j = none := by
  intro h
  simp [credit,List.all_eq_true] at h
  exact ⟨fun m => by have a := h.1 i m; grind,(unambiguous _ _ _ _ h.2).1,h.1⟩

private def seat : Port := ⟨1,2,(11,31),(22,32),.principal,.cny,9⟩
private def line (p : Port) (n : Nat) : Datum := ⟨p,n,2,15,1,2,true⟩
private def book : Book :=
  ⟨fun i => [line seat 100, line (need seat .principal .usd) 20,
    line (need seat .sendDay .day) 5, line (need seat .receiveDay .day) 8,
    line {seat with payer := seat.payee, payee := seat.payer} 100,
    line (need seat .penalty .cny) 100, line (need seat .rate .cnyPerUsd) 7,
    line seat 103][i]?,[0,1,2,3,4,5],[1],9,2⟩

theorem crossed :
    compose book seat ⟨0,1,6,3⟩ = ⟨some 100,some 20,none,some 8⟩ ∧
    compose book seat ⟨0,1,6,2⟩ = ⟨some 100,some 20,none,none⟩ ∧
    bindValue book seat 4 = none ∧ bindValue book seat 5 = none ∧
    bindValue book seat 1 = none ∧ bindValue {book with now := 15} seat 0 = none ∧
    bindValue {book with authorized := [0,7]} seat 0 = none ∧
    (compose {book with authorized := 6 :: book.authorized} seat ⟨0,1,6,3⟩).convertedOnly =
      some 140 ∧
    credit 100 [bindValue book seat 0] (bindValue book seat 0) = 0 ∧
    credit 100 [bindValue book seat 5] (bindValue book seat 0) = 1 := by decide +kernel

end Dock20
