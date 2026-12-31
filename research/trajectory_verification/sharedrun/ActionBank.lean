import Protocol11

namespace ActionBank
open Protocol11 (Key)

inductive Mode where
  | free | waiting (uid : Nat) | sealed (uid : Nat)
  deriving DecidableEq

structure Slot where
  gen : Nat := 0
  mode : Mode := .free
  deriving DecidableEq

-- Clear means definitive no-effect and quiescence for this attempt.
-- A timeout or a worker restart does not supply such a certificate.
inductive Op where
  | offer (grant : Key) (expiry : Nat) (quoted : Nat)
  | clear (uid : Nat)
  | confirm (uid : Nat)
  | timeout | restart
  deriving DecidableEq

structure Event where
  serial : Nat
  worker : Nat
  key : Key
  gen : Nat
  op : Op
  valid : Bool
  overhead : Nat
  deriving DecidableEq

inductive Mark where
  | skip | send | failed | success
  deriving DecidableEq

def decideStep (k : Key) (s : Slot) (e : Event) :=
  if e.key = k ∧ e.gen = s.gen ∧ e.valid = true then
    match e.op, s.mode with
    | .offer key last _, .free => if key = k ∧ e.serial ≤ last then Mark.send else .skip
    | .clear u, .waiting v => if u = v then .failed else .skip
    | .confirm u, .waiting v => if u = v then .success else .skip
    | _, _ => .skip
  else .skip

def next (k : Key) (s : Slot) (e : Event) :=
  match decideStep k s e with
  | .skip => s
  | .send => ⟨s.gen,.waiting e.serial⟩
  | .failed => ⟨s.gen+1,.free⟩
  | .success => ⟨s.gen,.sealed e.serial⟩

def stop (k : Key) (s : Slot) (xs : List Event) := xs.foldl (next k) s

def picks (k : Key) (m : Mark) (s : Slot) : List Event → List Event
  | [] => []
  | e::es =>
    let t := picks k m (next k s e) es
    if decideStep k s e = m then e::t else t

theorem dispatch (k : Key) (s : Slot) (e : Event) :
    decideStep k s e = .send ↔ e.key = k ∧ e.gen = s.gen ∧ e.valid = true ∧
      s.mode = .free ∧ ∃ last q, e.op = .offer k last q ∧ e.serial ≤ last := by
  cases a : s.mode <;> cases b : e.op <;> simp [decideStep,a,b] <;> grind

theorem settle (k : Key) (s : Slot) (e : Event) :
    (decideStep k s e = .failed ↔ e.key = k ∧ e.gen = s.gen ∧ e.valid = true ∧
      ∃ u, s.mode = .waiting u ∧ e.op = .clear u) ∧
    (decideStep k s e = .success ↔ e.key = k ∧ e.gen = s.gen ∧ e.valid = true ∧
      ∃ u, s.mode = .waiting u ∧ e.op = .confirm u) := by
  cases a : s.mode <;> cases b : e.op <;> simp [decideStep,a,b] <;> grind

theorem restart (k : Key) (s : Slot) (e : Event) (h : e.op = .restart ∨ e.op = .timeout) :
    decideStep k s e = .skip ∧ next k s e = s := by
  have a : decideStep k s e = .skip := by
    rcases h with h|h <;> cases v : s.mode <;> simp [decideStep,h,v]
  simp [next,a]

theorem locate (k : Key) (m : Mark) (s : Slot) (xs : List Event) (e : Event) :
    e ∈ picks k m s xs ↔ ∃ front back, xs = front ++ e::back ∧
      decideStep k (stop k s front) e = m := by
  induction xs generalizing s with
  | nil => simp [picks]
  | cons a xs ih =>
    have step : e ∈ picks k m s (a::xs) ↔
        (a = e ∧ decideStep k s a = m) ∨ e ∈ picks k m (next k s a) xs := by
      simp only [picks]
      split <;> simp_all only [List.mem_cons] <;> grind
    rw [step,ih]
    constructor
    · rintro (⟨rfl,h⟩|⟨u,v,h,y⟩)
      · exact ⟨[],xs,rfl,h⟩
      · exact ⟨a::u,v,by rw [h];rfl,y⟩
    · rintro ⟨_|⟨b,u⟩,v,h,y⟩
      · obtain ⟨rfl,_⟩ := List.cons.inj h
        exact .inl ⟨rfl,y⟩
      · obtain ⟨rfl,eq⟩ := List.cons.inj h
        exact .inr ⟨u,v,eq,y⟩

theorem append (k : Key) (m : Mark) (s : Slot) (xs ys : List Event) :
    stop k s (xs ++ ys) = stop k (stop k s xs) ys ∧
    picks k m s (xs ++ ys) = picks k m s xs ++ picks k m (stop k s xs) ys := by
  refine ⟨List.foldl_append,?_⟩
  induction xs generalizing s with
  | nil => simp [picks,stop]
  | cons x xs ih =>
    simp only [List.cons_append,picks,ih,show stop k s (x::xs) = stop k (next k s x) xs from rfl]
    split <;> rfl

def opened (s : Slot) := match s.mode with | .waiting _ => 1 | _ => 0
def paid (s : Slot) := match s.mode with | .sealed _ => 1 | _ => 0
def ordinal (s : Slot) := s.gen + opened s + paid s

private theorem changes (k : Key) (s : Slot) (e : Event) :
    let t := next k s e
    t.gen = s.gen + (if decideStep k s e = .failed then 1 else 0) ∧
    ordinal t = ordinal s + (if decideStep k s e = .send then 1 else 0) ∧
    paid t = paid s + (if decideStep k s e = .success then 1 else 0) := by
  cases h : decideStep k s e with
  | skip => simp [next,h]
  | send =>
    have a := ((dispatch _ _ _).mp h).2.2.2.1
    simp [next,h,ordinal,opened,paid,a]
  | failed =>
    obtain ⟨u,a,_⟩ := ((settle _ _ _).1.mp h).2.2.2
    simp [next,h,ordinal,opened,paid,a]
  | success =>
    obtain ⟨u,a,_⟩ := ((settle _ _ _).2.mp h).2.2.2
    simp [next,h,ordinal,opened,paid,a]

theorem counts (k : Key) (s : Slot) (xs : List Event) :
    let t := stop k s xs
    t.gen = s.gen + (picks k .failed s xs).length ∧
    ordinal t = ordinal s + (picks k .send s xs).length ∧
    paid t = paid s + (picks k .success s xs).length := by
  induction xs generalizing s with
  | nil => simp [stop,picks]
  | cons e es ih =>
    have a := changes k s e
    have z := ih (next k s e)
    simp only [show stop k s (e::es) = stop k (next k s e) es from rfl,picks]
    cases h : decideStep k s e <;> simp [h] at a ⊢ <;> omega

theorem balance (k : Key) (xs : List Event) :
    (picks k .send {} xs).length = (picks k .failed {} xs).length +
      (picks k .success {} xs).length + opened (stop k {} xs) ∧
    (picks k .success {} xs).length ≤ 1 := by
  have a := counts k {} xs
  have z : paid (stop k {} xs) ≤ 1 := by unfold paid; split <;> decide
  simp only [ordinal,show opened {} = 0 from rfl,show paid {} = 0 from rfl] at a
  change (stop k {} xs).gen = 0 + _ ∧ _ at a
  omega

-- Each new send must use the next ordinal, irrespective of worker.
theorem generations (k : Key) (s : Slot) (xs : List Event) :
    ((picks k .send s xs).map Event.gen).Pairwise (· < ·) := by
  induction xs generalizing s with
  | nil => simp [picks]
  | cons e es ih =>
    simp only [picks]
    split
    · rename_i h
      rw [List.map_cons,List.pairwise_cons]
      refine ⟨?_,ih _⟩
      intro n m
      obtain ⟨a,b,rfl⟩ := List.mem_map.mp m
      obtain ⟨u,_,_,send⟩ := (locate _ _ _ _ _).mp b
      have first := ((dispatch _ _ _).mp h).2.1
      have ⟨_,second,_,free,_⟩ := (dispatch _ _ _).mp send
      have z := (counts k (next k s e) u).2.1
      have f : ordinal (next k s e) = s.gen + 1 := by simp [ordinal,opened,paid,next,h]
      rw [f] at z
      simp only [ordinal,opened,paid,free] at z
      omega
    · exact ih _

end ActionBank
