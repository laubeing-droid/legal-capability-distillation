import Bridge

namespace Window
open Origin Clocked

variable {f : Image} {Y K : Type}

-- Only the input of the numerical evaluator is projected. Histories,
-- permissions, posteriors and the transition relation are unchanged.
def trim (k : Nat) (z : Packet) : Packet := ⟨z.raw,z.seen.take k⟩

private theorem slots (k : Nat) (l : List Int) (i : Nat) (h : i < k) :
    (l.take k)[i]? = l[i]? := by
  induction k generalizing l i with
  | zero => omega
  | succ k ih =>
    cases l with
    | nil => rfl
    | cons x xs =>
      cases i with
      | zero => rfl
      | succ i => exact ih xs i (by omega)

private theorem extend (k : Nat) (l r : List Int) :
    (l.take k ++ r).take k = (l ++ r).take k := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil => rfl
    | cons x xs => exact congrArg (List.cons x) (ih xs)

theorem commute (k : Nat) (z : Packet) (a : Reg f) (o : Int) :
    trim k (Clocked.append (trim k z) a o) = trim k (Clocked.append z a o) := by
  exact congrArg (Packet.mk z.raw) (extend k z.seen [(a.val:Int),o])

def early (f : Image) (k : Nat) :=
  f.code.all (fun n => decide (n.tag.tick ≤ k))

theorem stable (k : Nat) (h : early f k = true) (z : Packet) :
    load f (trim k z) f.code = load f z f.code := by
  have same : agree k (trim k z) z := ⟨rfl,slots k z.seen⟩
  have ticks : ∀ n ∈ f.code, n.tag.tick ≤ k := by
    simpa only [early,List.all_eq_true,decide_eq_true_eq] using h
  by_cases t : screen f f.code = true
  · have validCode : valid f.version 0 f.code = true := by simpa [screen] using t
    simpa only [load,t,if_true] using prefixRun same f f.code 0 [] validCode ticks
  · simp [load,t]

def project (k : Nat) (h : early f k = true) (z : Input f) : Input f :=
  ⟨trim k z.val, by
    unfold usable
    rw [stable k h z.val]
    exact z.property⟩

theorem preserve (k : Nat) (h : early f k = true) (z x : Input f)
    (eq : z.val = trim k x.val) : front z = front x := by
  have loaded (y : Input f) : load f y.val f.code = some (memory y) :=
    (Option.some_get (show (load f y.val f.code).isSome = true from y.property)).symm
  have e : memory z = memory x := by
    have a := loaded z
    rw [eq,stable k h x.val,loaded x] at a
    exact Option.some.inj a.symm
  funext i
  rw [front,front,e]

structure Chart (f : Image) where
  k : Nat
  rows : List (Input f)
  events : List (Reg f × Int)

def contains (c : Chart f) (z : Packet) :=
  decide (z ∈ c.rows.map Subtype.val)

def advance (k : Nat) (z : Packet) (e : Reg f × Int) :=
  trim k (Clocked.append z e.1 e.2)

def check (c : Chart f) (init : Input f) :=
  early f c.k && contains c (trim c.k init.val) &&
    c.rows.all (fun z => c.events.all (fun e => contains c (advance c.k z.val e)))

def Supported (c : Chart f) (q : Task f Y K) :=
  ∀ x a o y, q.transfer x a o y → (a,o) ∈ c.events

theorem closed (c : Chart f) (init : Input f) (ok : check c init = true) :
    early f c.k = true ∧ (∃ z ∈ c.rows, z.val = trim c.k init.val) ∧
    ∀ z ∈ c.rows, ∀ e ∈ c.events, ∃ u ∈ c.rows, u.val = advance c.k z.val e := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,contains,decide_eq_true_eq,
    List.mem_map] at ok
  exact ⟨ok.1.1,ok.1.2,ok.2⟩

theorem covers (c : Chart f) (q : Task f Y K) {init : Input f}
    (law : OriginLaw q init) (support : Supported c q) (checked : check c init = true)
    (s : State f Y → Prop) (reach : Flow.Reach q s) (x : State f Y) (hx : s x) :
    ∃ z ∈ c.rows, z.val = trim c.k x.1.val ∧ front z = front x.1 ∧
      z.val.raw = x.1.val.raw := by
  obtain ⟨h,base,step⟩ := closed c init checked
  have find : ∃ z ∈ c.rows, z.val = trim c.k x.1.val := by
    induction reach generalizing x with
    | start =>
      rw [law.first x hx]
      exact base
    | @advance s a o _ _ _ ih =>
      obtain ⟨y,hy,t⟩ := hx
      obtain ⟨z,m,u⟩ := ih y hy
      obtain ⟨v,b,w⟩ := step z m (a,o) (support y a o x t)
      refine ⟨v,b,?_⟩
      rw [w,law.receipt y a o x t,u]
      exact commute c.k y.1.val a o
  obtain ⟨z,m,e⟩ := find
  exact ⟨z,m,e,preserve c.k h z x.1 e,congrArg Packet.raw e⟩

-- One local check per representative supplies the numerical part of
-- every head. The bill for the full visible record is kept separate.
theorem transport {J : Type} [DecidableEq J] (d : Bridge.Rig f J)
    (B : Int) (z x : Input f) (i : Reg f) (same : front z = front x)
    (h : Bridge.Local d B z i)
    (room : Tariff.below (Bridge.limit d x i) d.ceiling) : Bridge.Local d B x i := by
  refine ⟨?_,room,?_,?_⟩
  · simpa only [Bridge.execute,same] using h.live
  · simpa only [Bridge.expr,same] using h.valid
  · simpa only [Bridge.expr,same] using h.budget

-- Enumerate the tree up to a caller-supplied depth and validate
-- closure independently. No recursive expansion after that depth.
private def burst {α : Type} (g : α → List Packet) : List α → List Packet
  | [] => []
  | x::t => g x ++ burst g t

def grow (k : Nat) (es : List (Reg f × Int)) : Nat → Packet → List Packet
  | 0, z => [trim k z]
  | d+1, z => trim k z :: burst (fun e => grow k es d (advance k z e)) es

def count (m : Nat) : Nat → Nat
  | 0 => 1
  | d+1 => 1 + m * count m d

private theorem width {α : Type} (g : α → List Packet) (n : Nat) (h : ∀ x, (g x).length = n)
    (l : List α) : (burst g l).length = l.length * n := by
  induction l with
  | nil => simp [burst]
  | cons x xs ih =>
    rw [burst,List.length_append,h x,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem generated (k : Nat) (es : List (Reg f × Int)) (depth : Nat) (z : Packet) :
    (grow k es depth z).length = count es.length depth := by
  induction depth generalizing z with
  | zero => rfl
  | succ d ih =>
    rw [grow,List.length_cons,width (fun e => grow k es d (advance k z e)) (count es.length d) (fun e => ih (advance k z e)),
      count,Nat.add_comm]

def build (k depth : Nat) (es : List (Reg f × Int)) (init : Input f) : Option (Chart f) :=
  let c : Chart f := ⟨k,(grow k es depth init.val).filterMap (admitInput f),es⟩
  if check c init then some c else none

theorem built (k depth : Nat) (es : List (Reg f × Int)) (init : Input f) (c : Chart f)
    (h : build k depth es init = some c) : check c init = true := by
  unfold build at h
  dsimp only at h
  split at h
  · next ok => exact (Option.some.inj h) ▸ ok
  · contradiction

end Window
