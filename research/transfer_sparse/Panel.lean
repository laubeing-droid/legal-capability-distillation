import Tickets
import Window

namespace Panel
open Bridge Clocked Tickets LegalAnonymizer.Spec.DistillationBound

variable {f : Origin.Image} {J Y K : Type} (d : Rig f J) (a : Slice f) (c : Window.Chart f)

-- A stamp contains the full identity records or their verified handles.
-- A handle is valid only in the authority's current registry.
structure Stamp where
  source : Nat
  version : Nat
  contract : Nat
  numeric : Nat
  rights : Nat
  parent : Nat
  deriving DecidableEq

def renew (expected actual : Stamp) (alive : Bool) :=
  decide (actual = expected) && alive

theorem fresh {e r : Stamp} {b : Bool} :
    renew e r b = true ↔ r = e ∧ b = true := by simp [renew]

-- The new packet must pay its own bill even when its projection is old.
def header (z : Input f) := a.c.heads.all fun i => Validate.fits d z i

def coordinate (k : Nat) (z : Input f) : Nat :=
  let pkt := Window.trim k z.val
  match pkt.seen with
  | [] => ((pkt.raw[0]?).getD 0).toNat
  | l => digits (2^a.coordinate) l

theorem position {k : Nat} {z x : Input f} (e : z.val = Window.trim k x.val) :
    pos a z = coordinate a k x := by
  unfold pos coordinate
  rw [e]
  rfl

def index (q : Clocked.Task f Y K) (s : State f Y → Prop) :=
  coordinate a c.k (q.encode s)

def value (j : Nat) (i : Reg f) := Surface.eval (Surface.extract (frozen a).c i) j

-- Check all pairs once. Any subset actually offered can be used.
def separate (E : Int) (j : Nat) :=
  a.c.heads.all fun i => a.c.heads.all fun l =>
    decide (l = i ∨ value a j i < value a j l ∨ 2*E < value a j i - value a j l)

variable [DecidableEq J]

def row (B E : Int) (z : Input f) :=
  decide (pos a z ≤ a.c.n) && separate a E (pos a z) &&
    a.c.heads.all fun i => Validate.check d B z i &&
      decide (iabs (value a (pos a z) i - Bridge.score d z i) ≤ a.c.noise)

def verify (qs : Points f) (init : Input f) (B E : Int) :=
  Window.check c init && header d a init && Tickets.check d a B qs &&
    c.rows.all (row d a B E)

structure Registry (f : Origin.Image) (Y : Type) where
  bound : Stamp
  current : State f Y → Stamp
  live : State f Y → Bool

def gate (g : Registry f Y) (x : State f Y) :=
  renew g.bound (g.current x) (g.live x) && header d a x.1

structure Host (q : Clocked.Task f Y K) (g : Registry f Y) : Prop where
  events : Window.Supported c q
  initial : ∀ x, q.start x → renew g.bound (g.current x) (g.live x) = true
  entered : ∀ x i o y, q.transfer x i o y → gate d a g y = true
  menu : ∀ s, (q.options s).length ≤ a.c.heads.length

omit [DecidableEq J] in
theorem offered (q : Clocked.Task f Y K) (g : Registry f Y) (h : Host d a c q g)
    (s : State f Y → Prop) : (Flow.menu q s).length ≤ a.c.heads.length := by
  classical
  unfold Flow.menu
  split
  · exact Nat.le_trans (List.length_filter_le _ _) (h.menu s)
  · simp

structure Hit (g : Registry f Y) (B E : Int) (x : State f Y) : Prop where
  stable : g.current x = g.bound
  live : g.live x = true
  witness : ∃ z ∈ c.rows, z.val = Window.trim c.k x.1.val ∧ front z = front x.1 ∧
    pos a z = coordinate a c.k x.1
  inside : coordinate a c.k x.1 ≤ a.c.n
  apart : separate a E (coordinate a c.k x.1) = true
  result : ∀ i, Result d B x.1 i ∧
    iabs (value a (coordinate a c.k x.1) i - Bridge.score d x.1 i) ≤ a.c.noise

variable {qs : Points f} {init : Input f} {B E : Int}
variable {q : Clocked.Task f Y K} {g : Registry f Y}

theorem cover (ver : verify d a c qs init B E = true) (good : Check d)
    (h : Host d a c q g) (law : OriginLaw q init)
    (s : State f Y → Prop) (rs : Flow.Reach q s) (x : State f Y) (hx : s x) :
    Hit d a c g B E x := by
  simp only [verify,Bool.and_eq_true,List.all_eq_true] at ver
  have entered : gate d a g x = true := by
    cases rs with
    | start _ =>
      unfold gate
      rw [Bool.and_eq_true]
      refine ⟨h.initial x hx,?_⟩
      rw [law.first x hx]
      exact ver.1.1.2
    | advance _ _ _ =>
      obtain ⟨y,_,t⟩ := hx
      exact h.entered _ _ _ _ t
  obtain ⟨z,mem,t,eq,_⟩ := Window.covers c q law h.events ver.1.1.1 s rs x hx
  have tk := ver.1.2
  simp only [Tickets.check,Bool.and_eq_true] at tk
  have hd : full a = true := tk.1.1.2
  have posEq := position a t
  simp only [gate,Bool.and_eq_true] at entered
  obtain ⟨l,r⟩ := entered
  obtain ⟨e,v⟩ := fresh.mp l
  have guard := ver.2 z mem
  simp only [row,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,posEq] at guard
  refine ⟨e,v,⟨z,mem,t,eq,posEq⟩,guard.1.1,guard.1.2,?_⟩
  intro i
  have m := allHeads a hd i
  have room : Tariff.below (limit d x.1 i) d.ceiling := by
    unfold Tariff.below
    exact of_decide_eq_true (List.all_eq_true.mp r i m)
  have hz := guard.2 i m
  have sample := (Validate.reflects d B z i).mp hz.1
  refine ⟨certified d good _ _ (Window.transport d B z x.1 i eq sample room),?_⟩
  simpa only [Bridge.score,expr,eq] using hz.2

end Panel
