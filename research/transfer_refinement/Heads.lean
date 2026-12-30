import Kernel
import Stair

namespace Heads
variable {I J : Type}

/-- Aligned internal interface, after the projections, gate functions,
    convolution and normalization. A pin has one shared source and only
    one permitted change on the surrogate side: requantization. -/
structure Pin (I : Type) where
  addr : I
  stride : Nat

def port (w : Nat) (b : Bool) (p : Pin I) : Teacher.Expr I :=
  if b then .input p.addr else
  let d := (p.stride:Int) + 1
  .scale (fun _ => d) (Stair.lower p.addr (Delta.nearest d) (-(w:Int)) (w+w))

def envelope (w : Nat) (x : I → Int) :=
  ∀ i, -(w:Int) ≤ x i ∧ x i ≤ (w:Int)

theorem pinValue (p : Pin I) (w : Nat) (x : I → Int) (h : envelope w x) :
    let d := (p.stride:Int)+1
    Teacher.eval true x (port w true p) = x p.addr ∧
    Teacher.eval true x (port w false p) = d * Delta.nearest d (x p.addr) := by
  refine ⟨rfl,?_⟩
  have a := h p.addr
  simp only [port,Bool.false_eq_true,if_false,Teacher.eval]
  rw [Stair.saturating _ _ _ _ _ a.1]
  rw [show min (x p.addr) (-(w:Int) + ((w+w:Nat):Int)) = x p.addr by omega]

structure Token (I J : Type) where
  key : J → Pin I
  value : J → Pin I
  write : Pin I
  decay : Pin I
  force : J → Int
  radius : J → Int

def frame (w : Nat) (t : Token I J) (c : J) (b : Bool) : Kernel.Frame I J :=
  ⟨fun i => port w b (t.key i),port w b (t.value c),port w b t.write,port w b t.decay⟩

def event (w : Nat) (c : J) (t : Token I J) : Kernel.Tick I J :=
  ⟨frame w t c,t.force c,t.radius c⟩

structure Head (I J : Type) where
  sites : List J
  U : Int
  H : Int
  T : Int
  tokens : List (Token I J)
  query : J → Pin I
  norm : Int
  den : Int
  error : J → Int

def tape (w : Nat) (h : Head I J) (c : J) : Kernel.Tape I J :=
  ⟨h.sites,h.U,h.H,h.T,h.tokens.map (event w c),
    fun b i => port w b (h.query i),h.norm,h.den,h.error c⟩

/-- Any two columns originate from the same history. Before rounding,
    every 2-by-2 minor of the injected matrix vanishes. -/
theorem joint (w : Nat) (h : Head I J) (c e : J) (t : Token I J)
    (x : I → Int) (b : Bool) (i j : J) :
    let a := tape w h c
    let d := tape w h e
    let p := Kernel.coefficients a x (frame w t c b)
    let q := Kernel.coefficients d x (frame w t e b)
    a.readout = d.readout ∧ p.k = q.k ∧ p.b = q.b ∧ p.a = q.a ∧
    p.inject i * q.inject j = p.inject j * q.inject i := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  simp only [Kernel.coefficients,tape,frame]
  ac_rfl

structure Bundle (I J : Type) where
  w : Nat
  plans : I → Frozen.Plan I
  group : Nat → Head I J
  route : Nat → Nat × J
  legal : ∀ g c, Kernel.valid (tape w (group g) c)

def schema (s : Bundle I J) : Kernel.Schema I J :=
  ⟨s.plans,fun n => tape s.w (s.group (s.route n).1) (s.route n).2,
   fun n => s.legal (s.route n).1 (s.route n).2⟩

end Heads
