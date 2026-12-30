import Frozen

namespace Kernel
variable {I J Z : Type}

-- No input-dependent call generator, bias port or free injection.
-- Integer scales for key, write and decay correspond to U,H,T.
structure Frame (I J : Type) where
  key : J → Teacher.Expr I
  value : Teacher.Expr I
  write : Teacher.Expr I
  decay : Teacher.Expr I

structure Tick (I J : Type) where
  side : Bool → Frame I J
  force : Int
  radius : Int

structure Tape (I J : Type) where
  sites : List J
  U : Int
  H : Int
  T : Int
  steps : List (Tick I J)
  readout : Bool → J → Teacher.Expr I
  norm : Int
  den : Int
  error : Int

variable (t : Tape I J) (x : I → Int)

def coefficients (f : Frame I J) : Delta.Coeff J :=
  let K := fun i => Teacher.eval true x (f.key i)
  let B := Teacher.eval true x f.write
  let V := Teacher.eval true x f.value
  ⟨K,t.H * t.U * t.U,B,Teacher.eval true x f.decay,
   fun i => t.T * B * t.U * K i * V⟩

def tick (a : Tick I J) : Delta.Step J :=
  ⟨fun side => coefficients t x (a.side side),
    t.T * (t.H * t.U * t.U),a.force,a.radius⟩

def run : Delta.Run J :=
  ⟨t.sites,fun _ _ => 0,0,t.steps.map (tick t x),
    ⟨fun b i => Teacher.eval true x (t.readout b i), fun _ => 0, t.norm,t.den,t.error⟩⟩

def valid := t.sites.Nodup ∧ (∀ i, i ∈ t.sites) ∧
  0 < t.U ∧ 0 < t.H ∧ 0 < t.T ∧ 0 < t.den

theorem injection (f : Frame I J) (state : J → Int) (i : J) :
    let p := coefficients t x f
    Delta.num t.sites p state i =
      p.a * (t.H * t.U * t.U * state i - p.b * Delta.dot t.sites state p.k * p.k i) +
      t.T * p.b * t.U * p.k i * Teacher.eval true x f.value := rfl

theorem noBypass :
    (run t x).steps.length = t.steps.length ∧
    (∀ b i, (run t x).initial b i = 0) ∧
    ∀ b, (run t x).query.bias b = 0 := by
  exact ⟨List.length_map _,fun _ _ => rfl,fun _ => rfl⟩

structure Schema (I J : Type) where
  heads : I → Frozen.Plan I
  tapes : Nat → Tape I J
  legal : ∀ n, valid (tapes n)

def family (front : Z → I → Int) (s : Schema I J) : Frozen.Family Z I J :=
  ⟨s.heads,fun z n => run (s.tapes n) (front z)⟩

/- Stronger than pointwise agreement on the supplied calibration set.
   Every dynamic coefficient is a fixed expression of the same inputs. -/
theorem extensional (front : Z → I → Int) (s : Schema I J) (z y : Z)
    (same : front z = front y) (slot : Nat) :
    (family front s).runs z slot = (family front s).runs y slot := by
  simp only [family,same]

end Kernel
