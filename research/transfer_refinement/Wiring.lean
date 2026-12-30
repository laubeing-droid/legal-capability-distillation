import Teacher
import Recover

/- Compile the *witness* into the existing frozen teacher syntax. The only
   deployment inputs are the skeleton and the measured ports. The proof
   does not hand source weights or the residual expressions to Recover. -/
namespace Wiring
open Program Teacher
variable {I Z : Type}

structure Port (I : Type) where
  serial : Nat
  dest : I
  rect : Bool
  pins : List I

structure Cell (I : Type) extends Port I where
  bias : Int
  coeff : I → Int
  extra : Teacher.Expr I

abbrev Reads (I : Type) := Nat → Option I → Int

def measured (h : Reads I) (p : Port I) : Recover.Row I :=
  ⟨p.dest,p.rect,h p.serial none,p.pins.map (fun i => (i,h p.serial (some i)))⟩

def device (h : Reads I) (c : Cell I) : Recover.Device I :=
  ⟨measured h c.toPort, c.bias, c.coeff,
    fun x => Teacher.eval true (fun i => Program.read (x i)) c.extra⟩

def observations (h : Reads I) (p : List (Port I)) := p.map (measured h)

theorem erase (h : Reads I) (p : List (Cell I)) :
    Recover.observed (p.map (device h)) = observations h (p.map Cell.toPort) := by
  simp only [Recover.observed,observations,List.map_map]
  rfl

def substExpr (v : I → Expr I) : Expr I → Expr I
  | .input i => v i
  | .bias c => .bias c
  | .scale c e => .scale c (substExpr v e)
  | .sum e g => .sum (substExpr v e) (substExpr v g)
  | .act e => .act (substExpr v e)
  | .product a b e g => .product a b (substExpr v e) (substExpr v g)

theorem substitution (x : I → Int) (v : I → Expr I) (u : I → Int)
    (eq : ∀ i, eval true x (v i) = u i) (e : Expr I) :
    eval true x (substExpr v e) = eval true u e := by
  induction e <;> simp only [substExpr,eval,eq,*]

def inputs (v : I → Expr I) (w : I → Int) : List I → Expr I
  | [] => .bias (fun _ => 0)
  | i :: t => .sum (.scale (fun _ => w i) (v i)) (inputs v w t)

def node (v : I → Expr I) (c : Cell I) : Expr I :=
  let a := Expr.sum (.sum (.bias (fun _ => c.bias)) (substExpr v c.extra))
    (inputs v c.coeff c.pins)
  if c.rect then .act a else a

theorem affine (h : I → Int) (x : I → Int) (v : I → Expr I) (y : Bank I)
    (eq : ∀ i, eval true x (v i) = Program.read (y i)) (w : I → Int) (ids : List I) :
    eval true x (inputs v w ids) =
      (terms true y (Recover.wired w (ids.map (fun i => (i,h i))))).sum := by
  induction ids with
  | nil => rfl
  | cons i t ih =>
    unfold Recover.wired at ih ⊢
    simp only [inputs,eval,eq,List.map_cons,terms,List.sum_cons,ih]

theorem nodeExact (h : Reads I) (x : I → Int) (v : I → Expr I) (y : Bank I)
    (eq : ∀ i, eval true x (v i) = Program.read (y i)) (c : Cell I) :
    eval true x (node v c) =
      Program.read (record true y (Recover.actual (device h c) y)) := by
  have a := affine (fun i => h c.serial (some i)) x v y eq c.coeff c.pins
  have b := substitution x v (fun i => Program.read (y i)) eq c.extra
  unfold node
  cases flag : c.rect <;>
    simp only [flag,eval,Program.read,record,Recover.actual,device,measured,
      List.sum_cons,Program.act,if_true,Bool.false_eq_true,if_false] at *
    <;> rw [a,b]

variable [DecidableEq I]
def emit : List (Cell I) → (I → Expr I) → I → Expr I
  | [], v => v
  | c :: p, v => emit p (put v c.dest (node v c))

theorem circuit (h : Reads I) (x : I → Int) (p : List (Cell I)) (v : I → Expr I)
    (y : Bank I) (eq : ∀ i, eval true x (v i) = Program.read (y i)) :
    ∀ i, eval true x (emit p v i) =
      Program.read (Recover.truth (p.map (device h)) y i) := by
  induction p generalizing v y with
  | nil => exact eq
  | cons c p ih =>
    rw [emit,List.map_cons,Recover.truth]
    apply ih
    intro i
    by_cases hi : i = c.dest
    · subst i
      simp only [step,put,Recover.actual,device,measured,if_true]
      exact nodeExact h x v y eq c
    · simp only [step,put,Recover.actual,device,measured,if_neg hi]
      exact eq i

def frozen (p : List (Cell I)) (cfg : Source Z I I) : Source Z I I :=
  { cfg with head := emit p Expr.input }

theorem alignment (h : Reads I) (p : List (Cell I)) (cfg : Source Z I I) (z : Z) (i : I) :
    Teacher.truth (frozen p cfg) z i =
      Program.read (Recover.truth (p.map (device h)) (seed (cfg.front z)) i) :=
  circuit h (cfg.front z) p Expr.input (seed (cfg.front z))
    (by intro j; simp [seed,eval,Program.read,Program.act]) i

end Wiring
