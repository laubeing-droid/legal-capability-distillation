import Std
namespace ControlledScope120

inductive Speaker where | plaintiff | defendant | witness | court
deriving DecidableEq

structure Frame where
  speaker : Speaker
  source : Nat
  time : Nat
  level : Nat
deriving DecidableEq

inductive Formula where
  | atom (subject predicate : Nat)
  | neg (body : Formula)
  | conjunction (a b : Formula)
  | implies (guard conclusion : Formula)
  | report (frame : Frame) (quoted : Formula)
  | except (domain excluded : List Nat) (predicate : Nat)
deriving DecidableEq

structure World where
  fact : Nat → Nat → Bool
  speech : Frame → Formula → Bool

def sourceEval (w : World) : Formula → Bool
  | .atom a p => w.fact a p
  | .neg a => !sourceEval w a
  | .conjunction a b => sourceEval w a && sourceEval w b
  | .implies a b => !sourceEval w a || sourceEval w b
  | .report f q => w.speech f q
  | .except ys xs p => ys.all (fun y => decide (y ∈ xs) || w.fact y p)

inductive IR where
  | truth
  | fact (subject predicate : Nat)
  | neg (body : IR)
  | conjunction (a b : IR)
  | implies (a b : IR)
  | speech (frame : Frame) (original : Formula)
deriving DecidableEq

def targetEval (w : World) : IR → Bool
  | .truth => true
  | .fact a p => w.fact a p
  | .neg a => !targetEval w a
  | .conjunction a b => targetEval w a && targetEval w b
  | .implies a b => !targetEval w a || targetEval w b
  | .speech f q => w.speech f q

def forallIR (p : Nat) : List Nat → IR
  | [] => .truth
  | y::ys => .conjunction (.fact y p) (forallIR p ys)

theorem forallIR_semantics (w : World) (p : Nat) (ys : List Nat) :
    targetEval w (forallIR p ys) = ys.all (fun y => w.fact y p) := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [forallIR,targetEval,ih]

def compile : Formula → IR
  | .atom a p => .fact a p
  | .neg b => .neg (compile b)
  | .conjunction a b => .conjunction (compile a) (compile b)
  | .implies a b => .implies (compile a) (compile b)
  | .report f original => .speech f original
  | .except ys xs p => forallIR p (ys.filter (fun y => decide (y ∉ xs)))

theorem except_scope_exact (w : World) (ys xs : List Nat) (p : Nat) :
    targetEval w (compile (.except ys xs p)) =
      ys.all (fun y => decide (y ∈ xs) || w.fact y p) := by
  rw [compile,forallIR_semantics]
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    by_cases hx : y ∈ xs <;> simp [hx]

theorem compile_preserves (w : World) (f : Formula) :
    targetEval w (compile f) = sourceEval w f := by
  induction f with
  | atom a p => rfl
  | neg b ih => simp [compile,sourceEval,targetEval,ih]
  | conjunction a b ia ib => simp [compile,sourceEval,targetEval,ia,ib]
  | implies a b ia ib => simp [compile,sourceEval,targetEval,ia,ib]
  | report frame q _ => rfl
  | except ys xs p => exact except_scope_exact w ys xs p

theorem report_does_not_lift (w : World) (f : Frame) (q : Formula) :
    targetEval w (compile (.report f q)) = w.speech f q := rfl

def speechOnlyWorld : World :=
  ⟨fun _ _ => false, fun _ _ => true⟩

def assertedExemption : Formula := .atom 5 7
def plaintiffFrame : Frame := ⟨.plaintiff,1,12,1⟩
def defendantFrame : Frame := ⟨.defendant,2,13,1⟩

theorem reported_not_objective :
    targetEval speechOnlyWorld
      (compile (.report defendantFrame (.report plaintiffFrame assertedExemption))) = true ∧
    targetEval speechOnlyWorld (compile assertedExemption) = false := by decide

-- Exception removes the universal predicate requirement, not its polar
-- opposite. Both truth assignments on excluded members are admissible.
def yesOnExcept : World := ⟨fun _ _ => true,fun _ _ => false⟩
def noOnExcept : World := ⟨fun n _ => n != 1,fun _ _ => false⟩
theorem exception_does_not_assert_negation :
    sourceEval yesOnExcept (.except [1,2] [1] 7) = true ∧
    sourceEval noOnExcept (.except [1,2] [1] 7) = true ∧
    sourceEval yesOnExcept (.atom 1 7) = true ∧ sourceEval noOnExcept (.atom 1 7) = false := by decide

-- Unsettled scope choices retain all structures, rather than force a false
-- or true status. This does not select a legal rule among them.
def compileChoices (fs : List Formula) := fs.map compile
def choiceValues (w : World) (fs : List Formula) := (compileChoices fs).map (targetEval w)

theorem choices_preserved (w : World) (fs : List Formula) :
    choiceValues w fs = fs.map (sourceEval w) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [choiceValues,compileChoices,compile_preserves]

def unresolved (w : World) (fs : List Formula) : Bool :=
  (choiceValues w fs).isEmpty ||
    ((choiceValues w fs).contains true && (choiceValues w fs).contains false)

theorem two_meanings_not_forced :
    unresolved noOnExcept [.atom 1 7,.neg (.atom 1 7)] = true := by decide

-- An unrecognized speech act abstains; the admitted alphabet is supplied.
def project (catalog : List Nat) (token : Nat) : Option Nat :=
  if token ∈ catalog then some token else none
theorem project_unknown (catalog : List Nat) (token : Nat) (h : token ∉ catalog) :
    project catalog token = none := by simp [project,h]

end ControlledScope120
