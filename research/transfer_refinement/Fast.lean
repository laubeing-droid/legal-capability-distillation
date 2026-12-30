import Release
import Wiring
import Lattice

namespace Fast
open Wiring Program Flow SystemProof Evolution Total LegalAnonymizer.Spec.DistillationBound
variable {I X O K Z J : Type} [DecidableEq I]

/- This is the information passed to the extractor. No source coefficients,
   no hidden outcomes and no oracle for future responses. -/
structure Trial (X I : Type) where
  probes : Reads I
  config : (X → Prop) → Instance I
  fixed : Nat
  overhead : Nat
  probeFee : Nat
  bitFee : Nat
  width : Nat
  eps : Int
  eta : Int
  inputRadius : (X → Prop) → I → Int

def rows (l : List (Port I)) (a : Trial X I) := observations a.probes l
def fitCost (l : List (Port I)) (a : Trial X I) :=
  (1 + a.probeFee) * Recover.bill (rows l a) +
    (1 + a.bitFee) * (a.width + 1) * Recover.work (rows l a)

def revision (l : List (Port I)) (a : Trial X I) : Revision X I :=
  ⟨0,fun _ => Recover.compileGraph (rows l a), a.config, a.fixed + fitCost l a, a.overhead⟩

def design (d : Teacher.Design Z I) : Teacher.Design Z I :=
  { d with bits := 0, decode := fun _ => [] }

structure Subject (X Z I O K : Type) where
  base : Job X Z I O K
  graph : List (Cell I)
  cfg : Teacher.Source Z I I
  d : Teacher.Design Z I

variable (p : Subject X Z I O K)
def skeleton := p.graph.map Cell.toPort
def src := Wiring.frozen p.graph p.cfg
def original := Total.source p.base (src p) (design p.d)
def job (a : Trial X I) := install (original p) (revision (skeleton p) a)
def witnesses (a : Trial X I) := p.graph.map (device a.probes)

theorem oneFile (a : Trial X I) :
    (job p a).fit.code = 0 ∧
    (job p a).fit.ops = Recover.compileGraph (rows (skeleton p) a) ∧
    (job p a).setup = a.fixed + fitCost (skeleton p) a := by
  have k : (job p a).fit.code < 2 ^ (0 : Nat) := Compiler.storage (job p a).fit
  rw [Nat.pow_zero] at k
  exact ⟨by omega,rfl,rfl⟩

def instruments (a : Trial X I) := ∀ d, d ∈ witnesses p a →
  (d.samples.tests.map Prod.fst).Nodup ∧
  iabs (Recover.pre d (seed (fun _ => 0)) - d.samples.origin) ≤ a.eps ∧
  iabs (d.residual (seed (fun _ => 0))) ≤ a.eta ∧
  ∀ e, e ∈ d.samples.tests →
    iabs (Recover.pre d (Recover.pulse e.1) - e.2) ≤ a.eps ∧
    iabs (d.residual (Recover.pulse e.1)) ≤ a.eta

def remainder (eta : Int) : List (Recover.Device I) → Bank I → Prop
  | [], _ => True
  | d :: l, y => iabs (d.residual y) ≤ eta ∧
      remainder eta l (step true y (Recover.actual d y))

theorem measuredGraph (a : Trial X I) (h : instruments p a) (x : Bank I)
    (valid : remainder a.eta (witnesses p a) x) :
    Recover.Valid (witnesses p a) (a.eps+a.eta) a.eta x := by
  suffices ∀ l : List (Recover.Device I), (∀ d, d ∈ l → d ∈ witnesses p a) →
      ∀ y, remainder a.eta l y → Recover.Valid l (a.eps+a.eta) a.eta y from
    this _ (fun _ t => t) _ valid
  intro l
  induction l with
  | nil => exact fun _ _ _ => True.intro
  | cons d l ih =>
    intro members y ok
    obtain ⟨u,g,j,k⟩ := h d (members d (by simp))
    rw [remainder] at ok
    rw [Recover.Valid]
    exact ⟨u,Recover.calibrate d a.eps a.eta u g j k,ok.1,
      ih (fun i e => members i (by simp [e])) _ ok.2⟩

def seedAt (z : Z) := seed (p.cfg.front z)
def recurrence (a : Trial X I) (y : Bank I) (b : I → Int) :=
  Recover.radii (rows (skeleton p) a) (a.eps+a.eta) a.eta y b

theorem wiringBound (a : Trial X I) (h : instruments p a) (z : Z) (y : Bank I) (b : I → Int)
    (res : remainder a.eta (witnesses p a) (seedAt p z))
    (start : Near (seedAt p z) y b) (side : Bool) (i : I) :
    iabs ((job p a).fit.teacher z i - Program.read (run side (job p a).fit.ops y i)) ≤
      recurrence p a y b i := by
  have bound := Recover.recovered _ _ _ _ _ _ (measuredGraph p a h _ res) start side i
  unfold witnesses at bound
  rw [Wiring.erase] at bound
  change iabs (Teacher.truth (src p) z i - Program.read (run side (job p a).fit.ops y i)) ≤ _
  unfold src
  rw [Wiring.alignment a.probes]
  exact bound
end Fast
