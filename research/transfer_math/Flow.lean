import Compiler
import SystemProof
import Dynamics

/- The controller sees the posterior only. Classical guards describe
   relations; executable instances require decision procedures. -/
namespace Flow
open Dynamics Program Contracts SystemProof LegalAnonymizer.Spec.DistillationBound
variable {X Z I O K : Type} [DecidableEq I]

structure Job (X Z I O K : Type) where
  fit : Compiler.Fit Z I
  raw : X → Z
  encode : (X → Prop) → Z
  blur : (X → Prop) → I → Int
  config : (X → Prop) → Instance I
  start : X → Prop
  options : (X → Prop) → List I
  defaultAct : I
  rights : X → I → Prop
  transfer : X → I → O → X → Prop
  fee : X → I → O → X → Nat
  ceiling : Nat
  need : X → List K
  check : X → K → Bool
  overhead : Nat
  setup : Nat

variable (p : Job X Z I O K)

def verified (x : X) := ∀ k, k ∈ p.need x → p.check x k = true
def world : World X I O where
  permitted x a := p.rights x a ∧
    ∀ o y, p.transfer x a o y → p.fee x a o y ≤ p.ceiling
  move := p.transfer
  done := verified p
  defaultAct := p.defaultAct

def obs := visible (world p)
def ready (s : X → Prop) := (obs p).goal s
def next (s : X → Prop) (a : I) (o : O) := post (world p) s a o

inductive Reach : (X → Prop) → Prop where
  | start : (∃ x, p.start x) → Reach p.start
  | advance {s a o} : Reach s → (obs p).legal s a →
      (obs p).possible s a o → Reach (next p s a o)

omit [DecidableEq I] in
theorem inhabited {s : X → Prop} (h : Reach p s) : ∃ x, s x := by
  cases h with
  | start live => exact live
  | advance _ _ live => exact live

def net (s : X → Prop) : Instance I :=
  { p.config s with ops := p.fit.ops, center := p.fit.center (p.encode s) }

def funds (s : X → Prop) :=
  Fits (net p s).resident (net p s).budget (before (net p s))
def openFor (s : X → Prop) := ¬ ready p s ∧ funds p s

open Classical in
noncomputable def menu (s : X → Prop) :=
  if openFor p s then (p.options s).filter (fun a => decide ((obs p).legal s a)) else []

theorem offered (s : X → Prop) (a : I) :
    a ∈ menu p s ↔ openFor p s ∧ a ∈ p.options s ∧ (obs p).legal s a := by
  classical
  by_cases h : openFor p s <;> simp [menu,h]

noncomputable def score (s : X → Prop) (i : I) := read (result (net p s) i)
noncomputable def radiusAt (s : X → Prop) (i : I) :=
  p.blur s i + p.fit.error (p.encode s) i + deviation (net p s) i
def teacher (x : X) (i : I) := p.fit.teacher (p.raw x) i

noncomputable def select (s : X → Prop) : Option I :=
  match menu p s with
  | [] => none
  | a :: rest => some (Rate.pick (fun t i => -score p t i) s a rest)

theorem selection (s : X → Prop) :
    match select p s with
    | none => menu p s = []
    | some a => a ∈ menu p s ∧ ∀ i, i ∈ menu p s → score p s i ≤ score p s a := by
  unfold select
  cases h : menu p s with
  | nil => rfl
  | cons a rest =>
    have b := Rate.pickBest (fun t i => -score p t i) s a rest
    refine ⟨b.1, ?_⟩
    intro i hi
    have k := b.2 i hi
    exact Int.le_of_neg_le_neg k

structure Inputs : Prop where
  sensing : ∀ s, Reach p s → ∀ x, s x → ∀ i,
    (p.fit.cost i).d (p.raw x) (p.encode s) ≤ p.blur s i
  complete : ∀ s, Reach p s → ∀ a, (obs p).legal s a → a ∈ p.options s

theorem calibrated (h : Inputs p) {s : X → Prop} (hs : Reach p s) (f : funds p s)
    (x : X) (hx : s x) (i : I) :
    iabs (teacher p x i - score p s i) ≤ radiusAt p s i := by
  have left := (p.fit.sound i).1 (p.raw x) (p.encode s)
  have right := (p.fit.sound i).1 (p.encode s) (p.raw x)
  rw [(p.fit.cost i).sym] at right
  have delta := h.sensing s hs x hx i
  dsimp only at left right
  have a : iabs (teacher p x i - p.fit.teacher (p.encode s) i) ≤ p.blur s i := by
    apply (iabs_le_iff _ _).mpr
    unfold teacher
    omega
  have b := Compiler.precision p.fit (p.encode s) i
  have c : iabs (score p s i - p.fit.mid (p.encode s) i) ≤ deviation (net p s) i :=
    (joint (net p s) f).intervals i
  rw [iabs_sub_comm] at c
  exact distillation_pointwise_triangle _ _ _ _ _
    (distillation_pointwise_triangle _ _ _ _ _ a b) c

structure Decision (s : X → Prop) (a : I) : Prop where
  active : openFor p s
  legal : (obs p).legal s a
  listed : ∀ i, i ∈ menu p s ↔ (obs p).legal s i
  record : Certificate (net p s)
  fidelity : ∀ x, s x → ∀ i, iabs (teacher p x i - score p s i) ≤ radiusAt p s i
  regret : ∀ x, s x → ∀ i, (obs p).legal s i →
    teacher p x i - teacher p x a ≤ radiusAt p s i + radiusAt p s a

theorem decideStep (h : Inputs p) {s : X → Prop} (hs : Reach p s) {a : I}
    (pick : select p s = some a) : Decision p s a := by
  have m := selection p s
  rw [pick] at m
  have ha := (offered p s a).mp m.1
  have listed (i : I) : i ∈ menu p s ↔ (obs p).legal s i := by
    rw [offered]
    exact ⟨fun l => l.2.2, fun l => ⟨ha.1,h.complete s hs i l,l⟩⟩
  have cal := calibrated p h hs ha.1.2
  refine ⟨ha.1,ha.2.2,listed,joint _ ha.1.2,cal,?_⟩
  intro x hx i legal
  have best := m.2 i ((listed i).mpr legal)
  have l := (iabs_le_iff _ _).mp (cal x hx i)
  have r := (iabs_le_iff _ _).mp (cal x hx a)
  omega

/-- No deleted successful option at a funded, nonterminal prefix. -/
theorem keep (h : Inputs p) {s : X → Prop} (hs : Reach p s) (f : openFor p s)
    (n : Nat) (a : I) (ok : First (obs p) n s a) :
    a ∈ menu p s ∧ ∀ o, (obs p).possible s a o →
      Reach p (next p s a o) ∧ Trajectory.viable (obs p) n (next p s a o) :=
  ⟨(offered p s a).mpr ⟨f,h.complete _ hs a ok.1.1,ok.1.1⟩,
    fun o ho => ⟨.advance hs ok.1.1 ho, ok.2 o ho⟩⟩

end Flow
