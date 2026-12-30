import Clocked
import Engine

namespace Bind
open Clocked Fast
variable {f : Origin.Image} {Y K : Type}
abbrev Case (f : Origin.Image) (Y K : Type) :=
  Subject (State f Y) (Input f) (Reg f) Int K

-- Assign consecutive public probe addresses. The calibration server
-- reads the frozen row, never a candidate or the hidden task outcome.
def number {I : Type} : Nat → List (Wiring.Cell I) → List (Wiring.Cell I)
  | _, [] => []
  | j, c::cs => {c with serial := j} :: number (j+1) cs

def internal {I : Type} [DecidableEq I] (c : Wiring.Cell I) (arg : Option I) :=
  let d := Wiring.device (fun _ _ => 0) c
  Recover.pre d (match arg with
    | none => Program.seed (fun _ => 0)
    | some j => Recover.pulse j)

def probe {I : Type} [DecidableEq I] (cs : List (Wiring.Cell I)) : Wiring.Reads I :=
  fun j arg => match cs[j]? with
    | none => 0
    | some c => internal c arg

private theorem lower {I : Type} (cs : List (Wiring.Cell I)) (j : Nat) (c : Wiring.Cell I)
    (h : c ∈ number j cs) : j ≤ c.serial := by
  induction cs generalizing j with
  | nil => simp [number] at h
  | cons a cs ih =>
    rw [number] at h
    rcases List.mem_cons.mp h with e|e
    · subst c
      exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_succ _) (ih _ e)

theorem numbered {I : Type} (cs : List (Wiring.Cell I)) (j i : Nat)
    (c : Wiring.Cell I) (mem : c ∈ number j cs) (pos : c.serial = j+i) :
    (number j cs)[i]? = some c := by
  induction cs generalizing j i with
  | nil => simp [number] at mem
  | cons a cs ih =>
    rw [number] at mem
    rcases List.mem_cons.mp mem with h | h
    · subst c
      have t : j = j+i := pos
      have r : i = 0 := by omega
      subst i
      rfl
    · have ge := lower cs (j+1) c h
      cases i with
      | zero => omega
      | succ i =>
        exact ih (j+1) i h (by omega)

variable (p : Case f Y K) (init : Input f)

-- The legacy fields raw, encode, front, center and measured are not used.
-- visible is an abstract representative. The runtime sees the public packet.
noncomputable def bindCase : Case f Y K :=
  {p with
    base := {p.base with raw := Prod.fst, encode := visible init, blur := fun _ _ => 0}
    cfg := {p.cfg with front := front, measured := fun i n => front (p.cfg.site i n)}
    d := {p.d with center := front}
    graph := number 0 p.graph}

def exactTrial (a : Trial (State f Y) (Reg f)) :=
  {a with probes := probe (number 0 p.graph), eps := 0, inputRadius := fun _ _ => 0}

theorem observed (a : Trial (State f Y) (Reg f))
    (c : Wiring.Cell (Reg f)) (mem : c ∈ number 0 p.graph) (arg : Option (Reg f)) :
    (exactTrial p a).probes c.serial arg = internal c arg := by
  have m := numbered p.graph 0 c.serial c mem (by omega)
  simp only [exactTrial,probe,m]

theorem imported (law : OriginLaw p.base init) :
    OriginLaw (original (bindCase p init)) init := ⟨law.first,law.receipt⟩

theorem sensor (law : OriginLaw p.base init) :
    Interfaces.sensor (original (bindCase p init)) := by
  intro s hs x hx i
  have e := unique _ (imported p init law) s hs x hx
  let u := original (bindCase p init)
  change (u.fit.cost i).d x.1 (visible init s) ≤ 0
  rw [e,(u.fit.cost i).diag]
  exact Int.le_refl _

theorem onState (law : OriginLaw p.base init) (a : Trial (State f Y) (Reg f))
    (s : State f Y → Prop) (h : Flow.Reach (job (bindCase p init) a) s)
    (x : State f Y) (hx : s x) :
    (Flow.net (job (bindCase p init) a) s).center = front x.1 := by
  have e := unique (job (bindCase p init) a) (z := init) ⟨law.first,law.receipt⟩ s h x hx
  exact congrArg front e

def coarse (x : Reg f → Int) (i : Reg f) := x i / 2 + x i / 2

noncomputable def install (a : Trial (State f Y) (Reg f)) :=
  {exactTrial p a with config := fun s =>
    let now := front (visible init s)
    {a.config s with center := now, old := coarse now, proposed := now, width := fun _ => 0}}

theorem stages (law : OriginLaw p.base init) (a : Trial (State f Y) (Reg f))
    (s : State f Y → Prop)
    (h : Flow.Reach (job (bindCase p init) (install p init a)) s)
    (x : State f Y) (hx : s x) :
    let net := Flow.net (job (bindCase p init) (install p init a)) s
    net.old = coarse (front x.1) ∧ net.proposed = front x.1 ∧ net.center = front x.1 := by
  have e := onState p init law (install p init a) s h x hx
  exact ⟨congrArg coarse e,e,e⟩

end Bind
