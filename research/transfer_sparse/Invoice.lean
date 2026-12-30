import Price
import Posterior
import Cut
import Align

namespace Invoice
open Clocked Bridge Tickets Flow EndToEnd Walk Total
variable {f : Origin.Image} {J Y K : Type} [DecidableEq J]
variable (d : Rig f J) (a : Slice f) (c : Window.Chart f) (qs : Points f)
variable (p : Cut.Plan f) (N : Nat)

def payload :=
  Tariff.listBits (fun i : Reg f => Tariff.natBits i.val) p.ports +
  Tariff.listBits (Tariff.listBits Tariff.sint) p.edits + Tariff.sint p.tol +
  (a.c.heads.map (fun i => Capacity16.bits (Cut.model a i))).sum

def rect := (a.c.heads.map (fun i => Capacity16.fee (Cut.model a i))).sum

-- One construction and replay. Never charge an entire axis to a state.
def extra :=
  let g := Cut.spec d a c p
  let v := Price.touch d a c.rows qs (c.events.map Prod.snd) c.k N + payload a p
  let replay := Price.replay d a c.rows qs (c.events.map Prod.snd) c.k N
  let splice := c.rows.length * (p.edits.length+1)^2 * (p.ports.length+1)^2
  3*payload a p + rect a +
    (splice + (p.ports.length+1)^2 + p.edits.length + 1)*v +
    (Prune.budget g + 1)*(replay + (p.ports.length+1)*(Price.graph d a+1)*v)

def offline := Price.offline d a c.rows qs (c.events.map Prod.snd) c.k N + extra d a c qs p N
def step := Price.step d a c.rows qs (c.events.map Prod.snd) c.k N + 2*rect a

def reserve := Price.work d a c.rows qs (c.events.map Prod.snd) c.k N +
  extra d a c qs p N + (N+1)*(2*rect a)

def route (l : Nat) := offline d a c qs p N + (l+1)*step d a c qs N

theorem within {l : Nat} (h : l ≤ N) :
    route d a c qs p N l ≤ reserve d a c qs p N := by
  have le := Price.permit d a c.rows qs (c.events.map Prod.snd) c.k N l h
  have tail : (l+1)*(2*rect a) ≤ (N+1)*(2*rect a) := Nat.mul_le_mul_right (2*rect a) (Nat.succ_le_succ h)
  unfold route offline step reserve
  rw [Nat.mul_add]
  omega

theorem counted :
    Surface.cost (frozen a).c + c.rows.length*a.c.heads.length*a.c.probeFee ≤
      offline d a c qs p N ∧
    a.c.heads.length * (d.ceiling.work + d.ceiling.work) ≤ step d a c qs N := by
  refine ⟨Nat.le_trans (Nat.add_le_add_right (Surface.metered (frozen a).c).2 _) ?_,?_⟩
  · exact Nat.le_trans (Price.frontPaid d a c.rows qs (c.events.map Prod.snd) c.k N)
      (Nat.le_add_right _ _)
  · exact Nat.le_trans (Price.held d a c.rows qs (c.events.map Prod.snd) c.k N)
      (Nat.le_add_right _ _)

variable (sub : Bind.Case f Y K) (init : Input f) (r : Fast.Trial (State f Y) (Reg f))

-- Project the old induction only onto its numerical conclusion.
include a in
theorem regret {F : Int} (ev : Evidence d (machine sub init r) F)
    {x z : State f Y} {t : Log f Y} {u : State f Y → Prop} {e cap}
    (hx : (machine sub init r).start x)
    (rep : Report (machine sub init r) cap e N (machine sub init r).start x t u z)
    (v : Rival (State f Y) (Reg f)) :
    expense d sub init r v (machine sub init r).start x t ≤
      prior d sub init r v (machine sub init r).start x t + (N:Int)*(F+F) := by
  have live : Reach (machine sub init r) (machine sub init r).start := .start ⟨x,hx⟩
  have err := (Walk.history d a sub init r ev v _ x t live hx rep.log).2
  have pos := Int.le_trans (LegalAnonymizer.Spec.DistillationBound.iabs_nonneg _)
    (ev _ live x hx (machine sub init r).defaultAct).2.1
  exact Int.le_trans err (Int.add_le_add (Int.le_refl _) (Int.mul_le_mul_of_nonneg_right
    (show (t.length:Int) ≤ (N:Int) by have k := rep.length; omega) (Int.add_nonneg pos pos)))

end Invoice
