import Scope
import Invoice

namespace Attach
open Clocked Bridge Tickets
variable {f : Origin.Image} {J Y K : Type} [DecidableEq J]
variable (d : Rig f J) (a : Slice f) (c : Window.Chart f) (qs : Points f)
variable (p : Cut.Plan f) (g : Panel.Registry f Y) (init : Input f) (B E F : Int)

-- Deny before arithmetic unless a separate authority supplies the finite
-- scope and the active receipt has the same identity as the certificate.
def check :=
  Scope.pinned a qs && Panel.verify d a c qs init B E &&
    Align.differential d a c F && Cut.test d a c p

def choose (rows : List (Reg f × Surface.Model)) (j : Nat) : List (Reg f) → Option (Reg f)
  | [] => none
  | i :: l =>
    some (Rate.pick (fun t k => -Capacity16.run
      ((Dispatch.find k rows).getD ⟨0,0,[]⟩) t) j i l)

def guarded (stamp : Panel.Stamp) (current : Panel.Stamp) (live : Bool)
    (rows : List (Reg f × Surface.Model)) (j : Nat) (l : List (Reg f)) :=
  if Panel.renew stamp current live then some (choose rows j l) else none

omit [DecidableEq J] in
theorem rejected (current : Panel.Stamp) (live : Bool)
    (rows : List (Reg f × Surface.Model)) (j : Nat) (l : List (Reg f))
    (bad : current ≠ g.bound ∨ live = false) :
    guarded g.bound current live rows j l = none := by
  have no : Panel.renew g.bound current live ≠ true := by
    intro h
    obtain ⟨u,v⟩ := Panel.fresh.mp h
    rcases bad with b|b
    · exact b u
    · rw [b] at v; contradiction
  rw [guarded,if_neg no]

theorem choice (active : Cut.test d a c p = true) (hd : full a = true)
    {x : State f Y} (hit : Panel.Hit d a c g F E x) (j : Nat) (l : List (Reg f)) :
    guarded g.bound (g.current x) (g.live x) (Dispatch.image a) j l =
      some (Shadow.chooseAt (Surface.extract (frozen a).c) j l) := by
  have access := Panel.fresh.mpr ⟨hit.stable,hit.live⟩
  rw [guarded,if_pos access]
  have same : (fun (t : Nat) (k : Reg f) => -Capacity16.run
      ((Dispatch.find k (Dispatch.image a)).getD ⟨0,0,[]⟩) t) =
      (fun t k => -Surface.eval (Surface.extract (frozen a).c k) t) := by
    funext t k
    rw [Tickets.readBack a hd k]
    exact congrArg Neg.neg (Cut.realized d a c p active hd k t).1
  cases l with
  | nil => rfl
  | cons i l => rw [choose,same]; rfl

def stampBits (s : Panel.Stamp) :=
  Tariff.listBits Tariff.natBits [s.source,s.version,s.contract,s.numeric,s.rights,s.parent]

def extra (A : Int) (N fan parents : Nat) (failed : List Tariff.Bill) :=
  let fields := Price.packet init + stampBits g.bound +
    Tariff.listBits Tariff.sint [A,B,E,F] + Tariff.natBits fan + Tariff.natBits parents
  let watch := 1 + parents * (max fan 1)^N
  let unit := Price.touch d a c.rows qs (c.events.map Prod.snd) c.k N
  (Tariff.series failed).work + (N+2)*(3*fields+watch*(fan+1)*unit)

end Attach
