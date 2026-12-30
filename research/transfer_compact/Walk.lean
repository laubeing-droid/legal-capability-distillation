import Requests
import Shadow

namespace Walk
open Clocked Bridge EndToEnd Flow LegalAnonymizer.Spec.DistillationBound
variable {f : Origin.Image} {J Y K : Type} [DecidableEq J]
variable (d : Rig f J) (a : Slice f)
abbrev Log (f : Origin.Image) (Y : Type) := History (Reg f) Int (State f Y)

def pair (z : Input f) (i : Reg f) (b : Bool) :=
  debit d z i ((execute d z i b).getD (0,0)).2

def overhead := Requests.extra d a + 2*(a.c.fuel+2)*Surface.unitFee a.c

def usage (z : Input f) (i : Reg f) :=
  (pair d z i true).work + (pair d z i false).work + overhead d a

def reserve := d.ceiling.work + d.ceiling.work + overhead d a
def budget := a.c.heads.length * reserve d a
def bill (z : Input f) := (a.c.heads.map (usage d a z)).sum

def spent : Input f → Log f Y → Nat
  | z, [] => bill d a z
  | z, (_,_,y)::t => bill d a z + spent y.1 t

theorem each {B : Int} {z : Input f} {i : Reg f} (h : Result d B z i) (b : Bool) :
    Tariff.below (pair d z i b) d.ceiling := by
  obtain ⟨r,e,_,bnd⟩ := h.2.2 b
  rw [pair,e]
  exact
    (show Tariff.below (debit d z i r.2) d.ceiling from bnd)

private theorem sumBound {I : Type} (l : List I) (g : I → Nat) (k : Nat)
    (h : ∀ i, g i ≤ k) : (l.map g).sum ≤ l.length*k := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (l.length*k)]
    exact Nat.add_le_add (h i) ih

theorem batch {B : Int} {z : Input f} (h : ∀ i, Result d B z i) : bill d a z ≤ budget d a := by
  exact sumBound _ _ _ (fun i => Nat.add_le_add (Nat.add_le_add (each d (h i) true).1
    (each d (h i) false).1) (Nat.le_refl _))

variable (p : Bind.Case f Y K) (init : Input f) (r : Fast.Trial (State f Y) (Reg f))
noncomputable def machine := Fast.job (Bind.bindCase p init) (Bind.install p init r)

noncomputable def expense (u : Rival (State f Y) (Reg f)) :
    (State f Y → Prop) → State f Y → Log f Y → Int
  | _, _, [] => 0
  | s, x, (i,o,y)::t => (Bridge.score d x.1 (u s x i) - Bridge.score d x.1 i) +
      expense u (Flow.next (machine p init r) s i o) y t

noncomputable def prior (u : Rival (State f Y) (Reg f)) :=
  Mixed.regret (Bind.bindCase p init) (Frozen.signals (Bind.bindCase p init)
    (Seal.circuit (Bind.bindCase p init) d.net)) (Bind.install p init r) u

def Evidence (q : Clocked.Task f Y K) (B : Int) :=
  ∀ s, Reach q s → ∀ x, s x → ∀ i, Result d B x.1 i

theorem history {B : Int} (ok : Evidence d (machine p init r) B)
    (u : Rival (State f Y) (Reg f)) (s : State f Y → Prop) (x : State f Y) (t : Log f Y)
    (rs : Reach (machine p init r) s) (hx : s x) (log : checks (machine p init r) s x t) :
    spent d a x.1 t ≤ (t.length+1)*budget d a ∧
    expense d p init r u s x t ≤ prior d p init r u s x t + (t.length:Int)*(B+B) := by
  induction t generalizing s x with
  | nil =>
    exact ⟨by simpa [spent] using batch d a (ok s rs x hx),by simp [expense,prior,Mixed.regret]⟩
  | cons e t ih =>
    obtain ⟨i,o,y⟩ := e
    let q := machine p init r
    rw [checks] at log
    obtain ⟨_,_,step,_,chosen,tail⟩ := log
    have m := selection q s
    rw [show select q s = some i from chosen] at m
    have ny : Flow.next q s i o y := ⟨x,hx,step⟩
    have nr : Reach q (Flow.next q s i o) :=
      .advance rs ((offered q s i).mp m.1).2.2 ⟨y,ny⟩
    obtain ⟨fees,gap⟩ := ih _ _ nr ny tail
    have take := batch d a (ok s rs x hx)
    constructor
    · rw [spent,List.length_cons,Nat.succ_mul]
      exact Nat.le_trans (Nat.add_le_add take fees) (Nat.le_of_eq (Nat.add_comm _ _))
    · have g := (iabs_le_iff _ _).mp (ok s rs x hx (u s x i)).2.1
      have k := (iabs_le_iff _ _).mp (ok s rs x hx i).2.1
      rw [expense,List.length_cons,show ((t.length+1:Nat):Int) = (t.length:Int)+1 by omega,
        Int.add_mul,Int.one_mul]
      change _ ≤ (ideal d x.1 (u s x i) - ideal d x.1 i) +
        prior d p init r u (Flow.next q s i o) y t + _
      change (Bridge.score d x.1 (u s x i) - Bridge.score d x.1 i) +
        expense d p init r u (Flow.next q s i o) y t ≤ _
      omega

end Walk
