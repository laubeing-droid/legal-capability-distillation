import Bind
import Tariff
import Surface
import Interval

namespace Bridge
open Clocked LegalAnonymizer.Spec.DistillationBound

structure Rig (f : Origin.Image) (J : Type) where
  net : Heads.Bundle (Reg f) J
  width : Nat
  book : Reg f → Engine.Tables
  format : Interval.Format
  scale : Int
  evidence : Tariff.Files
  ceiling : Tariff.Bill

variable {f : Origin.Image} {J : Type} (d : Rig f J)

def expr (z : Input f) (i : Reg f) := Engine.signals d.net (front z) (d.net.plans i)
def score (z : Input f) (i : Reg f) := Interval.fscore d.scale d.format (expr d z i)
def ideal (z : Input f) (i : Reg f) := Mixed.eval true (expr d z i)
def limit (z : Input f) (i : Reg f) :=
  Tariff.limit f z.val d.net (d.book i) d.width i d.evidence
def debit (z : Input f) (i : Reg f) (cycles : Nat) :=
  Tariff.invoice (Tariff.rate f z.val d.net (d.book i) d.width i d.evidence)
    (memory z).length cycles

variable [DecidableEq J]

def execute (z : Input f) (i : Reg f) (side : Bool) :=
  Engine.drive d.net (d.book i) d.width (front z) side [] (d.net.plans i)

structure Local (B : Int) (z : Input f) (i : Reg f) : Prop where
  live : ∀ b, (execute d z i b).isSome = true
  room : Tariff.below (limit d z i) d.ceiling
  valid : Interval.prepared d.scale d.format (expr d z i)
  budget : Interval.fradius d.scale d.format (expr d z i) ≤ B

structure Check : Prop where
  positive : 0 < d.scale
  env : ∀ z : Input f, Heads.envelope d.net.w (front z)
  full : ∀ i, Engine.full (d.book i) [] (d.net.plans i)

def Result (B : Int) (z : Input f) (i : Reg f) :=
  Origin.Trace f z.val f.code [] (memory z) ∧
  iabs (score d z i - ideal d z i) ≤ B ∧
  ∀ b, ∃ r, execute d z i b = some r ∧
    r.1 = Mixed.eval b (expr d z i) ∧ Tariff.below (debit d z i r.2) d.ceiling

theorem certified {B : Int} (ok : Check d) (z : Input f) (i : Reg f) (h : Local d B z i) :
    Result d B z i := by
  have gap := Interval.floatBound d.scale (expr d z i) d.format ok.positive h.valid
  refine ⟨(derived z).1,Int.le_trans gap h.budget,?_⟩
  intro b
  let r := (execute d z i b).get (h.live b)
  have read : Origin.load f z.val f.code = some (memory z) :=
    (Option.some_get (show (Origin.load f z.val f.code).isSome = true from z.property)).symm
  have run : execute d z i b = some r := (Option.some_get (h.live b)).symm
  obtain ⟨eq,fee⟩ := Tariff.receipt f z.val d.net (d.book i) d.width i d.evidence
    (front z) b read (ok.env z) (ok.full i) run
  exact ⟨r,run,eq,Nat.le_trans fee.1 h.room.1,Nat.le_trans fee.2 h.room.2⟩

-- A legal calibration slice is separate from the extraction algorithm.
structure Slice (f : Origin.Image) where
  c : Surface.Setup (Reg f)
  axis : Nat → Input f
  coordinate : Nat
  allowed : Input f → Reg f → Prop
  readings : List (Nat × Reg f × Int)
  auditWork : Nat

def zig (x : Int) := if x < 0 then 2*(-x).toNat-1 else 2*x.toNat

def digits (r : Nat) : List Int → Nat
  | [] => 0
  | x::xs => 1+zig x+r*digits r xs

def pos (a : Slice f) (z : Input f) : Nat :=
  match z.val.seen with
  | [] => ((z.val.raw[0]?).getD 0).toNat
  | l => digits (2^a.coordinate) l

def response (a : Slice f) (t : Nat) := score d (a.axis t)

def thin (a : Slice f) :=
  a.c.fuel ≤ a.c.width ∧ a.c.depth ≤ a.c.width ∧ a.c.fuel+1 < a.c.n ∧
  a.c.heads.Nodup ∧ Surface.cap a.c < a.c.n+1

omit [DecidableEq J] in
theorem queryCap (a : Slice f) (h : thin a) :
    Surface.calls a.c < a.c.n+1 ∧
    Surface.calls a.c ≤ 2*(a.c.width*(a.c.width+1))+a.c.heads.length*(a.c.width+1) := by
  have le := (Surface.metered a.c).1
  refine ⟨Nat.lt_of_le_of_lt le h.2.2.2.2,Nat.le_trans le ?_⟩
  exact Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.mul_le_mul h.1 (Nat.succ_le_succ h.2.1)))
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ h.1))

omit [DecidableEq J] in
theorem combine {a : Slice f} (auth : Surface.Auth a.c (response d a))
    (z : Input f) (coord : pos a z ≤ a.c.n ∧ a.axis (pos a z) = z) (i : Reg f)
    {A B E v : Int} (first : iabs (score d z i - ideal d z i) ≤ B)
    (second : iabs (ideal d z i - v) ≤ A + E) :
    iabs (Surface.eval (Surface.extract a.c i) (pos a z) - v) ≤ a.c.noise + B + A + E := by
  have u := Surface.accuracy a.c _ auth (pos a z) coord.1 i
  rw [response,coord.2,iabs_sub_comm] at u
  have y := distillation_pointwise_triangle _ _ _ _ _ first second
  exact Int.le_trans (distillation_pointwise_triangle _ _ _ _ _ u y) (by omega)

end Bridge
