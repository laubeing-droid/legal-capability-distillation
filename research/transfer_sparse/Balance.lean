import Saving
import Attach

namespace Balance
open Clocked Bridge Tickets
variable {f : Origin.Image} {J Y : Type} [DecidableEq J]
variable (d : Rig f J) (a : Slice f) (c : Window.Chart f) (qs : Points f)
variable (p : Cut.Plan f) (g : Panel.Registry f Y) (init : Input f)
variable (B E F A : Int) (N fan parents : Nat) (failed : List Tariff.Bill) (paid base : Nat)

-- Components with independent size/price evidence. In particular this
-- does not bound invoice, certification work, or walk length by fiat.
structure Data (s : Nat) : Prop where
  sizes : Price.Sizes d a c.rows qs (c.events.map Prod.snd) c.k N s
  ports : p.ports.length ≤ s
  edits : p.edits.length ≤ s
  payload : Invoice.payload a p ≤ s
  rect : Invoice.rect a ≤ s
  header : Price.packet init + Attach.stampBits g.bound +
    Tariff.listBits Tariff.sint [A,B,E,F] + Tariff.natBits fan + Tariff.natBits parents ≤ s
  linear : fan ≤ 1
  initial : parents ≤ s
  losses : (Tariff.series failed).work ≤ s
  prior : paid ≤ s
  old : base ≤ s

def bill :=
  paid + base + Invoice.reserve d a c qs p N +
    Attach.extra d a c qs g init B E F A N fan parents failed

private theorem factor (x y : Nat) : x ≤ (y+1)*x := by
  rw [Nat.succ_mul]
  exact Nat.le_add_left _ _

private theorem sq {s x n : Nat} (h : x ≤ s^n) : x^2 ≤ s^(n+n) := by
  rw [Nat.pow_two]
  exact Price.times h h

set_option maxHeartbeats 950000 in
theorem total {s : Nat} (h : Data d a c qs p g init B E F A N fan parents failed paid base s) :
    bill d a c qs p g init B E F A N fan parents failed paid base ≤ s^79 := by
  have big := h.sizes.base
  have two : 2 ≤ s := by omega
  have h1 := Price.atom (show 1 ≤ s by omega)
  have h2 := Price.atom two
  have h3 := Price.atom (show 3 ≤ s by omega)
  have core := Price.polynomial d a c.rows qs (c.events.map Prod.snd) c.k N s h.sizes
  have r : Price.replay d a c.rows qs (c.events.map Prod.snd) c.k N ≤ s^60 := by
    apply Nat.le_trans _ core.1
    unfold Price.work
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    apply Nat.le_trans _ (factor _ _)
    unfold Price.step
    exact Nat.le_trans (factor _ _) (Nat.le_add_left _ _)
  have t : Price.touch d a c.rows qs (c.events.map Prod.snd) c.k N ≤ s^33 := by
    apply Nat.le_trans _ core.2
    unfold Price.space
    exact Nat.le_trans (factor _ _) (Nat.le_add_left _ _)
  have bigT := Nat.le_trans t (Nat.pow_le_pow_right (show 0 < s by omega) (by decide : 33 ≤ 60))
  have le := Price.atom h.edits
  have lp := Price.atom h.ports
  have lr := Price.atom h.sizes.rows
  have lg := Price.atom h.sizes.cells
  have lh := Price.atom h.sizes.heads
  have lt := Price.atom h.sizes.steps
  have fields := Price.atom h.payload
  have rect := Price.atom h.rect
  have v := Price.plus two bigT fields
  have combos := Price.times (Price.times lr (sq (Price.plus two le h1))) (sq (Price.plus two lp h1))
  have attempts : Prune.budget (Cut.spec d a c p) ≤ s^6 := by
    simp only [Prune.budget,Cut.spec,List.length_map]
    exact Price.times (Price.times (Price.times (Price.times (Price.plus two lp h1) lr) le) lh) h2
  have left := Price.plus two (Price.times h3 fields) rect
  have middle := Price.times (Price.plus two (Price.plus two
    (Price.plus two combos (sq (Price.plus two lp h1))) le) h1) v
  have right := Price.times (Price.plus two attempts h1)
    (Price.plus two r (Price.times (Price.times (Price.plus two lp h1) (Price.plus two lg h1)) v))
  have ex : Invoice.extra d a c qs p N ≤ s^75 :=
    Price.plus two (Price.plus two left middle) right
  have reserve : Invoice.reserve d a c qs p N ≤ s^77 :=
    Price.plus two (Price.plus two core.1 ex) (Price.times (Price.plus two lt h1) (Price.times h2 rect))
  have watched : parents * (max fan 1)^N ≤ s := by
    have small := h.linear
    have m : max fan 1 = 1 := by omega
    simp only [m,Nat.one_pow,Nat.mul_one]
    exact h.initial
  have stamp : Attach.extra d a c qs g init B E F A N fan parents failed ≤ s^68 :=
    Price.plus two (Price.atom h.losses) (Price.times (Price.plus two lt h2)
      (Price.plus two (Price.times h3 (Price.atom h.header))
        (Price.times (Price.times (Price.plus two h1 (Price.atom watched))
          (Price.plus two (Price.atom (Nat.le_trans h.linear (by omega : 1 ≤ s))) h1)) bigT)))
  exact Price.plus two (Price.plus two (Price.plus two (Price.atom h.prior)
    (Price.atom h.old)) reserve) stamp

theorem strict (z : Input f) (radix : 1 ≤ a.coordinate) (inRange : pos a z ≤ a.c.n)
    (C u t : Nat) (long : C^79*(u*79+1)^(u*79) ≤ t)
    (len : z.val.seen.length = (u*79+1)*t)
    (sizes : Data d a c qs p g init B E F A N fan parents failed paid base
      (C*(z.val.seen.length+1)^u)) :
    bill d a c qs p g init B E F A N fan parents failed paid base < Requests.extra d a := by
  have h := Blind.legacy d a z radix inRange
  apply Nat.lt_of_le_of_lt (total d a c qs p g init B E F A N fan parents failed paid base sizes)
  apply Nat.lt_of_lt_of_le _ (Nat.le_trans h.1 h.2)
  rw [Nat.mul_pow,← Nat.pow_mul,len]
  exact Blind.separation (C^79) (u*79) t long

end Balance
