import Charge17

namespace Recheck17
open Clocked Bridge Repair Guard17 Journeys

-- The same edit need not preserve an old ordering after a row swap.
theorem reversal :
    (5:Int) > 0 ∧ (3:Int) > 0 ∧ 5 - (3:Int) ≤ 2 ∧ (5:Int) > 2 ∧
      (5:Int) - 4 > 0 ∧ (3:Int) - 4 < 0 := by decide

variable {f : Origin.Image} {Y K : Type}
variable (a : Slice f) (c : Window.Chart f) (r : Kernel17.Row f)
variable (g : Panel.Registry f Y)
variable (d : Finite.Data (State f Y) (Reg f) Int K)
variable (b : Board (State f Y) (Reg f)) (e : Edit (Reg f)) (p : Receipt (Reg f))

-- An edit trial on the new bank. No original score on the writable branch.
-- A stale input or failed invocation cannot produce a tool request.
def edited (s : List (State f Y)) : Option (Reg f) :=
  if mutableAt d b.mandate e s then
    match s with
    | [] => none
    | y::_ =>
      if s.all (fun z => Panel.renew g.bound (g.current z) (g.live z)) then
        let t := Panel.coordinate a c.k y.1
        let ports := Swap17.shadow r (Swap17.reduced a r) t
        match Kernel17.issue r ports with
        | none => none
        | some v =>
          let w := fun j => if j = r.target then v.1 else ports j
          Swap17.ballot (fun i => if i = e.head then w i + e.bias else w i)
            (Interpreter.row (Finite.machine d) s)
      else none
  else old d s

-- Evaluate the actual new controller, never import an old patch's verdict.
def accept (n : Nat) :=
  let π := edited a c r g d b e
  ok b e p && decide (p.toll ≤ b.allowance) &&
    decide (losses b π b.primary < losses b (old d) b.primary) &&
    b.metrics.all (fun j => decide (losses b π j ≤ losses b (old d) j)) &&
    d.initial.all (test d π n d.initial)

def choose (n : Nat) :=
  if accept a c r g d b e p n then edited a c r g d b e else old d

def Valid (n : Nat) (x : State f Y) : Prop :=
  let π := choose a c r g d b e p n
  (accept a c r g d b e p n = false → π = old d) ∧
  (∀ s, mutableAt d b.mandate e s = false → π s = old d s) ∧
  (accept a c r g d b e p n = true →
    ok b e p = true ∧ p.toll ≤ b.allowance ∧
    losses b π b.primary < losses b (old d) b.primary ∧
    ∀ j ∈ b.metrics, losses b π j ≤ losses b (old d) j) ∧
  (∃ t l z, (t,l,z) ∈ traces d π n d.initial x) ∧
  ∀ t l z, (t,l,z) ∈ traces d π n d.initial x →
    ∃ s, (t,s,z) ∈ collect d n d.initial x ∧ Finite.view s = Finite.view l

theorem revalidate (q : Clocked.Task f Y K) (w : Evolution.Policy (State f Y))
    (u : Interfaces.Task (State f Y) K) (x : State f Y) (mem : x ∈ d.initial)
    (h : Regression.Archive d q w u x) : Valid a c r g d b e p w.fuel x := by
  unfold Valid
  dsimp only
  by_cases yes : accept a c r g d b e p w.fuel = true
  · have no : accept a c r g d b e p w.fuel ≠ false := by rw [yes]; decide
    rw [choose,if_pos yes]
    simp only [accept,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at yes
    have safe := feasible d (edited a c r g d b e) w.fuel d.initial x (yes.2 x mem)
    obtain ⟨⟨t,l,z⟩,member⟩ := safe.1
    refine ⟨fun bad => (no bad).elim,?_,fun _ =>
      ⟨yes.1.1.1.1,yes.1.1.1.2,yes.1.1.2,yes.1.2⟩,⟨t,l,z,member⟩,?_⟩
    · intro s no
      simp [edited,no]
    · exact fun _ l' _ m => ⟨l',safe.2 _ m,rfl⟩

  · rw [choose,if_neg yes]
    have orig : ∃ t l z, (t,l,z) ∈ traces d (old d) w.fuel d.initial x := by
      obtain ⟨live,_,rollback,_,_⟩ := h.review b.mandate e
        { review d b e p with signed := false }
      rw [rollback (by simp [Regression.accepts,decideEdit,Regression.pass])] at live
      exact live
    exact ⟨fun _ => rfl,fun _ _ => rfl,fun bad => (yes bad).elim,orig,h.original⟩

end Recheck17
