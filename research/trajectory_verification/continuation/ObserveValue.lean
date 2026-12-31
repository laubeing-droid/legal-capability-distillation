import RiskValue

namespace ObserveValue
open LawfulTree RiskValue Frontier17

theorem deeper (a : Terms) (p : Plan) (m n : Nat) (h : m ≤ n) (e : Safe a m p) :
    Safe a n p := by
  induction p generalizing m n with
  | finish i => cases m <;> cases n <;> exact e
  | ask k y z iy iz =>
    cases m with
    | zero => exact False.elim e
    | succ m =>
      cases n with
      | zero => omega
      | succ n =>
        obtain ⟨g,u,l,r⟩ := e
        exact ⟨g,u,iy m n (by omega) l,iz m n (by omega) r⟩

theorem reuse (c : Case) (p : Plan) (m n : Nat) (h : m ≤ n) (a : Allowed c m p) :
    Allowed c n p := ⟨deeper _ _ _ _ h a.1,a.2⟩

-- The optimum is attained. Missing baseline and a zero gain are different.
theorem comparison (c : Case) (d : Nat) (base : Plan) (old : base ∈ offer c 0) :
    ∃ p ∈ offer c d, worst c base ≤ worst c p ∧
      (worst c base < worst c p ↔
       ∃ k y z, Allowed c d (.ask k y z) ∧ worst c base < worst c (.ask k y z)) := by
  obtain ⟨ok,top⟩ := (optimum _ _ _).mp old
  have yes := reuse _ _ _ d (Nat.zero_le _) ok
  have ne : offer c d ≠ [] := fun e => (failure _ _).mp e base yes
  let p := (offer c d).head ne
  have m : p ∈ offer c d := List.head_mem ne
  obtain ⟨valid,win⟩ := (optimum _ _ _).mp m
  refine ⟨p,m,win _ yes,?_⟩
  constructor
  · intro strict
    generalize e : p = t at strict valid
    cases t with
    | ask k y z => exact ⟨k,y,z,valid,strict⟩
    | finish i =>
      have safe : Safe c.terms 0 (.finish i) := by
        have a := valid.1
        cases d <;> exact a
      exact False.elim (Rat.not_le.mpr strict (top _ ⟨safe,valid.2⟩))
  · rintro ⟨k,y,z,a,b⟩
    have v := win _ a
    grind

-- Only one worst population for the common stop is needed to bound
-- the maximin. It must anchor ALL fixed actions there, not just legal stops.
theorem costly (c : Case) (i : Nat) (d : Nat) (ok : Allowed c d (.finish i))
    (ws : List World) (m : ws ∈ groups c) (tight : worst c (.finish i) = score c (.finish i) ws)
    (span : Rat) (anchor : Inquiry15.Anchor ws (income c) i)
    (width : Inquiry15.Spread ws (income c) span)
    (k : Nat) (y z : Plan)
    (fee : Inquiry15.mass ws * span < Inquiry15.total ws (query c.terms k).fee) :
    worst c (.ask k y z) < worst c (.finish i) := by
  have ne := (ok.2 _ m).1
  have t := Inquiry15.stopStrict ws ne _ i span anchor width (query c.terms k) fee
    (compile c.terms y) (compile c.terms z)
  have pos : 0 < (ws.length : Rat)⁻¹ :=
    Rat.inv_pos.mpr (Rat.natCast_pos.mpr (List.length_pos_iff.mpr ne))
  have e : score c (.ask k y z) ws < score c (.finish i) ws :=
    Rat.mul_lt_mul_of_pos_right t pos
  have b : worst c (.ask k y z) ≤ score c (.ask k y z) ws :=
    (floorSpec _ _ _).1 ws m
  rw [tight]
  grind

theorem joint (c : Case) (d : Nat) (p : Plan) (h : p ∈ offer c d)
    (ws : List World) (m : ws ∈ groups c) :
    ws ≠ [] ∧ risk c p ws ≤ c.limit ∧
    verify c.edges c.facts c.stage c.terms.ids ws (acts p ws) = true ∧
    (∀ q, Allowed c d q → ∃ vs ∈ groups c, score c q vs ≤ score c p ws) ∧
    ∀ w ∈ ws, execute c.terms w p = some (run w p) ∧
      (∀ v : World, (∀ e ∈ (run w p).2, v e.1 = e.2) → execute c.terms v p = some (run w p)) ∧
      let r := run w p
      let x := c.route r.1 w
      order x = c.command r.1 ∧ x.gaps = [] ∧
      Choice20.charge x + bill c.terms.fee r.2 ≤ c.budget ∧
      x.delay + bill c.terms.delay r.2 ≤ c.time ∧
      (x.work.flatMap Repair78.calls).Pairwise Repair78.Apart ∧
      ∀ a ∈ x.work.flatMap Repair78.calls, Repair78.gate [] a = true := by
  obtain ⟨ok,top⟩ := (advised _ _ _).mp h
  obtain ⟨v,b⟩ := witnessed _ _ _ ok ws m
  refine ⟨(ok.2 _ m).1,(ok.2 _ m).2.2,v,fun q a => top q a ws m,?_⟩
  intro w mw
  obtain ⟨exec,cmd,complete,inside,f,t⟩ := b w mw
  have eq := of_decide_eq_true (Bool.and_eq_true_iff.mp inside).2
  have pair := (Repair78.allDispatched [] _).mp eq
  refine ⟨exec,?_,cmd,complete,f,t,pair.2,pair.1⟩
  intro u obs
  exact (LawfulTree.replay _ _ _ ok.1 u).1.trans (congrArg some (readOnly _ _ _ obs))

theorem sameOrder (c : Case) (d : Nat) (p : Plan) (ok : Allowed c d p)
    (ws vs : List World) (m : ws ∈ groups c) (n : vs ∈ groups c)
    (w v : World) (x : w ∈ ws) (y : v ∈ vs)
    (obs : ∀ e ∈ (run w p).2, v e.1 = e.2) :
    order (c.route (run w p).1 w) = order (c.route (run v p).1 v) := by
  rw [((witnessed _ _ _ ok _ m).2 w x).2.1, ((witnessed _ _ _ ok _ n).2 v y).2.1,
    readOnly p w v obs]

-- All three route prices are independent of the hidden bit. With a
-- fixed lawful stop the anchor for the unrestricted income can still fail.
def exampleCase : Case where
  terms := ⟨[0,1,2],[0],[0],fun _ => 1,fun _ => 1⟩
  first := [fun _ => false,fun _ => true]
  others := []
  edges := fun _ => []
  facts := fun i => if i < 2 then [(0,i == 1)] else []
  stage := 1
  command := fun i => ([i],[])
  route := fun i _ =>
    let v := if i < 2 then 10 else 4
    ⟨[i],true,v,v,0,0,0,[],[]⟩
  time := 1
  budget := 1
  damage := fun i _ => if i = 1 then 2 else 0
  exposure := fun _ => 0
  limit := 1

def informed := Plan.ask 0 (.finish 1) (.finish 0)

theorem changingChoice :
    offer exampleCase 0 = [.finish 2] ∧ offer exampleCase 1 = [informed] ∧
    worst exampleCase (.finish 2) = 4 ∧ worst exampleCase informed = 9 ∧
    risk exampleCase informed exampleCase.first = 1 ∧
    offer { exampleCase with limit := 0 } 1 = [.ask 0 (.finish 2) (.finish 0)] ∧
    offer { exampleCase with others := [[fun _ => true]] } 1 = [.finish 2] := by
  decide +kernel

theorem anchorFails :
    Inquiry15.Spread exampleCase.first (income exampleCase) 0 ∧
    ¬ Inquiry15.Anchor exampleCase.first (income exampleCase) 2 := by
  constructor
  · intro i w _ v _
    have t : income exampleCase i w = income exampleCase i v := rfl
    rw [t]
    grind
  · intro h
    exact (by decide +kernel : ¬ Inquiry15.total exampleCase.first (income exampleCase 1) ≤
      Inquiry15.total exampleCase.first (income exampleCase 2)) (h 1)

theorem refusal :
    offer { exampleCase with budget := 0 } 1 = [.finish 2] ∧
    offer { exampleCase with terms := { exampleCase.terms with grant := [],ids := [0,1] } } 1 = [] ∧
    offer { exampleCase with terms := { exampleCase.terms with up := [] } } 1 = [.finish 2] ∧
    offer { exampleCase with first := [] } 1 = [] := by
  decide +kernel

-- The offline route table would choose a different command for the same
-- observed action. The ordinary per-route check alone misses it.
def leak : Case :=
  {exampleCase with route := fun i w =>
    {exampleCase.route i w with path := if w 0 then [99] else [i]}}

theorem pathSmuggling :
    Choice20.within 1 1 (leak.route 2 (fun _ => true)) = true ∧
    Choice20.within 1 1 (leak.route 2 (fun _ => false)) = true ∧
    offer leak 1 = [] := by decide +kernel

end ObserveValue
