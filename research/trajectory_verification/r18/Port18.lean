import Witness18

namespace Port18
open Witness18 Frontier17

-- For this direct-read contract the only world access is w k, and
-- both access control and availability are frozen before that read.
structure Access where
  grant : List Nat
  up : List Nat
  keys : List Nat

def direct (c : Access) : Probe :=
  ⟨c.grant,c.keys,fun w k => if k ∈ c.grant ∧ k ∈ c.up then some (w k) else none⟩

theorem observations (c : Access) (w : World) :
    observe (direct c) w =
      if c.keys.all (fun k => decide (k ∈ c.grant ∧ k ∈ c.up))
      then some (c.keys.map w) else none := by
  have read (xs : List Nat) : xs.mapM ((direct c).port w) =
      if xs.all (fun k => decide (k ∈ c.grant ∧ k ∈ c.up))
      then some (xs.map w) else none := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.mapM_cons,ih]
      by_cases ok : i ∈ c.grant ∧ i ∈ c.up
      · simp [direct,ok.1,ok.2]
        split <;> rfl
      · simp [direct,ok]
  simp only [observe,read]
  simp [direct]
  exact fun i hi denied => ⟨i,hi,fun x => (denied x).elim⟩

theorem hidden (c : Access) (w v : World) (same : ∀ k ∈ c.grant, w k = v k) :
    observe (direct c) w = observe (direct c) v := by
  rw [observations,observations]
  split
  · rename_i ok
    congr 1
    exact List.map_congr_left fun k m => same k
      (of_decide_eq_true (List.all_eq_true.mp ok k m)).1
  · rfl

-- Produce the actual observation and policy trace, not an arbitrary
-- existential list from an offline success checker.
def trace (q : Probe) (f : List Bool → Option Nat) (ws : List World) :=
  ws.mapM fun w => do
    let o ← observe q w
    let i ← f o
    return (o,i)

private theorem aligned (t : Task) (q : Probe) (f : List Bool → Option Nat)
    (ok : works t q f) (ws : List World) (sub : ws ⊆ t.worlds) :
    ∃ log, trace q f ws = some log ∧
      log.map Prod.fst = ws.map (fun w => (observe q w).getD []) ∧
      (∀ p ∈ log, f p.1 = some p.2) ∧
      verify t.g t.p t.depth t.ids ws (log.map Prod.snd) = true := by
  induction ws with
  | nil => exact ⟨[],rfl,rfl,by simp,rfl⟩
  | cons w ws ih =>
    obtain ⟨o,i,e,a,m,g⟩ := ok w (sub List.mem_cons_self)
    obtain ⟨log,r,v,p,z⟩ := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    refine ⟨(o,i)::log,?_,by simp [e,v],?_,?_⟩
    · unfold trace at *
      rw [List.mapM_cons,r]
      simp [e,a]
    · intro y my
      rcases List.mem_cons.mp my with rfl|h
      · exact a
      · exact p _ h
    · unfold valid at g
      simp [verify,g,m,z]

theorem actual (t : Task) (q : Probe) (ok : admits t q = true) :
    ∃ log, trace q (choose t q) t.worlds = some log ∧ log ≠ [] ∧
      log.map Prod.fst = t.worlds.map (fun w => (observe q w).getD []) ∧
      (∀ p ∈ log, choose t q p.1 = some p.2) ∧
      verify t.g t.p t.depth t.ids t.worlds (log.map Prod.snd) = true := by
  obtain ⟨ne,h⟩ := constructed _ _ ok
  obtain ⟨log,r,v,p,z⟩ := aligned t q _ h t.worlds (fun _ m => m)
  exact ⟨log,r,by intro bad; simp [bad,ne] at v,v,p,z⟩

theorem portAttack :
    let t : Task := ⟨fun _ => [],fun i => [(1,i == 1)],1,[0,1],
      [fun _ => false,fun k => k == 1]⟩
    let bad : Probe := ⟨[0],[0],fun w _ => some (w 1)⟩
    admits t bad = true ∧ admits t (direct ⟨[0],[0,1],[0]⟩) = false ∧
    admits t (direct ⟨[0],[0,1],[1]⟩) = false ∧
    admits t (direct ⟨[1],[0,1],[1]⟩) = true := by decide +kernel

theorem twoReplays :
    let t : Task := ⟨fun _ => [],fun i => if i = 0 then [(1,false)] else [],1,[0,1],
      [fun _ => false,fun k => k == 1]⟩
    evidence t.g t.p t.depth t.ids t.worlds = some [0,1] ∧
    trace silent (choose t silent) t.worlds = some [([],1),([],1)] ∧
    verify t.g t.p t.depth t.ids t.worlds [1,1] = true := by decide +kernel

end Port18
