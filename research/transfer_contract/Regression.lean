import Repair

namespace Regression
open Interpreter Flow EndToEnd Journeys Repair Interfaces Evolution
variable {X Z I O K : Type} [DecidableEq I] [DecidableEq O]
variable (f : Finite.Data X I O K) (q : Job X Z I O K)
variable (g : Mandate X I) (e : Edit I)

-- Both intervals refer to the same frozen task and candidate pair.
-- An unsigned holdout, a missing class or an inconclusive gap vetoes it.
structure Review where
  tests : List Nat
  loss : Audit Bool Nat
  signed : Bool
  room : Nat
  toll : Nat

def pass (r : Review) := r.signed && decide (r.toll ≤ r.room) &&
  decide (r.loss.high true r.loss.primary < r.loss.low false r.loss.primary) &&
  r.tests.all (fun j => decide (r.loss.high true j ≤ r.loss.low false j))

def accepts (r : Review) (n : Nat) := decideEdit f g e (pass r) n

theorem audit (r : Review) (n : Nat) (h : accepts f g e r n = true) :
    r.signed = true ∧ r.toll ≤ r.room ∧
    r.loss.actual true r.loss.primary < r.loss.actual false r.loss.primary ∧
    ∀ j ∈ r.tests, r.loss.actual true j ≤ r.loss.actual false j := by
  simp only [accepts,decideEdit,pass,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨sign,room⟩,strict⟩,all⟩ := h.1.1
  have lo := (r.loss.external false r.loss.primary).1
  have hi := (r.loss.external true r.loss.primary).2
  exact ⟨sign,room,by omega,fun j m => Nat.le_trans (r.loss.external true j).2
    (Nat.le_trans (all j m) (r.loss.external false j).1)⟩

def fees (x : X) : History I O X → Nat
  | [] => 0
  | (a,o,y)::l => q.fee x a o y + fees y l

omit [DecidableEq O] in
theorem bill {n : Nat} {s : X → Prop} {x : X} {t : History I O X} {u : X → Prop}
    {z : X} (path : Done q n s x t u z) (start : s x) :
    fees q x t ≤ t.length * q.ceiling := by
  induction path with
  | stop => simp [fees]
  | @step n d x i o y t u z _ law mv _ ih =>
    have cap := (law x start).1.2 o y mv
    have tail := ih ⟨x,start,mv⟩
    rw [fees,List.length_cons,Nat.succ_mul]
    omega

variable (fmt : Total.Format X Z I O K) (delta : Assets.Manifest)
variable (w : Evolution.Policy X) (task : Interfaces.Task X K) (x : X)

structure Archive : Prop where
  exactPaths : ∀ t d z, (∃ l, (t,l,z) ∈ collect f w.fuel f.initial x ∧ Finite.view l = d) ↔
    Done q w.fuel q.start x t d z
  verified : ∀ t l z, (t,l,z) ∈ collect f w.fuel f.initial x →
    z ∈ l ∧ met task z ∧ (∀ j, task.required x j → task.holds z j) ∧
    t.length ≤ w.fuel ∧ fees q x t ≤ t.length*q.ceiling
  original : ∀ t l z, (t,l,z) ∈ traces f (old f) w.fuel f.initial x →
    ∃ s, (t,s,z) ∈ collect f w.fuel f.initial x ∧ Finite.view s = Finite.view l
  review : ∀ g e r,
    let π := released f g e (pass r) w.fuel
    (∃ t l z, (t,l,z) ∈ traces f π w.fuel f.initial x) ∧
    (∀ t l z, (t,l,z) ∈ traces f π w.fuel f.initial x →
      ∃ s, (t,s,z) ∈ collect f w.fuel f.initial x ∧ Finite.view s = Finite.view l) ∧
    (accepts f g e r w.fuel = false → π = old f) ∧
    (∀ s, mutableAt f g e s = false → π s = old f s) ∧
    (accepts f g e r w.fuel = true → r.signed = true ∧ r.toll ≤ r.room ∧
      r.loss.actual true r.loss.primary < r.loss.actual false r.loss.primary ∧
      ∀ j ∈ r.tests, r.loss.actual true j ≤ r.loss.actual false j)

theorem preserve (cert : Total.Certified fmt delta q) (run : Total.Realization fmt delta q task w x)
    (v : Verifier q task) (retain : conserved q task) (start : q.start x) :
    Archive (Total.data fmt delta q) q w task x := by
  let b := Total.data fmt delta q
  have link : Finite.Link b q := Total.connect fmt delta q cert
  have hx : x ∈ b.initial := show Finite.view b.initial x from link.initial.symm ▸ start
  have original : ∀ t l z, (t,l,z) ∈ traces b (old b) w.fuel b.initial x →
      ∃ s, (t,s,z) ∈ collect b w.fuel b.initial x ∧ Finite.view s = Finite.view l := by
    intro t l z m
    rw [baseline] at m
    have path := (run.exactTree t (Finite.view l) z).mp ⟨l,m,rfl⟩
    have good := (Finite.verdict b q link l).mp (run.actual t l z m).1
    exact complete b q link (includes q path good) _ link.initial
  refine ⟨?_,?_,original,?_⟩
  · intro t d z
    constructor
    · rintro ⟨l,m,rfl⟩
      have yes := Journeys.sound b q link _ _ _ _ _ _ m
      rw [link.initial] at yes
      exact yes
    · exact fun path => complete b q link path _ link.initial
  · intro t l z m
    have yes := Journeys.sound b q link _ _ _ _ _ _ m
    obtain ⟨member,goal,kept,len⟩ := terminal q yes v retain hx
    exact ⟨member,goal,kept,len,bill q yes hx⟩
  · intro g e r π
    refine ⟨?_,?_,rollback b g e (pass r) w.fuel,?_,audit b g e r w.fuel⟩
    · unfold π released
      split
      · rename_i ok
        simp only [decideEdit,Bool.and_eq_true,List.all_eq_true] at ok
        obtain ⟨⟨t,l,z⟩,mem⟩ := (feasible b _ _ _ x (ok.2 x hx)).1
        exact ⟨t,l,z,mem⟩
      · rw [baseline]
        exact run.live
    · intro t l z m
      unfold π released at m
      split at m
      · rename_i ok
        simp only [decideEdit,Bool.and_eq_true,List.all_eq_true] at ok
        exact ⟨l,(feasible b _ _ _ x (ok.2 x hx)).2 _ m,rfl⟩
      · exact original _ _ _ m
    · intro s block
      unfold π released
      split
      · exact localOnly b g e s block
      · rfl

end Regression
