import Closure16

namespace Journeys
open Interpreter Flow EndToEnd Interfaces Evolution
variable {X Z I O K : Type} [DecidableEq I] [DecidableEq O]
variable (f : Finite.Data X I O K) (q : Job X Z I O K)

inductive Done : Nat → (X → Prop) → X → History I O X → (X → Prop) → X → Prop where
  | stop {n s x} : ready q s → Done n s x [] s x
  | step {n s x i o y t u z} :
      openFor q s → (obs q).legal s i → q.transfer x i o y →
      Done n (next q s i o) y t u z → Done (n+1) s x ((i,o,y)::t) u z

def moves (s : List X) :=
  if (Finite.machine f).continueNow s then f.registers.filter (Finite.lawful f s) else []

def collect : Nat → List X → X → List (History I O X × List X × X)
  | 0, s, x => if Finite.valid f s then [([],s,x)] else []
  | n+1, s, x =>
    if Finite.valid f s then [([],s,x)] else
      (moves f s).flatMap fun i => (f.env x i).flatMap fun oy =>
        (collect n (Finite.advance f s i oy.1) oy.2).map fun r => ((i,oy.1,oy.2)::r.1,r.2)

theorem offered (h : Finite.Link f q) (s : List X) (i : I) :
    i ∈ moves f s ↔ openFor q (Finite.view s) ∧ (obs q).legal (Finite.view s) i := by
  have e := (Finite.implements f q h).go s
  unfold moves
  by_cases b : (Finite.machine f).continueNow s = true
  · rw [if_pos b,List.mem_filter]
    simp only [h.full i,Finite.permission f q h,e.mp b,true_and]
  · rw [if_neg b]
    simp [mt e.mpr b]

theorem sound (h : Finite.Link f q) (n : Nat) (s : List X) (x : X)
    (t : History I O X) (l : List X) (z : X) (m : (t,l,z) ∈ collect f n s x) :
    Done q n (Finite.view s) x t (Finite.view l) z := by
  induction n generalizing s x t with
  | zero =>
    rw [collect] at m
    split at m
    · rename_i b
      simp only [List.mem_singleton,Prod.mk.injEq] at m
      obtain ⟨rfl,rfl,rfl⟩ := m
      exact .stop ((Finite.verdict f q h _).mp b)
    · contradiction
  | succ n ih =>
    rw [collect] at m
    split at m
    · rename_i b
      simp only [List.mem_singleton,Prod.mk.injEq] at m
      obtain ⟨rfl,rfl,rfl⟩ := m
      exact .stop ((Finite.verdict f q h _).mp b)
    · obtain ⟨i,mi,m⟩ := List.mem_flatMap.mp m
      obtain ⟨⟨o,y⟩,hy,m⟩ := List.mem_flatMap.mp m
      obtain ⟨⟨u,w,v⟩,hu,eq⟩ := List.mem_map.mp m
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl,rfl⟩ := eq
      have ok := (offered f q h s i).mp mi
      refine .step ok.1 ok.2 ((h.moves x i o y).mp hy) ?_
      rw [← Finite.posterior f q h s i o]
      exact ih _ _ _ hu

theorem complete (h : Finite.Link f q) {n : Nat} {d : X → Prop} {x : X}
    {t : History I O X} {u : X → Prop} {z : X} (path : Done q n d x t u z)
    (s : List X) (eq : Finite.view s = d) :
    ∃ l, (t,l,z) ∈ collect f n s x ∧ Finite.view l = u := by
  induction path generalizing s with
  | @stop n d x done =>
    have b := (Finite.verdict f q h s).mpr (eq.symm ▸ done)
    exact ⟨s,by cases n <;> simp [collect,b],eq⟩
  | @step n d x i o y t u z go law mv _ ih =>
    subst d
    have no := mt (Finite.verdict f q h s).mp go.1
    obtain ⟨l,m,view⟩ := ih _ (Finite.posterior f q h s i o)
    refine ⟨l,?_,view⟩
    rw [collect,if_neg no]
    exact List.mem_flatMap.mpr ⟨i,(offered f q h s i).mpr ⟨go,law⟩,
      List.mem_flatMap.mpr ⟨(o,y),(h.moves x i o y).mpr mv,
        List.mem_map.mpr ⟨(t,l,z),m,rfl⟩⟩⟩

omit [DecidableEq I] [DecidableEq O] in
theorem terminal {n : Nat} {d : X → Prop} {x : X}
    {t : History I O X} {u : X → Prop} {z : X} (path : Done q n d x t u z)
    {task : Interfaces.Task X K} (v : Verifier q task) (retain : conserved q task) (hx : d x) :
    u z ∧ met task z ∧ (∀ k, task.required x k → task.holds z k) ∧ t.length ≤ n := by
  induction path with
  | stop done =>
    have hold := verify q v (done _ hx)
    exact ⟨hx,hold,hold.2,Nat.zero_le _⟩
  | @step n d x i o y t u z _ law mv _ ih =>
    obtain ⟨member,hold,old,depth⟩ := ih ⟨x,hx,mv⟩
    exact ⟨member,hold,fun k need => old k (retain x i o y (law x hx).1.1 mv k need),
      Nat.succ_le_succ depth⟩

omit [DecidableEq O] in
theorem includes {n : Nat} {d : X → Prop} {x : X} {t : History I O X}
    {u : X → Prop} {z : X} (path : Path q n d x t u z) (ends : ready q u) :
    Done q n d x t u z := by
  induction path with
  | stop => exact .stop ends
  | @send n s x i o y t d z sel mv _ ih =>
    have best := Flow.selection q s
    rw [sel] at best
    have ok := (Flow.offered q s i).mp best.1
    exact .step ok.1 ok.2.2 mv (ih ends)

private theorem flat {α β : Type} (l : List α) (g : α → List β) (m : Nat)
    (h : ∀ u, (g u).length ≤ m) : (l.flatMap g).length ≤ l.length*m := by
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm (l.length*m)]
    exact Nat.add_le_add (h u) ih

theorem count (fan : Nat) (branch : ∀ x i, (f.env x i).length ≤ fan)
    (n : Nat) (s : List X) (x : X) :
    (collect f n s x).length ≤ (max 1 (f.registers.length*fan))^n := by
  have pos (k : Nat) : 1 ≤ (max 1 (f.registers.length*fan))^k :=
    Nat.pow_pos (by omega)
  induction n generalizing s x with
  | zero => simp only [collect]; split <;> simp
  | succ n ih =>
    rw [collect]
    split
    · exact pos _
    · let w := max 1 (f.registers.length*fan)
      have size : (moves f s).length ≤ f.registers.length := by
        unfold moves
        split
        · exact List.length_filter_le _ _
        · exact Nat.zero_le _
      refine Nat.le_trans (flat _ _ (fan*w^n) ?_) ?_
      · intro i
        refine Nat.le_trans (flat _ _ (w^n) ?_) (Nat.mul_le_mul_right _ (branch x i))
        intro e
        rw [List.length_map]
        exact ih _ _
      · change (moves f s).length * (fan*w^n) ≤ w^(n+1)
        rw [← Nat.mul_assoc,Nat.pow_succ,Nat.mul_comm (w^n)]
        exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_right _ size) (Nat.le_max_right _ _))

end Journeys
