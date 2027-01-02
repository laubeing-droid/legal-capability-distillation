import GroupF19

namespace GeneralKRun494
open Spine19 GroupF19

structure GuardedSystemK {f : Origin.Image} (K : Nat)
    (step : State19 f → Option (StepEvent19 f × State19 f)) : Prop where
  sound : ∀ s ev t, step s = some (ev,t) → GuardedTransitionK19 K s ev t
  complete : ∀ s, step s = none → s.2.phase.isTerminal = true

def runK {f : Origin.Image} (K : Nat)
    (step : State19 f → Option (StepEvent19 f × State19 f)) (s : State19 f) :=
  runIntrinsicAux19 step (lexPotential19 K s+1) s

theorem terminal_has_no_successor {f : Origin.Image} {K : Nat}
    {step : State19 f → Option (StepEvent19 f × State19 f)}
    (h : GuardedSystemK K step) (s : State19 f) (hs : s.2.phase.isTerminal=true) :
    step s = none := by
  cases he : step s with
  | none => rfl
  | some x =>
    have hh := h.sound s x.1 x.2 (by simpa using he)
    have hfalse := hh.1
    rw [hs] at hfalse
    contradiction

private theorem auxK_complete {f : Origin.Image} {K : Nat}
    {step : State19 f → Option (StepEvent19 f × State19 f)}
    (h : GuardedSystemK K step) (b : Nat) (s : State19 f)
    (hp : lexPotential19 K s < b) :
    let out := runIntrinsicAux19 step b s
    ValidTrajectoryK19 K s out.1 out.2 ∧
    out.2.2.phase.isTerminal=true ∧ step out.2=none ∧
    out.1.length ≤ lexPotential19 K s ∧
    countRepairs19 out.1+out.2.2.repairRemaining ≤ s.2.repairRemaining := by
  induction b generalizing s with
  | zero => omega
  | succ b ih =>
    cases he : step s with
    | none =>
      simp only [runIntrinsicAux19,he]
      exact ⟨.nil s,h.complete s he,trivial,Nat.zero_le _,by simp [countRepairs19]⟩
    | some pair =>
      rcases pair with ⟨ev,t⟩
      simp only [runIntrinsicAux19,he]
      have hg : GuardedTransitionK19 K s ev t := h.sound s ev t he
      have hd := lexPotential19_strict_decrease hg
      have hb : lexPotential19 K t < b := by omega
      obtain ⟨ht,hterm,hstop,hlen,_⟩ := ih t hb
      have htrace : ValidTrajectoryK19 K s (ev::(runIntrinsicAux19 step b t).1)
         (runIntrinsicAux19 step b t).2 := .cons hg ht
      have hr := (globalRepairBoundAcrossTransitionsK19 htrace).1
      exact ⟨htrace,hterm,hstop,by simp only [List.length_cons]; omega,hr⟩

theorem complete_intrinsic_run {f : Origin.Image} {K : Nat}
    {step : State19 f → Option (StepEvent19 f × State19 f)}
    (h : GuardedSystemK K step) (s : State19 f) :
    let out := runK K step s
    ValidTrajectoryK19 K s out.1 out.2 ∧
    out.2.2.phase.isTerminal=true ∧ step out.2=none ∧
    out.1.length ≤ lexPotential19 K s ∧
    countRepairs19 out.1+out.2.2.repairRemaining ≤ s.2.repairRemaining := by
  exact auxK_complete h (lexPotential19 K s+1) s (by omega)

theorem runK_terminal_identity {f : Origin.Image} {K : Nat}
    {step : State19 f → Option (StepEvent19 f × State19 f)}
    (h : GuardedSystemK K step) (s : State19 f) (hs : s.2.phase.isTerminal=true) :
    runK K step s = ([],s) := by
  unfold runK
  rw [runIntrinsicAux19,terminal_has_no_successor h s hs]

theorem no_infinite_K_trace {f : Origin.Image} {K : Nat}
    (seq : Nat → State19 f) (ev : Nat → StepEvent19 f) :
    ¬ (∀ t, GuardedTransitionK19 K (seq t) (ev t) (seq (t+1))) := by
  intro h
  have hp : ∀ t, lexPotential19 K (seq t) + t ≤ lexPotential19 K (seq 0) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h' := lexPotential19_strict_decrease (h t)
      omega
  have hc := hp (lexPotential19 K (seq 0)+1)
  omega

end GeneralKRun494
