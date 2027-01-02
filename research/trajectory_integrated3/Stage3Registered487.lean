import GroupF19
import LiveGapTransitions

namespace Stage3Registered487
open Spine19 GroupF19
open LiveGapTransitions (Action State Receipt Safe)

structure Registry where
  matter : Nat
  version : Nat
  actions : List Action

structure Env (f : Origin.Image) where
  core : State19 f
  feeBudget : Nat
  attemptLog : List (Nat × Receipt)

def sameScope {f : Origin.Image} (reg : Registry) (env : Env f) : Prop :=
  reg.matter = env.core.2.matterId ∧ reg.version = env.core.2.matterVersion

instance {f : Origin.Image} (reg : Registry) (env : Env f) : Decidable (sameScope reg env) := by
  unfold sameScope
  infer_instance

def gapOf {f : Origin.Image} (env : Env f) : Option State :=
  match env.core.2.determination with
  | .missingRequired keys => some ⟨keys,env.core.2.authorityMask,env.feeBudget,env.attemptLog⟩
  | _ => none

def select {f : Origin.Image} (reg : Registry) (env : Env f) : Option Action :=
  if sameScope reg env then
    (gapOf env).bind (LiveGapTransitions.choose reg.actions)
  else none

def route {f : Origin.Image} (reg : Registry) (env : Env f) : Stage3Decision19 :=
  stage3Route19 env.core.2.determination ((select reg env).map (fun a => a.id))

theorem resolved_gap_view {f : Origin.Image} (env : Env f) (keys : List Nat)
    (hd : env.core.2.determination=.missingRequired keys) :
    gapOf env = some ⟨keys,env.core.2.authorityMask,env.feeBudget,env.attemptLog⟩ := by
  simp [gapOf,hd]

theorem wrong_scope_no_selection {f : Origin.Image} (reg : Registry) (env : Env f)
    (h : ¬ sameScope reg env) :
    select reg env = none := by simp [select,h]

theorem select_sound {f : Origin.Image} (reg : Registry) (env : Env f) (a : Action)
    (h : select reg env = some a) :
    sameScope reg env ∧ ∃ s, gapOf env = some s ∧ a ∈ reg.actions ∧ Safe s a := by
  unfold select at h
  split at h
  next hs =>
    cases hv : gapOf env with
    | none => simp [hv] at h
    | some s =>
      have hc : LiveGapTransitions.choose reg.actions s=some a := by simpa [hv] using h
      obtain ⟨hm,ha⟩ := LiveGapTransitions.choose_some reg.actions s a hc
      exact ⟨hs,s,rfl,hm,ha⟩
  next => simp at h

theorem select_none_iff_no_scoped_action {f : Origin.Image} (reg : Registry) (env : Env f)
    (s : State) (hg : gapOf env=some s) :
    select reg env = none ↔ ¬sameScope reg env ∨ (∀ a ∈ reg.actions, ¬ Safe s a) := by
  unfold select
  by_cases hs : sameScope reg env
  · simp [hs,hg,LiveGapTransitions.choose_none_iff]
  · simp [hs]

theorem actual_selected_route {f : Origin.Image} (reg : Registry) (env : Env f)
    (keys : List Nat) (a : Action)
    (hd : env.core.2.determination=.missingRequired keys)
    (ha : select reg env=some a) :
    route reg env = .invokeAuthorizedSkillGapStep keys a.id := by
  simp [route,hd,ha,stage3Route19]

theorem actual_no_selection_hold {f : Origin.Image} (reg : Registry) (env : Env f)
    (keys : List Nat) (hd : env.core.2.determination=.missingRequired keys)
    (h : select reg env=none) :
    route reg env = .escalateHumanHold keys 1 := by
  simp [route,hd,h,stage3Route19]

theorem lawful_menu_not_wrongly_held {f : Origin.Image} (reg : Registry) (env : Env f)
    (keys : List Nat) (hd : env.core.2.determination=.missingRequired keys)
    (hs : sameScope reg env)
    (a : Action) (ha : a∈reg.actions)
    (hSafe : Safe ⟨keys,env.core.2.authorityMask,env.feeBudget,env.attemptLog⟩ a) :
    ∃ b, b∈reg.actions ∧ Safe ⟨keys,env.core.2.authorityMask,env.feeBudget,env.attemptLog⟩ b ∧
      route reg env = .invokeAuthorizedSkillGapStep keys b.id := by
  have hg := resolved_gap_view env keys hd
  cases hsel : select reg env with
  | none =>
    rcases (select_none_iff_no_scoped_action reg env _ hg).1 hsel with bad|bad
    · exact (bad hs).elim
    · exact (bad a ha hSafe).elim
  | some b =>
    obtain ⟨_,s,hgs,hb,hbSafe⟩ := select_sound reg env b hsel
    rw [hg] at hgs
    cases Option.some.inj hgs
    exact ⟨b,hb,hbSafe,actual_selected_route reg env keys b hd hsel⟩

-- Receipt acceptance never produces a legally determined result; only an
-- updated gap view. Independent adjudication remains required.
def update {f : Origin.Image} (env : Env f) (s : State) : Env f :=
  ⟨(env.core.1,{env.core.2 with determination:=.missingRequired s.missing}),s.budget,s.log⟩

def attempt {f : Origin.Image} (reg : Registry) (env : Env f) (r : Receipt) :
    Option (Action × Env f) :=
  match gapOf env,select reg env with
  | some st,some a =>
    match LiveGapTransitions.registeredStep reg.actions st a r with
    | some t => some (a,update env t)
    | none => none
  | _,_ => none

theorem update_same_scope {f : Origin.Image} (env : Env f) (s : State) :
    (update env s).core.2.matterId=env.core.2.matterId ∧
    (update env s).core.2.matterVersion=env.core.2.matterVersion ∧
    (update env s).core.2.authorityMask=env.core.2.authorityMask :=
  ⟨rfl,rfl,rfl⟩

theorem updated_gap_view {f : Origin.Image} (env : Env f) (s : State)
    (hg : s.grants=env.core.2.authorityMask) :
    gapOf (update env s)=some s := by
  cases s
  simp [gapOf,update] at *
  simp [hg]

theorem attempt_exact {f : Origin.Image} (reg : Registry) (env : Env f)
    (r : Receipt) (a : Action) (out : Env f) :
    attempt reg env r = some (a,out) ↔
    ∃ s, gapOf env=some s ∧ select reg env=some a ∧ a∈reg.actions ∧ Safe s a ∧
      out=update env (LiveGapTransitions.apply s a r) := by
  unfold attempt
  cases hg : gapOf env with
  | none => simp
  | some s =>
    cases hs : select reg env with
    | none => simp
    | some b =>
      cases hx : LiveGapTransitions.registeredStep reg.actions s b r with
      | none =>
        constructor
        · simp [hx]
        · rintro ⟨s',h1,h2,hm,hsafe,_⟩
          have he : s=s' := Option.some.inj h1
          have ha : b=a := Option.some.inj h2
          subst s'; subst a
          have hh := (LiveGapTransitions.registered_accept reg.actions s b r
            (LiveGapTransitions.apply s b r)).2 ⟨hm,hsafe,rfl⟩
          rw [hx] at hh
          contradiction
      | some s' =>
        obtain ⟨hm,hsa,he⟩ := (LiveGapTransitions.registered_accept reg.actions s b r s').1 hx
        subst s'
        change (match LiveGapTransitions.registeredStep reg.actions s b r with
                  | some t => some (b,update env t)
                  | none => none) = some (a,out) ↔ _
        rw [hx]
        constructor
        · intro hh
          have hp := Option.some.inj hh
          have hb : b=a := congrArg Prod.fst hp
          have ho := congrArg Prod.snd hp
          subst a
          exact ⟨s,rfl,rfl,hm,hsa,ho.symm⟩
        · rintro ⟨s',h1,h2,_,_,hout⟩
          have he : s=s' := Option.some.inj h1
          have hb : b=a := Option.some.inj h2
          subst s'; subst a
          rw [hout]

theorem attempt_actual_receipt_and_charge {f : Origin.Image} (reg : Registry) (env : Env f)
    (r : Receipt) (a : Action) (out : Env f) (h : attempt reg env r=some (a,out)) :
    out.feeBudget+a.cost=env.feeBudget ∧ out.feeBudget<env.feeBudget ∧
    out.attemptLog=(a.id,r)::env.attemptLog ∧
    ∃ keys, env.core.2.determination=.missingRequired keys ∧
      out.core.2.determination=.missingRequired
        (if r=Receipt.verified then LiveGapTransitions.dropItem keys a.target else keys) := by
  obtain ⟨s,hg,_,hm,hsa,he⟩ := (attempt_exact reg env r a out).1 h
  subst out
  cases hd : env.core.2.determination <;> simp [gapOf,hd] at hg
  rename_i keys
  subst s
  have hb := LiveGapTransitions.safe_charge _ a r hsa
  exact ⟨hb.1,hb.2,rfl,keys,rfl,rfl⟩

theorem attempt_next_menu_recomputed {f : Origin.Image} (reg : Registry) (env : Env f)
    (r : Receipt) (a : Action) (out : Env f)
    (h : attempt reg env r=some (a,out)) :
    ∃ s, gapOf env=some s ∧ select reg out =
      LiveGapTransitions.choose reg.actions (LiveGapTransitions.apply s a r) := by
  obtain ⟨s,hg,hsel,_,_,hOut⟩ := (attempt_exact reg env r a out).1 h
  have hs := (select_sound reg env a hsel).1
  subst out
  have hgGrant : s.grants=env.core.2.authorityMask := by
    cases hd : env.core.2.determination <;> simp [gapOf,hd] at hg
    subst s
    rfl
  have hgNext := updated_gap_view env (LiveGapTransitions.apply s a r) (by
    change s.grants=env.core.2.authorityMask
    exact hgGrant)
  have hsNext : sameScope reg (update env (LiveGapTransitions.apply s a r)) := hs
  exact ⟨s,hg,by simp [select,hsNext,hgNext]⟩

end Stage3Registered487
