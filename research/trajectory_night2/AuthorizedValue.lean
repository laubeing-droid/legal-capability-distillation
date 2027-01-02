import LiveGapTransitions
import TerminalRiskTree

namespace AuthorizedValue
open LiveGapTransitions

-- Independently specified finite trial table. Evidence status is not a
-- learned assertion of a zero-cost result.
structure Trial where
  row : TerminalRiskTree.Row
  receipt : Receipt
  harmIfUnverified : Rat

def replyPolicy (a : Action) (zero one : Bool) : TerminalRiskTree.Tree :=
  .node a.id (.leaf zero) (.leaf one)

def beforeLoss (t : Trial) (before : Bool) : Rat :=
  TerminalRiskTree.rowLoss t.row before

def afterLoss (t : Trial) (a : Action) (zero one : Bool) : Rat :=
  TerminalRiskTree.rowLoss t.row (TerminalRiskTree.rowAction t.row (replyPolicy a zero one))

def gross (a : Action) (before zero one : Bool) (t : Trial) : Rat :=
  if t.receipt = .verified then beforeLoss t before - afterLoss t a zero one else 0

def failure (t : Trial) : Rat :=
  if t.receipt = .verified then 0 else t.harmIfUnverified

def Trial.weight (t : Trial) : Nat := t.row.weight

def mass : List Trial → Nat
  | [] => 0
  | t::ts => t.weight + mass ts

def successMass : List Trial → Nat
  | [] => 0
  | t::ts => (if t.receipt = .verified then t.weight else 0) + successMass ts

def failureMass : List Trial → Nat
  | [] => 0
  | t::ts => (if t.receipt = .verified then 0 else t.weight) + failureMass ts

theorem mass_partition (ts : List Trial) :
    successMass ts + failureMass ts = mass ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      by_cases h : t.receipt = .verified <;> simp [successMass,failureMass,mass,h] <;> omega

def totalGross (a : Action) (before zero one : Bool) : List Trial → Rat
  | [] => 0
  | t::ts => (t.weight : Rat) * gross a before zero one t + totalGross a before zero one ts

def totalFailure : List Trial → Rat
  | [] => 0
  | t::ts => (t.weight : Rat) * failure t + totalFailure ts

def net (ts : List Trial) (a : Action) (before zero one : Bool) (fee : Rat) : Rat :=
  totalGross a before zero one ts - totalFailure ts - (mass ts : Rat)*fee

def actualExpectedDelta (a : Action) (before zero one : Bool) (fee : Rat) : List Trial → Rat
  | [] => 0
  | t::ts =>
      (t.weight : Rat) * (gross a before zero one t - failure t - fee)
      + actualExpectedDelta a before zero one fee ts

theorem actual_reply_loss (a : Action) (before zero one : Bool) (t : Trial)
    (h : t.receipt = .verified) :
    gross a before zero one t =
    (TerminalRiskTree.rowLoss t.row before : Rat) -
      (TerminalRiskTree.rowLoss t.row (if t.row.reply a.id then one else zero) : Rat) := by
  simp [gross,h,beforeLoss,afterLoss,replyPolicy,TerminalRiskTree.rowAction]

theorem net_actual_trial_sum (a : Action) (before zero one : Bool) (fee : Rat) (ts : List Trial) :
    net ts a before zero one fee = actualExpectedDelta a before zero one fee ts := by
  unfold net
  induction ts with
  | nil => simp [actualExpectedDelta,totalGross,totalFailure,mass]; grind
  | cons t ts ih =>
      simp only [actualExpectedDelta,totalGross,totalFailure,mass]
      simp [Rat.natCast_add,Rat.add_mul]
      grind

theorem no_effect_receipt_not_gross (a : Action) (f z o : Bool) (t : Trial)
    (h : t.receipt ≠ .verified) : gross a f z o t = 0 ∧ failure t = t.harmIfUnverified := by
  simp [gross,failure,h]

theorem constant_success_gain (a : Action) (f z o : Bool) (ts : List Trial) (V : Rat)
    (h : ∀ t ∈ ts, t.receipt = .verified → gross a f z o t = V) :
    totalGross a f z o ts = (successMass ts : Rat) * V := by
  induction ts with
  | nil => simp [totalGross,successMass]
  | cons t ts ih =>
      have hrest := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      by_cases hv : t.receipt = .verified
      · have hg := h t (by simp) hv
        simp [totalGross,successMass,hv,hg,hrest,Rat.natCast_add,Rat.add_mul]
        <;> grind
      · simp [totalGross,successMass,hv,gross,hrest] <;> grind

theorem constant_failed_harm (ts : List Trial) (F : Rat)
    (h : ∀ t ∈ ts, t.receipt ≠ .verified → failure t = F) :
    totalFailure ts = (failureMass ts : Rat)*F := by
  induction ts with
  | nil => simp [totalFailure,failureMass]
  | cons t ts ih =>
      have hrest := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      by_cases hv : t.receipt = .verified
      · simp [totalFailure,failureMass,hv,failure,hrest] <;> grind
      · have hf := h t (by simp) hv
        simp [totalFailure,failureMass,hv,hf,hrest,Rat.natCast_add,Rat.add_mul]
        <;> grind

-- Exact source threshold, without rounding probability or dividing by a
-- potentially zero total mass. With mass>0 this is p*(V+F)>c+F.
theorem exact_weighted_threshold (a : Action) (f z o : Bool) (ts : List Trial)
    (V F c : Rat)
    (hg : ∀ t ∈ ts, t.receipt = .verified → gross a f z o t = V)
    (hf : ∀ t ∈ ts, t.receipt ≠ .verified → failure t = F) :
    0 < net ts a f z o c ↔
      (mass ts : Rat)*(c+F) < (successMass ts : Rat)*(V+F) := by
  have hm := mass_partition ts
  have hr : (successMass ts : Rat) + (failureMass ts : Rat) = (mass ts : Rat) := by
    exact_mod_cast hm
  rw [net,constant_success_gain _ _ _ _ _ _ hg,constant_failed_harm _ _ hf,← hr]
  simp [Rat.mul_add,Rat.add_mul]
  grind

theorem probability_threshold (a : Action) (f z o : Bool) (ts : List Trial)
    (V F c : Rat) (hMass : 0 < (mass ts : Rat)) (hGain : 0 < V+F)
    (hg : ∀ t ∈ ts, t.receipt = .verified → gross a f z o t = V)
    (hf : ∀ t ∈ ts, t.receipt ≠ .verified → failure t = F) :
    0 < net ts a f z o c ↔ (c+F)/(V+F) < (successMass ts : Rat)/(mass ts : Rat) := by
  rw [exact_weighted_threshold _ _ _ _ _ _ _ _ hg hf,Rat.lt_div_iff hMass]
  have he : ((c+F)/(V+F))*(mass ts : Rat) = ((mass ts : Rat)*(c+F))/(V+F) := by
    simp only [Rat.div_def]
    grind
  rw [he,Rat.div_lt_iff hGain]

-- Boolean lookup is the exact registered step gate plus positive weighted
-- net value. It cannot turn a non-verified/no-input condition into success.
def shouldCall (registry : List Action) (s : State) (a : Action)
    (ts : List Trial) (f z o : Bool) (fee : Rat) : Bool :=
  decide (a ∈ registry ∧ Safe s a ∧ s.missing ≠ [] ∧
    0 < mass ts ∧ 0 ≤ fee ∧ 0 < net ts a f z o fee)

theorem should_call_iff (registry : List Action) (s : State) (a : Action)
    (ts : List Trial) (f z o : Bool) (fee : Rat) :
    shouldCall registry s a ts f z o fee = true ↔
    a ∈ registry ∧ Safe s a ∧ s.missing ≠ [] ∧
    0 < mass ts ∧ 0 ≤ fee ∧ 0 < net ts a f z o fee := by
  simp [shouldCall]

def call (registry : List Action) (s : State) (a : Action)
    (ts : List Trial) (f z o : Bool) (fee : Rat)
    (independentReceipt : State → Action → Receipt) : Option State :=
  if shouldCall registry s a ts f z o fee then
    registeredStep registry s a (independentReceipt s a)
  else none

theorem closed_case_hard_stop (registry : List Action) (s : State) (a : Action)
    (ts : List Trial) (f z o : Bool) (fee : Rat)
    (oracle : State → Action → Receipt) (h : s.missing = []) :
    call registry s a ts f z o fee oracle = none := by
  simp [call,shouldCall,h]

theorem no_positive_net_no_call (registry : List Action) (s : State) (a : Action)
    (ts : List Trial) (f z o : Bool) (fee : Rat)
    (oracle : State → Action → Receipt) (h : net ts a f z o fee ≤ 0) :
    call registry s a ts f z o fee oracle = none := by
  have hn : ¬ 0 < net ts a f z o fee := by grind
  simp [call,shouldCall,hn]

theorem actual_call_authorized (registry : List Action) (s : State) (a : Action)
    (ts : List Trial) (f z o : Bool) (fee : Rat)
    (oracle : State → Action → Receipt) (out : State)
    (h : call registry s a ts f z o fee oracle = some out) :
    a ∈ registry ∧ Safe s a ∧
      out = apply s a (oracle s a) ∧ out.budget + a.cost = s.budget ∧ 0 < net ts a f z o fee := by
  unfold call at h
  split at h
  · rename_i hv
    obtain ⟨hr,hs,he⟩ := (registered_accept _ _ _ _ _).mp h
    refine ⟨hr,hs,he,?_,((should_call_iff _ _ _ _ _ _ _ _).mp hv).2.2.2.2.2⟩
    rw [he]; exact (safe_charge _ _ _ hs).1
  · contradiction

theorem pending_call_is_charged_without_closing_gap (registry : List Action) (s : State) (a : Action)
    (ts : List Trial) (f z o : Bool) (fee : Rat)
    (oracle : State → Action → Receipt) (out : State)
    (h : call registry s a ts f z o fee oracle = some out)
    (hp : oracle s a = .pending) :
    out.missing = s.missing ∧ out.budget + a.cost = s.budget ∧
    out.budget < s.budget ∧ out.log = (a.id,.pending)::s.log := by
  obtain ⟨hr,hs,he,hb,_⟩ := actual_call_authorized _ _ _ _ _ _ _ _ _ _ h
  rw [he,hp]
  refine ⟨?_,(safe_charge _ _ _ hs).1,(safe_charge _ _ _ hs).2,?_⟩
  · exact apply_missing_other _ _ _ (by decide)
  · exact apply_log _ _ _

end AuthorizedValue
