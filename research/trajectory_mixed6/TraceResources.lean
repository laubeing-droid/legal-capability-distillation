import SharedPermitDelta
import Std

namespace TraceResources

inductive Axis where
  | arith | bits | memoryTraffic | lookupTraffic | certificates | rescues | human
  deriving DecidableEq

inductive Part where | front | left | right | sync
  deriving DecidableEq

structure Event where
  key : Nat
  version : Nat
  part : Part
  start : Nat
  finish : Nat
  cost : Axis → Nat

def observed (p : Part) (xs : List Event) : List Event :=
  xs.filter (fun a => decide (a.part = p))

def total (axis : Axis) (xs : List Event) : Nat :=
  (xs.map (fun a => a.cost axis)).sum

def phaseCost (axis : Axis) (p : Part) (xs : List Event) : Nat :=
  total axis (observed p xs)

theorem recorded_phases_exhaust (axis : Axis) (xs : List Event) :
    total axis xs = phaseCost axis .front xs + phaseCost axis .left xs +
      phaseCost axis .right xs + phaseCost axis .sync xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
      cases ha : a.part <;> simp [phaseCost,observed,total,ha] at * <;> omega

-- Match physical front event occurrences, not merely equal payloads.
-- The split counterfactual has two comparable front occurrences and exact
-- matching branch costs; all synchronizations are read from each trace.
def oneFront (key ver : Nat) (xs : List Event) : Prop :=
  ∃ f, observed .front xs = [f] ∧ f.key = key ∧ f.version = ver

def sameBranches (a b : List Event) : Prop :=
  ∀ axis, phaseCost axis .left a = phaseCost axis .left b ∧
    phaseCost axis .right a = phaseCost axis .right b

def comparableFront (key ver : Nat) (shared duplicate : List Event) : Prop :=
  ∃ f g h, observed .front shared = [f] ∧ observed .front duplicate = [g,h] ∧
    f.key = key ∧ f.version = ver ∧ g.version = ver ∧ h.version = ver ∧
    g.key ≠ h.key ∧ ∀ ax, f.cost ax = g.cost ax ∧ f.cost ax = h.cost ax

def approvalWindow (lo hi : Nat) (xs : List Event) : Prop :=
  ∀ a ∈ xs, lo ≤ a.start ∧ a.start ≤ a.finish ∧ a.finish ≤ hi

theorem actual_trace_cost_bridge (axis : Axis) (key ver : Nat)
    (shared duplicate : List Event) (hF : comparableFront key ver shared duplicate)
    (hB : sameBranches shared duplicate) :
    total axis shared + phaseCost axis .front shared + phaseCost axis .sync duplicate =
      total axis duplicate + phaseCost axis .sync shared := by
  obtain ⟨f,g,h,hs,hd,_,_,_,_,_,hf⟩ := hF
  have hS := recorded_phases_exhaust axis shared
  have hD := recorded_phases_exhaust axis duplicate
  obtain ⟨hl,hr⟩ := hB axis
  obtain ⟨hfg,hfh⟩ := hf axis
  have hfront : phaseCost axis .front shared = f.cost axis := by simp [phaseCost,hs,total]
  have hdup : phaseCost axis .front duplicate = g.cost axis+h.cost axis := by simp [phaseCost,hd,total]
  omega

theorem actual_shared_saving_iff (axis : Axis) (key ver : Nat)
    (shared duplicate : List Event) (hF : comparableFront key ver shared duplicate)
    (hB : sameBranches shared duplicate) :
    total axis shared < total axis duplicate ↔
     phaseCost axis .sync shared <
       phaseCost axis .front shared + phaseCost axis .sync duplicate := by
  have h := actual_trace_cost_bridge axis key ver shared duplicate hF hB
  omega

theorem two_front_occurrences_not_shared (xs : List Event) (a b : Event) (key ver : Nat)
    (h : observed .front xs = [a,b]) :
    ¬ oneFront key ver xs := by
  rintro ⟨f,hf,_,_⟩
  rw [h] at hf
  have hl := congrArg List.length hf
  simp at hl

def approved_period_cost (lo hi : Nat) (axis : Axis) (xs : List Event) : Nat :=
  total axis (xs.filter fun a => decide (lo ≤ a.start ∧ a.start ≤ a.finish ∧ a.finish ≤ hi))

theorem approved_period_exact (lo hi : Nat) (axis : Axis) (xs : List Event)
    (h : approvalWindow lo hi xs) :
    approved_period_cost lo hi axis xs = total axis xs := by
  unfold approved_period_cost
  congr 1
  apply List.filter_eq_self.mpr
  intro a ha
  exact decide_eq_true (h a ha)

-- Explicit physical allocation identities, half-open lifetimes and release time.
-- Retained front outputs keep their original lifetime through both branch consumers.
structure Object where
  id : Nat
  bytes : Nat
  born : Nat
  released : Nat
  deriving DecidableEq

def live (t : Nat) (a : Object) : Bool :=
  decide (a.born ≤ t ∧ t < a.released)

def atTime (t : Nat) (xs : List Object) : Nat :=
  ((xs.filter (live t)).map Object.bytes).sum

def wellFormed (xs : List Object) : Prop :=
  (xs.map Object.id).Nodup ∧ ∀ x ∈ xs, x.born ≤ x.released

def peak (xs : List Object) : Nat → Nat
  | 0 => atTime 0 xs
  | t+1 => max (atTime (t+1) xs) (peak xs t)

theorem lifetime_exact (t : Nat) (x : Object) :
    live t x = true ↔ x.born ≤ t ∧ t < x.released := by simp [live]

theorem atTime_append (t : Nat) (a b : List Object) :
    atTime t (a++b) = atTime t a + atTime t b := by simp [atTime,List.filter_append,List.map_append,List.sum_append]

theorem release_excludes (t : Nat) (x : Object) (xs : List Object)
    (h : x.released ≤ t) :
    atTime t (x::xs) = atTime t xs := by
  have hn : live t x = false := by simp [live,Nat.not_lt.mpr h]
  simp [atTime,hn]

theorem active_in_peak (xs : List Object) (t endTime : Nat) (h : t ≤ endTime) :
    atTime t xs ≤ peak xs endTime := by
  induction endTime with
  | zero =>
      have ht : t = 0 := by omega
      subst t
      simp [peak]
  | succ n ih =>
      by_cases eq : t = n+1
      · subst t; exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih (by omega)) (Nat.le_max_right _ _)

theorem peak_bound_for_every_time (xs : List Object) (endTime cap : Nat)
    (h : ∀ t ≤ endTime, atTime t xs ≤ cap) : peak xs endTime ≤ cap := by
  induction endTime with
  | zero => exact h 0 (by omega)
  | succ n ih =>
      simp only [peak]
      exact Nat.max_le.mpr ⟨h _ (by omega),ih (fun t ht => h t (by omega))⟩

theorem joint_peak_upper (a b : List Object) (endTime : Nat) :
    peak (a++b) endTime ≤ peak a endTime + peak b endTime := by
  apply peak_bound_for_every_time
  intro t ht
  rw [atTime_append]
  exact Nat.add_le_add (active_in_peak _ _ _ ht) (active_in_peak _ _ _ ht)

-- Strong sequential reuse premise: no simultaneously live objects from both
-- branch-local sets. Retained common front allocation still remains separate.
theorem sequential_bound_with_retention (front a b : List Object) (endTime : Nat)
    (h : ∀ t ≤ endTime, atTime t a = 0 ∨ atTime t b = 0) :
    peak (front++a++b) endTime ≤ peak front endTime + max (peak a endTime) (peak b endTime) := by
  apply peak_bound_for_every_time
  intro t ht
  simp only [atTime_append]
  have hf := active_in_peak front t endTime ht
  have ha := active_in_peak a t endTime ht
  have hb := active_in_peak b t endTime ht
  rcases h t ht with hz|hz <;> omega

theorem concurrent_peak_with_retention (front a b : List Object) (endTime : Nat) :
    peak (front++a++b) endTime ≤ peak front endTime + peak a endTime + peak b endTime := by
  have h := joint_peak_upper (front++a) b endTime
  have h' := joint_peak_upper front a endTime
  omega

def f : Object := ⟨10,3,0,3⟩
def l : Object := ⟨11,5,1,2⟩
def r : Object := ⟨12,7,1,2⟩

theorem simultaneous_peak_counterexample :
    wellFormed [f,l,r] ∧ peak [l] 2 = 5 ∧ peak [r] 2 = 7 ∧
    peak [f,l,r] 2 = 15 ∧ peak [f,l,r] 2 > max (peak [l] 2) (peak [r] 2) := by
  constructor
  · simp [wellFormed,f,l,r]
  · decide

-- Marshal actual actions into accounting events; the rescues axis is the
-- consumed shared repair quota, not an independently invented count.
def fromAction (a : SharedPermitDelta.Action) (other : Axis → Nat) : Event :=
  ⟨a.id,a.permit.generation, (match a.side with | .left => .left | .right => .right),
   a.time,a.time, fun axis => if axis = .rescues then a.retryCost else other axis⟩

def actionEvents (unit : SharedPermitDelta.Action → Axis → Nat)
    (xs : List SharedPermitDelta.Action) : List Event :=
   xs.map (fun a => fromAction a (unit a))

theorem trace_repairs_exact (unit : SharedPermitDelta.Action → Axis → Nat)
    (xs : List SharedPermitDelta.Action) :
    total .rescues (actionEvents unit xs) = SharedPermitDelta.totalRepair xs := by
  simp [total,actionEvents,fromAction,SharedPermitDelta.totalRepair,List.map_map,Function.comp_def]

theorem actual_joint_trace_rescue_bound (sc : SharedPermitDelta.Scope) (b : SharedPermitDelta.Books)
    (s : SharedPermitDelta.Joint) (xs : List SharedPermitDelta.Action)
    (unit : SharedPermitDelta.Action → Axis → Nat)
    (h : SharedPermitDelta.valid sc b s xs) :
    total .rescues (actionEvents unit xs) + (SharedPermitDelta.run b s xs).remaining = s.remaining := by
  rw [trace_repairs_exact,Nat.add_comm]
  exact SharedPermitDelta.joint_budget_exact sc b s xs h

theorem actual_action_event_time (unit : SharedPermitDelta.Action → Axis → Nat)
    (xs : List SharedPermitDelta.Action) (lo hi : Nat)
    (h : ∀ a ∈ xs, lo ≤ a.time ∧ a.time ≤ hi) :
    approvalWindow lo hi (actionEvents unit xs) := by
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  exact ⟨(h a ha).1,Nat.le_refl _,(h a ha).2⟩

end TraceResources
