import Std
import Route4Currency211

namespace Route4Collection211
open Route4Currency211

structure Hold where
  id : Nat
  channel : Channel
  minor : Nat
  deriving DecidableEq, Repr

def pending (scale : Nat) (hs : List Hold) : Nat :=
  (hs.map (fun h => h.minor * scale)).sum

def matching (p : Payment) (h : Hold) : Bool :=
  decide (h.id = p.reservationId ∧ h.channel = p.channel)

def released (p : Payment) (hs : List Hold) : List Hold := hs.filter (matching p)
def kept (p : Payment) (hs : List Hold) : List Hold := hs.filter (fun h => !(matching p h))

theorem pending_split (scale : Nat) (p : Payment) (hs : List Hold) :
    pending scale hs = pending scale (released p hs) + pending scale (kept p hs) := by
  induction hs with
  | nil => simp [pending,released,kept]
  | cons h hs ih =>
    cases hm : matching p h <;> simp [pending,released,kept,hm] at * <;> omega

theorem pending_filter_le (scale : Nat) (hs : List Hold) (f : Hold → Bool) :
    pending scale (hs.filter f) ≤ pending scale hs := by
  induction hs with
  | nil => simp [pending]
  | cons h hs ih => cases hf : f h <;> simp [pending,hf] at * <;> omega

structure State where
  scale : Nat
  cap : Nat
  quotes : List Quote
  actual : List Payment
  holds : List Hold
  used : List Nat
  anomalies : List Payment

def initial (scale cap : Nat) (quotes : List Quote) : State :=
  ⟨scale,cap,quotes,[],[],[],[]⟩

def load (s : State) : Nat := exactTotal s.scale s.actual + pending s.scale s.holds
def frozen (s : State) : Prop := s.anomalies ≠ [] ∨ s.cap*s.scale < load s
instance (s : State) : Decidable (frozen s) := by unfold frozen; infer_instance
def capBound (s : State) : Prop := load s ≤ s.cap*s.scale

def canReserve (s : State) (h : Hold) : Prop :=
  0 < s.scale ∧ h.id ∉ s.used ∧ ¬ frozen s ∧
    mayReserve s.scale s.cap (pending s.scale s.holds) h.minor s.actual
instance (s : State) (h : Hold) : Decidable (canReserve s h) := by unfold canReserve; infer_instance

def reserve (s : State) (h : Hold) : State :=
  if canReserve s h then {s with holds := h::s.holds, used := h.id::s.used} else s

theorem approved_reserve_load (s : State) (h : Hold) (ok : canReserve s h) :
    load (reserve s h) = load s + h.minor * s.scale ∧
    (reserve s h).actual = s.actual := by simp [reserve,ok,load,pending]; omega

theorem reserve_cap (s : State) (h : Hold) (old : capBound s) :
    capBound (reserve s h) := by
  by_cases ok : canReserve s h
  · have h0 := ok.2.2.2
    have h1 := (approved_reserve_load s h ok).1
    unfold capBound
    rw [h1]
    simp [reserve,ok]
    unfold mayReserve at h0
    simpa [load,Nat.add_assoc] using h0
  · simp [reserve,ok,old]

theorem frozen_no_further_approval (s : State) (h : Hold) (hf : frozen s) :
    reserve s h = s := by simp [reserve,canReserve,hf]

theorem used_no_duplicate_reserve (s : State) (h : Hold) (hu : h.id ∈ s.used) :
    reserve s h = s := by simp [reserve,canReserve,hu]

def cancel (s : State) (id : Nat) : State :=
  {s with holds := s.holds.filter (fun h => decide (h.id ≠ id))}

theorem cancel_cap (s : State) (id : Nat) (old : capBound s) :
    capBound (cancel s id) := by
  have h := pending_filter_le s.scale s.holds (fun h => decide (h.id ≠ id))
  unfold capBound load at old ⊢
  simp only [cancel]
  omega

def seenId (s : State) (p : Payment) : Prop :=
  p.eventId ∈ s.actual.map Payment.eventId ∨ p.eventId ∈ s.anomalies.map Payment.eventId
instance (s : State) (p : Payment) : Decidable (seenId s p) := by unfold seenId; infer_instance

def covered (s : State) (p : Payment) : Prop :=
  released p s.holds ≠ [] ∧ exactScaled s.scale p ≤ pending s.scale (released p s.holds)
instance (s : State) (p : Payment) : Decidable (covered s p) := by unfold covered; infer_instance

def post (s : State) (p : Payment) : State :=
  if p ∈ s.actual ∨ p ∈ s.anomalies then s
  else if seenId s p then {s with anomalies := p::s.anomalies}
  else if valid s.scale s.quotes p then
    { s with
      actual := p::s.actual
      holds := kept p s.holds
      anomalies := if covered s p then s.anomalies else p::s.anomalies }
  else {s with anomalies := p::s.anomalies}

theorem duplicate_no_change (s : State) (p : Payment) (h : p ∈ s.actual ∨ p ∈ s.anomalies) :
    post s p = s := by simp [post,h]

theorem fresh_actual_post (s : State) (p : Payment)
    (fresh : ¬ seenId s p) (ok : valid s.scale s.quotes p) :
    (post s p).actual = p::s.actual ∧ (post s p).holds = kept p s.holds := by
  have a : p ∉ s.actual := by
    intro m; exact fresh (Or.inl (List.mem_map.mpr ⟨p,m,rfl⟩))
  have b : p ∉ s.anomalies := by
    intro m; exact fresh (Or.inr (List.mem_map.mpr ⟨p,m,rfl⟩))
  simp [post,a,b,fresh,ok]

theorem fresh_exact_collection (s : State) (p : Payment)
    (fresh : ¬ seenId s p) (ok : valid s.scale s.quotes p) :
    exactTotal s.scale (post s p).actual = exactTotal s.scale s.actual + exactScaled s.scale p := by
  rw [(fresh_actual_post s p fresh ok).1]
  simp [exactTotal,Nat.add_comm]

theorem post_cap_compliant (s : State) (p : Payment)
    (old : capBound s) (fresh : ¬ seenId s p) (ok : valid s.scale s.quotes p)
    (cov : covered s p) : capBound (post s p) := by
  have a : p ∉ s.actual := by intro m; exact fresh (Or.inl (List.mem_map.mpr ⟨p,m,rfl⟩))
  have b : p ∉ s.anomalies := by intro m; exact fresh (Or.inr (List.mem_map.mpr ⟨p,m,rfl⟩))
  have hs := pending_split s.scale p s.holds
  have hc := cov.2
  unfold capBound load at old ⊢
  simp only [post,a,b,or_self,if_false,fresh,ok,if_true,exactTotal,List.map_cons,List.sum_cons]
  unfold exactTotal at old
  omega

theorem disagreement_recorded (s : State) (p : Payment)
    (newPayload : ¬ (p ∈ s.actual ∨ p ∈ s.anomalies)) (id : seenId s p) :
    (post s p).actual = s.actual ∧ (post s p).anomalies = p::s.anomalies := by
  simp [post,newPayload,id]

theorem unresolved_fx_retained (s : State) (p : Payment)
    (newPayload : ¬ (p ∈ s.actual ∨ p ∈ s.anomalies)) (fresh : ¬ seenId s p)
    (bad : ¬ valid s.scale s.quotes p) :
    (post s p).anomalies = p::s.anomalies ∧ (post s p).actual = s.actual := by
  simp [post,newPayload,fresh,bad]

theorem external_excess_retained_and_frozen (s : State) (p : Payment)
    (fresh : ¬ seenId s p) (ok : valid s.scale s.quotes p) (excess : ¬ covered s p) :
    (post s p).actual = p::s.actual ∧
    (post s p).anomalies = p::s.anomalies ∧
    frozen (post s p) := by
  have a : p ∉ s.actual := by intro m; exact fresh (Or.inl (List.mem_map.mpr ⟨p,m,rfl⟩))
  have b : p ∉ s.anomalies := by intro m; exact fresh (Or.inr (List.mem_map.mpr ⟨p,m,rfl⟩))
  simp [post,a,b,fresh,ok,excess,frozen]

theorem true_excess_not_truncated (s : State) (p : Payment)
    (fresh : ¬ seenId s p) (ok : valid s.scale s.quotes p)
    (excess : s.cap*s.scale < exactTotal s.scale s.actual + exactScaled s.scale p) :
    s.cap*s.scale < exactTotal s.scale (post s p).actual := by
  rw [fresh_exact_collection s p fresh ok]; exact excess

theorem no_duplicate_actual_id (s : State) (p : Payment)
    (old : (s.actual.map Payment.eventId).Nodup) :
    ((post s p).actual.map Payment.eventId).Nodup := by
  unfold post
  split
  · exact old
  · split
    · exact old
    · rename_i hf
      split
      · change (p.eventId :: s.actual.map Payment.eventId).Nodup
        exact List.nodup_cons.mpr ⟨fun m => hf (Or.inl m),old⟩
      · exact old

inductive Event where
  | reserve (h : Hold)
  | cancel (id : Nat)
  | receipt (p : Payment)

def step (s : State) : Event → State
  | .reserve h => reserve s h
  | .cancel id => cancel s id
  | .receipt p => post s p

def compliant (s : State) : Event → Prop
  | .reserve _ => True
  | .cancel _ => True
  | .receipt p => p ∈ s.actual ∨ (¬ seenId s p ∧ valid s.scale s.quotes p ∧ covered s p)

theorem compliant_step_cap (s : State) (e : Event)
    (old : capBound s) (h : compliant s e) : capBound (step s e) := by
  cases e with
  | reserve r => exact reserve_cap s r old
  | cancel id => exact cancel_cap s id old
  | receipt p =>
    have h' : p ∈ s.actual ∨ (¬ seenId s p ∧ valid s.scale s.quotes p ∧ covered s p) := h
    rcases h' with dup | ⟨fresh,ok,cov⟩
    · simp [step,duplicate_no_change s p (Or.inl dup),old]
    · exact post_cap_compliant s p old fresh ok cov

def run (s : State) : List Event → State
  | [] => s
  | e::es => run (step s e) es

def safeRun (s : State) : List Event → Prop
  | [] => True
  | e::es => compliant s e ∧ safeRun (step s e) es

theorem prefix_compliant_cap (s : State) (es : List Event) (old : capBound s)
    (safe : safeRun s es) (n : Nat) : capBound (run s (es.take n)) := by
  induction es generalizing s n with
  | nil => simpa [run] using old
  | cons e es ih =>
    cases n with
    | zero => simpa [run] using old
    | succ n =>
      have h : compliant s e ∧ safeRun (step s e) es := safe
      exact ih (step s e) (compliant_step_cap s e old h.1) h.2 n

theorem prefix_actual_id_unique (s : State) (es : List Event)
    (old : (s.actual.map Payment.eventId).Nodup) (n : Nat) :
    ((run s (es.take n)).actual.map Payment.eventId).Nodup := by
  induction es generalizing s n with
  | nil => simpa [run] using old
  | cons e es ih =>
    cases n with
    | zero => simpa [run] using old
    | succ n =>
      have stepUnique : ((step s e).actual.map Payment.eventId).Nodup := by
        cases e with
        | reserve h => simp [step,reserve]; split <;> exact old
        | cancel id => exact old
        | receipt p => exact no_duplicate_actual_id s p old
      exact ih (step s e) stepUnique n

theorem initial_cap (scale cap : Nat) (quotes : List Quote) :
    capBound (initial scale cap quotes) := by simp [capBound,load,initial,exactTotal,pending]


structure Report where
  actualMainland : Nat
  actualHongKong : Nat
  actualCombined : Nat
  pendingCombined : Nat
  actualExcess : Nat
  loadExcess : Nat
  exceptions : List Payment

def report (s : State) : Report :=
  ⟨exactTotal s.scale (channelRows .mainland s.actual),
   exactTotal s.scale (channelRows .hongkong s.actual),
   exactTotal s.scale s.actual,
   pending s.scale s.holds,
   exactTotal s.scale s.actual - s.cap*s.scale,
   load s - s.cap*s.scale,s.anomalies⟩

theorem report_true_excess (s : State)
    (h : s.cap*s.scale ≤ exactTotal s.scale s.actual) :
    s.cap*s.scale + (report s).actualExcess = (report s).actualCombined := by
  simp [report]; omega

theorem report_pending_excess (s : State) (h : s.cap*s.scale ≤ load s) :
    s.cap*s.scale + (report s).loadExcess = (report s).actualCombined + (report s).pendingCombined := by
  simp [report]; unfold load at *; omega

theorem recorded_exceptions_reject_reserve (s : State) (h : Hold)
    (e : (report s).exceptions ≠ []) : reserve s h = s :=
  frozen_no_further_approval s h (Or.inl e)

def q : Quote := ⟨1,.cny,1,0,0⟩
def start : State := initial 1 100 [q]
def holdCN : Hold := ⟨1,.mainland,60⟩
def holdHK : Hold := ⟨2,.hongkong,40⟩
def actual80 : Payment := ⟨1,.mainland,1,80,q⟩
def first : State := post (reserve start holdCN) actual80

theorem example_old_failure_corrected :
    exactTotal first.scale first.actual = 80 ∧ first.anomalies = [actual80] ∧
    (reserve first holdHK).holds = [] := by decide

theorem example_late_success_retained :
    (post (cancel (reserve start holdCN) 1) actual80).actual = [actual80] ∧
    (post (cancel (reserve start holdCN) 1) actual80).anomalies = [actual80] := by decide

def bothLocalApprove : Bool :=
  decide (canReserve start ⟨10,.mainland,100⟩) &&
  decide (canReserve start ⟨20,.hongkong,100⟩)

theorem independent_local_counterexample :
    bothLocalApprove = true ∧ 100 + 100 > start.cap := by decide

theorem global_second_blocked :
    (reserve (reserve start ⟨10,.mainland,100⟩) ⟨20,.hongkong,100⟩).holds.length = 1 := by decide

end Route4Collection211
