import Std

namespace StaleWrites

structure Request (k : Nat) where
  key : Fin k
  input : List Nat
  lo : Int
  hi : Int
  deriving DecidableEq

structure Snapshot where
  ruleV : Nat
  permV : Nat
  ruleValue : Nat
  permValue : Nat
  epoch : Nat
  now : Int
  deriving DecidableEq

structure Binding (k : Nat) where
  req : Request k
  ruleV : Nat
  permV : Nat
  ruleValue : Nat
  permValue : Nat
  epoch : Nat
  deriving DecidableEq

def capture (r : Request k) (s : Snapshot) : Binding k :=
  ⟨r,s.ruleV,s.permV,s.ruleValue,s.permValue,s.epoch⟩

def valid (s : Snapshot) (b : Binding k) : Bool :=
  decide (capture b.req s = b ∧ b.req.lo ≤ s.now ∧ s.now < b.req.hi)

theorem valid_iff (s : Snapshot) (b : Binding k) :
    valid s b = true ↔ capture b.req s = b ∧ b.req.lo ≤ s.now ∧ s.now < b.req.hi := by
  simp [valid]

theorem valid_epoch (s : Snapshot) (b : Binding k) (h : valid s b = true) :
    b.epoch = s.epoch :=
  (congrArg Binding.epoch ((valid_iff s b).mp h).1).symm

theorem expired_rejected (s : Snapshot) (b : Binding k) (h : b.req.hi ≤ s.now) :
    valid s b = false := by
  simp [valid]; omega

def updateRule (s : Snapshot) (v : Nat) : Snapshot :=
  {s with ruleValue := v, ruleV := s.epoch+1, epoch := s.epoch+1}

def updatePerm (s : Snapshot) (v : Nat) : Snapshot :=
  {s with permValue := v, permV := s.epoch+1, epoch := s.epoch+1}

def tick (s : Snapshot) (t : Int) : Snapshot := {s with now := t}

theorem updateRule_fresh (s : Snapshot) (v : Nat) :
    s.epoch < (updateRule s v).ruleV ∧
      (updateRule s v).ruleV = (updateRule s v).epoch := by simp [updateRule]

theorem updatePerm_fresh (s : Snapshot) (v : Nat) :
    s.epoch < (updatePerm s v).permV ∧
      (updatePerm s v).permV = (updatePerm s v).epoch := by simp [updatePerm]

theorem aba_rejected (s : Snapshot) (b : Binding k) (h : b.epoch < s.epoch) :
    valid s b = false := by
  cases hv : valid s b with
  | false => rfl
  | true => have he := valid_epoch s b hv; omega

structure Entry (k : Nat) where
  binding : Binding k
  value : Nat
  deriving DecidableEq

def sound (F : Binding k → Nat) (e : Entry k) : Prop := e.value = F e.binding

def scan (b : Binding k) : List (Entry k) → Nat × Option (Entry k)
  | [] => (0,none)
  | e::es =>
    if e.binding = b then (1,some e)
    else let r := scan b es; (r.1+1,r.2)

theorem scan_hit (b : Binding k) (xs : List (Entry k)) (e : Entry k)
    (h : (scan b xs).2 = some e) : e ∈ xs ∧ e.binding = b := by
  induction xs with
  | nil => simp [scan] at h
  | cons x xs ih =>
    by_cases hx : x.binding = b
    · simp [scan,hx] at h; subst e; exact ⟨List.mem_cons_self,hx⟩
    · simp [scan,hx] at h
      exact ⟨List.mem_cons_of_mem _ (ih h).1,(ih h).2⟩

theorem scan_miss (b : Binding k) (xs : List (Entry k)) :
    (scan b xs).2 = none ↔ ∀ e ∈ xs, e.binding ≠ b := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    by_cases h : x.binding = b
    · simp [scan,h]
    · simp [scan,h,ih]

theorem scan_cost_bound (b : Binding k) (xs : List (Entry k)) :
    (scan b xs).1 ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    by_cases h : x.binding = b <;> simp [scan,h] <;> omega

theorem miss_cost_exact (b : Binding k) (xs : List (Entry k))
    (h : (scan b xs).2 = none) : (scan b xs).1 = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := (scan_miss b (x::xs)).mp h x List.mem_cons_self
    simp [scan,hx] at h ⊢
    exact ih h

def without (b : Binding k) (xs : List (Entry k)) : List (Entry k) :=
  xs.filter (fun e => decide (e.binding ≠ b))

def lru (cap : Nat) (e : Entry k) (xs : List (Entry k)) : List (Entry k) :=
  (e :: without e.binding xs).take cap

theorem lru_capacity (cap : Nat) (e : Entry k) (xs : List (Entry k)) :
    (lru cap e xs).length ≤ cap := List.length_take_le _ _

theorem lru_front (cap : Nat) (e : Entry k) (xs : List (Entry k)) (h : 0 < cap) :
    (lru cap e xs).head? = some e := by
  unfold lru
  rw [List.take_cons h]
  rfl

theorem lru_old_order (cap : Nat) (e : Entry k) (xs : List (Entry k)) (h : 0 < cap) :
    lru cap e xs = e :: (without e.binding xs).take (cap-1) := by
  unfold lru
  rw [List.take_cons h]

theorem lru_no_duplicate_binding (cap : Nat) (e : Entry k) (xs : List (Entry k))
    (h : 0 < cap) (x : Entry k) (hx : x ∈ (lru cap e xs).tail) :
    x.binding ≠ e.binding := by
  rw [lru_old_order _ _ _ h] at hx
  exact of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hx)).2

def moveCost (cap : Nat) (e : Entry k) (xs : List (Entry k)) : Nat × Nat :=
  (xs.length,(lru cap e xs).length)

theorem move_cost_exact (cap : Nat) (e : Entry k) (xs : List (Entry k)) :
    moveCost cap e xs = (xs.length,min cap (1+(without e.binding xs).length)) := by
  simp [moveCost,lru,Nat.add_comm]

inductive Kind where
  | read
  | write
  deriving DecidableEq

structure Pending (k : Nat) where
  ticket : Nat
  kind : Kind
  entry : Entry k

structure State (k : Nat) where
  world : Snapshot
  cap : Nat
  cache : List (Entry k)
  pending : List (Pending k)
  next : Nat

def initial (cap : Nat) (rv pv : Nat) (time : Int) : State k :=
  ⟨⟨0,1,rv,pv,1,time⟩,cap,[],[],0⟩

def chooseEntry (F : Binding k → Nat) (b : Binding k) (kind : Kind) (xs : List (Entry k)) : Entry k :=
  match kind with
  | .write => ⟨b,F b⟩
  | .read => match (scan b xs).2 with
    | some e => e
    | none => ⟨b,F b⟩

theorem choose_read_hit (F : Binding k → Nat) (b : Binding k) (xs : List (Entry k)) (e : Entry k)
    (h : (scan b xs).2 = some e) : chooseEntry F b .read xs = e := by
  simp [chooseEntry,h]

theorem choose_read_miss (F : Binding k → Nat) (b : Binding k) (xs : List (Entry k))
    (h : (scan b xs).2 = none) : chooseEntry F b .read xs = ⟨b,F b⟩ := by
  simp [chooseEntry,h]

theorem choose_binding (F : Binding k → Nat) (b : Binding k) (kind : Kind) (xs : List (Entry k)) :
    (chooseEntry F b kind xs).binding = b := by
  cases kind with
  | write => rfl
  | read =>
    cases h : (scan b xs).2 with
    | none => simp [chooseEntry,h]
    | some e => simpa [chooseEntry,h] using (scan_hit b xs e h).2

theorem choose_sound (F : Binding k → Nat) (b : Binding k) (kind : Kind) (xs : List (Entry k))
    (hs : ∀ e ∈ xs, sound F e) : sound F (chooseEntry F b kind xs) := by
  cases kind with
  | write => rfl
  | read =>
    cases h : (scan b xs).2 with
    | none => simp [chooseEntry,h,sound]
    | some e => simpa [chooseEntry,h] using hs e (scan_hit b xs e h).1

def begin (F : Binding k → Nat) (s : State k) (r : Request k) (kind : Kind) : State k :=
  let e := chooseEntry F (capture r s.world) kind s.cache
  {s with pending := ⟨s.next,kind,e⟩ :: s.pending, next := s.next+1}

def commit (s : State k) (ticket : Nat) : State k × Option (Pending k) :=
  match s.pending.find? (fun p => p.ticket == ticket) with
  | none => (s,none)
  | some p =>
    if valid s.world p.entry.binding then
      ({s with cache := lru s.cap p.entry s.cache,
               pending := s.pending.filter (fun q => q.ticket != ticket)},some p)
    else (s,none)

def invariant (F : Binding k → Nat) (s : State k) : Prop :=
  s.cache.length ≤ s.cap ∧ (∀ e ∈ s.cache, sound F e) ∧ ∀ p ∈ s.pending, sound F p.entry

theorem initial_invariant (F : Binding k → Nat) (cap rv pv : Nat) (time : Int) :
    invariant F (initial cap rv pv time) := by simp [initial,invariant]

theorem begin_preserves (F : Binding k → Nat) (s : State k) (r : Request k) (kind : Kind)
    (h : invariant F s) : invariant F (begin F s r kind) := by
  obtain ⟨hc,hs,hp⟩ := h
  refine ⟨hc,hs,?_⟩
  intro p hp'
  simp only [begin,List.mem_cons] at hp'
  rcases hp' with rfl | hp'
  · exact choose_sound F _ _ _ hs
  · exact hp p hp'

theorem commit_preserves (F : Binding k → Nat) (s : State k) (ticket : Nat)
    (h : invariant F s) : invariant F (commit s ticket).1 := by
  obtain ⟨hc,hs,hp⟩ := h
  unfold commit
  cases hf : s.pending.find? (fun p => p.ticket == ticket) with
  | none => exact ⟨hc,hs,hp⟩
  | some p =>
    have hp' := hp p (List.mem_of_find?_eq_some hf)
    by_cases hv : valid s.world p.entry.binding = true
    · simp only [hv,if_true,invariant]
      refine ⟨lru_capacity _ _ _,?_,?_⟩
      · intro e he
        have hh := List.mem_of_mem_take he
        rw [List.mem_cons] at hh
        rcases hh with rfl | hh
        · exact hp'
        · exact hs e (List.mem_filter.mp hh).1
      · intro q hq
        exact hp q (List.mem_filter.mp hq).1
    · simp [hv]; exact ⟨hc,hs,hp⟩

theorem commit_accepted (F : Binding k → Nat) (s : State k) (ticket : Nat) (p : Pending k)
    (h : invariant F s) (ha : (commit s ticket).2 = some p) :
    p ∈ s.pending ∧ p.ticket = ticket ∧ valid s.world p.entry.binding = true ∧
      p.entry.value = F (capture p.entry.binding.req s.world) ∧
      (commit s ticket).1.cache = lru s.cap p.entry s.cache := by
  cases hf : s.pending.find? (fun p => p.ticket == ticket) with
  | none => simp [commit,hf] at ha
  | some q =>
    by_cases hv : valid s.world q.entry.binding = true
    · have heq : some q = some p := by simpa only [commit,hf,hv,if_true] using ha
      have heq' : q = p := Option.some.inj heq
      subst p
      have hm := List.mem_of_find?_eq_some hf
      have he := (valid_iff _ _).mp hv
      have ht : (q.ticket == ticket) = true := List.find?_some (p := fun (p : Pending k) => p.ticket == ticket) hf
      refine ⟨hm,beq_iff_eq.mp ht,hv,?_,?_⟩
      · rw [he.1]; exact h.2.2 q hm
      · simp [commit,hf,hv]
    · simp [commit,hf,hv] at ha

theorem stale_pending_rejected (s : State k) (ticket : Nat) (p : Pending k)
    (hf : s.pending.find? (fun q => q.ticket == ticket) = some p)
    (h : p.entry.binding.epoch < s.world.epoch) : commit s ticket = (s,none) := by
  simp [commit,hf,aba_rejected _ _ h]

inductive Event (k : Nat) where
  | start (r : Request k) (kind : Kind)
  | finish (ticket : Nat)
  | rule (value : Nat)
  | perm (value : Nat)
  | time (t : Int)

def step (F : Binding k → Nat) (s : State k) : Event k → State k
  | .start r kind => begin F s r kind
  | .finish ticket => (commit s ticket).1
  | .rule v => {s with world := updateRule s.world v}
  | .perm v => {s with world := updatePerm s.world v}
  | .time t => {s with world := tick s.world t}

def run (F : Binding k → Nat) (s : State k) : List (Event k) → State k
  | [] => s
  | a::as => run F (step F s a) as

theorem step_preserves (F : Binding k → Nat) (s : State k) (e : Event k)
    (h : invariant F s) : invariant F (step F s e) := by
  cases e with
  | start r kind => exact begin_preserves F s r kind h
  | finish ticket => exact commit_preserves F s ticket h
  | rule v => exact h
  | perm v => exact h
  | time t => exact h

theorem run_preserves (F : Binding k → Nat) (s : State k) (es : List (Event k))
    (h : invariant F s) : invariant F (run F s es) := by
  induction es generalizing s with
  | nil => exact h
  | cons a as ih => exact ih _ (step_preserves F s a h)

theorem run_initial_capacity (F : Binding k → Nat) (cap rv pv : Nat) (time : Int)
    (es : List (Event k)) : (run F (initial cap rv pv time) es).cache.length ≤
      (run F (initial cap rv pv time) es).cap :=
  (run_preserves F _ _ (initial_invariant F cap rv pv time)).1

theorem arbitrary_interleaved_commit (F : Binding k → Nat) (cap rv pv : Nat) (time : Int)
    (es : List (Event k)) (ticket : Nat) (p : Pending k)
    (ha : (commit (run F (initial cap rv pv time) es) ticket).2 = some p) :
    let s := run F (initial cap rv pv time) es
    valid s.world p.entry.binding = true ∧
    p.entry.value = F (capture p.entry.binding.req s.world) ∧
    (commit s ticket).1.cache.length ≤ (commit s ticket).1.cap := by
  let s := run F (initial cap rv pv time) es
  have hi := run_preserves F _ es (initial_invariant F cap rv pv time)
  have hc := commit_accepted F s ticket p hi ha
  exact ⟨hc.2.2.1,hc.2.2.2.1,(commit_preserves F s ticket hi).1⟩

theorem step_epoch_monotone (F : Binding k → Nat) (s : State k) (e : Event k) :
    s.world.epoch ≤ (step F s e).world.epoch := by
  cases e with
  | start r kind => exact Nat.le_refl _
  | rule v => simp [step,updateRule]
  | perm v => simp [step,updatePerm]
  | time t => exact Nat.le_refl _
  | finish ticket =>
    cases h : s.pending.find? (fun p => p.ticket == ticket) with
    | none => simp [step,commit,h]
    | some p =>
      by_cases hv : valid s.world p.entry.binding = true <;> simp [step,commit,h,hv]

theorem run_epoch_monotone (F : Binding k → Nat) (s : State k) (es : List (Event k)) :
    s.world.epoch ≤ (run F s es).world.epoch := by
  induction es generalizing s with
  | nil => exact Nat.le_refl _
  | cons e es ih => exact Nat.le_trans (step_epoch_monotone F s e) (ih _)

theorem earlier_version_never_reused (F : Binding k → Nat) (s : State k) (v old : Nat)
    (h : old ≤ s.world.epoch) (es : List (Event k)) :
    old < (run F (step F s (.rule v)) es).world.epoch ∧
    old < (run F (step F s (.perm v)) es).world.epoch := by
  have hr := run_epoch_monotone F (step F s (.rule v)) es
  have hp := run_epoch_monotone F (step F s (.perm v)) es
  change s.world.epoch+1 ≤ (run F (step F s (.rule v)) es).world.epoch at hr
  change s.world.epoch+1 ≤ (run F (step F s (.perm v)) es).world.epoch at hp
  omega

theorem scan_hit_cost_exact (b : Binding k) (pref tail : List (Entry k)) (e : Entry k)
    (he : e.binding = b) (hp : ∀ x ∈ pref, x.binding ≠ b) :
    scan b (pref ++ e::tail) = (pref.length+1,some e) := by
  induction pref with
  | nil => simp [scan,he]
  | cons x xs ih =>
    have hx := hp x List.mem_cons_self
    have hxs := ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))
    simp [scan,hx,hxs,Nat.add_comm]

theorem step_cap (F : Binding k → Nat) (s : State k) (e : Event k) :
    (step F s e).cap = s.cap := by
  cases e with
  | start r kind => rfl
  | rule v => rfl
  | perm v => rfl
  | time t => rfl
  | finish ticket =>
    cases h : s.pending.find? (fun p => p.ticket == ticket) with
    | none => simp [step,commit,h]
    | some p =>
      by_cases hv : valid s.world p.entry.binding = true <;> simp [step,commit,h,hv]

theorem run_cap (F : Binding k → Nat) (s : State k) (es : List (Event k)) :
    (run F s es).cap = s.cap := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => exact (ih _).trans (step_cap F s e)

theorem run_initial_fixed_capacity (F : Binding k → Nat) (cap rv pv : Nat) (time : Int)
    (es : List (Event k)) : (run F (initial cap rv pv time) es).cache.length ≤ cap := by
  have h := run_initial_capacity F cap rv pv time es
  rw [run_cap] at h
  exact h

theorem restored_value_rejects_old (s : Snapshot) (r : Request k) (v : Nat) :
    let later := updateRule (updateRule s v) s.ruleValue
    later.ruleValue = s.ruleValue ∧ valid later (capture r s) = false := by
  refine ⟨rfl, aba_rejected _ _ ?_⟩
  simp [updateRule,capture]
  omega

/- Distinct full bindings are preserved over arbitrary traces. -/
def distinct (xs : List (Entry k)) : Prop :=
  xs.Pairwise (fun a b => a.binding ≠ b.binding)

theorem lru_preserves_distinct (cap : Nat) (e : Entry k) (xs : List (Entry k))
    (h : distinct xs) : distinct (lru cap e xs) := by
  unfold distinct lru
  apply List.Pairwise.sublist (List.take_sublist _ _)
  apply List.pairwise_cons.mpr
  constructor
  · intro x hx
    have hx' := of_decide_eq_true (List.mem_filter.mp hx).2
    exact Ne.symm hx'
  · exact h.filter _

theorem step_distinct (F : Binding k → Nat) (s : State k) (ev : Event k)
    (h : distinct s.cache) : distinct (step F s ev).cache := by
  cases ev with
  | start r kind => exact h
  | rule v => exact h
  | perm v => exact h
  | time t => exact h
  | finish ticket =>
    cases hf : s.pending.find? (fun p => p.ticket == ticket) with
    | none => simpa [step,commit,hf] using h
    | some p =>
      by_cases hv : valid s.world p.entry.binding = true
      · simpa [step,commit,hf,hv] using lru_preserves_distinct s.cap p.entry s.cache h
      · simpa [step,commit,hf,hv] using h

theorem run_distinct (F : Binding k → Nat) (s : State k) (es : List (Event k))
    (h : distinct s.cache) : distinct (run F s es).cache := by
  induction es generalizing s with
  | nil => exact h
  | cons ev es ih => exact ih _ (step_distinct F s ev h)

theorem run_initial_distinct (F : Binding k → Nat) (cap rv pv : Nat) (time : Int)
    (es : List (Event k)) : distinct (run F (initial cap rv pv time) es).cache :=
  run_distinct F _ _ List.Pairwise.nil

/- Fully charged equality: one list-shape test per recursive step; two when
   both cons (shape plus element equality); all eight scalar bound fields.
   A scalar equality/order is charged one unit, not its machine bit complexity. -/
def inputCompare : List Nat → List Nat → Bool × Nat
  | [], [] => (true,1)
  | [], _::_ => (false,1)
  | _::_, [] => (false,1)
  | x::xs,y::ys =>
    let t := inputCompare xs ys
    (decide (x=y) && t.1,t.2+2)

theorem inputCompare_correct (xs ys : List Nat) :
    (inputCompare xs ys).1 = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [inputCompare]
  | cons x xs ih =>
    cases ys with
    | nil => simp [inputCompare]
    | cons y ys => simp [inputCompare,ih]

theorem inputCompare_cost (xs ys : List Nat) :
    (inputCompare xs ys).2 = 2 * min xs.length ys.length + 1 := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp [inputCompare,ih,Nat.add_min_add_right]
      omega

def bindingCompare (a b : Binding k) : Bool × Nat :=
  let t := inputCompare a.req.input b.req.input
  let bs : List Bool :=
    [decide (a.req.key=b.req.key), decide (a.req.lo=b.req.lo),
     decide (a.req.hi=b.req.hi), decide (a.ruleV=b.ruleV), decide (a.permV=b.permV),
     decide (a.ruleValue=b.ruleValue), decide (a.permValue=b.permValue),
     decide (a.epoch=b.epoch)]
  (bs.all id && t.1,bs.length+t.2)

theorem bindingCompare_correct (a b : Binding k) :
    (bindingCompare a b).1 = true ↔ a = b := by
  cases a with
  | mk ar arv apv aval pval ep =>
    cases b with
    | mk br brv bpv bval qval ep' =>
      cases ar
      cases br
      simp [bindingCompare,inputCompare_correct,and_assoc,and_left_comm,and_comm]

theorem bindingCompare_cost (a b : Binding k) :
    (bindingCompare a b).2 = 9 + 2 * min a.req.input.length b.req.input.length := by
  simp [bindingCompare,inputCompare_cost]
  omega

structure Cost where
  keyComparisons : Nat := 0
  scalarAndInputTests : Nat := 0
  rowCopies : Nat := 0
  pureEvaluations : Nat := 0
  deriving DecidableEq

def scanCosted (b : Binding k) : List (Entry k) → Cost × Option (Entry k)
  | [] => ({},none)
  | e::es =>
    let c := bindingCompare e.binding b
    if c.1 then (⟨1,c.2,0,0⟩,some e)
    else let r := scanCosted b es
         ({r.1 with keyComparisons := r.1.keyComparisons+1,
                     scalarAndInputTests := r.1.scalarAndInputTests+c.2},r.2)

theorem scanCosted_refines (b : Binding k) (xs : List (Entry k)) :
    ((scanCosted b xs).1.keyComparisons,(scanCosted b xs).2) = scan b xs := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e.binding = b
    · have hc : (bindingCompare b b).1 = true := (bindingCompare_correct b b).mpr rfl
      simp [scanCosted,scan,h,hc]
    · have hc : (bindingCompare e.binding b).1 = false := by
        cases he : (bindingCompare e.binding b).1 with
        | false => rfl
        | true => exact False.elim (h ((bindingCompare_correct e.binding b).mp he))
      have hn : (scanCosted b es).1.keyComparisons = (scan b es).1 := congrArg Prod.fst ih
      have hr : (scanCosted b es).2 = (scan b es).2 := congrArg Prod.snd ih
      simp [scanCosted,scan,h,hc,hn,hr]

theorem scanCosted_field_charge (b : Binding k) (xs : List (Entry k)) :
    9 * (scanCosted b xs).1.keyComparisons ≤ (scanCosted b xs).1.scalarAndInputTests := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    have hc := bindingCompare_cost e.binding b
    cases he : (bindingCompare e.binding b).1 <;> simp [scanCosted,he,hc] at * <;> omega

/- Charge every tested row in full, including the list comparison. Rebuild
   one surviving output row per filter result; later prefix copy charged again. -/
def removeCosted (b : Binding k) : List (Entry k) → Cost × List (Entry k)
  | [] => ({},[])
  | e::es =>
    let t := bindingCompare e.binding b
    let r := removeCosted b es
    ({r.1 with keyComparisons := r.1.keyComparisons+1,
               scalarAndInputTests := r.1.scalarAndInputTests+t.2,
               rowCopies := r.1.rowCopies + (if t.1 then 0 else 1)},
      if t.1 then r.2 else e::r.2)

theorem removeCosted_refines (b : Binding k) (xs : List (Entry k)) :
    (removeCosted b xs).2 = without b xs := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e.binding=b
    · have hc : (bindingCompare b b).1 = true := (bindingCompare_correct b b).mpr rfl
      simp [removeCosted,without,h,hc,ih,without] 
    · have hc : (bindingCompare e.binding b).1 = false := by
        cases he : (bindingCompare e.binding b).1 with
        | false => rfl
        | true => exact False.elim (h ((bindingCompare_correct _ _).mp he))
      simpa [removeCosted,without,h,hc] using congrArg (List.cons e) ih

theorem removeCosted_keycount (b : Binding k) (xs : List (Entry k)) :
    (removeCosted b xs).1.keyComparisons = xs.length := by
  induction xs with
  | nil => rfl
  | cons e es ih => simp [removeCosted,ih]

theorem removeCosted_field_charge (b : Binding k) (xs : List (Entry k)) :
    (removeCosted b xs).1.scalarAndInputTests =
      (xs.map (fun e => (bindingCompare e.binding b).2)).sum := by
  induction xs with
  | nil => rfl
  | cons e es ih => simp [removeCosted,ih,Nat.add_comm]

theorem removeCosted_copycount (b : Binding k) (xs : List (Entry k)) :
    (removeCosted b xs).1.rowCopies = (removeCosted b xs).2.length := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    cases h : (bindingCompare e.binding b).1 <;> simp [removeCosted,h,ih]

def lruCosted (cap : Nat) (e : Entry k) (xs : List (Entry k)) : Cost × List (Entry k) :=
  let r := removeCosted e.binding xs
  let ys := (e::r.2).take cap
  ({r.1 with rowCopies := r.1.rowCopies+1+ys.length},ys)

theorem lruCosted_refines (cap : Nat) (e : Entry k) (xs : List (Entry k)) :
    (lruCosted cap e xs).2 = lru cap e xs := by
  simp [lruCosted,lru,removeCosted_refines]

theorem lruCosted_exact (cap : Nat) (e : Entry k) (xs : List (Entry k)) :
    let c := (lruCosted cap e xs).1
    c.keyComparisons = xs.length ∧
    c.scalarAndInputTests = (xs.map (fun x => 9 + 2* min x.binding.req.input.length e.binding.req.input.length)).sum ∧
    c.rowCopies = (without e.binding xs).length+1+(lru cap e xs).length := by
  simp [lruCosted,lru,removeCosted_refines,removeCosted_keycount,
        removeCosted_field_charge,removeCosted_copycount,bindingCompare_cost]

def chooseCosted (F : Binding k → Nat) (b : Binding k) (kind : Kind)
    (xs : List (Entry k)) : Cost × Entry k :=
  match kind with
  | .write => (⟨0,0,0,1⟩,⟨b,F b⟩)
  | .read =>
    let r := scanCosted b xs
    match r.2 with
    | some e => (r.1,e)
    | none => ({r.1 with pureEvaluations := 1},⟨b,F b⟩)

theorem chooseCosted_refines (F : Binding k → Nat) (b : Binding k) (kind : Kind)
    (xs : List (Entry k)) : (chooseCosted F b kind xs).2 = chooseEntry F b kind xs := by
  cases kind with
  | write => rfl
  | read =>
    have h : (scanCosted b xs).2 = (scan b xs).2 := congrArg Prod.snd (scanCosted_refines b xs)
    cases hc : (scan b xs).2 <;> simp [chooseCosted,chooseEntry,h,hc]

def beginCosted (F : Binding k → Nat) (s : State k) (r : Request k) (kind : Kind) :
    Cost × State k :=
  let e := chooseCosted F (capture r s.world) kind s.cache
  (e.1,{s with pending := ⟨s.next,kind,e.2⟩ :: s.pending, next := s.next+1})

theorem beginCosted_refines (F : Binding k → Nat) (s : State k) (r : Request k) (kind : Kind) :
    (beginCosted F s r kind).2 = begin F s r kind := by
  simp [beginCosted,begin,chooseCosted_refines]

def commitCosted (s : State k) (ticket : Nat) : Cost × (State k × Option (Pending k)) :=
  match s.pending.find? (fun p => p.ticket == ticket) with
  | none => ({},s,none)
  | some p =>
    let t := bindingCompare (capture p.entry.binding.req s.world) p.entry.binding
    let chk : Cost := ⟨1,t.2+2,0,0⟩
    if t.1 && decide (p.entry.binding.req.lo ≤ s.world.now) &&
        decide (s.world.now < p.entry.binding.req.hi) then
      let r := lruCosted s.cap p.entry s.cache
      ({r.1 with keyComparisons := r.1.keyComparisons+chk.keyComparisons,
                 scalarAndInputTests := r.1.scalarAndInputTests+chk.scalarAndInputTests},
       {s with cache := r.2, pending := s.pending.filter (fun q => q.ticket != ticket)}, some p)
    else (chk,s,none)

theorem guardedComparison (s : Snapshot) (b : Binding k) :
    ((bindingCompare (capture b.req s) b).1 && decide (b.req.lo ≤ s.now) &&
       decide (s.now < b.req.hi)) = valid s b := by
  have h : (((bindingCompare (capture b.req s) b).1 && decide (b.req.lo ≤ s.now) &&
       decide (s.now < b.req.hi)) = true) ↔ valid s b = true := by
    simp [bindingCompare_correct,valid,and_assoc]
  cases hl : ((bindingCompare (capture b.req s) b).1 && decide (b.req.lo ≤ s.now) &&
       decide (s.now < b.req.hi)) <;> cases hr : valid s b <;> simp_all

theorem commitCosted_refines (s : State k) (ticket : Nat) :
    (commitCosted s ticket).2 = commit s ticket := by
  cases hf : s.pending.find? (fun p => p.ticket == ticket) with
  | none => simp [commitCosted,commit,hf]
  | some p =>
    by_cases hv : valid s.world p.entry.binding = true <;>
      simp [commitCosted,commit,hf,guardedComparison,hv,lruCosted_refines]

theorem costed_commit_sound (F : Binding k → Nat) (cap rv pv : Nat) (time : Int)
    (es : List (Event k)) (ticket : Nat) (p : Pending k)
    (ha : (commitCosted (run F (initial cap rv pv time) es) ticket).2.2 = some p) :
    let s := run F (initial cap rv pv time) es
    valid s.world p.entry.binding = true ∧
    p.entry.value = F (capture p.entry.binding.req s.world) ∧
    (commitCosted s ticket).2.1.cache.length ≤ s.cap := by
  have hc := congrArg Prod.snd (commitCosted_refines (run F (initial cap rv pv time) es) ticket)
  have hu := arbitrary_interleaved_commit F cap rv pv time es ticket p (hc ▸ ha)
  dsimp
  rw [commitCosted_refines]
  refine ⟨hu.1,hu.2.1,?_⟩
  have hcap := step_cap F (run F (initial cap rv pv time) es) (.finish ticket)
  change (commit (run F (initial cap rv pv time) es) ticket).1.cap = _ at hcap
  simpa [hcap] using hu.2.2

/- Concrete ABA traces, with a stale computed write and a stale cache-hit read.
   Restore the exact original visible rule value; generations are different. -/
def exampleRequest : Request 1 := ⟨⟨0,by decide⟩,[7,11],0,10⟩

def exampleF (b : Binding 1) : Nat := b.ruleValue+b.permValue+b.req.input.sum

def exampleWrite : State 1 :=
  run exampleF (initial 2 17 23 1)
    [.start exampleRequest .write,.rule 99,.rule 17]

theorem stale_write_ABA_example :
    exampleWrite.world.ruleValue = 17 ∧ (commit exampleWrite 0).2.isNone = true := by decide

def exampleRead : State 1 :=
  run exampleF (initial 2 17 23 1)
    [.start exampleRequest .write,.finish 0,.start exampleRequest .read,.rule 99,.rule 17]

theorem stale_read_ABA_example :
    exampleRead.world.ruleValue = 17 ∧ exampleRead.cache.length = 1 ∧
      (commit exampleRead 1).2.isNone = true := by decide

/- The measured scan charges exactly the prefix it actually inspects. -/
theorem scanCosted_fields_hit (b : Binding k) (pref rest : List (Entry k)) (e : Entry k)
    (he : e.binding = b) (hp : ∀ x ∈ pref, x.binding ≠ b) :
    (scanCosted b (pref ++ e::rest)).1.scalarAndInputTests =
      (pref.map (fun x => (bindingCompare x.binding b).2)).sum + (bindingCompare e.binding b).2 := by
  induction pref with
  | nil =>
    have hc : (bindingCompare b b).1 = true := (bindingCompare_correct b b).mpr rfl
    simp [scanCosted,he,hc]
  | cons x xs ih =>
    have hx := hp x List.mem_cons_self
    have hxs := ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))
    have hc : (bindingCompare x.binding b).1 = false := by
      cases h : (bindingCompare x.binding b).1 with
      | false => rfl
      | true => exact False.elim (hx ((bindingCompare_correct _ _).mp h))
    simp [scanCosted,hc,hxs,Nat.add_left_comm,Nat.add_comm]

theorem scanCosted_fields_miss (b : Binding k) (xs : List (Entry k))
    (hp : ∀ x ∈ xs, x.binding ≠ b) :
    (scanCosted b xs).1.scalarAndInputTests = (xs.map (fun x => (bindingCompare x.binding b).2)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := hp x List.mem_cons_self
    have hxs := ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))
    have hc : (bindingCompare x.binding b).1 = false := by
      cases h : (bindingCompare x.binding b).1 with
      | false => rfl
      | true => exact False.elim (hx ((bindingCompare_correct _ _).mp h))
    simp [scanCosted,hc,hxs,Nat.add_comm]

theorem scanCosted_no_compute_move (b : Binding k) (xs : List (Entry k)) :
    (scanCosted b xs).1.pureEvaluations = 0 ∧ (scanCosted b xs).1.rowCopies = 0 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    cases h : (bindingCompare x.binding b).1 <;> simp [scanCosted,h,ih]

theorem chooseCosted_no_recompute_hit (F : Binding k → Nat) (b : Binding k)
    (xs : List (Entry k)) (e : Entry k) (h : (scan b xs).2 = some e) :
    (chooseCosted F b .read xs).1.pureEvaluations = 0 := by
  have h' : (scanCosted b xs).2 = some e :=
    (congrArg Prod.snd (scanCosted_refines b xs)).trans h
  simp [chooseCosted,h',(scanCosted_no_compute_move b xs).1]

theorem chooseCosted_compute_miss (F : Binding k → Nat) (b : Binding k)
    (xs : List (Entry k)) (h : (scan b xs).2 = none) :
    (chooseCosted F b .read xs).1.pureEvaluations = 1 := by
  have h' : (scanCosted b xs).2 = none :=
    (congrArg Prod.snd (scanCosted_refines b xs)).trans h
  simp [chooseCosted,h']

theorem chooseCosted_compute_write (F : Binding k → Nat) (b : Binding k)
    (xs : List (Entry k)) : (chooseCosted F b .write xs).1.pureEvaluations = 1 := rfl

def Cost.plus (a b : Cost) : Cost :=
  ⟨a.keyComparisons+b.keyComparisons,a.scalarAndInputTests+b.scalarAndInputTests,
   a.rowCopies+b.rowCopies,a.pureEvaluations+b.pureEvaluations⟩

def stepCosted (F : Binding k → Nat) (s : State k) : Event k → Cost × State k
  | .start r kind => beginCosted F s r kind
  | .finish ticket => ((commitCosted s ticket).1,(commitCosted s ticket).2.1)
  | .rule v => ({},{s with world := updateRule s.world v})
  | .perm v => ({},{s with world := updatePerm s.world v})
  | .time t => ({},{s with world := tick s.world t})

theorem stepCosted_refines (F : Binding k → Nat) (s : State k) (e : Event k) :
    (stepCosted F s e).2 = step F s e := by
  cases e with
  | start r kind => exact beginCosted_refines F s r kind
  | finish ticket => exact congrArg Prod.fst (commitCosted_refines s ticket)
  | rule v => rfl
  | perm v => rfl
  | time t => rfl

def runCosted (F : Binding k → Nat) (s : State k) : List (Event k) → Cost × State k
  | [] => ({},s)
  | ev::es =>
    let one := stepCosted F s ev
    let rest := runCosted F one.2 es
    (one.1.plus rest.1,rest.2)

theorem runCosted_refines (F : Binding k → Nat) (s : State k) (es : List (Event k)) :
    (runCosted F s es).2 = run F s es := by
  induction es generalizing s with
  | nil => rfl
  | cons ev es ih => simp [runCosted,run,ih,stepCosted_refines]

theorem runCosted_initial_capacity (F : Binding k → Nat) (cap rv pv : Nat) (t : Int)
    (es : List (Event k)) : (runCosted F (initial cap rv pv t) es).2.cache.length ≤ cap := by
  rw [runCosted_refines]
  exact run_initial_fixed_capacity F cap rv pv t es

theorem runCosted_initial_distinct (F : Binding k → Nat) (cap rv pv : Nat) (t : Int)
    (es : List (Event k)) : distinct (runCosted F (initial cap rv pv t) es).2.cache := by
  rw [runCosted_refines]
  exact run_initial_distinct F cap rv pv t es

/- Both dependency versions are at most the global never-reused generation.
   A future assignment is strictly later than every prior assigned version. -/
def versionsBounded (s : Snapshot) : Prop := s.ruleV ≤ s.epoch ∧ s.permV ≤ s.epoch

theorem step_versions_bounded (F : Binding k → Nat) (s : State k) (ev : Event k)
    (h : versionsBounded s.world) : versionsBounded (step F s ev).world := by
  cases ev with
  | start r kind => exact h
  | time t => exact h
  | rule v =>
    have hp := h.2
    simp [versionsBounded,step,updateRule]
    omega
  | perm v =>
    have hr := h.1
    simp [versionsBounded,step,updatePerm]
    omega
  | finish ticket =>
    cases hf : s.pending.find? (fun p => p.ticket == ticket) with
    | none => simpa [step,commit,hf] using h
    | some p =>
      by_cases hv : valid s.world p.entry.binding = true <;> simpa [step,commit,hf,hv] using h

theorem run_versions_bounded (F : Binding k → Nat) (s : State k) (es : List (Event k))
    (h : versionsBounded s.world) : versionsBounded (run F s es).world := by
  induction es generalizing s with
  | nil => exact h
  | cons ev es ih => exact ih _ (step_versions_bounded F s ev h)

theorem no_reused_version_after_trace (F : Binding k → Nat) (cap rv pv : Nat) (t : Int)
    (pref mid : List (Event k)) (v : Nat) :
    let prev := run F (initial cap rv pv t) pref
    let curr := run F prev mid
    prev.world.ruleV < (updateRule curr.world v).ruleV ∧
    prev.world.permV < (updateRule curr.world v).ruleV ∧
    prev.world.ruleV < (updatePerm curr.world v).permV ∧
    prev.world.permV < (updatePerm curr.world v).permV := by
  dsimp
  have h := run_versions_bounded F (initial cap rv pv t) pref (by simp [versionsBounded,initial])
  obtain ⟨hr,hp⟩ := h
  have hm := run_epoch_monotone F (run F (initial cap rv pv t) pref) mid
  simp [updateRule,updatePerm]
  omega

/- Direct statement for the executable, counted trace and its commit. -/
theorem measured_arbitrary_interleaving (F : Binding k → Nat) (cap rv pv : Nat) (t : Int)
    (es : List (Event k)) (ticket : Nat) (p : Pending k)
    (ha : (commitCosted (runCosted F (initial cap rv pv t) es).2 ticket).2.2 = some p) :
    let s := (runCosted F (initial cap rv pv t) es).2
    valid s.world p.entry.binding = true ∧ p.entry.value = F (capture p.entry.binding.req s.world) ∧
      (commitCosted s ticket).2.1.cache.length ≤ cap := by
  simp only [runCosted_refines] at ha ⊢
  have hc := costed_commit_sound F cap rv pv t es ticket p ha
  simpa only [run_cap] using hc

theorem commitCosted_accepted_charge (s : State k) (ticket : Nat) (p : Pending k)
    (ha : (commitCosted s ticket).2.2 = some p) :
    let c := (commitCosted s ticket).1
    c.keyComparisons = s.cache.length+1 ∧
    c.scalarAndInputTests =
      (s.cache.map (fun x => (bindingCompare x.binding p.entry.binding).2)).sum +
        ((bindingCompare (capture p.entry.binding.req s.world) p.entry.binding).2+2) ∧
    c.rowCopies = (without p.entry.binding s.cache).length + 1 +
      (lru s.cap p.entry s.cache).length := by
  cases hf : s.pending.find? (fun q => q.ticket == ticket) with
  | none => simp [commitCosted,hf] at ha
  | some q =>
    by_cases hv : valid s.world q.entry.binding = true
    · have hqp : q=p := by simpa [commitCosted,hf,guardedComparison,hv] using ha
      subst p
      simp [commitCosted,hf,guardedComparison,hv,lruCosted,removeCosted_keycount,
            removeCosted_field_charge,removeCosted_copycount,removeCosted_refines,lru]
    · simp [commitCosted,hf,guardedComparison,hv] at ha

/- Machine-created tickets are fresh; an arbitrary interleaving cannot forge
   a duplicate ticket or attach conflicting pending entries to it. -/
def uniqueTickets (s : State k) : Prop :=
  (∀ p ∈ s.pending, p.ticket < s.next) ∧
    s.pending.Pairwise (fun a b => a.ticket ≠ b.ticket)

theorem step_uniqueTickets (F : Binding k → Nat) (s : State k) (ev : Event k)
    (h : uniqueTickets s) : uniqueTickets (step F s ev) := by
  cases ev with
  | start r kind =>
    obtain ⟨hb,hu⟩ := h
    unfold uniqueTickets
    constructor
    · intro p hp
      simp only [step,begin,List.mem_cons] at hp
      rcases hp with rfl | hp
      · simp [step,begin]
      · have hh := hb p hp
        simp only [step,begin]
        omega
    · apply List.pairwise_cons.mpr
      refine ⟨?_,hu⟩
      intro p hp
      have hh := hb p hp
      change s.next ≠ p.ticket
      omega
  | rule v => exact h
  | perm v => exact h
  | time t => exact h
  | finish ticket =>
    cases hf : s.pending.find? (fun p => p.ticket == ticket) with
    | none => simpa [step,commit,hf] using h
    | some p =>
      by_cases hv : valid s.world p.entry.binding = true
      · obtain ⟨hb,hu⟩ := h
        simp only [step,commit,hf,hv,if_true,uniqueTickets]
        constructor
        · intro q hq
          exact hb q (List.mem_filter.mp hq).1
        · exact hu.filter _
      · simpa [step,commit,hf,hv] using h

theorem run_initial_uniqueTickets (F : Binding k → Nat) (cap rv pv : Nat) (t : Int)
    (es : List (Event k)) : uniqueTickets (run F (initial cap rv pv t) es) := by
  have h : ∀ (s : State k) (xs : List (Event k)),
      uniqueTickets s → uniqueTickets (run F s xs) := by
    intro s xs hs
    induction xs generalizing s with
    | nil => exact hs
    | cons ev xs ih => exact ih _ (step_uniqueTickets F s ev hs)
  exact h _ es (by simp [uniqueTickets,initial])

end StaleWrites
