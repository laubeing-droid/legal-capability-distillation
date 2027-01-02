import Std

namespace LiveGapTransitions

/- Receipts of an attempt: verified / pending / void. -/
inductive Receipt
  | verified | pending | void
deriving DecidableEq

structure Action where
  id : Nat
  target : Nat
  pre : List Nat
  access : Nat
  cost : Nat
  deriving DecidableEq

structure State where
  missing : List Nat
  grants : List Nat
  budget : Nat
  log : List (Nat × Receipt)
  deriving DecidableEq

inductive Verdict
  | cleared | openGaps
deriving DecidableEq

/- membership scan over Nat lists -/
def inList : List Nat → Nat → Bool
  | [], _ => false
  | x :: xs, t => if x = t then true else inList xs t

theorem inList_nil (t : Nat) : inList [] t = false := rfl

theorem inList_cons (x : Nat) (xs : List Nat) (t : Nat) :
    inList (x :: xs) t = if x = t then true else inList xs t := rfl

theorem inList_iff (l : List Nat) (t : Nat) : inList l t = true ↔ t ∈ l := by
  induction l with
  | nil =>
    constructor
    · intro h
      rw [inList_nil] at h
      cases h
    · intro h
      cases h
  | cons x xs ih =>
    rw [inList_cons, List.mem_cons]
    by_cases hx : x = t
    · rw [if_pos hx]
      constructor
      · intro _
        exact Or.inl hx.symm
      · intro _
        rfl
    · rw [if_neg hx]
      constructor
      · intro h
        exact Or.inr (ih.mp h)
      · intro h
        cases h with
        | inl he => exact absurd he.symm hx
        | inr hm => exact ih.mpr hm

/- prerequisites: every prerequisite item is absent from the current gap list -/
def preOK : List Nat → List Nat → Bool
  | [], _ => true
  | p :: ps, m => if inList m p then false else preOK ps m

theorem preOK_cons (p : Nat) (ps m : List Nat) :
    preOK (p :: ps) m = if inList m p then false else preOK ps m := rfl

theorem preOK_iff (pre m : List Nat) : preOK pre m = true ↔ ∀ p ∈ pre, p ∉ m := by
  induction pre with
  | nil => simp [preOK]
  | cons p ps ih =>
    rw [preOK_cons]
    by_cases hm : inList m p = true
    · rw [if_pos hm]
      constructor
      · intro h; cases h
      · intro h
        exact False.elim (h p List.mem_cons_self ((inList_iff m p).mp hm))
    · rw [if_neg hm]
      constructor
      · intro h q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact fun he => hm ((inList_iff m _).mpr he)
        · exact ih.mp h q hq
      · intro h
        exact ih.mpr (fun x hx => h x (List.mem_cons_of_mem p hx))


theorem andB_true {x y : Bool} : (x && y) = true ↔ x = true ∧ y = true := by
  cases x <;> cases y <;> simp_all

theorem decideB_true {p : Prop} [dp : Decidable p] : decide p = true ↔ p := by simp

/- compliance: the action targets a current gap, its prerequisites hold, the
   access right is granted, and the fee is affordable -/
def compliantB (st : State) (a : Action) : Bool :=
  inList st.missing a.target && preOK a.pre st.missing
    && inList st.grants a.access && decide (a.cost ≤ st.budget)

def Compliant (st : State) (a : Action) : Prop :=
  a.target ∈ st.missing ∧ (∀ p ∈ a.pre, p ∉ st.missing) ∧
    a.access ∈ st.grants ∧ a.cost ≤ st.budget

theorem compliantB_iff (st : State) (a : Action) :
    compliantB st a = true ↔ Compliant st a := by
  simp [compliantB,Compliant,Bool.and_eq_true,inList_iff,preOK_iff,and_assoc]


/- filling: removing a verified target from the gap list -/
def dropItem : List Nat → Nat → List Nat
  | [], _ => []
  | x :: xs, t => if x = t then dropItem xs t else x :: dropItem xs t

theorem dropItem_cons (x : Nat) (xs : List Nat) (t : Nat) :
    dropItem (x :: xs) t = if x = t then dropItem xs t else x :: dropItem xs t := rfl

theorem not_mem_dropItem : ∀ (l : List Nat) (t : Nat), t ∉ dropItem l t := by
  intro l
  induction l with
  | nil => intro t h; cases h
  | cons x xs ih =>
    intro t h
    rw [dropItem_cons] at h
    by_cases hx : x = t
    · rw [if_pos hx] at h
      exact ih t h
    · rw [if_neg hx] at h
      rw [List.mem_cons] at h
      cases h with
      | inl he => exact hx he.symm
      | inr hm => exact ih t hm

theorem dropItem_length_le : ∀ (l : List Nat) (t : Nat),
    (dropItem l t).length ≤ l.length := by
  intro l
  induction l with
  | nil => intro t; simp [dropItem]
  | cons x xs ih =>
    intro t
    rw [dropItem_cons]
    by_cases hx : x = t
    · rw [if_pos hx, List.length_cons]
      have h3 := ih t
      omega
    · rw [if_neg hx, List.length_cons, List.length_cons]
      have h3 := ih t
      omega

theorem dropItem_length_lt : ∀ (l : List Nat) (t : Nat), t ∈ l →
    (dropItem l t).length < l.length := by
  intro l
  induction l with
  | nil => intro t h; cases h
  | cons x xs ih =>
    intro t h
    rw [dropItem_cons]
    rw [List.mem_cons] at h
    by_cases hx : x = t
    · rw [if_pos hx, List.length_cons]
      have h3 := dropItem_length_le xs t
      omega
    · cases h with
      | inl he => exact absurd he.symm hx
      | inr hm =>
        rw [if_neg hx, List.length_cons, List.length_cons]
        have h3 := ih t hm
        omega

/- one attempt: always charges and records the receipt; fills the target only
   on a verified receipt -/
def apply (st : State) (a : Action) (r : Receipt) : State :=
  { st with
    budget := st.budget - a.cost
    log := (a.id, r) :: st.log
    missing := if r = Receipt.verified then dropItem st.missing a.target else st.missing }

theorem apply_budget (st : State) (a : Action) (r : Receipt) :
    (apply st a r).budget = st.budget - a.cost := rfl

theorem apply_log (st : State) (a : Action) (r : Receipt) :
    (apply st a r).log = (a.id, r) :: st.log := rfl

theorem apply_missing (st : State) (a : Action) (r : Receipt) :
    (apply st a r).missing =
      if r = Receipt.verified then dropItem st.missing a.target else st.missing := rfl

theorem apply_missing_verified (st : State) (a : Action) (r : Receipt)
    (h : r = Receipt.verified) :
    (apply st a r).missing = dropItem st.missing a.target := by
  simp [apply_missing,h]

theorem apply_missing_other (st : State) (a : Action) (r : Receipt)
    (h : r ≠ Receipt.verified) :
    (apply st a r).missing = st.missing := by
  rw [apply_missing, if_neg h]

theorem only_verified_fills (st : State) (a : Action) (r : Receipt)
    (hne : r ≠ Receipt.verified) :
    (apply st a r).missing = st.missing :=
  apply_missing_other st a r hne

theorem verified_clears (st : State) (a : Action) :
    (apply st a Receipt.verified).missing = dropItem st.missing a.target ∧
      a.target ∉ (apply st a Receipt.verified).missing := by
  refine ⟨apply_missing_verified st a Receipt.verified rfl, ?_⟩
  rw [apply_missing_verified st a Receipt.verified rfl]
  exact not_mem_dropItem st.missing a.target

theorem verified_step_shrinks_gaps (o : Action → Receipt) (st : State) (a : Action)
    (hc : Compliant st a) (hv : o a = Receipt.verified) :
    (apply st a (o a)).missing.length < st.missing.length := by
  rw [apply_missing_verified st a (o a) hv]
  exact dropItem_length_lt st.missing a.target hc.1

/- legal transition: only compliant actions move the state -/
def step (o : Action → Receipt) (st : State) (a : Action) : Option State :=
  if compliantB st a then some (apply st a (o a)) else none

theorem step_eq_none (o : Action → Receipt) (st : State) (a : Action)
    (h : compliantB st a = false) : step o st a = none := by
  simp [step, h]

theorem step_eq_some (o : Action → Receipt) (st : State) (a : Action) (r : Receipt)
    (hc : compliantB st a = true) (ho : o a = r) :
    step o st a = some (apply st a r) := by
  simp [step, hc, ho]

/- final adjudication: cleared is issued only when the gap list is empty -/
def adjudicate (st : State) : Verdict :=
  if st.missing = [] then Verdict.cleared else Verdict.openGaps

theorem adjudicate_open (st : State) (hm : st.missing ≠ []) :
    adjudicate st = Verdict.openGaps := by
  simp only [adjudicate, if_neg hm]

theorem stuck_steps_none (o : Action → Receipt) (st : State)
    (hnc : ∀ a, ¬ Compliant st a) (a : Action) : step o st a = none := by
  have hb : compliantB st a = false := by
    cases hb : compliantB st a with
    | true => exact absurd ((compliantB_iff st a).mp hb) (hnc a)
    | false => rfl
  exact step_eq_none o st a hb

theorem halted_iff_no_compliant (o : Action → Receipt) (st : State) :
    (∀ a, step o st a = none) ↔ ∀ a, ¬ Compliant st a := by
  constructor
  · intro h a hc
    have hs : step o st a = some (apply st a (o a)) :=
      step_eq_some o st a (o a) ((compliantB_iff st a).mpr hc) rfl
    rw [h a] at hs
    cases hs
  · exact fun h a => stuck_steps_none o st h a

theorem stuck_preserves_open (o : Action → Receipt) (st : State)
    (hnc : ∀ a, ¬ Compliant st a) (hm : st.missing ≠ []) :
    (∀ a, step o st a = none) ∧ adjudicate st = Verdict.openGaps :=
  ⟨fun a => stuck_steps_none o st hnc a, adjudicate_open st hm⟩

theorem live_progress (o : Action → Receipt) (st : State) (a : Action)
    (hc : Compliant st a) :
    ∃ s', step o st a = some s' ∧ s'.log.length = st.log.length + 1 ∧
      s'.budget + a.cost = st.budget := by
  refine ⟨apply st a (o a), ?_, ?_, ?_⟩
  · exact step_eq_some o st a (o a) ((compliantB_iff st a).mpr hc) rfl
  · rw [apply_log]
    simp [List.length_cons]
  · rw [apply_budget]
    have hcb : a.cost ≤ st.budget := hc.2.2.2
    omega

/- total cost of a schedule -/
def costOf : List Action → Nat
  | [] => 0
  | a :: t => a.cost + costOf t

theorem costOf_cons (a : Action) (t : List Action) :
    costOf (a :: t) = a.cost + costOf t := rfl

theorem costOf_ge_len : ∀ (sched : List Action), (∀ a ∈ sched, 0 < a.cost) →
    sched.length ≤ costOf sched := by
  intro sched
  induction sched with
  | nil => intro _; simp [costOf]
  | cons a t ih =>
    intro hl
    rw [List.length_cons, costOf_cons]
    have h1 : 0 < a.cost := hl a (by rw [List.mem_cons]; exact Or.inl rfl)
    have h2 : t.length ≤ costOf t :=
      ih (fun x hx => hl x (by rw [List.mem_cons]; exact Or.inr hx))
    omega

/- stepwise run of a schedule under an exogenous receipt authority -/
def runO (o : Action → Receipt) : State → List Action → Option State
  | s, [] => some s
  | s, a :: t =>
    match step o s a with
    | none => none
    | some s' => runO o s' t

theorem runO_nil (o : Action → Receipt) (s : State) : runO o s [] = some s := rfl

theorem runO_cons (o : Action → Receipt) (s : State) (a : Action) (t : List Action) :
    runO o s (a :: t) =
      match step o s a with
      | none => none
      | some s' => runO o s' t := rfl

theorem runO_cons_eq (o : Action → Receipt) (s : State) (a : Action) (t : List Action)
    (hs : step o s a = none) : runO o s (a :: t) = none := by
  simp [runO_cons, hs]

theorem runO_cons_some (o : Action → Receipt) (s : State) (a : Action) (t : List Action)
    (s' : State) (hs : step o s a = some s') : runO o s (a :: t) = runO o s' t := by
  simp [runO_cons, hs]

/- every executed attempt is charged exactly, so the ledger never truncates and
   the whole run stays inside the initial budget -/
theorem run_account (o : Action → Receipt) :
    ∀ (s0 : State) (sched : List Action), (∀ a ∈ sched, 0 < a.cost) →
      ∀ sF, runO o s0 sched = some sF → sF.budget + costOf sched = s0.budget := by
  intro s0 sched
  induction sched generalizing s0 with
  | nil =>
    intro _ sF h
    rw [runO_nil] at h
    cases h
    simp [costOf]
  | cons a t ih =>
    intro hl sF h
    cases hs : step o s0 a with
    | none =>
      rw [runO_cons_eq o s0 a t hs] at h
      cases h
    | some s1 =>
      rw [runO_cons_some o s0 a t s1 hs] at h
      have hcomp : compliantB s0 a = true := by
        cases hc : compliantB s0 a with
        | true => rfl
        | false =>
          rw [step_eq_none o s0 a hc] at hs
          cases hs
      rw [step_eq_some o s0 a (o a) hcomp rfl] at hs
      cases hs
      have hacct := ih (apply s0 a (o a))
        (fun x hx => hl x (by rw [List.mem_cons]; exact Or.inr hx)) sF h
      have hle : a.cost ≤ s0.budget := ((compliantB_iff s0 a).mp hcomp).2.2.2
      have h1 : (apply s0 a (o a)).budget + a.cost = s0.budget := by
        rw [apply_budget]
        omega
      rw [costOf_cons]
      omega

theorem run_spend_le_initial (o : Action → Receipt) (s0 : State) (sched : List Action)
    (hl : ∀ a ∈ sched, 0 < a.cost) (sF : State) (hr : runO o s0 sched = some sF) :
    costOf sched ≤ s0.budget := by
  have h := run_account o s0 sched hl sF hr
  omega

theorem run_len_bound (o : Action → Receipt) (s0 : State) (sched : List Action)
    (hl : ∀ a ∈ sched, 0 < a.cost) (sF : State) (hr : runO o s0 sched = some sF) :
    sched.length ≤ s0.budget := by
  have h1 := run_account o s0 sched hl sF hr
  have h2 := costOf_ge_len sched hl
  omega

/- finite registry scan -/
def anyLegal : List Action → State → Bool
  | [], _ => false
  | a :: as, st => if compliantB st a then true else anyLegal as st

theorem anyLegal_nil (st : State) : anyLegal [] st = false := rfl

theorem anyLegal_cons (a : Action) (as : List Action) (st : State) :
    anyLegal (a :: as) st = if compliantB st a then true else anyLegal as st := rfl

theorem anyLegal_false : ∀ (acts : List Action) (st : State),
    anyLegal acts st = false → ∀ a, a ∈ acts → ¬ Compliant st a := by
  intro acts
  induction acts with
  | nil => intro st _ a ha; cases ha
  | cons b t ih =>
    intro st h a ha
    rw [anyLegal_cons] at h
    rw [List.mem_cons] at ha
    have h2 : anyLegal t st = false := by
      by_cases hb : compliantB st b = true
      · rw [if_pos hb] at h
        cases h
      · rw [if_neg hb] at h
        exact h
    rcases ha with he | hm
    · rw [he]
      intro hcb
      rw [if_pos ((compliantB_iff st b).mpr hcb)] at h
      cases h
    · exact ih st h2 a hm

theorem anyLegal_true : ∀ (acts : List Action) (st : State),
    anyLegal acts st = true → ∃ a, a ∈ acts ∧ Compliant st a := by
  intro acts
  induction acts with
  | nil =>
    intro st h
    rw [anyLegal_nil] at h
    cases h
  | cons b t ih =>
    intro st h
    rw [anyLegal_cons] at h
    by_cases hb : compliantB st b = true
    · refine ⟨b, ?_, (compliantB_iff st b).mp hb⟩
      rw [List.mem_cons]
      exact Or.inl rfl
    · rw [if_neg hb] at h
      obtain ⟨a, ha, hca⟩ := ih st h
      exact ⟨a, by rw [List.mem_cons]; exact Or.inr ha, hca⟩

theorem halted_no_progress (acts : List Action) (st : State)
    (h : anyLegal acts st = false) (a : Action) (ha : a ∈ acts) (o : Action → Receipt) :
    step o st a = none :=
  step_eq_none o st a (by
    cases hc : compliantB st a with
    | false => rfl
    | true => exact False.elim (anyLegal_false acts st h a ha ((compliantB_iff st a).mp hc)))

theorem receipts_distinct :
    Receipt.pending ≠ Receipt.verified ∧ Receipt.void ≠ Receipt.verified := by
  decide

/- counterexample: with an empty grant list the run halts on the remaining gap,
   yet regranting the permission makes the very same gap reachable under the
   same initial budget -/
def actCheck : Action := { id := 7, target := 101, pre := [], access := 5, cost := 2 }

def s0 : State := { missing := [101], grants := [], budget := 10, log := [] }

def authVerified : Action → Receipt := fun _ => Receipt.verified

def regrant (g : List Nat) (st : State) : State := { st with grants := g }

def sF : State :=
  { missing := [], grants := [5], budget := 8, log := [(7, Receipt.verified)] }

theorem ce_cost_positive : 0 < actCheck.cost := by decide

theorem ce_gaps_remain : s0.missing ≠ [] := by decide

theorem ce_no_compliant (a : Action) (ha : a ∈ [actCheck]) : ¬ Compliant s0 a := by
  rw [List.mem_cons] at ha
  rcases ha with he | hm
  · rw [he]
    intro hc
    have h5 : actCheck.access ∈ s0.grants := hc.2.2.1
    have hsg : s0.grants = ([] : List Nat) := rfl
    rw [hsg] at h5
    cases h5
  · cases hm

theorem ce_halted_now : anyLegal [actCheck] s0 = false := by decide

theorem ce_judgment_kept : adjudicate s0 = Verdict.openGaps :=
  adjudicate_open s0 ce_gaps_remain

theorem ce_reachable_after_regrant :
    runO authVerified (regrant [5] s0) [actCheck] = some sF := by
  have hc' : compliantB (regrant [5] s0) actCheck = true := by decide
  rw [runO_cons_some authVerified (regrant [5] s0) actCheck []
    (apply (regrant [5] s0) actCheck Receipt.verified)
    (step_eq_some authVerified (regrant [5] s0) actCheck Receipt.verified hc' rfl)]
  rw [runO_nil]
  rfl

theorem ce_cleared_after : adjudicate sF = Verdict.cleared := by decide

theorem ce_summary :
    (∀ (o : Action → Receipt) (a : Action), a ∈ [actCheck] → step o s0 a = none) ∧
    s0.missing ≠ [] ∧
    adjudicate s0 = Verdict.openGaps ∧
    runO authVerified (regrant [5] s0) [actCheck] = some sF ∧
    adjudicate sF = Verdict.cleared ∧
    sF.budget + costOf [actCheck] = s0.budget := by
  refine ⟨?_, ce_gaps_remain, ce_judgment_kept, ce_reachable_after_regrant,
    ce_cleared_after, ?_⟩
  · intro o a ha
    exact halted_no_progress [actCheck] s0 ce_halted_now a ha o
  · decide


/- Operational interface: registry membership and positive fee are enforced,
   rather than assumed externally. Old unrestricted interface is retained only
   as the mathematical primitive for backward-compatible statements. -/
def safeB (s : State) (a : Action) : Bool := compliantB s a && decide (0 < a.cost)

def Safe (s : State) (a : Action) : Prop := Compliant s a ∧ 0 < a.cost

theorem safe_iff (s : State) (a : Action) : safeB s a = true ↔ Safe s a := by
  simp [safeB,Safe,Bool.and_eq_true,compliantB_iff]

-- Executable decidable test through the existing boolean guard.
instance safeDecidable (s : State) (a : Action) : Decidable (Safe s a) :=
  decidable_of_iff (safeB s a = true) (safe_iff s a)

def registeredStep (registry : List Action) (s : State) (a : Action) (r : Receipt) : Option State :=
  if a ∈ registry ∧ Safe s a then some (apply s a r) else none

theorem registered_accept (registry : List Action) (s : State) (a : Action) (r : Receipt) (f : State) :
    registeredStep registry s a r = some f ↔ a ∈ registry ∧ Safe s a ∧ f = apply s a r := by
  by_cases h : a ∈ registry ∧ Safe s a
  · simp [registeredStep,h,eq_comm]
  · simp [registeredStep,h]
    exact fun hm hs _ => h ⟨hm,hs⟩

theorem safe_charge (s : State) (a : Action) (r : Receipt) (h : Safe s a) :
    (apply s a r).budget + a.cost = s.budget ∧ (apply s a r).budget < s.budget := by
  have hl := h.1.2.2.2
  have hp := h.2
  rw [apply_budget]
  omega

def choose (registry : List Action) (s : State) : Option Action :=
  registry.find? (safeB s)

theorem choose_some (registry : List Action) (s : State) (a : Action)
    (h : choose registry s = some a) : a ∈ registry ∧ Safe s a :=
  ⟨List.mem_of_find?_eq_some h,(safe_iff s a).mp (List.find?_some h)⟩

theorem choose_none_iff (registry : List Action) (s : State) :
    choose registry s = none ↔ ∀ a ∈ registry, ¬ Safe s a := by
  simp [choose,List.find?_eq_none,safe_iff]

-- Recognize every successful attempt in a trace, with its own receipt.
inductive Trace (registry : List Action) : State → List (Action × Receipt) → State → Prop where
  | stop (s : State) : Trace registry s [] s
  | next (s s' f : State) (a : Action) (r : Receipt) (rest : List (Action × Receipt))
      (h : registeredStep registry s a r = some s') (tail : Trace registry s' rest f) :
      Trace registry s ((a,r)::rest) f

theorem trace_account (registry : List Action) (s f : State) (xs : List (Action × Receipt))
    (h : Trace registry s xs f) :
    f.budget + costOf (xs.map Prod.fst) = s.budget ∧
      xs.length ≤ costOf (xs.map Prod.fst) ∧ f.log.length = s.log.length + xs.length := by
  induction h with
  | stop s => simp [costOf]
  | next s s' f a r rest h tail ih =>
    obtain ⟨_,hs,rfl⟩ := (registered_accept registry s a r s').mp h
    have hb := (safe_charge s a r hs).1
    have hp := hs.2
    simp only [List.map_cons,costOf_cons,List.length_cons,apply_log] at ih ⊢
    omega

theorem trace_budget_bound (registry : List Action) (s f : State) (xs : List (Action × Receipt))
    (h : Trace registry s xs f) :
    costOf (xs.map Prod.fst) ≤ s.budget ∧ xs.length ≤ s.budget := by
  obtain ⟨ha,hl,_⟩ := trace_account registry s f xs h
  omega

-- Receipts are supplied by the current trusted external check; it sees state
-- including the actual attempt log, so the same action can receive a new reply.
def drive (registry : List Action) (oracle : State → Action → Receipt) :
    Nat → State → State × List (Action × Receipt)
  | 0, s => (s,[])
  | fuel+1, s =>
    match choose registry s with
    | none => (s,[])
    | some a =>
      let r := oracle s a
      let next := drive registry oracle fuel (apply s a r)
      (next.1,(a,r)::next.2)

def execute (registry : List Action) (oracle : State → Action → Receipt) (s : State) :
    State × List (Action × Receipt) := drive registry oracle s.budget s

theorem drive_trace (registry : List Action) (oracle : State → Action → Receipt)
    (fuel : Nat) (s : State) :
    Trace registry s (drive registry oracle fuel s).2 (drive registry oracle fuel s).1 := by
  induction fuel generalizing s with
  | zero => exact Trace.stop s
  | succ fuel ih =>
    cases hc : choose registry s with
    | none => simpa [drive,hc] using (Trace.stop (registry := registry) s)
    | some a =>
      have hs := choose_some registry s a hc
      simp only [drive,hc]
      exact Trace.next s _ _ a (oracle s a) _ ((registered_accept _ _ _ _ _).mpr ⟨hs.1,hs.2,rfl⟩) (ih _)

theorem drive_no_early_stop (registry : List Action) (oracle : State → Action → Receipt)
    (fuel : Nat) (s : State) (h : s.budget ≤ fuel) :
    choose registry (drive registry oracle fuel s).1 = none := by
  induction fuel generalizing s with
  | zero =>
    change choose registry s = none
    apply (choose_none_iff registry s).mpr
    intro a _ ha
    have hp := ha.2
    have hle := ha.1.2.2.2
    omega
  | succ fuel ih =>
    cases hc : choose registry s with
    | none => simp [drive,hc]
    | some a =>
      have hs := (choose_some registry s a hc).2
      have hlt := (safe_charge s a (oracle s a) hs).2
      simp only [drive,hc]
      exact ih _ (by omega)

theorem execute_correct (registry : List Action) (oracle : State → Action → Receipt) (s : State) :
    let f := execute registry oracle s
    Trace registry s f.2 f.1 ∧
    (∀ a ∈ registry, ¬ Safe f.1 a) ∧
    f.1.budget + costOf (f.2.map Prod.fst) = s.budget ∧ f.2.length ≤ s.budget := by
  have ht := drive_trace registry oracle s.budget s
  have hn := drive_no_early_stop registry oracle s.budget s (Nat.le_refl _)
  exact ⟨ht,(choose_none_iff _ _).mp hn,(trace_account _ _ _ _ ht).1,(trace_budget_bound _ _ _ _ ht).2⟩

theorem execute_open_if_missing (registry : List Action) (oracle : State → Action → Receipt) (s : State)
    (h : (execute registry oracle s).1.missing ≠ []) :
    adjudicate (execute registry oracle s).1 = Verdict.openGaps ∧
    ∀ a ∈ registry, ¬ Safe (execute registry oracle s).1 a := by
  exact ⟨adjudicate_open _ h,(execute_correct registry oracle s).2.1⟩

def varyingReceipt (s : State) (_ : Action) : Receipt :=
  if s.log.isEmpty then Receipt.pending else Receipt.verified

theorem verified_later_example :
    let f := execute [actCheck] varyingReceipt (regrant [5] s0)
    f.1.missing = [] ∧ f.1.budget = 6 ∧ f.2.map Prod.snd = [Receipt.pending,Receipt.verified] := by decide

theorem registry_permission_example :
    (execute [actCheck] (fun _ _ => Receipt.verified) s0).1 = s0 ∧
    (execute [actCheck] (fun _ _ => Receipt.verified) (regrant [5] s0)).1 = sF := by decide

end LiveGapTransitions
