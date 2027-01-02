import Std

namespace ReopenedBudget

abbrev Id := Nat

inductive Event where
  | add (ids : List Id)
  | use (id : Id)

def countOf (x : Id) : List Id → Nat
  | [] => 0
  | y :: ys => (if y = x then 1 else 0) + countOf x ys

def removeOne (x : Id) : List Id → Option (List Id)
  | [] => none
  | y :: ys =>
      if y = x then
        some ys
      else
        match removeOne x ys with
        | none => none
        | some rest => some (y :: rest)

def step (pending : List Id) (e : Event) : Option (List Id) :=
  match e with
  | Event.add ids => some (pending ++ ids)
  | Event.use x => removeOne x pending

def run (pending : List Id) : List Event → Option (List Id)
  | [] => some pending
  | e :: es =>
      match step pending e with
      | none => none
      | some next => run next es

def addedInEvent (x : Id) : Event → Nat
  | Event.add ids => countOf x ids
  | Event.use _ => 0

def processedInEvent (x : Id) : Event → Nat
  | Event.add _ => 0
  | Event.use y => if y = x then 1 else 0

def addedCount (x : Id) : List Event → Nat
  | [] => 0
  | e :: es => addedInEvent x e + addedCount x es

def processedCount (x : Id) : List Event → Nat
  | [] => 0
  | e :: es => processedInEvent x e + processedCount x es

def IsPrefix (p es : List Event) : Prop :=
  ∃ rest, p ++ rest = es

def NoReject (pending : List Id) (es : List Event) : Prop :=
  ∃ final, run pending es = some final

def SafeFrom (pending : List Id) (es : List Event) : Prop :=
  ∀ p, IsPrefix p es → ∀ x : Id,
    processedCount x p ≤ countOf x pending + addedCount x p

def PrefixSafe (init : List Id) (es : List Event) : Prop :=
  SafeFrom init es

def addedAmountInEvent : Event → Nat
  | Event.add ids => ids.length
  | Event.use _ => 0

def totalAdded : List Event → Nat
  | [] => 0
  | e :: es => addedAmountInEvent e + totalAdded es

def processedAmountInEvent : Event → Nat
  | Event.add _ => 0
  | Event.use _ => 1

def totalProcessed : List Event → Nat
  | [] => 0
  | e :: es => processedAmountInEvent e + totalProcessed es

def idleSteps (es : List Event) : Nat :=
  es.length - totalProcessed es

def AddedBounded (es : List Event) (B : Nat) : Prop :=
  ∀ p, IsPrefix p es → totalAdded p ≤ B

def repeatId (n : Nat) (x : Id) : List Id :=
  match n with
  | 0 => []
  | k + 1 => x :: repeatId k x

def useEvents : List Id → List Event
  | [] => []
  | x :: xs => Event.use x :: useEvents xs

def repeatAdd (n : Nat) (x : Id) : List Event :=
  match n with
  | 0 => []
  | k + 1 => Event.add [x] :: repeatAdd k x

def reopenLoop (x : Id) : Nat → List Event
  | 0 => []
  | k + 1 => Event.add [x] :: Event.use x :: reopenLoop x k

theorem countOf_append (x : Id) (xs zs : List Id) :
    countOf x (xs ++ zs) = countOf x xs + countOf x zs := by
  induction xs with
  | nil => simp [countOf]
  | cons y ys ih =>
      change (if y = x then 1 else 0) + countOf x (ys ++ zs) =
        ((if y = x then 1 else 0) + countOf x ys) + countOf x zs
      rw [ih]
      omega

theorem removeOne_some_of_count_pos (x : Id) (xs : List Id)
    (h : countOf x xs > 0) : ∃ rest, removeOne x xs = some rest := by
  induction xs with
  | nil => simp [countOf] at h
  | cons y ys ih =>
      by_cases hy : y = x
      · exact ⟨ys, by simp [removeOne, hy]⟩
      · have hpos : countOf x ys > 0 := by
          simpa [countOf, hy] using h
        rcases ih hpos with ⟨rest, hrest⟩
        refine ⟨y :: rest, ?_⟩
        simp [removeOne, hy, hrest]

theorem countOf_removeOne_same (x : Id) (xs rest : List Id)
    (h : removeOne x xs = some rest) :
    countOf x rest + 1 = countOf x xs := by
  induction xs generalizing rest with
  | nil => simp [removeOne] at h
  | cons y ys ih =>
      by_cases hy : y = x
      · subst y
        simp [removeOne] at h
        subst rest
        simp [countOf]
        omega
      · cases hrec : removeOne x ys with
        | none =>
            simp [removeOne, hy, hrec] at h
        | some r =>
            simp [removeOne, hy, hrec] at h
            subst rest
            have hih := ih r hrec
            simpa [countOf, hy] using hih

theorem countOf_removeOne_ne (x z : Id) (hne : z ≠ x)
    (xs rest : List Id) (h : removeOne z xs = some rest) :
    countOf x rest = countOf x xs := by
  induction xs generalizing rest with
  | nil => simp [removeOne] at h
  | cons y ys ih =>
      by_cases hyz : y = z
      · subst y
        simp [removeOne] at h
        subst rest
        simp [countOf, hne]
      · cases hrec : removeOne z ys with
        | none =>
            simp [removeOne, hyz, hrec] at h
        | some r =>
            simp [removeOne, hyz, hrec] at h
            subst rest
            have hih := ih r hrec
            simp [countOf, hih]

theorem length_removeOne (x : Id) (xs rest : List Id)
    (h : removeOne x xs = some rest) :
    rest.length + 1 = xs.length := by
  induction xs generalizing rest with
  | nil => simp [removeOne] at h
  | cons y ys ih =>
      by_cases hy : y = x
      · subst y
        simp [removeOne] at h
        subst rest
        simp
      · cases hrec : removeOne x ys with
        | none =>
            simp [removeOne, hy, hrec] at h
        | some r =>
            simp [removeOne, hy, hrec] at h
            subst rest
            have hih := ih r hrec
            simp
            omega

theorem step_count (pending final : List Id) (e : Event)
    (h : step pending e = some final) (x : Id) :
    countOf x final + processedInEvent x e =
      countOf x pending + addedInEvent x e := by
  cases e with
  | add ids =>
      simp [step] at h
      subst final
      change countOf x (pending ++ ids) + 0 =
        countOf x pending + countOf x ids
      simp [countOf_append]
  | use y =>
      simp [step] at h
      by_cases hyx : y = x
      · subst x
        have hsame := countOf_removeOne_same y pending final h
        simpa [processedInEvent, addedInEvent] using hsame
      · have hne := countOf_removeOne_ne x y hyx pending final h
        simp [processedInEvent, addedInEvent, hyx, hne]

theorem step_total (pending final : List Id) (e : Event)
    (h : step pending e = some final) :
    final.length + processedAmountInEvent e =
      pending.length + addedAmountInEvent e := by
  cases e with
  | add ids =>
      simp [step] at h
      subst final
      change (pending ++ ids).length + 0 = pending.length + ids.length
      simp [List.length_append]
  | use y =>
      simp [step] at h
      have hlen := length_removeOne y pending final h
      simpa [processedAmountInEvent, addedAmountInEvent] using hlen

theorem run_count (pending : List Id) (es : List Event) (final : List Id)
    (h : run pending es = some final) (x : Id) :
    countOf x final + processedCount x es =
      countOf x pending + addedCount x es := by
  induction es generalizing pending final with
  | nil =>
      have hp : pending = final := by simpa [run] using h
      subst final
      simp [processedCount, addedCount]
  | cons e es ih =>
      cases hstep : step pending e with
      | none =>
          have hnone : run pending (e :: es) = none := by simp [run, hstep]
          rw [hnone] at h
          simp at h
      | some mid =>
          have hrun : run pending (e :: es) = run mid es := by simp [run, hstep]
          rw [hrun] at h
          have hrec := ih mid final h
          have hsc := step_count pending mid e hstep x
          change countOf x final + (processedInEvent x e + processedCount x es) =
            countOf x pending + (addedInEvent x e + addedCount x es)
          omega

theorem run_prefix_some (s : List Id) (p q : List Event) (final : List Id)
    (h : run s (p ++ q) = some final) :
    ∃ mid, run s p = some mid ∧ run mid q = some final := by
  induction p generalizing s with
  | nil =>
      exact ⟨s, rfl, h⟩
  | cons e p ih =>
      cases hstep : step s e with
      | none =>
          have hnone : run s ((e :: p) ++ q) = none := by
            simp [run, hstep]
          rw [hnone] at h
          simp at h
      | some next =>
          have hrest : run next (p ++ q) = some final := by
            simpa [run, hstep] using h
          rcases ih next hrest with ⟨mid, hmidp, hmidq⟩
          refine ⟨mid, ?_, hmidq⟩
          simp [run, hstep, hmidp]

theorem safeFrom_of_run (pending : List Id) (es : List Event) (final : List Id)
    (h : run pending es = some final) :
    SafeFrom pending es := by
  intro p hp x
  rcases hp with ⟨q, hq⟩
  rw [← hq] at h
  rcases run_prefix_some pending p q final h with ⟨mid, hmid, _⟩
  have hcnt := run_count pending p mid hmid x
  omega

theorem run_some_of_safe (pending : List Id) (es : List Event)
    (h : SafeFrom pending es) :
    ∃ final, run pending es = some final := by
  induction es generalizing pending with
  | nil =>
      exact ⟨pending, rfl⟩
  | cons e es ih =>
      cases e with
      | add ids =>
          have hs : SafeFrom (pending ++ ids) es := by
            intro p hp x
            rcases hp with ⟨q, hq⟩
            have hpref : IsPrefix (Event.add ids :: p) (Event.add ids :: es) := by
              refine ⟨q, ?_⟩
              simp [hq]
            have hle := h (Event.add ids :: p) hpref x
            simp [processedCount, addedCount, processedInEvent, addedInEvent] at hle
            rw [countOf_append]
            omega
          rcases ih (pending ++ ids) hs with ⟨final, hfinal⟩
          refine ⟨final, ?_⟩
          simp [run, step, hfinal]
      | use y =>
          have hpref : IsPrefix [Event.use y] (Event.use y :: es) := by
            refine ⟨es, ?_⟩
            simp
          have hle := h [Event.use y] hpref y
          have hpos : countOf y pending > 0 := by
            simp [processedCount, addedCount, processedInEvent, addedInEvent] at hle
            omega
          rcases removeOne_some_of_count_pos y pending hpos with ⟨rest, hrest⟩
          have hs : SafeFrom rest es := by
            intro p hp x
            rcases hp with ⟨q, hq⟩
            have hpref' : IsPrefix (Event.use y :: p) (Event.use y :: es) := by
              refine ⟨q, ?_⟩
              simp [hq]
            have hle' := h (Event.use y :: p) hpref' x
            have hstep : step pending (Event.use y) = some rest := by
              simp [step, hrest]
            have hsc := step_count pending rest (Event.use y) hstep x
            simp [processedCount, addedCount, processedInEvent, addedInEvent] at hle'
            simp [processedInEvent, addedInEvent] at hsc
            omega
          rcases ih rest hs with ⟨final, hfinal⟩
          refine ⟨final, ?_⟩
          simp [run, step, hrest, hfinal]

theorem noReject_iff_prefixSafe (init : List Id) (es : List Event) :
    NoReject init es ↔ PrefixSafe init es := by
  constructor
  · intro h
    rcases h with ⟨final, hrun⟩
    exact safeFrom_of_run init es final hrun
  · intro h
    exact run_some_of_safe init es h

theorem totalAdded_append (p q : List Event) :
    totalAdded (p ++ q) = totalAdded p + totalAdded q := by
  induction p with
  | nil => simp [totalAdded]
  | cons e p ih =>
      change addedAmountInEvent e + totalAdded (p ++ q) =
        (addedAmountInEvent e + totalAdded p) + totalAdded q
      rw [ih]
      omega

theorem run_total (pending : List Id) (es : List Event) (final : List Id)
    (h : run pending es = some final) :
    final.length + totalProcessed es = pending.length + totalAdded es := by
  induction es generalizing pending final with
  | nil =>
      have hp : pending = final := by simpa [run] using h
      subst final
      simp [totalProcessed, totalAdded]
  | cons e es ih =>
      cases hstep : step pending e with
      | none =>
          have hnone : run pending (e :: es) = none := by simp [run, hstep]
          rw [hnone] at h
          simp at h
      | some mid =>
          have hrun : run pending (e :: es) = run mid es := by simp [run, hstep]
          rw [hrun] at h
          have hrec := ih mid final h
          have hsc := step_total pending mid e hstep
          change final.length + (processedAmountInEvent e + totalProcessed es) =
            pending.length + (addedAmountInEvent e + totalAdded es)
          omega

theorem totalProcessed_bound (init : List Id) (es : List Event) (B : Nat)
    (hB : AddedBounded es B) (hok : NoReject init es) :
    totalProcessed es ≤ init.length + B := by
  rcases hok with ⟨final, hrun⟩
  have htot := run_total init es final hrun
  have hes : totalAdded es ≤ B := by
    apply hB
    refine ⟨[], ?_⟩
    simp
  omega

theorem totalProcessed_bound_safe (init : List Id) (es : List Event) (B : Nat)
    (hB : AddedBounded es B) (hsafe : PrefixSafe init es) :
    totalProcessed es ≤ init.length + B :=
  totalProcessed_bound init es B hB ((noReject_iff_prefixSafe init es).2 hsafe)

theorem repeatId_length (n : Nat) (x : Id) :
    (repeatId n x).length = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp [repeatId, ih]

theorem useEvents_length (xs : List Id) :
    (useEvents xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp [useEvents, ih]

theorem totalProcessed_useEvents (xs : List Id) :
    totalProcessed (useEvents xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change 1 + totalProcessed (useEvents xs) = xs.length + 1
      rw [ih]
      omega

theorem totalAdded_useEvents (xs : List Id) :
    totalAdded (useEvents xs) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change 0 + totalAdded (useEvents xs) = 0
      simp [ih]

theorem run_useEvents (xs : List Id) :
    run xs (useEvents xs) = some [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp [useEvents, run, step, removeOne, ih]

theorem repeatAdd_length (n : Nat) (x : Id) :
    (repeatAdd n x).length = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp [repeatAdd, ih]

theorem totalProcessed_repeatAdd (n : Nat) (x : Id) :
    totalProcessed (repeatAdd n x) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simpa [repeatAdd, totalProcessed, processedAmountInEvent] using ih

theorem totalAdded_repeatAdd (n : Nat) (x : Id) :
    totalAdded (repeatAdd n x) = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      change 1 + totalAdded (repeatAdd k x) = k + 1
      rw [ih]
      omega

theorem run_repeatAdd (pending : List Id) (n : Nat) (x : Id) :
    run pending (repeatAdd n x) = some (pending ++ repeatId n x) := by
  induction n generalizing pending with
  | zero =>
      simp [repeatAdd, repeatId, run]
  | succ k ih =>
      change run (pending ++ [x]) (repeatAdd k x) =
        some (pending ++ (x :: repeatId k x))
      rw [ih (pending ++ [x])]
      exact congrArg some (List.append_assoc pending [x] (repeatId k x))

theorem reopenLoop_length (x : Id) (n : Nat) :
    (reopenLoop x n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      change (reopenLoop x k).length + 1 + 1 = 2 * (k + 1)
      rw [ih, Nat.mul_succ]

theorem run_reopenLoop (x : Id) (n : Nat) :
    run [x] (reopenLoop x n) = some [x] := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp [reopenLoop, run, step, removeOne, ih]

theorem totalProcessed_reopenLoop (x : Id) (n : Nat) :
    totalProcessed (reopenLoop x n) = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      change 0 + (1 + totalProcessed (reopenLoop x k)) = k + 1
      rw [Nat.zero_add, ih]
      omega

theorem idleSteps_repeatAdd (n : Nat) (x : Id) :
    idleSteps (repeatAdd n x) = n := by
  simp [idleSteps, repeatAdd_length, totalProcessed_repeatAdd]

theorem idleSteps_reopenLoop (x : Id) (n : Nat) :
    idleSteps (reopenLoop x n) = n := by
  unfold idleSteps
  rw [reopenLoop_length, totalProcessed_reopenLoop]
  omega

theorem repeatAdd_all_same (x : Id) (n : Nat) :
    ∀ e, e ∈ repeatAdd n x → e = Event.add [x] := by
  induction n with
  | zero =>
      intro e he
      simp [repeatAdd] at he
  | succ k ih =>
      intro e he
      simp [repeatAdd] at he
      rcases he with h | h
      · exact h
      · exact ih e h

theorem example_noReject (init : List Id) (x : Id) (B : Nat) :
    NoReject init
      (Event.add (repeatId B x) :: useEvents (init ++ repeatId B x)) := by
  refine ⟨[], ?_⟩
  simp [run, step, run_useEvents]

theorem example_totalProcessed (init : List Id) (x : Id) (B : Nat) :
    totalProcessed
        (Event.add (repeatId B x) :: useEvents (init ++ repeatId B x)) =
      init.length + B := by
  simp [totalProcessed, processedAmountInEvent, totalProcessed_useEvents,
    List.length_append, repeatId_length]

theorem example_addBound (init : List Id) (x : Id) (B : Nat) :
    AddedBounded
      (Event.add (repeatId B x) :: useEvents (init ++ repeatId B x)) B := by
  intro p hp
  rcases hp with ⟨q, hq⟩
  have htotal :
      totalAdded
        (Event.add (repeatId B x) :: useEvents (init ++ repeatId B x)) = B := by
    simp [totalAdded, addedAmountInEvent, totalAdded_useEvents, repeatId_length]
  have hsum := totalAdded_append p q
  rw [hq, htotal] at hsum
  omega

theorem bound_tight (init : List Id) (x : Id) (B : Nat) :
    AddedBounded
      (Event.add (repeatId B x) :: useEvents (init ++ repeatId B x)) B ∧
    NoReject init
      (Event.add (repeatId B x) :: useEvents (init ++ repeatId B x)) ∧
    totalProcessed
        (Event.add (repeatId B x) :: useEvents (init ++ repeatId B x)) =
      init.length + B := by
  constructor
  · exact example_addBound init x B
  · constructor
    · exact example_noReject init x B
    · exact example_totalProcessed init x B

theorem arbitrary_long_reopen_prefixes (x : Id) (L : Nat) :
    (repeatAdd L x).length = L ∧
    NoReject [x] (repeatAdd L x) ∧
    run [x] (repeatAdd L x) = some ([x] ++ repeatId L x) ∧
    totalProcessed (repeatAdd L x) = 0 ∧
    idleSteps (repeatAdd L x) = L := by
  constructor
  · exact repeatAdd_length L x
  · constructor
    · exact ⟨[x] ++ repeatId L x, run_repeatAdd [x] L x⟩
    · constructor
      · exact run_repeatAdd [x] L x
      · constructor
        · exact totalProcessed_repeatAdd L x
        · exact idleSteps_repeatAdd L x

theorem reopen_loop_never_empty (x : Id) (n : Nat) :
    (reopenLoop x n).length = 2 * n ∧
    run [x] (reopenLoop x n) = some [x] ∧
    totalProcessed (reopenLoop x n) = n ∧
    idleSteps (reopenLoop x n) = n := by
  constructor
  · exact reopenLoop_length x n
  · constructor
    · exact run_reopenLoop x n
    · constructor
      · exact totalProcessed_reopenLoop x n
      · exact idleSteps_reopenLoop x n

end ReopenedBudget
