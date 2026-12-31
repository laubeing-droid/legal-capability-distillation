import P8Machine

namespace P8Timing

-- Invariant setup is done once. The first lane computes the current
-- proposal and completes the future state before the next proposal.
-- The ordered release lane starts only after the proposal is available.
structure Job where
  curr : Nat
  fut : Nat
  base : Nat
  extra : Nat
  needed : Bool
  deriving DecidableEq

def front (j : Job) := j.curr + j.fut
def back (j : Job) := j.base + if j.needed then j.extra else 0
def cost (j : Job) := front j + back j

structure Cursor where
  kv : Nat
  released : Nat
  deriving DecidableEq

def beginAt (inv : Nat) : Cursor := ⟨inv,inv⟩
def endAt (s : Cursor) := max s.kv s.released
def tick (s : Cursor) (j : Job) : Cursor :=
  ⟨s.kv + front j,max s.released (s.kv + j.curr) + back j⟩

def finish (s : Cursor) (js : List Job) := js.foldl tick s

-- A legal schedule may insert idle time. All three release constraints
-- are independent: next state, output lane, and current proposal.
inductive Legal : Cursor → List Job → Cursor → Prop where
  | done (s) : Legal s [] s
  | step {s u t : Cursor} {j : Job} {js : List Job}
      (state : s.kv + j.curr + j.fut ≤ u.kv)
      (lane : s.released + back j ≤ u.released)
      (input : s.kv + j.curr + back j ≤ u.released)
      (next : Legal u js t) : Legal s (j::js) t

private theorem earliest (s w t : Cursor) (js : List Job)
    (a : s.kv ≤ w.kv) (b : s.released ≤ w.released) (ok : Legal w js t) :
    (finish s js).kv ≤ t.kv ∧ (finish s js).released ≤ t.released := by
  induction ok generalizing s with
  | done => exact ⟨a,b⟩
  | step state lane input _ ih =>
    apply ih (tick s _)
    · simp only [tick,front]; omega
    · simp only [tick]; omega

theorem critical (s : Cursor) (js : List Job) :
    Legal s js (finish s js) ∧ ∀ t, Legal s js t → endAt (finish s js) ≤ endAt t := by
  constructor
  · induction js generalizing s with
    | nil => exact .done _
    | cons j js ih =>
      exact .step (by simp [tick,front,Nat.add_assoc]) (by simp only [tick]; omega)
        (by simp only [tick]; omega) (ih (tick s j))
  · intro t ok
    obtain ⟨a,b⟩ := earliest s s t js (by omega) (by omega) ok
    unfold endAt
    omega

def work (js : List Job) := (js.map cost).sum

def idle (s : Cursor) : List Job → Nat
  | [] => 0
  | j::js => s.kv + j.curr - s.released + idle (tick s j) js

private theorem budget (s : Cursor) (js : List Job) :
    let z := finish s js
    z.kv + z.released = s.kv + s.released + work js + idle s js ∧
    endAt z ≤ endAt s + work js := by
  induction js generalizing s with
  | nil => simp [finish,work,idle]
  | cons j js ih =>
    have h := ih (tick s j)
    have g : work (j::js) = cost j + work js := by simp [work]
    rw [g,idle]
    rw [show finish s (j::js) = finish (tick s j) js from rfl]
    simp only [tick,cost,front,endAt] at h ⊢
    omega

-- An increase in idle time does not lower the active work. Even with two
-- lanes, identical work, and no contention the speedup cannot exceed two.
theorem ceiling (inv : Nat) (js : List Job) :
    let z := finish (beginAt inv) js
    let serial := inv + work js
    z.kv + z.released = inv + serial + idle (beginAt inv) js ∧
    endAt z ≤ serial ∧ serial ≤ 2 * endAt z := by
  have h := budget (beginAt inv) js
  simp only [beginAt,endAt] at h ⊢
  omega

-- Steady-state launch interval is the slower lane. The terminal future
-- state also has to be materialized, even if the last release is earlier.
theorem uniform (inv n : Nat) (j : Job) :
    let js := List.replicate (n+1) j
    let z := finish (beginAt inv) js
    z.kv = inv + (n+1) * front j ∧
    z.released = inv + j.curr + back j + n * max (front j) (back j) := by
  induction n with
  | zero => simp [finish,beginAt,tick]
  | succ n ih =>
    have h : List.replicate (n+1+1) j = List.replicate (n+1) j ++ [j] :=
      List.replicate_succ' ..
    have f : ∀ xs, finish (beginAt inv) (xs ++ [j]) = tick (finish (beginAt inv) xs) j :=
      by intro xs; simp [finish]
    dsimp only at ih ⊢
    rw [h,f]
    simp only [tick,ih.1,ih.2,Nat.succ_mul]
    by_cases b : front j ≤ back j
    · rw [Nat.max_eq_right b]
      have w := Nat.mul_le_mul_left n b
      omega
    · rw [Nat.max_eq_left (by omega : back j ≤ front j)]
      omega

def speculate (j : Job) := {j with needed := true}
def waste (j : Job) := if j.needed then 0 else j.extra

theorem branches (js : List Job) :
    work (js.map speculate) = work js + (js.map waste).sum := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have e : cost (speculate j) = cost j + waste j := by
      cases b : j.needed <;> simp [speculate,cost,front,back,waste,b,Nat.add_assoc]
    simp only [work,List.map_cons,List.sum_cons,e] at *
    omega

variable {R C S I A O : Type}

-- R is the frozen instance. A proposal must carry everything consumed by
-- release. No dependency from the release lane into the next input or KV.
structure Kernel (R C S I A O : Type) where
  Finv : R → C × Nat
  Fcurr : C → S → I → A
  Ffut : C → S → I → A → S
  need : A → Bool
  normal : A → O
  Fcond : A → O
  nowCost : A → Nat
  kvCost : A → Nat
  testCost : A → Nat
  extraCost : A → Nat

def release (a : Kernel R C S I A O) (y : A) :=
  let b := a.need y
  let o := if b then a.Fcond y else a.normal y
  (o,Job.mk (a.nowCost y) (a.kvCost y) (a.testCost y) (a.extraCost y) b)

def reference (a : Kernel R C S I A O) (c : C) : P8Machine.Cell S I (O × Job) :=
  ⟨fun s i => a.Ffut c s i (a.Fcurr c s i),fun s i => release a (a.Fcurr c s i)⟩

-- One materialized proposal per input, one future transition even on
-- the last input. Ordered release may consume its own copy later.
def produce (a : Kernel R C S I A O) (c : C) (s : S) : List I → List A × S
  | [] => ([],s)
  | i::is =>
    let y := a.Fcurr c s i
    let t := a.Ffut c s i y
    let r := produce a c t is
    (y :: r.1,r.2)

def carry (a : P8Machine.Cell S I (O × Job)) (s : S) (xs : List I) :=
  xs.foldl a.advance s

theorem reorder (a : Kernel R C S I A O) (c : C) (s : S) (xs : List I) :
    let r := produce a c s xs
    (r.1.map (release a),r.2) =
      (P8Machine.run (reference a c) s xs,carry (reference a c) s xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i is ih =>
    have e := ih (a.Ffut c s i (a.Fcurr c s i))
    simp only [produce,List.map_cons,P8Machine.run,carry,List.foldl_cons,reference,
      Prod.mk.injEq] at e ⊢
    rw [e.1,e.2]
    exact ⟨rfl,rfl⟩

private theorem carried (a : P8Machine.Cell S I (O × Job)) {m : Nat}
    (q : P8Machine.Index S m) (D : S → Prop) (cert : P8Machine.Stable a q D)
    (s : S) (hs : D s) (xs : List I) :
    q.code (carry a s xs) = carry (P8Machine.mealy a q) (q.code s) xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨valid,_,step⟩ := cert s hs i
    change q.code (carry a (a.advance s i) is) = _
    rw [ih _ valid,step]
    rfl

-- Release, explicit fees, and future state are observations of one trace.
-- A smaller implementation must preserve the complete observation type.
theorem linked (a : Kernel R C S I A O) (r : R) (s : S) (xs : List I)
    {m : Nat} (q : P8Machine.Index S m) (D : S → Prop) (hs : D s)
    (cert : P8Machine.Stable (reference a (a.Finv r).1) q D) :
    let z := a.Finv r
    let reports := (produce a z.1 s xs).1.map (release a)
    let js := reports.map Prod.snd
    let init := beginAt z.2
    reports = P8Machine.run (P8Machine.mealy (reference a z.1) q) (q.code s) xs ∧
    q.code (produce a z.1 s xs).2 =
      carry (P8Machine.mealy (reference a z.1) q) (q.code s) xs ∧
    Legal init js (finish init js) ∧
      (∀ t, Legal init js t → endAt (finish init js) ≤ endAt t) ∧
      endAt (finish init js) ≤ z.2 + work js ∧
      z.2 + work js ≤ 2 * endAt (finish init js) := by
  intro z reports js init
  obtain ⟨out,fut⟩ := Prod.mk.inj (reorder a z.1 s xs)
  exact ⟨out.trans (P8Machine.trace _ q D cert s hs xs).symm,
    (congrArg q.code fut).trans (carried _ q D cert s hs xs),(critical init js).1,
    (critical init js).2,(ceiling z.2 js).2⟩

-- A required exception cannot be moved past the first public release.
theorem exceptionNow (a : Kernel R C S I A O) (c : C) (s : S) (i : I) (is : List I)
    (needed : a.need (a.Fcurr c s i) = true)
    (changes : a.normal (a.Fcurr c s i) ≠ a.Fcond (a.Fcurr c s i)) :
    let reports := (produce a c s (i::is)).1.map (release a)
    (reports.map Prod.fst).head? = some (a.Fcond (a.Fcurr c s i)) ∧
      (reports.map Prod.fst).head? ≠ some (a.normal (a.Fcurr c s i)) := by
  simp [produce,release,needed,Ne.symm changes]

private def toggles : Kernel Unit Unit Bool Unit Bool Bool :=
  ⟨fun _ => ((),0),fun _ s _ => s,fun _ s _ _ => !s,fun _ => false,
   id,id,fun _ => 1,fun _ => 5,fun _ => 1,fun _ => 8⟩

theorem staleKey :
    let first := toggles.Fcurr () false ()
    let stale := [first,toggles.Fcurr () false ()]
    let z := (produce toggles () false [(),()]).1
    let jobs := z.map (fun y => (release toggles y).2)
    stale = [false,false] ∧ z = [false,true] ∧
      work jobs = 14 ∧ work (jobs.map speculate) = 30 ∧
      finish (beginAt 0) jobs = ⟨12,8⟩ := by
  decide +kernel

end P8Timing
