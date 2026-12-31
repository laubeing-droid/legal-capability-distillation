import Init

namespace Repair78

/- An entry records the pre-dispatch scope snapshot and the subsequent
   outcome. Permission and scope must be obtained atomically at the host. -/
inductive Outcome where
  | revoked | empty | failed | ok
  deriving DecidableEq

structure Entry where
  tool : Nat
  scope : List Nat
  permitted : Bool
  status : Outcome
  paid : Nat
  deriving DecidableEq

def gate (bar : List Nat) (a : Entry) : Bool :=
  a.permitted && a.scope.all (fun k => !(bar.contains k))

def advance (bar : List Nat) (a : Entry) : List Nat :=
  if a.status = .revoked then a.scope ++ bar else bar

-- The returned prefix excludes a blocked attempt and all of its successors.
def emit (bar : List Nat) : List Entry → List Entry
  | [] => []
  | a :: es => if gate bar a then a :: emit (advance bar a) es else []

def Apart (a b : Entry) : Prop :=
  a.status = .revoked → ∀ k ∈ a.scope, k ∉ b.scope

private theorem enabled (bar : List Nat) (a : Entry) :
    gate bar a = true ↔ a.permitted = true ∧ ∀ k ∈ a.scope, k ∉ bar := by
  simp [gate]

private theorem update (bar : List Nat) (a b : Entry) :
    gate (advance bar a) b = true ↔ gate bar b = true ∧ Apart a b := by
  simp only [enabled, advance, Apart]
  split
  · rename_i yes
    simp only [List.mem_append,not_or]
    exact ⟨fun h => ⟨⟨h.1,fun k hk => (h.2 k hk).2⟩,
      fun _ k ha hb => (h.2 k hb).1 ha⟩,
      fun h => ⟨h.1.1,fun k hb => ⟨fun ha => h.2 yes k ha hb,h.1.2 k hb⟩⟩⟩
  · rename_i no
    simp [no]

theorem accumulatedRevokedScope_blocksTransitiveReentry (bar : List Nat) (es : List Entry) :
    (∀ a ∈ emit bar es, gate bar a = true) ∧ (emit bar es).Pairwise Apart := by
  induction es generalizing bar with
  | nil => simp [emit]
  | cons a es ih =>
    obtain ⟨valid, safe⟩ := ih (advance bar a)
    rw [emit]
    split
    · rename_i ok
      rw [List.pairwise_cons]
      exact ⟨fun b hb => (List.mem_cons.mp hb).elim (fun eq => eq.symm ▸ ok)
          (fun h => ((update bar a b).mp (valid b h)).1),
        fun b hb => ((update bar a b).mp (valid b hb)).2, safe⟩
    · simp

theorem allDispatched (bar : List Nat) (es : List Entry) :
    emit bar es = es ↔ (∀ a ∈ es, gate bar a = true) ∧ es.Pairwise Apart := by
  constructor
  · intro h
    have p := accumulatedRevokedScope_blocksTransitiveReentry bar es
    rwa [h] at p
  · induction es generalizing bar with
    | nil => intro; rfl
    | cons a es ih =>
      rintro ⟨v,p⟩
      obtain ⟨h,t⟩ := List.pairwise_cons.mp p
      rw [emit, if_pos (v a (by simp))]
      exact congrArg (List.cons a) (ih _ ⟨fun b hb => (update _ _ _).mpr
        ⟨v b (List.mem_cons_of_mem _ hb),h b hb⟩,t⟩)

theorem adjacentFails :
    let a : Entry := ⟨1,[1],true,.revoked,1⟩
    let b : Entry := ⟨2,[2],true,.empty,1⟩
    let c : Entry := ⟨3,[1],true,.ok,1⟩
    gate (advance [] a) b = true ∧ gate (advance [] b) c = true ∧
    emit [] [a,b,c] = [a,b] := by
  decide

/- A typed serial suffix. The version list represents provenance, not
   a hash or a numeric answer. Every attempted step is charged. -/
structure Token (α : Type) where
  value : α
  parents : List Nat
  deriving DecidableEq

structure Stage (α β : Type) where
  version : Nat
  run : α → Option β
  fee : Nat

inductive Chain : Type → Type → Type 1 where
  | done : Chain α α
  | step : Stage α β → Chain β γ → Chain α γ

structure Record (α : Type) where
  result : Option (Token α)
  fee : Nat
  seals : List (List Nat)
  deriving DecidableEq

variable {α β γ : Type}

def join {α β γ : Type} : Chain α β → Chain β γ → Chain α γ
  | .done, t => t
  | .step x s, t => .step x (join s t)

def replay {α β : Type} : Chain α β → Token α → Record β
  | .done, p => ⟨some p,0,[]⟩
  | .step x s, p =>
    let tag := x.version :: p.parents
    match x.run p.value with
    | none => ⟨none,x.fee,[tag]⟩
    | some y =>
      let r := replay s ⟨y,tag⟩
      ⟨r.result, x.fee + r.fee, tag :: r.seals⟩

theorem splice (s : Chain α β) (t : Chain β γ) (p : Token α) (q : Token β)
    (ok : (replay s p).result = some q) :
    replay (join s t) p =
      ⟨(replay t q).result, (replay s p).fee + (replay t q).fee,
        (replay s p).seals ++ (replay t q).seals⟩ := by
  induction s with
  | done =>
    simp [replay] at ok
    simp [join,replay,ok]
  | step x s ih =>
    cases h : x.run p.value with
    | none => simp [replay,h] at ok
    | some y =>
      simp only [replay,h] at ok
      simp only [join,replay,h,ih t ⟨y,x.version :: p.parents⟩ q ok]
      simp [Nat.add_assoc]

theorem downstreamInvalid (s : Chain α β) (p q : Token α)
    (diff : p.parents ≠ q.parents) :
    ∀ z ∈ (replay s p).seals.zip (replay s q).seals, z.1 ≠ z.2 := by
  induction s with
  | done => simp [replay]
  | step x s ih =>
    cases hp : x.run p.value <;> cases hq : x.run q.value <;>
      simp [replay,hp,hq,diff]
    rename_i u v
    intro a b hz
    exact ih ⟨u,x.version :: p.parents⟩ ⟨v,x.version :: q.parents⟩ (by simp [diff]) (a,b) hz

def resume [DecidableEq α] (s : Chain α β) (old fresh : Token α)
    (cached : Record β) : Record β × Nat :=
  if old = fresh then (cached,0)
  else
    let r := replay s fresh
    (r,r.fee)

theorem resumeExact [DecidableEq α] (s : Chain α β) (old fresh : Token α) :
    resume s old fresh (replay s old) =
    (replay s fresh, if old = fresh then 0 else (replay s fresh).fee) := by
  by_cases h : old = fresh <;> simp [resume,h]

theorem staleParent :
    let t : Chain Nat Bool := .step ⟨1,fun n => some (decide (n ≤ 100)),3⟩
      (.step ⟨2,fun b => if b then some true else none,5⟩ .done)
    let a : Token Nat := ⟨100,[0]⟩
    let b : Token Nat := ⟨100,[9]⟩
    let c : Token Nat := ⟨200,[10]⟩
    let cached := replay t a
    cached.result = some ⟨true,[2,1,0]⟩ ∧
    (resume t a b cached).1.result = some ⟨true,[2,1,9]⟩ ∧
    (resume t a b cached).2 = 8 ∧
    (resume t a c cached).1.result = none ∧
    (resume t a c cached).2 = 8 := by
  decide

/- One episode per primary visit. Re-entry starts a new charged episode.
   A blocked request incurs gate/audit work but no tool payment. -/
structure Episode where
  slot : Nat
  first : Entry
  cap : Nat
  retries : List Entry
  back : Option Entry
  audit : Nat
  rebuild : Nat

def calls (e : Episode) := e.first :: (e.retries ++ e.back.toList)

def units (e : Episode) := if e.first.status = .ok then 0 else 1
def permits (e : Episode) := e.cap * units e
def flags (e : Episode) := if e.back.isSome then 1 else 0

def budget (c t : Nat) (e : Episode) : Prop :=
  (e.first.status = .ok → e.retries = [] ∧ e.back = none) ∧
  e.retries.length ≤ e.cap ∧ (∀ x ∈ e.retries, x.paid ≤ c) ∧
  (∀ x ∈ e.back, x.paid ≤ t)

def sumOf {ι : Type} (f : ι → Nat) : List ι → Nat
  | [] => 0
  | r :: rs => f r + sumOf f rs

abbrev Scenario := Nat × List Episode
abbrev Table := List Scenario

def protectedRun (c t : Nat) (m : Table) : Prop :=
  ∀ r ∈ m, emit [] (r.2.flatMap calls) = r.2.flatMap calls ∧ ∀ e ∈ r.2, budget c t e

def retryBill (e : Episode) := sumOf Entry.paid e.retries
def backup (e : Episode) := (e.back.map Entry.paid).getD 0
def fixed (e : Episode) := e.first.paid + e.audit + e.rebuild
def total (e : Episode) := fixed e + retryBill e + backup e

-- Unnormalized integer frequency. A common positive denominator cancels.
def mass (m : Table) (f : Episode → Nat) :=
  sumOf (fun r : Scenario => r.1 * sumOf f r.2) m

private theorem sumMono {ι : Type} (f g : ι → Nat) (xs : List ι)
    (point : ∀ x ∈ xs, f x ≤ g x) : sumOf f xs ≤ sumOf g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (point x (by simp))
      (ih (fun e he => point _ (List.mem_cons_of_mem _ he)))

private theorem sumAdd {ι : Type} (f g : ι → Nat) (xs : List ι) :
    sumOf (fun x => f x + g x) xs = sumOf f xs + sumOf g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [sumOf,sumOf,sumOf,ih]; omega

private theorem sumScale {ι : Type} (c : Nat) (f : ι → Nat) (xs : List ι) :
    sumOf (fun x => c * f x) xs = c * sumOf f xs := by
  induction xs with
  | nil => simp [sumOf]
  | cons x xs ih => rw [sumOf,sumOf,ih,Nat.mul_add]

private theorem massAdd (m : Table) (f g : Episode → Nat) :
    mass m (fun e => f e + g e) = mass m f + mass m g := by
  unfold mass
  simp only [sumAdd,Nat.mul_add]

private theorem massBound (m : Table) (c : Nat) (f g : Episode → Nat)
    (h : ∀ r ∈ m, ∀ e ∈ r.2, f e ≤ c * g e) : mass m f ≤ c * mass m g := by
  unfold mass
  rw [← sumScale]
  apply sumMono
  intro r hr
  rw [Nat.mul_left_comm,← sumScale c g]
  exact Nat.mul_le_mul_left _ (sumMono _ _ _ (h r hr))

private theorem retryCap (xs : List Entry) (c : Nat) (h : ∀ x ∈ xs, x.paid ≤ c) :
    sumOf Entry.paid xs ≤ c * xs.length := by
  induction xs with
  | nil => simp [sumOf]
  | cons x xs ih =>
    rw [sumOf,List.length_cons,Nat.mul_succ,Nat.add_comm (c * xs.length)]
    exact Nat.add_le_add (h _ (by simp)) (ih (fun e he => h _ (List.mem_cons_of_mem _ he)))

private theorem countCap {e : Episode} {c t : Nat} (ok : budget c t e) :
    e.retries.length ≤ permits e := by
  unfold permits units
  split
  · rename_i h
    simp [(ok.1 h).1]
  · simpa using ok.2.1

theorem costAtVisits (m : Table) (c t : Nat) (ok : protectedRun c t m) :
    (∀ r ∈ m, (r.2.flatMap calls).Pairwise Apart) ∧
    mass m retryBill ≤ c * mass m permits ∧ mass m backup ≤ t * mass m flags := by
  refine ⟨fun r hr => ((allDispatched _ _).mp (ok r hr).1).2, ?_, ?_⟩
  · apply massBound
    intro r hr e he
    have h := (ok r hr).2 e he
    exact Nat.le_trans (retryCap _ c h.2.2.1) (Nat.mul_le_mul_left c (countCap h))
  · apply massBound
    intro r hr e he
    have h := ((ok r hr).2 e he).2.2.2
    cases hx : e.back with
    | none => simp [backup,flags,hx]
    | some x => simpa [backup,flags,hx] using h x (by simp [hx])

theorem localBudget (m : Table) (c t k : Nat) (ok : protectedRun c t m)
    (lim : ∀ r ∈ m, ∀ e ∈ r.2, e.cap ≤ k) :
    mass m retryBill ≤ c * (k * mass m units) :=
  Nat.le_trans (costAtVisits m c t ok).2.1 (Nat.mul_le_mul_left c
    (massBound m k permits units (fun r hr e he => Nat.mul_le_mul_right _ (lim r hr e he))))

theorem microBudget (m : Table) (c t d a : Nat) (ok : protectedRun c t m)
    (_den : 0 < d) (residual : d * mass m flags ≤ a * mass m units) :
    d * mass m total ≤ d * (mass m fixed + c * mass m permits) + t * (a * mass m units) := by
  obtain ⟨_,paid,back⟩ := costAtVisits m c t ok
  unfold total
  rw [massAdd,massAdd,Nat.mul_add]
  apply Nat.add_le_add
  · exact Nat.mul_le_mul_left d (Nat.add_le_add_left paid _)
  · apply Nat.le_trans (Nat.mul_le_mul_left d back)
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left t residual

def repaired [DecidableEq β] (t : Chain β γ) (old fresh : Token β)
    (cached : Record γ) (e : Episode) : Record γ × Episode :=
  let update := resume t old fresh cached
  (update.1,{e with rebuild := e.rebuild + update.2})

-- The old record must be from the very same continuation.
theorem chargedRepair [DecidableEq β] (s : Chain α β) (t : Chain β γ)
    (p : Token α) (old fresh : Token β) (e : Episode) (c v : Nat)
    (ok : (replay s p).result = some fresh) :
    let r := repaired t old fresh (replay t old) e
    r.1.result = (replay (join s t) p).result ∧
    calls r.2 = calls e ∧ (budget c v r.2 ↔ budget c v e) ∧
    total r.2 = total e + (if old = fresh then 0 else (replay t fresh).fee) := by
  simp only [repaired, resumeExact, splice s t p fresh ok]
  refine ⟨trivial,rfl,Iff.rfl,?_⟩
  simp only [total,fixed,retryBill,backup]
  omega

theorem reentryFailure :
    let e : Episode := ⟨42,⟨1,[1],true,.empty,2⟩,1,[⟨2,[2],true,.failed,10⟩],none,1,8⟩
    let m : Table := [(1,[e,e])]
    protectedRun 10 0 m ∧ mass m retryBill = 20 ∧ 10 * 1 < mass m retryBill ∧
    mass m permits = 2 ∧ mass m total = 42 := by
  refine ⟨?_,by decide⟩
  simp [protectedRun,budget]
  decide

private theorem sumConcat {ι : Type} (f : ι → Nat) (xs ys : List ι) :
    sumOf f (xs ++ ys) = sumOf f xs + sumOf f ys := by
  induction xs with
  | nil => simp [sumOf]
  | cons x xs ih => simp [sumOf,ih,Nat.add_assoc]

-- Account for failed as well as successful invocations and all revisits.
theorem fullBill (es : List Episode) :
    sumOf total es =
      sumOf Entry.paid (es.flatMap calls) + sumOf Episode.audit es + sumOf Episode.rebuild es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons,sumConcat,sumOf,ih,sumOf,sumOf]
    unfold calls total fixed retryBill backup
    rw [sumOf,sumConcat]
    cases h : e.back <;> simp only [Option.toList,Option.map,Option.getD,sumOf] <;> omega

def anyTrigger (es : List Episode) := if sumOf units es = 0 then 0 else 1
def triggerMass (m : Table) := sumOf (fun r : Scenario => r.1 * anyTrigger r.2) m

private theorem quiet {c t : Nat} (es : List Episode) (ok : ∀ e ∈ es, budget c t e)
    (noneSeen : sumOf units es = 0) : sumOf retryBill es = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [sumOf] at noneSeen
    have u : units e = 0 := by omega
    have empty : e.retries = [] := by
      have h := countCap (ok e (by simp))
      simpa [permits,u] using h
    rw [sumOf,ih (fun a ha => ok _ (List.mem_cons_of_mem e ha)) (by omega)]
    simp [retryBill,empty,sumOf]

theorem globalBudget (m : Table) (c t k : Nat) (ok : protectedRun c t m)
    (hard : ∀ r ∈ m, sumOf (fun e => e.retries.length) r.2 ≤ k) :
    mass m retryBill ≤ (c * k) * triggerMass m ∧ triggerMass m ≤ mass m units := by
  constructor
  · unfold triggerMass mass
    rw [← sumScale]
    apply sumMono
    intro r hr
    rw [Nat.mul_left_comm]
    apply Nat.mul_le_mul_left
    have op := (ok r hr).2
    unfold anyTrigger
    split
    · rename_i h
      simp [quiet r.2 op h]
    · rw [Nat.mul_one]
      apply Nat.le_trans _ (Nat.mul_le_mul_left c (hard r hr))
      rw [← sumScale]
      exact sumMono _ _ _ (fun e he => retryCap e.retries c (op e he).2.2.1)
  · apply sumMono
    intro r _
    apply Nat.mul_le_mul_left
    unfold anyTrigger
    split <;> omega

/- One homogeneous stage runs before the first fallback decision. -/
def whole (c t q : Rat) : Nat → Rat
  | 0 => 0
  | s+1 => c + q*t + (1-q)*whole c t q s

def geometric (q : Rat) : Nat → Rat
  | 0 => 0
  | s+1 => 1 + (1-q)*geometric q s

theorem noLatch (c t q : Rat) (s : Nat) :
    whole c t q s = (c + q*t) * geometric q s ∧
    q * geometric q s = 1 - (1-q)^s := by
  induction s with
  | zero => simp [whole,geometric]; decide +kernel
  | succ s ih =>
    rw [whole, geometric, ih.1, Rat.pow_succ]
    constructor
    · grind
    · have h := ih.2
      grind

theorem noTrigger (c t : Rat) (s : Nat) : whole c t 0 s = (s : Rat) * c := by
  induction s with
  | zero => simp [whole]
  | succ s ih =>
    rw [whole,ih]
    grind

theorem inversion (c t q : Rat) (s : Nat) (pos : 0 < q) :
    t < whole c t q s ↔ (1-q)^s * (c + q*t) < c := by
  have formula := noLatch c t q s
  rw [← Rat.mul_lt_mul_left pos,formula.1,← Rat.mul_assoc,Rat.mul_comm q (c+q*t),Rat.mul_assoc,formula.2]
  grind

end Repair78
