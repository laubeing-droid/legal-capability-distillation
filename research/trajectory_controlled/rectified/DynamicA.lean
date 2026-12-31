import WitnessA

namespace DynamicA

-- Read-only evidence windows [first, stop). No production API is asserted here.
structure Job where
  document : Nat
  scope : Panel.Stamp
  first : Nat
  stop : Nat
  ceiling : Nat
  deriving DecidableEq

structure Cap where
  tool : Nat
  epoch : Nat
  document : Nat
  scope : Panel.Stamp
  low : Nat
  high : Nat
  limit : Nat
  deriving DecidableEq

structure View where
  offered : List Cap
  granted : List Nat
  deriving DecidableEq

structure Request where
  cap : Cap
  serial : Nat
  start : Nat
  count : Nat
  deriving DecidableEq

inductive Payload where
  | pages (ids : List Nat)
  | retry (ceiling : Nat)
  deriving DecidableEq

structure Answer where
  echo : Request
  body : Payload
  deriving DecidableEq

abbrev Past := List Answer

structure Cursor where
  pos : Nat
  limit : Nat
  failuresLeft : Nat
  blocked : List Nat
  past : Past
  deriving DecidableEq

-- The environment is functional on the actual prior events and the exact request.
-- A missing receive authorisation is distinct from an authenticated negative business reply.
structure Host where
  view : Past → View
  commit : Past → Request → View
  reply : Past → Request → Option Answer
  receive : Past → Request → View

abbrev Advice := Cursor → List Nat

def allowed (v : View) (c : Cap) : Bool :=
  decide (c ∈ v.offered ∧ c.tool ∈ v.granted)

def fits (q : Job) (s : Cursor) (v : View) (c : Cap) : Bool :=
  decide (c.tool ∈ v.granted ∧ c.tool ∉ s.blocked ∧
    c.document = q.document ∧ c.scope = q.scope ∧
    q.first ≤ s.pos ∧ c.low ≤ s.pos ∧ s.pos < c.high ∧ 0 < c.limit ∧
    s.pos < q.stop ∧ 0 < q.ceiling ∧ 0 < s.limit)

def rank (v : View) (a : List Nat) : List Cap :=
  (v.offered.filter fun c => decide (c.tool ∈ a)) ++ v.offered

def select (q : Job) (s : Cursor) (v : View) (a : List Nat) : Option Cap :=
  (rank v a).find? (fits q s v)

theorem found {q : Job} {s : Cursor} {v : View} {a : List Nat} {c : Cap}
    (e : select q s v a = some c) :
    c ∈ v.offered ∧ fits q s v c = true := by
  have m := List.mem_of_find?_eq_some e
  refine ⟨?_,List.find?_some e⟩
  rcases List.mem_append.mp m with h | h
  · exact (List.mem_filter.mp h).1
  · exact h

theorem noTool (q : Job) (s : Cursor) (v : View) (a : List Nat) :
    select q s v a = none ↔ ∀ c ∈ v.offered, fits q s v c ≠ true := by
  constructor
  · intro h c m
    exact List.find?_eq_none.mp h c (List.mem_append.mpr (.inr m))
  · intro h
    cases e : select q s v a with
    | none => rfl
    | some c =>
      have u := found e
      exact False.elim (h c u.1 u.2)

def amount (q : Job) (s : Cursor) (c : Cap) :=
  min (q.stop - s.pos) (min (c.high - s.pos) (min c.limit (min s.limit q.ceiling)))

def bind (q : Job) (s : Cursor) (c : Cap) : Request :=
  ⟨c,s.past.length,s.pos,amount q s c⟩

-- No solution may trade document scope or either cap for a larger window.
def Legal (q : Job) (s : Cursor) (v : View) (u : Request) : Prop :=
  allowed v u.cap = true ∧ u.cap.tool ∉ s.blocked ∧ u.cap.scope = q.scope ∧
  u.cap.document = q.document ∧ u.serial = s.past.length ∧ u.start = s.pos ∧
  q.first ≤ u.start ∧ u.cap.low ≤ u.start ∧ 0 < u.count ∧ u.start + u.count ≤ q.stop ∧
  u.start + u.count ≤ u.cap.high ∧ u.count ≤ u.cap.limit ∧
  u.count ≤ s.limit ∧ u.count ≤ q.ceiling

theorem constrained {q : Job} {s : Cursor} {v : View} {a : List Nat} {c : Cap}
    (h : select q s v a = some c) : Legal q s v (bind q s c) := by
  obtain ⟨m,f⟩ := found h
  simp only [fits,decide_eq_true_eq] at f
  obtain ⟨g,b,d,k,lo,l,hi,cp,endp,lim,sz⟩ := f
  refine ⟨by simp [allowed,bind,m,g],b,k,d,rfl,rfl,lo,l,?_⟩
  simp only [bind,amount]
  omega

theorem maximal {q : Job} {s : Cursor} {v : View} {u : Request}
    (h : Legal q s v u) : u.count ≤ amount q s u.cap := by
  unfold Legal at h
  unfold amount
  omega

def beginAt (q : Job) (k : Nat) : Cursor := ⟨q.first,q.ceiling,k,[],[]⟩

-- The projected state is derived from the issued request and checked reply, never a supplied cursor.
def accept (s : Cursor) (r : Answer) : Cursor :=
  match r.body with
  | .pages _ => {s with pos := s.pos + r.echo.count, past := r::s.past}
  | .retry cap =>
    {s with
      limit := min cap s.limit
      failuresLeft := s.failuresLeft - 1
      blocked := r.echo.cap.tool :: s.blocked, past := r::s.past}

def useful (s : Cursor) (u : Request) : Payload → Bool
  | .pages ids => decide (ids = List.range' s.pos u.count)
  | .retry cap => decide (0 < cap ∧ 0 < s.failuresLeft)

def budget (q : Job) (s : Cursor) := q.stop - s.pos + s.failuresLeft

theorem advances {q : Job} {s : Cursor} {v : View} {r : Answer}
    (law : Legal q s v r.echo) (ok : useful s r.echo r.body = true) :
    budget q (accept s r) < budget q s ∧
    s.pos ≤ (accept s r).pos ∧ (accept s r).pos ≤ q.stop ∧
    (accept s r).past.length = s.past.length + 1 := by
  unfold Legal at law
  cases e : r.body <;>
    simp only [accept,e,useful,decide_eq_true_eq,budget,List.length_cons,and_true] at ok ⊢ <;> omega

theorem quarantine {s : Cursor} {r : Answer} {k : Nat} (h : r.body = .retry k) :
    (accept s r).pos = s.pos ∧ (accept s r).limit = min k s.limit ∧
    ∀ (q : Job) (v : View) (a : List Nat) (c : Cap),
      select q (accept s r) v a = some c → c.tool ≠ r.echo.cap.tool := by
  simp only [accept,h,true_and]
  intro q v a c d
  have e := (found d).2
  simp only [fits,decide_eq_true_eq] at e
  exact fun eq => e.2.1 (List.mem_cons.mpr (.inl eq))

inductive Reason where
  | complete | fuel | unavailable
  | revoked (request : Request)
  | lost (request : Request)
  | quarantined (request : Request) (reply : Answer)
  deriving DecidableEq

inductive Trail where
  | halt (reason : Reason)
  | seen (reply : Answer) (rest : Trail)
  deriving DecidableEq

def Trail.finish : Trail → Reason
  | .halt e => e
  | .seen _ t => t.finish

def Trail.pieces : Trail → List Nat
  | .halt _ => []
  | .seen r t =>
    match r.body with
    | .pages ids => ids ++ t.pieces
    | .retry _ => t.pieces

def Trail.calls : Trail → Nat
  | .halt (.lost _) | .halt (.quarantined ..) => 1
  | .halt _ => 0
  | .seen _ t => 1 + t.calls

variable (q : Job) (w : Host) (adv : Advice)

-- Only read the response after atomic authorisation on the same capability and epoch.
def poll (s : Cursor) : Except Reason Answer :=
  match select q s (w.view s.past) (adv s) with
  | none => .error .unavailable
  | some c =>
    let u := bind q s c
    if allowed (w.commit s.past u) c then
      match w.reply s.past u with
      | none => .error (.lost u)
      | some r =>
        if allowed (w.receive s.past u) c && decide (r.echo = u) && useful s u r.body then
          .ok r
        else .error (.quarantined u r)
    else .error (.revoked u)

def run : Nat → Cursor → Trail
  | 0,s => .halt (if s.pos = q.stop then .complete else .fuel)
  | n+1,s =>
    if s.pos = q.stop then .halt .complete else
    match poll q w adv s with
    | .error reason => .halt reason
    | .ok r => .seen r (run n (accept s r))

theorem polled {s : Cursor} {r : Answer} (h : poll q w adv s = .ok r) :
    Legal q s (w.view s.past) r.echo ∧
    allowed (w.commit s.past r.echo) r.echo.cap = true ∧
    w.reply s.past r.echo = some r ∧ allowed (w.receive s.past r.echo) r.echo.cap = true ∧
    useful s r.echo r.body = true := by
  unfold poll at h
  split at h
  · contradiction
  · rename_i c pick
    dsimp only at h
    split at h
    · rename_i on
      split at h
      · contradiction
      · rename_i a io
        split at h
        · rename_i good
          have e : a = r := Except.ok.inj h
          subst a
          simp only [Bool.and_eq_true,decide_eq_true_eq] at good
          rw [good.1.2]
          exact ⟨constrained pick,on,io,good.1.1,good.2⟩
        · contradiction
    · contradiction

theorem canonical {s : Cursor} {r : Answer} (h : poll q w adv s = .ok r) :
    r.echo = bind q s r.echo.cap := by
  unfold poll at h
  split at h
  · contradiction
  · dsimp only at h
    split at h
    · split at h
      · contradiction
      · split at h
        · rename_i good
          cases h
          simp only [Bool.and_eq_true,decide_eq_true_eq] at good
          rw [good.1.2]
          rfl
        · contradiction
    · contradiction

theorem bounded (n : Nat) (s : Cursor) : (run q w adv n s).calls ≤ n := by
  induction n generalizing s with
  | zero => rw [run]; split <;> exact Nat.le_refl _
  | succ n ih =>
    rw [run]
    split
    · exact Nat.zero_le _
    split
    · rename_i reason _
      cases reason <;> simp [Trail.calls]
    · rw [Trail.calls,Nat.add_comm]; exact Nat.succ_le_succ (ih _)

theorem segments (s : Cursor) (c : Cap) (v : View)
    (law : Legal q s v (bind q s c)) :
    List.range' s.pos (bind q s c).count ++
      List.range' (s.pos + (bind q s c).count) (q.stop - (s.pos + (bind q s c).count)) =
      List.range' s.pos (q.stop - s.pos) := by
  rw [List.range'_append_1]
  unfold Legal at law
  simp only [bind] at law ⊢
  congr 1
  omega

-- Completion is checked against the independent interval, never the model's verdict.
theorem coverage (n : Nat) (s : Cursor)
    (ok : (run q w adv n s).finish = .complete) :
    (run q w adv n s).pieces = List.range' s.pos (q.stop - s.pos) := by
  induction n generalizing s with
  | zero =>
    rw [run] at ok ⊢
    split at ok
    · rename_i e
      simp [e,Trail.pieces]
    · contradiction
  | succ n ih =>
    rw [run] at ok ⊢
    by_cases g : s.pos = q.stop
    · simp [g,Trail.pieces]
    rw [if_neg g] at ok ⊢
    cases e : poll q w adv s with
    | error why =>
      rw [e] at ok
      change why = .complete at ok
      subst why
      unfold poll at e
      split at e
      · cases e
      · dsimp only at e
        split at e
        · split at e
          · cases e
          · split at e <;> cases e
        · cases e
    | ok r =>
      rw [e] at ok
      have tail := ih (accept s r) ok
      have hit := polled q w adv e
      have law := hit.1
      have good := hit.2.2.2.2
      unfold Legal at law
      simp only [Trail.pieces]
      cases b : r.body with
      | retry k => simpa only [accept,b] using tail
      | pages ids =>
        simp only [b,useful,decide_eq_true_eq] at good
        simp only [accept,b] at tail ⊢
        rw [good,tail,List.range'_append_1]
        congr 1
        omega

-- All prefixes obtainable from legal observations, not just the single favoured run.
inductive Reach (q : Job) (w : Host) (start : Cursor) : Cursor → Prop where
  | root : Reach q w start start
  | extend {s r} : Reach q w start s →
      Legal q s (w.view s.past) r.echo → r.echo = bind q s r.echo.cap →
      allowed (w.commit s.past r.echo) r.echo.cap = true →
      w.reply s.past r.echo = some r → allowed (w.receive s.past r.echo) r.echo.cap = true →
      useful s r.echo r.body = true → Reach q w start (accept s r)

structure Service (start : Cursor) : Prop where
  discover : ∀ s, Reach q w start s → s.pos < q.stop →
    ∃ c ∈ (w.view s.past).offered, fits q s (w.view s.past) c = true
  available : ∀ s, Reach q w start s → s.pos < q.stop →
    ∀ c ∈ (w.view s.past).offered, fits q s (w.view s.past) c = true →
    let u := bind q s c
    allowed (w.commit s.past u) c = true ∧
    ∃ r, w.reply s.past u = some r ∧ allowed (w.receive s.past u) c = true ∧
      r.echo = u ∧ useful s u r.body = true

theorem nextExists {start : Cursor} (live : Service q w start)
    {s : Cursor} (reach : Reach q w start s) (lt : s.pos < q.stop) :
    ∃ r, poll q w adv s = .ok r := by
  unfold poll
  cases e : select q s (w.view s.past) (adv s) with
  | none =>
    obtain ⟨c,m,h⟩ := live.discover s reach lt
    exact False.elim ((noTool _ _ _ _).mp e c m h)
  | some c =>
    obtain ⟨m,h⟩ := found e
    obtain ⟨on,r,io,now,eq,b⟩ := live.available s reach lt c m h
    exact ⟨r,by simp [on,io,now,eq,b]⟩

theorem progress {start : Cursor} (live : Service q w start)
    (n : Nat) (s : Cursor) (reach : Reach q w start s)
    (stop : s.pos ≤ q.stop) (fuel : budget q s ≤ n) :
    (run q w adv n s).finish = .complete := by
  induction n generalizing s with
  | zero =>
    unfold budget at fuel
    have eq : s.pos = q.stop := by omega
    simp [run,eq,Trail.finish]
  | succ n ih =>
    rw [run]
    by_cases done : s.pos = q.stop
    · rw [if_pos done]; rfl
    obtain ⟨r,e⟩ := nextExists q w adv live reach (by omega)
    have checked := polled q w adv e
    have step := advances checked.1 checked.2.2.2.2
    rw [if_neg done,e]
    have eq := canonical q w adv e
    exact ih (accept s r) (.extend reach checked.1 eq checked.2.1 checked.2.2.1
      checked.2.2.2.1 checked.2.2.2.2) step.2.2.1 (by omega)

def audit : Nat → Cursor → Trail → Bool
  | 0,s,.halt e => decide (e = if s.pos = q.stop then .complete else .fuel)
  | 0,_,.seen .. => false
  | _+1,s,.halt e =>
    if s.pos = q.stop then decide (e = .complete)
    else match poll q w adv s with
    | .error a => decide (e = a)
    | .ok _ => false
  | n+1,s,.seen r tail =>
    if s.pos = q.stop then false
    else match poll q w adv s with
    | .error _ => false
    | .ok a => decide (r = a) && audit n (accept s a) tail

theorem exact (n : Nat) (s : Cursor) (t : Trail) :
    audit q w adv n s t = true ↔ t = run q w adv n s := by
  induction n generalizing s t with
  | zero => cases t <;> simp [audit,run]
  | succ n ih =>
    by_cases h : s.pos = q.stop
    · cases t <;> simp [audit,run,h]
    · cases e : poll q w adv s <;> cases t <;> simp [audit,run,h,e,ih]

theorem samePrefix (v : Host) (s : Cursor)
    (view : w.view s.past = v.view s.past)
    (commit : ∀ u, w.commit s.past u = v.commit s.past u) :
    let prepare := fun (h : Host) =>
      ((select q s (h.view s.past) (adv s)).map (bind q s)).filter
        fun u => allowed (h.commit s.past u) u.cap
    prepare w = prepare v := by
  simp only [view,commit]

end DynamicA
