import PulseRun

namespace EpochProof
open PulseRun LawfulTree
open SeriesWatch (Source Domain)
open CurrentRead (view)

def Cut (xs : List Pulse) (r : Report) (go : List Pulse → Report) :=
  (∃ tail, xs = r.used ++ tail ∧ (r.exit = .short → tail = [])) ∧
    (r.exit ≠ .short → ∀ more, go (r.used ++ more) = r)

private theorem stopped (x : Pulse) (xs : List Pulse) (v : Exit) (ne : v ≠ .short)
    (g : List Pulse → Report) (h : ∀ ys, g (x::ys) = halt x v) :
    Cut (x::xs) (halt x v) g := by
  exact ⟨⟨xs,rfl,fun b => False.elim (ne b)⟩,fun _ ys => h _⟩

private theorem step (x : Pulse) (xs : List Pulse) (u : Option Ticket)
    (r : Report) (g f : List Pulse → Report)
    (h : ∀ ys, g (x::ys) = put x u (f ys))
    (ih : Cut xs r f) : Cut (x::xs) (put x u r) g := by
  obtain ⟨⟨zs,e,b⟩,a⟩ := ih
  refine ⟨⟨zs,congrArg (x :: ·) e,b⟩,?_⟩
  intro ne more
  change g (x :: (r.used ++ more)) = _
  rw [h,a ne]

-- In particular, a completed refusal cannot be repaired by appending
-- a future re-grant. A short input is explicitly distinct.
theorem causal (d : Domain) (b : Terms) (s : Source) (p : Plan)
    (bag : List Ticket) (xs : List Pulse) :
    Cut xs (scan d b s p bag xs) (scan d b s p bag) := by
  induction xs generalizing s p bag with
  | nil => exact ⟨⟨[],rfl,fun _ => rfl⟩,fun bad => False.elim (bad rfl)⟩
  | cons x xs ih =>
    simp only [scan]
    split
    · rename_i bad
      exact stopped _ _ _ (by decide) _ (fun ys => by simp only [scan,if_pos bad])
    · rename_i ok
      split
      · rename_i turn
        cases p with
        | finish i =>
          simp only
          split
          · rename_i yes
            exact stopped _ _ _ (by simp) _ (fun ys => by simp only [scan,if_neg ok]; simp [turn,yes])
          · rename_i no
            exact stopped _ _ _ (by decide) _ (fun ys => by simp only [scan,if_neg ok]; simp [turn,no])
        | ask k y z =>
          simp only
          split
          · rename_i key
            split
            · rename_i bad
              exact stopped _ _ _ (by decide) _ (fun ys => by simp only [scan,if_neg ok]; simp [turn,key,bad])
            · rename_i a eq
              exact step _ _ _ _ _ _ (fun ys => by simp only [scan,if_neg ok]; simp [turn,key,eq]) (ih _ _ _)
          · rename_i no
            exact stopped _ _ _ (by decide) _ (fun ys => by simp only [scan,if_neg ok]; simp [turn,no])
      · rename_i skip
        exact step _ _ _ _ _ _ (fun ys => by simp only [scan,if_neg ok]; simp [skip]) (ih _ _ _)

def events (rs : List Row) := rs.map (fun z => z.1.event)
def tickets (rs : List Row) := rs.filterMap Prod.snd
def after (d : Domain) (s : Source) (rs : List Row) :=
  ((EventTrack.states d s (events rs)).getLast?.getD s)

theorem actual (d : Domain) (s : Source) (rs : List Row) :
    after d s rs = (TimedLog.replay d s (events rs)).2.base :=
  EventTrack.finalState _ _ _

theorem advance (d : Domain) (s : Source) (x : Pulse) (u : Option Ticket) (rs : List Row) :
    after d s ((x,u)::rs) = after d (post d s x) rs := by
  simp only [after,events,List.map_cons,EventTrack.states,List.getLast?_cons,post]
  cases EventTrack.states d (SeriesWatch.fullStep d s x.event).1 (List.map (fun z => z.1.event) rs)
    <;> rfl

-- Discharge all old obligations against the actual state AFTER each
-- intervening input, including turns on which the plan did not ask.
theorem crossing (d : Domain) (s : Source) (bag : List Ticket)
    (pre tail : List Row) (x : Pulse) (u : Option Ticket)
    (ok : Good d s bag (pre ++ (x,u)::tail)) :
    let before := after d s pre
    let now := post d before x
    before.floor ≤ x.event.time ∧ EventTrack.Authorized d before x.event ∧
    (∀ a ∈ tickets pre ++ bag, fresh d now x a = true) ∧
    (∀ a ∈ u.toList, Mint d now x a) := by
  induction pre generalizing s bag with
  | nil =>
    obtain ⟨a,b,c,e,_⟩ := ok
    exact ⟨a,b,c,e⟩
  | cons z pre ih =>
    obtain ⟨y,v⟩ := z
    rw [List.cons_append,Good] at ok
    obtain ⟨a,b,c,e⟩ := ih _ _ ok.2.2.2.2
    simp only [advance]
    refine ⟨a,b,?_,e⟩
    intro m h
    apply c
    cases v <;> simp [tickets] at h ⊢ <;> grind

def AtEvery (d : Domain) (s : Source) (rs : List Row) :=
  ∀ pre x u tail, rs = pre ++ (x,u)::tail →
    let before := (TimedLog.replay d s (events pre)).2.base
    let now := (TimedLog.replay d s (events (pre ++ [(x,u)]))).2.base
    before.floor ≤ x.event.time ∧ EventTrack.Authorized d before x.event ∧
    (∀ a ∈ tickets (pre ++ [(x,u)]), fresh d now x a = true) ∧
    (∀ a ∈ u.toList, Mint d now x a)

private theorem extend (d : Domain) (s : Source) (pre : List Row) (x : Pulse) (u : Option Ticket) :
    after d s (pre ++ [(x,u)]) = post d (after d s pre) x := by
  induction pre generalizing s with
  | nil => rfl
  | cons z pre ih =>
    obtain ⟨y,v⟩ := z
    rw [List.cons_append,advance,advance,ih]

theorem every (d : Domain) (s : Source) (rs : List Row) (h : Good d s [] rs) :
    AtEvery d s rs := by
  intro pre x u tail eq
  subst rs
  obtain ⟨a,b,c,e⟩ := crossing _ _ _ _ _ _ _ h
  simp only [← actual,extend]
  refine ⟨a,b,?_,e⟩
  intro t m
  simp only [List.append_nil] at c
  simp only [tickets,List.filterMap_append,List.mem_append] at m
  rcases m with l|r
  · exact c _ l
  · apply issued
    apply e
    cases u with
    | none => simp at r
    | some q => simpa using r

-- The fallback only completes the mathematical world on hidden keys.
-- Every consumed answer is still supported at the exact dispatch point.
def complete (d : Domain) (s : Source) (x : Pulse)
    (other : Frontier17.World) : Frontier17.World :=
  fun k => match view d s x.permit x.event.time k with
    | some u => u.bit
    | none => other k

def Endorse (d : Domain) (s : Source) (p : Plan) (r : Report) (i : Nat) :=
  let now := (TimedLog.replay d s r.events).2.base
  ∃ pre x, r.rows = pre ++ [(x,none)] ∧
    (∀ a ∈ r.reads, fresh d now x a = true) ∧
    ∀ other, run (complete d now x other) p = (i,r.log)

theorem coherent (d : Domain) (b : Terms) (s : Source) (p : Plan) (r : Report)
    (i : Nat) (ok : Sound d b s p [] i r) : Endorse d s p r i := by
  obtain ⟨good,⟨pre,x,e,_⟩,path,_⟩ := ok
  have last := every _ _ _ good pre x none [] e
  have valid (a) (m : a ∈ r.reads) :
      fresh d (TimedLog.replay d s r.events).2.base x a = true := by
    change a ∈ tickets r.rows at m
    have frames : r.events = events r.rows := by simp [Report.events,Report.used,events,Function.comp_def]
    rw [frames]
    rw [e] at m ⊢
    exact last.2.2.1 a m
  refine ⟨pre,x,e,valid,?_⟩
  intro other
  apply path
  intro z m
  obtain ⟨a,h,rfl⟩ := List.mem_map.mp m
  have v := valid a h
  simp only [fresh,Bool.and_eq_true,decide_eq_true_eq] at v
  simp only [Ticket.entry,complete,v.2]

-- If a transition ever invalidated a read, agreement at a later
-- endpoint does not suffice. This also covers a quiet intermediate tick.
theorem broken (d : Domain) (b : Terms) (s : Source) (p : Plan) (xs : List Pulse)
    (pre tail : List Row) (x : Pulse) (u : Option Ticket) (a : Ticket)
    (path : (scan d b s p [] xs).rows = pre ++ (x,u)::tail) (old : a ∈ tickets pre)
    (bad : fresh d (TimedLog.replay d s (events (pre ++ [(x,u)]))).2.base x a = false) :
    ∀ i, (scan d b s p [] xs).exit ≠ .issue i := by
  intro i e
  have good := (checked d b s p [] xs i e).1
  have live := (every d s _ good pre x u tail path).2.2.1 a
  have ok := live (by simp only [tickets,List.filterMap_append,List.mem_append]; exact Or.inl old)
  rw [bad] at ok
  contradiction

end EpochProof
