import Std

namespace DeltaWorklist

abbrev Pair := Nat × Nat

structure Edge where
  src : Nat
  dst : Nat
  permits : Nat → Bool

structure Ticket where
  src : Nat
  dst : Nat
  mark : Nat
  deriving DecidableEq, Repr

def Ticket.source (t : Ticket) : Pair := (t.src,t.mark)
def Ticket.target (t : Ticket) : Pair := (t.dst,t.mark)

def onEdge (e : Edge) : List Nat → List Ticket
  | [] => []
  | m :: ms =>
    if e.permits m then ⟨e.src,e.dst,m⟩ :: onEdge e ms else onEdge e ms

def makeTickets (marks : List Nat) : List Edge → List Ticket
  | [] => []
  | e :: es => onEdge e marks ++ makeTickets marks es

theorem onEdge_mem (e : Edge) (marks : List Nat) (t : Ticket) :
    t ∈ onEdge e marks ↔
      t.src = e.src ∧ t.dst = e.dst ∧ t.mark ∈ marks ∧ e.permits t.mark = true := by
  induction marks with
  | nil => simp [onEdge]
  | cons m ms ih =>
    cases hp : e.permits m with
    | false =>
      simp only [onEdge, hp, Bool.false_eq_true, if_false, ih, List.mem_cons]
      constructor
      · rintro ⟨h1,h2,h3,h4⟩
        exact ⟨h1,h2,Or.inr h3,h4⟩
      · rintro ⟨h1,h2,h3,h4⟩
        rcases h3 with heq | hmem
        · rw [heq,hp] at h4
          contradiction
        · exact ⟨h1,h2,hmem,h4⟩
    | true =>
      simp only [onEdge, hp, if_true, List.mem_cons, ih]
      constructor
      · intro h
        rcases h with he | ⟨h1,h2,h3,h4⟩
        · subst t
          exact ⟨rfl,rfl,Or.inl rfl,hp⟩
        · exact ⟨h1,h2,Or.inr h3,h4⟩
      · rintro ⟨h1,h2,h3,h4⟩
        rcases h3 with heq | hmem
        · left
          cases t
          simp_all
        · exact Or.inr ⟨h1,h2,hmem,h4⟩

theorem makeTickets_mem (marks : List Nat) (edges : List Edge) (t : Ticket) :
    t ∈ makeTickets marks edges ↔
      ∃ e ∈ edges, t.src = e.src ∧ t.dst = e.dst ∧
        t.mark ∈ marks ∧ e.permits t.mark = true := by
  induction edges with
  | nil => simp [makeTickets]
  | cons e es ih =>
    simp only [makeTickets,List.mem_append,onEdge_mem,ih,List.mem_cons]
    constructor
    · intro h
      rcases h with he | ⟨f,hf,hh⟩
      · exact ⟨e,Or.inl rfl,he⟩
      · exact ⟨f,Or.inr hf,hh⟩
    · rintro ⟨f,hf,hh⟩
      rcases hf with h | h
      · subst f
        exact Or.inl hh
      · exact Or.inr ⟨f,h,hh⟩

theorem onEdge_length (e : Edge) (marks : List Nat) :
    (onEdge e marks).length ≤ marks.length := by
  induction marks with
  | nil => simp [onEdge]
  | cons m ms ih =>
    cases hp : e.permits m <;> simp [onEdge,hp] <;> omega

theorem makeTickets_length (marks : List Nat) (edges : List Edge) :
    (makeTickets marks edges).length ≤ marks.length * edges.length := by
  induction edges with
  | nil => simp [makeTickets]
  | cons e es ih =>
    have hb := onEdge_length e marks
    simp only [makeTickets,List.length_append,List.length_cons,Nat.mul_succ]
    omega

def outgoing (p : Pair) (xs : List Ticket) :=
  xs.filter (fun t => decide (t.source = p))
def remaining (p : Pair) (xs : List Ticket) :=
  xs.filter (fun t => decide (t.source ≠ p))
def sends (p : Pair) (xs : List Ticket) :=
  (outgoing p xs).map Ticket.target

theorem outgoing_mem (p : Pair) (xs : List Ticket) (t : Ticket) :
    t ∈ outgoing p xs ↔ t ∈ xs ∧ t.source = p := by
  simp [outgoing]

theorem remaining_mem (p : Pair) (xs : List Ticket) (t : Ticket) :
    t ∈ remaining p xs ↔ t ∈ xs ∧ t.source ≠ p := by
  simp [remaining]

theorem sends_mem (p : Pair) (xs : List Ticket) (q : Pair) :
    q ∈ sends p xs ↔ ∃ t ∈ xs, t.source = p ∧ t.target = q := by
  simp [sends,outgoing_mem]
  constructor
  · rintro ⟨t,⟨h1,h2⟩,h3⟩
    exact ⟨t,h1,h2,h3⟩
  · rintro ⟨t,h1,h2,h3⟩
    exact ⟨t,⟨h1,h2⟩,h3⟩

theorem partition_count (p : Pair) (xs : List Ticket) :
    (sends p xs).length + (remaining p xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    simp only [sends,List.length_map] at ih ⊢
    by_cases h : t.source = p
    · simp [outgoing,remaining,h] at ih ⊢
      omega
    · simp [outgoing,remaining,h] at ih ⊢
      omega

inductive Reach (seeds : List Pair) (tickets : List Ticket) : Pair → Prop
  | seed {p} : p ∈ seeds → Reach seeds tickets p
  | forward {t} : t ∈ tickets → Reach seeds tickets t.source →
      Reach seeds tickets t.target

inductive PermittedPath (marks : List Nat) (edges : List Edge) (seeds : List Pair) : Pair → Prop
  | seed {p} : p ∈ seeds → PermittedPath marks edges seeds p
  | forward {e m} : e ∈ edges → m ∈ marks → e.permits m = true →
      PermittedPath marks edges seeds (e.src,m) →
      PermittedPath marks edges seeds (e.dst,m)

theorem reach_iff_permitted (marks : List Nat) (edges : List Edge) (seeds : List Pair) (p : Pair) :
    Reach seeds (makeTickets marks edges) p ↔ PermittedPath marks edges seeds p := by
  constructor
  · intro hr
    induction hr with
    | seed h => exact PermittedPath.seed h
    | @forward t ht _ ih =>
      rcases (makeTickets_mem marks edges t).mp ht with ⟨e,he,hs,hd,hm,hp⟩
      have hpath : PermittedPath marks edges seeds (e.src,t.mark) := by
        simpa [Ticket.source,hs] using ih
      simpa [Ticket.target,hd] using PermittedPath.forward he hm hp hpath
  · intro hr
    induction hr with
    | seed h => exact Reach.seed h
    | @forward e m he hm hp _ ih =>
      have ht : (⟨e.src,e.dst,m⟩ : Ticket) ∈ makeTickets marks edges :=
        (makeTickets_mem marks edges _).mpr ⟨e,he,rfl,rfl,hm,hp⟩
      exact Reach.forward ht ih

structure State where
  todo : List Pair
  seen : List Pair
  reserve : List Ticket
  deriving Repr

def initial (seeds : List Pair) (tickets : List Ticket) : State :=
  ⟨seeds, [], tickets⟩

def advance (s : State) (p : Pair) (rest : List Pair) : State :=
  if p ∈ s.seen then ⟨rest,s.seen,s.reserve⟩
  else ⟨rest ++ sends p s.reserve,p :: s.seen,remaining p s.reserve⟩

def measure (s : State) : Nat := s.todo.length + s.reserve.length

def covered (s : State) (p : Pair) : Prop := p ∈ s.seen ∨ p ∈ s.todo

inductive Step : State → State → Prop
  | pick (s : State) (p : Pair) (pre post : List Pair)
      (h : s.todo = pre ++ p :: post) : Step s (advance s p (pre ++ post))

theorem pop_mem (s : State) (p q : Pair) (pre post : List Pair)
    (h : s.todo = pre ++ p :: post) :
    q ∈ s.todo ↔ q = p ∨ q ∈ pre ++ post := by
  rw [h]
  simp only [List.mem_append,List.mem_cons]
  constructor
  · rintro (hh | hh | hh)
    · exact Or.inr (Or.inl hh)
    · exact Or.inl hh
    · exact Or.inr (Or.inr hh)
  · rintro (hh | hh | hh)
    · exact Or.inr (Or.inl hh)
    · exact Or.inl hh
    · exact Or.inr (Or.inr hh)

theorem step_measure {s t : State} (h : Step s t) : measure s = measure t + 1 := by
  cases h with
  | pick p pre post he =>
    have hs : s.todo.length = (pre ++ post).length + 1 := by
      rw [he]
      simp
      omega
    simp only [List.length_append] at hs
    have hp := partition_count p s.reserve
    by_cases hv : p ∈ s.seen
    · simp [advance,hv,measure]
      omega
    · simp [advance,hv,measure]
      omega

structure Inv (seeds : List Pair) (tickets : List Ticket) (s : State) : Prop where
  sound : ∀ p, covered s p → Reach seeds tickets p
  reserve_exact : ∀ t, t ∈ s.reserve ↔ t ∈ tickets ∧ t.source ∉ s.seen
  seed_covered : ∀ p, p ∈ seeds → covered s p
  transfer_covered : ∀ t ∈ tickets, t.source ∈ s.seen → covered s t.target
  seen_unique : s.seen.Nodup

theorem initial_inv (seeds : List Pair) (tickets : List Ticket) :
    Inv seeds tickets (initial seeds tickets) := by
  constructor
  · intro p h
    have hp : p ∈ seeds := by simpa [covered,initial] using h
    exact Reach.seed hp
  · intro t
    simp [initial]
  · intro p h
    simpa [covered,initial] using h
  · intro t _ h
    simp [initial] at h
  · simp [initial]

theorem advance_preserves_covered (s : State) (p q : Pair) (pre post : List Pair)
    (h : s.todo = pre ++ p :: post) (hc : covered s q) :
    covered (advance s p (pre ++ post)) q := by
  rcases hc with hs | ht
  · by_cases hv : p ∈ s.seen
    · simp [advance,hv,covered,hs]
    · simp [advance,hv,covered,hs]
  · rcases (pop_mem s p q pre post h).mp ht with he | hm
    · subst q
      by_cases hv : p ∈ s.seen <;> simp [advance,hv,covered]
    · by_cases hv : p ∈ s.seen
      · simp only [advance,hv,if_true,covered]
        exact Or.inr hm
      · simp only [advance,hv,if_false,covered]
        exact Or.inr (List.mem_append.mpr (Or.inl hm))

theorem advance_inv (seeds : List Pair) (tickets : List Ticket)
    (s : State) (p : Pair) (pre post : List Pair)
    (h : s.todo = pre ++ p :: post) (hi : Inv seeds tickets s) :
    Inv seeds tickets (advance s p (pre ++ post)) := by
  have hp : p ∈ s.todo := (pop_mem s p p pre post h).mpr (Or.inl rfl)
  have hr : Reach seeds tickets p := hi.sound p (Or.inr hp)
  have hrest : ∀ q, q ∈ pre ++ post → q ∈ s.todo :=
    fun q hq => (pop_mem s p q pre post h).mpr (Or.inr hq)
  have preserve : ∀ q, covered s q → covered (advance s p (pre ++ post)) q :=
    fun q hq => advance_preserves_covered s p q pre post h hq
  by_cases hv : p ∈ s.seen
  · constructor
    · intro q hq
      simp only [advance,hv,if_true,covered] at hq
      rcases hq with hq | hq
      · exact hi.sound q (Or.inl hq)
      · exact hi.sound q (Or.inr (hrest q hq))
    · intro t
      simpa [advance,hv] using hi.reserve_exact t
    · intro q hq
      exact preserve q (hi.seed_covered q hq)
    · intro t ht hs
      have hs' : t.source ∈ s.seen := by simpa [advance,hv] using hs
      exact preserve _ (hi.transfer_covered t ht hs')
    · simpa [advance,hv] using hi.seen_unique
  · constructor
    · intro q hq
      simp only [advance,hv,if_false,covered,List.mem_cons,List.mem_append] at hq
      rcases hq with (he | hs) | (ht | hsend)
      · subst q
        exact hr
      · exact hi.sound q (Or.inl hs)
      · exact hi.sound q (Or.inr (hrest q (List.mem_append.mpr ht)))
      · rcases (sends_mem p s.reserve q).mp hsend with ⟨t,ht,hs,he⟩
        subst q
        have ht0 := ((hi.reserve_exact t).mp ht).1
        apply Reach.forward ht0
        simpa [hs] using hr
    · intro t
      simp only [advance,hv,if_false,remaining_mem,hi.reserve_exact,List.mem_cons]
      constructor
      · rintro ⟨⟨ht,hnot⟩,hn⟩
        refine ⟨ht,?_⟩
        intro hh
        rcases hh with hh | hh
        · exact hn hh
        · exact hnot hh
      · rintro ⟨ht,hn⟩
        exact ⟨⟨ht,fun hh => hn (Or.inr hh)⟩,fun hh => hn (Or.inl hh)⟩
    · intro q hq
      exact preserve q (hi.seed_covered q hq)
    · intro t ht hs
      have hs' : t.source = p ∨ t.source ∈ s.seen := by
        simpa [advance,hv] using hs
      rcases hs' with he | hs'
      · have hn : t.source ∉ s.seen := by simpa [he] using hv
        have ht' := (hi.reserve_exact t).mpr ⟨ht,hn⟩
        have hsend : t.target ∈ sends p s.reserve :=
          (sends_mem p s.reserve _).mpr ⟨t,ht',he,rfl⟩
        simp [advance,hv,covered,hsend]
      · exact preserve _ (hi.transfer_covered t ht hs')
    · simp [advance,hv,hi.seen_unique]

theorem step_inv {seeds : List Pair} {tickets : List Ticket} {s t : State}
    (h : Step s t) (hi : Inv seeds tickets s) :
    Inv seeds tickets t := by
  cases h with
  | pick p pre post he => exact advance_inv seeds tickets s p pre post he hi

inductive Trace : Nat → State → State → Prop
  | refl (s : State) : Trace 0 s s
  | next {n s t u} : Step s t → Trace n t u → Trace (n+1) s u

theorem trace_measure {n s t} (h : Trace n s t) : measure s = n + measure t := by
  induction h with
  | refl s => simp
  | next hs ht ih =>
    have h1 := step_measure hs
    omega

theorem trace_inv {seeds tickets n s t} (h : Trace n s t)
    (hi : Inv seeds tickets s) : Inv seeds tickets t := by
  induction h with
  | refl s => exact hi
  | next hs ht ih => exact ih (step_inv hs hi)

theorem terminal_exact {seeds tickets s} (hi : Inv seeds tickets s) (he : s.todo = [])
    (p : Pair) : p ∈ s.seen ↔ Reach seeds tickets p := by
  constructor
  · exact fun h => hi.sound p (Or.inl h)
  · intro hr
    induction hr with
    | seed hh =>
      have h1 := hi.seed_covered _ hh
      simpa [covered,he] using h1
    | forward ht _ ih =>
      have h1 := hi.transfer_covered _ ht ih
      simpa [covered,he] using h1

theorem terminal_order_independent {seeds tickets n m s t}
    (ha : Trace n (initial seeds tickets) s) (hb : Trace m (initial seeds tickets) t)
    (hs : s.todo = []) (ht : t.todo = []) :
    ∀ p, p ∈ s.seen ↔ p ∈ t.seen := by
  intro p
  rw [terminal_exact (trace_inv ha (initial_inv seeds tickets)) hs p,
      terminal_exact (trace_inv hb (initial_inv seeds tickets)) ht p]

theorem all_orders_pop_bound (marks : List Nat) (edges : List Edge)
    (seeds : List Pair) {n : Nat} {s : State}
    (h : Trace n (initial seeds (makeTickets marks edges)) s) :
    n ≤ seeds.length + marks.length * edges.length := by
  have hm := trace_measure h
  have hb := makeTickets_length marks edges
  simp [measure,initial] at hm
  omega

def run : Nat → State → State × Nat
  | 0,s => (s,0)
  | n+1,s =>
    match s.todo with
    | [] => (s,0)
    | p :: rest =>
      let r := run n (advance s p rest)
      (r.1,r.2+1)

theorem run_trace (fuel : Nat) (s : State) :
    Trace (run fuel s).2 s (run fuel s).1 := by
  induction fuel generalizing s with
  | zero => exact Trace.refl s
  | succ n ih =>
    cases he : s.todo with
    | nil => simpa [run,he] using Trace.refl s
    | cons p rest =>
      have hstep : Step s (advance s p rest) := by
        simpa using Step.pick s p [] rest (by simpa using he)
      simpa [run,he] using Trace.next hstep (ih (advance s p rest))

theorem run_done (fuel : Nat) (s : State) (h : measure s ≤ fuel) :
    (run fuel s).1.todo = [] := by
  induction fuel generalizing s with
  | zero =>
    have hl : s.todo.length = 0 := by
      unfold measure at h
      omega
    have he : s.todo = [] := by simpa using hl
    simpa [run] using he
  | succ n ih =>
    cases he : s.todo with
    | nil => simp [run,he]
    | cons p rest =>
      have hstep : Step s (advance s p rest) := by
        simpa using Step.pick s p [] rest (by simpa using he)
      have hm := step_measure hstep
      have h' : measure (advance s p rest) ≤ n := by omega
      simpa [run,he] using ih (advance s p rest) h'

def solve (marks : List Nat) (edges : List Edge) (seeds : List Pair) : State × Nat :=
  let s := initial seeds (makeTickets marks edges)
  run (measure s) s

theorem solve_done (marks : List Nat) (edges : List Edge) (seeds : List Pair) :
    (solve marks edges seeds).1.todo = [] := by
  unfold solve
  exact run_done _ _ (Nat.le_refl _)

theorem solve_exact (marks : List Nat) (edges : List Edge) (seeds : List Pair) (p : Pair) :
    p ∈ (solve marks edges seeds).1.seen ↔ PermittedPath marks edges seeds p := by
  let s := initial seeds (makeTickets marks edges)
  have hi := initial_inv seeds (makeTickets marks edges)
  have hrun := run_trace (measure s) s
  have hv := trace_inv hrun hi
  have he := run_done (measure s) s (Nat.le_refl _)
  exact (terminal_exact hv he p).trans (reach_iff_permitted marks edges seeds p)

theorem solve_pop_bound (marks : List Nat) (edges : List Edge) (seeds : List Pair) :
    (solve marks edges seeds).2 ≤ seeds.length + marks.length * edges.length := by
  unfold solve
  exact all_orders_pop_bound marks edges seeds (run_trace _ _)

theorem solve_seen_unique (marks : List Nat) (edges : List Edge) (seeds : List Pair) :
    (solve marks edges seeds).1.seen.Nodup := by
  let s := initial seeds (makeTickets marks edges)
  exact (trace_inv (run_trace (measure s) s) (initial_inv seeds (makeTickets marks edges))).seen_unique

-- Finite least-closure characterization and order independence.
def Closed (seeds : List Pair) (tickets : List Ticket) (P : Pair → Prop) : Prop :=
  (∀ p ∈ seeds, P p) ∧ (∀ t ∈ tickets, P t.source → P t.target)

theorem reach_least {seeds tickets P} (h : Closed seeds tickets P) {p : Pair}
    (hr : Reach seeds tickets p) : P p := by
  induction hr with
  | seed hs => exact h.1 _ hs
  | forward ht _ ih => exact h.2 _ ht ih

theorem solve_least {marks edges seeds P} (h : Closed seeds (makeTickets marks edges) P)
    {p : Pair} (hp : p ∈ (solve marks edges seeds).1.seen) : P p := by
  exact reach_least h ((reach_iff_permitted marks edges seeds p).mpr ((solve_exact marks edges seeds p).mp hp))

-- Unprocessed tickets cannot be repeatedly charged; even an arbitrary finite
-- sequence of pop choices strictly reduces the finite queue-plus-reserve potential.
theorem no_trace_above_bound (marks : List Nat) (edges : List Edge)
    (seeds : List Pair) (n : Nat) (h : seeds.length + marks.length * edges.length < n) :
    ¬ ∃ s, Trace n (initial seeds (makeTickets marks edges)) s := by
  rintro ⟨s,hs⟩
  have hb := all_orders_pop_bound marks edges seeds hs
  omega

-- Ring + self-loop and duplicate seeds. Only mark 0 allowed on edge 0->1;
-- mark 1 follows edge 1->0 only, so the two labels cannot be collapsed.
def ringEdges : List Edge :=
  [⟨0,0,fun _ => true⟩,⟨0,1,fun m => m == 0⟩,⟨1,0,fun m => m == 0⟩]
def ringSeeds : List Pair := [(0,0),(0,0),(0,1)]

theorem ring_self_duplicate_pop : (solve [0,1] ringEdges ringSeeds).2 = 7 := by decide
theorem ring_keeps_both_labels :
    (0,0) ∈ (solve [0,1] ringEdges ringSeeds).1.seen ∧
    (0,1) ∈ (solve [0,1] ringEdges ringSeeds).1.seen ∧
    (1,0) ∈ (solve [0,1] ringEdges ringSeeds).1.seen ∧
    (1,1) ∉ (solve [0,1] ringEdges ringSeeds).1.seen := by decide

-- A deliberately wrong node-only implementation, used solely as a counterexample.
def nodeOnlyAdvance (s : State) (p : Pair) (rest : List Pair) : State :=
  if p.1 ∈ s.seen.map Prod.fst then ⟨rest,s.seen,s.reserve⟩
  else ⟨rest ++ sends p s.reserve,p :: s.seen,remaining p s.reserve⟩

def nodeOnlyRun : Nat → State → State
  | 0,s => s
  | n+1,s =>
    match s.todo with
    | [] => s
    | p::rest => nodeOnlyRun n (nodeOnlyAdvance s p rest)

def missedEdge : List Edge := [⟨0,1,fun m => m == 1⟩]
def missedSeeds : List Pair := [(0,0),(0,1)]

theorem node_only_loses_mark :
    (1,1) ∈ (solve [0,1] missedEdge missedSeeds).1.seen ∧
    (1,1) ∉ (nodeOnlyRun 4 (initial missedSeeds (makeTickets [0,1] missedEdge))).seen := by decide

end DeltaWorklist
