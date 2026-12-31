import TemporalClosure

namespace CarryProof
open PulseRun LawfulTree EpochProof
open SeriesWatch (Domain Source)

def rest : Plan → List Ticket → Plan
  | p, [] => p
  | .finish i, _::_ => .finish i
  | .ask _ y z, a::us => rest (if a.token.bit then y else z) us

-- Reconstruct all three pieces of state. The environment is the actual
-- incremental replay; the carried tickets are in reverse issuance order.
def join (d : Domain) (b : Terms) (s : Source) (p : Plan)
    (bag : List Ticket) (r : Report) (ys : List Pulse) : Report :=
  if r.exit = .short then
    let src := (TimedLog.replay d s (events r.rows)).2.base
    let v := scan d b src (rest p r.reads) (r.reads.reverse ++ bag) ys
    ⟨v.exit,r.rows ++ v.rows⟩
  else r

private theorem blocked (d : Domain) (b : Terms) (s : Source) (p : Plan)
    (bag : List Ticket) (x : Pulse) (e : Exit) (h : e ≠ .short) (ys : List Pulse) :
    join d b s p bag (halt x e) ys = halt x e := by
  simp only [join,halt,if_neg h]

private theorem quiet (d : Domain) (b : Terms) (s : Source) (p : Plan)
    (bag : List Ticket) (x : Pulse) (r : Report) (ys : List Pulse) :
    join d b s p bag (put x none r) ys =
      put x none (join d b (post d s x) p bag r ys) := by
  by_cases e : r.exit = .short <;>
    simp [join,put,Report.reads,e,← actual,advance]

private theorem asked (d : Domain) (b : Terms) (s : Source) (y z : Plan) (k : Nat)
    (bag : List Ticket) (x : Pulse) (a : Ticket) (r : Report) (ys : List Pulse) :
    join d b s (.ask k y z) bag (put x (some a) r) ys =
      put x (some a) (join d b (post d s x) (if a.token.bit then y else z) (a::bag) r ys) := by
  by_cases e : r.exit = .short <;>
    simp [join,put,Report.reads,e,← actual,advance,rest,List.append_assoc]

theorem resume (d : Domain) (b : Terms) (s : Source) (p : Plan)
    (bag : List Ticket) (xs ys : List Pulse) :
    scan d b s p bag (xs ++ ys) = join d b s p bag (scan d b s p bag xs) ys := by
  induction xs generalizing s p bag with
  | nil =>
    simp only [List.nil_append,scan,join,if_true,← actual]
    rfl
  | cons x xs ih =>
    simp only [List.cons_append,scan]
    split
    · exact (blocked _ _ _ _ _ _ _ (by decide) _).symm
    · split
      · cases p with
        | finish i =>
          simp only
          split
          · exact (blocked _ _ _ _ _ _ _ (by simp) _).symm
          · exact (blocked _ _ _ _ _ _ _ (by decide) _).symm
        | ask k y z =>
          simp only
          split
          · split
            · exact (blocked _ _ _ _ _ _ _ (by decide) _).symm
            · rw [ih,asked]
          · exact (blocked _ _ _ _ _ _ _ (by decide) _).symm
      · rw [ih,quiet]

theorem monotoneRows (d : Domain) (b : Terms) (s : Source) (p : Plan)
    (bag : List Ticket) (xs ys : List Pulse) :
    ∃ tail, (scan d b s p bag (xs ++ ys)).rows = (scan d b s p bag xs).rows ++ tail := by
  rw [resume,join]
  split
  · exact ⟨_,rfl⟩
  · exact ⟨[],by simp⟩

-- A restarted audit checks all original dependencies, including the
-- period before the checkpoint. No empty-ticket reset is allowed.
theorem connected (t : SeriesChoice.Trial) (n : Nat) (p : Plan)
    (win : p ∈ SeriesChoice.choose t n) (ws : List Frontier17.World)
    (m : ws ∈ RiskValue.groups t.task.job.c) (w) (a : w ∈ ws)
    (xs ys : List Pulse) (split : t.task.feed w = xs ++ ys) :
    let h := t.task
    let d := h.environment
    let s := h.start
    let b := h.job.c.terms
    let r := join d b s p [] (scan d b s p [] xs) ys
    r = PulseCost.attempt t.task w p ∧ TemporalClosure.Continuity t w p r ∧
      TemporalClosure.Accounts t w p r := by
  have x := ((TemporalClosure.joint t n p win).2.2.2 ws m).2.2.2.2 w a
  dsimp only
  rw [← resume,← split]
  exact ⟨rfl,x.1,x.2.2.2.2.2.2.2.2.2.2.2.2⟩

end CarryProof
