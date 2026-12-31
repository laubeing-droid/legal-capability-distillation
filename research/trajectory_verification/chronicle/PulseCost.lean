import EpochProof
import PathCharge

namespace PulseCost
open PulseRun LawfulTree RiskValue
open SeriesWatch (Source Domain Note)

structure Task where
  job : LiveChoice.Job
  environment : Domain
  start : Source
  feed : Frontier17.World → List Pulse
  cap : Nat

-- feeds are fixed externally. scan itself receives neither the hidden
-- world nor an instruction for how to answer a query.
def attempt (h : Task) (w : Frontier17.World) (p : Plan) :=
  scan h.environment h.job.c.terms h.start p [] (h.feed w)

def outside (h : Task) (r : Report) :=
  (TimedLog.replay h.environment h.start r.events).1

def inside (h : Task) (r : Report) (i : Nat) :=
  let j := h.job
  (TimedLog.replay j.d j.s (TimedLog.frames j.c j.a r.times (i,r.log))).1

-- Additional retained records. One permission header per processed
-- pulse, all entries of its three tables, a header per minted ticket,
-- plus the ordered visits and the exact tree used in the seal.
def nodes : Watch19.Tree → Nat
  | .leaf r => 1 + r.deadlines.length
  | .test _ _ y n => 1 + nodes y + nodes n

def ticketSize (u : Ticket) :=
  1 + u.token.frame.log.length + u.token.frame.value.deadlines.length + nodes u.token.rule.body

def keep (x : Row) :=
  1 + x.1.permit.facts.length + x.1.permit.slots.length + x.1.orders.length +
    (x.2.map ticketSize).getD 0

-- One validation reservation for each previous ticket at each later
-- pulse, even on a short-circuited refusal. Not the number of CPU reads.
def reserve (n : Nat) : List Row → Nat
  | [] => 0
  | (_,u)::xs => n + reserve (n + u.toList.length) xs

def laterUses : List Row → Nat
  | [] => 0
  | (_,u)::xs => u.toList.length * xs.length + laterUses xs

theorem attribution (n : Nat) (xs : List Row) :
    reserve n xs = n * xs.length + laterUses xs := by
  induction xs generalizing n with
  | nil => simp [reserve,laterUses]
  | cons y xs ih =>
    obtain ⟨x,u⟩ := y
    rw [reserve,ih,laterUses,List.length_cons,Nat.mul_succ,Nat.add_mul]
    omega

theorem concatenate (n : Nat) (xs ys : List Row) :
    reserve n (xs ++ ys) =
      reserve n xs + reserve (n + (EpochProof.tickets xs).length) ys := by
  induction xs generalizing n with
  | nil => simp [reserve,EpochProof.tickets]
  | cons y xs ih =>
    obtain ⟨x,u⟩ := y
    rw [List.cons_append,reserve,reserve,ih]
    cases u <;> simp [EpochProof.tickets,Nat.add_assoc,Nat.add_comm]

def material (r : Report) := Repair78.sumOf keep r.rows + reserve 0 r.rows
def extra (h : Task) (r : Report) := PathCharge.overhead (outside h r) + material r
def intake (h : Task) (r : Report) :=
  bill h.job.c.terms.fee r.log + extra h r

-- No route or internal command log charged on observation failure.
-- On issuance this is the conditional cost of completing that route.
def cost (h : Task) (w : Frontier17.World) (r : Report) :=
  match r.exit with
  | .issue i => PathCharge.charge h.job.c w (i,r.log) (inside h r i) + extra h r
  | _ => intake h r

theorem rejected (h : Task) (w : Frontier17.World) (r : Report)
    (no : ∀ i, r.exit ≠ .issue i) :
    cost h w r = intake h r ∧
    bill h.job.c.terms.fee r.log + r.events.length * (1 + h.environment.ids.length)
      + material r ≤ cost h w r := by
  have e : cost h w r = intake h r := by
    unfold cost
    cases a : r.exit with
    | issue i => exact False.elim (no i a)
    | _ => rfl
  refine ⟨e,?_⟩
  rw [e,intake,extra,← Nat.add_assoc]
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (PathCharge.recorded h.environment (SeriesWatch.openAt _ h.start) r.events) _) _

theorem invoice (h : Task) (w : Frontier17.World) (r : Report) (i : Nat)
    (e : r.exit = .issue i) :
    cost h w r = PathCharge.ledger (h.job.c.route i w)
      (bill h.job.c.terms.fee r.log) (inside h r i) +
      (Repair78.sumOf PathCharge.work (outside h r) +
        Repair78.sumOf PathCharge.evidence (outside h r) +
        (Repair78.sumOf keep r.rows + laterUses r.rows)) := by
  simp only [cost,e,PathCharge.expanded,extra,PathCharge.columns,material,attribution,
    Nat.zero_mul,Nat.zero_add]

theorem minimum (h : Task) (w : Frontier17.World) (r : Report) (i : Nat)
    (e : r.exit = .issue i) (audit : JointScope.Audit h.job r.times w (i,r.log)) :
    Choice20.charge (h.job.c.route i w) + bill h.job.c.terms.fee r.log +
    (r.log.length + 1) * (1 + h.job.d.ids.length) +
      (r.events.length * (1 + h.environment.ids.length) + material r) ≤ cost h w r := by
  simp only [cost,e,extra]
  exact Nat.add_le_add (PathCharge.auditedFloor _ _ _ _ audit)
    (Nat.add_le_add_right (PathCharge.recorded _ (SeriesWatch.openAt _ _) _) _)

-- A terminated attempt can be replayed on its consumed prefix alone.
-- Replacing the unseen suffix cannot alter even its rejection bill.
theorem fixed (h : Task) (w : Frontier17.World) (p : Plan)
    (endNow : (attempt h w p).exit ≠ .short) :
    let r := attempt h w p
    ∀ tail, let v := scan h.environment h.job.c.terms h.start p [] (r.used ++ tail)
      v = r ∧ cost h w v = cost h w r := by
  intro r tail
  have e := (EpochProof.causal h.environment h.job.c.terms h.start p [] (h.feed w)).2 endNow tail
  exact ⟨e,congrArg (cost h w) e⟩

end PulseCost
