import EventTrack
import CurrentRead

namespace PulseRun
open LawfulTree CurrentRead
open SeriesWatch (Source Domain Input fullStep)

-- A trusted event feed may advance between two opportunities to act.
-- The decision tree never receives the tail, group, or scenario index.
structure Pulse where
  event : Input
  permit : Permit
  orders : List Nat
  turn : Bool

structure Ticket where
  token : Token
  issued : Nat
  expiry : Nat
  deriving DecidableEq

def Ticket.entry (a : Ticket) := (a.token.slot, a.token.bit)
def post (d : Domain) (s : Source) (x : Pulse) := (fullStep d s x.event).1

def fresh (d : Domain) (t : Source) (x : Pulse) (a : Ticket) :=
  decide (a.issued ≤ x.event.time ∧ x.event.time ≤ a.expiry) &&
    decide (view d t x.permit x.event.time a.token.slot = some a.token)

def Mint (d : Domain) (t : Source) (x : Pulse) (a : Ticket) :=
  x.turn = true ∧ a.issued = x.event.time ∧ a.expiry = x.permit.last ∧
  view d t x.permit x.event.time a.token.slot = some a.token

theorem current (d : Domain) (s : Source) (x : Pulse) (a : Ticket)
    (ok : fresh d s x a = true) :
    a.issued ≤ x.event.time ∧ x.event.time ≤ a.expiry ∧
    a.token.epoch = x.permit.epoch ∧ a.token.clock = x.permit.clock ∧
    x.event.time ≤ x.permit.last ∧ a.token.slot ∈ d.ids ∧
    a.token.slot ∈ x.permit.slots ∧ s.rules a.token.slot = some a.token.rule ∧
    a.token.frame = ReadSupport.record s.facts a.token.rule.body ∧
    a.token.frame.value.verdict ≤ 1 ∧
    ∀ k ∈ ReadSupport.keys a.token.frame, k ∈ x.permit.facts := by
  simp only [fresh,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1,ok.1.2,(valid ok.2).2⟩

theorem issued (d : Domain) (s : Source) (x : Pulse) (a : Ticket)
    (h : Mint d s x a) : fresh d s x a = true := by
  obtain ⟨_,i,e,v⟩ := h
  simp only [fresh,i,e,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨Nat.le_refl _,(valid v).2.2.2.1⟩,v⟩

inductive Exit where
  | short | stale | blocked | issue (i : Nat)
  deriving DecidableEq

abbrev Row := Pulse × Option Ticket
structure Report where
  exit : Exit
  rows : List Row

def Report.used (r : Report) := r.rows.map Prod.fst
def Report.reads (r : Report) := r.rows.filterMap Prod.snd
def Report.log (r : Report) := r.reads.map Ticket.entry
def Report.times (r : Report) :=
  (r.used.filter Pulse.turn).map fun x => x.event.time
def Report.events (r : Report) := r.used.map Pulse.event

def put (x : Pulse) (a : Option Ticket) (r : Report) : Report :=
  ⟨r.exit,(x,a)::r.rows⟩

def halt (x : Pulse) (v : Exit) : Report := ⟨v,[(x,none)]⟩

-- Check the original expiry AND the current permission, including on
-- ticks with no new question. Retain the frame even on a refusal.
def scan (d : Domain) (b : Terms) (s : Source) (p : Plan)
    (bag : List Ticket) : List Pulse → Report
  | [] => ⟨.short,[]⟩
  | x::xs =>
    let t := post d s x
    if x.event.time < s.floor ∨ EventTrack.clear d s x.event = false ∨ bag.all (fresh d t x) = false then halt x .stale
    else if x.turn then
      match p with
      | .finish i =>
        if i ∈ b.ids ∧ i ∈ x.orders ∧ x.event.time ≤ x.permit.last then halt x (.issue i)
        else halt x .blocked
      | .ask k y z =>
        if k ∈ b.grant ∧ k ∈ b.up then
          match view d t x.permit x.event.time k with
          | none => halt x .blocked
          | some a =>
            let u : Ticket := ⟨a,x.event.time,x.permit.last⟩
            put x (some u) (scan d b t (if a.bit then y else z) (u::bag) xs)
        else halt x .blocked
    else put x none (scan d b t p bag xs)

def Good (d : Domain) (s : Source) (bag : List Ticket) : List Row → Prop
  | [] => True
  | (x,r)::xs =>
    s.floor ≤ x.event.time ∧ EventTrack.Authorized d s x.event ∧
    (∀ u ∈ bag, fresh d (post d s x) x u = true) ∧
    (∀ u ∈ r.toList, Mint d (post d s x) x u) ∧
    Good d (post d s x) (r.toList ++ bag) xs

def Authorized (b : Terms) (i : Nat) (r : Report) :=
  ∃ pre x, r.rows = pre ++ [(x,none)] ∧ x.turn = true ∧ i ∈ b.ids ∧
    i ∈ x.orders ∧ x.event.time ≤ x.permit.last

def Faithful (p : Plan) (i : Nat) (r : Report) :=
  ∀ w : Frontier17.World, (∀ e ∈ r.log, w e.1 = e.2) → run w p = (i,r.log)

def Sound (d : Domain) (b : Terms) (s : Source) (p : Plan) (bag : List Ticket)
    (i : Nat) (r : Report) :=
  Good d s bag r.rows ∧ Authorized b i r ∧ Faithful p i r ∧
    r.times.length = r.log.length + 1

private theorem later (b : Terms) (i : Nat) (r : Report) (x : Pulse)
    (u : Option Ticket) (h : Authorized b i r) : Authorized b i (put x u r) := by
  obtain ⟨pre,z,e,a⟩ := h
  exact ⟨(x,u)::pre,z,by simp only [put,e,List.cons_append],a⟩

theorem checked (d : Domain) (b : Terms) (s : Source) (p : Plan)
    (bag : List Ticket) (xs : List Pulse) (i : Nat)
    (endOk : (scan d b s p bag xs).exit = .issue i) :
    Sound d b s p bag i (scan d b s p bag xs) := by
  induction xs generalizing s p bag with
  | nil => contradiction
  | cons x xs ih =>
    have h : ¬(x.event.time < s.floor ∨ EventTrack.clear d s x.event = false ∨ bag.all (fresh d (post d s x) x) = false) := by
      intro bad
      simp only [scan,if_pos bad] at endOk
      contradiction
    have time := Nat.le_of_not_gt (fun e => h (.inl e))
    have event : EventTrack.Authorized d s x.event := by
      apply (EventTrack.clearance _ _ _).mp
      cases e : EventTrack.clear d s x.event with
      | false => exact False.elim (h (.inr (.inl e)))
      | true => rfl
    have yes : bag.all (fresh d (post d s x) x) = true := by
      cases e : bag.all (fresh d (post d s x) x) with
      | false => exact False.elim (h (.inr (.inr e)))
      | true => rfl
    have live := List.all_eq_true.mp yes
    simp only [scan,if_neg h] at endOk ⊢
    split at endOk
    · rename_i turn
      rw [if_pos turn]
      cases p with
      | finish j =>
        simp only at endOk ⊢
        split at endOk
        · rename_i ok
          rw [if_pos ok]
          cases endOk
          exact ⟨⟨time,event,live,by simp,trivial⟩,⟨[],x,rfl,turn,ok⟩,
            fun _ _ => rfl, by simp [Report.times,Report.used,Report.log,Report.reads,halt,turn]⟩
        · contradiction
      | ask k y z =>
        simp only at endOk ⊢
        split at endOk
        · rename_i key
          rw [if_pos key]
          split at endOk
          · contradiction
          · rename_i a e
            let u : Ticket := ⟨a,x.event.time,x.permit.last⟩
            let q := if a.bit then y else z
            let r := scan d b (post d s x) q (u::bag) xs
            obtain ⟨g,w,f,l⟩ := ih (post d s x) q (u::bag) endOk
            have slot := (valid e).1
            have minted : Mint d (post d s x) x u := by
              refine ⟨turn,rfl,rfl,?_⟩
              simpa only [u,slot] using e
            change Sound _ _ _ _ _ _ (put x (some u) r)
            refine ⟨⟨time,event,live,by simpa using minted,g⟩,later _ _ _ _ _ w,?_,?_⟩
            · intro v obs
              have log : (put x (some u) r).log = (k,a.bit)::r.log := by
                simp [put,Report.log,Report.reads,u,Ticket.entry,slot]
              rw [log] at obs ⊢
              obtain ⟨bit,tail⟩ := List.forall_mem_cons.mp obs
              change v k = a.bit at bit
              have aa : run v (if a.bit then y else z) = (i,r.log) := f v tail
              rw [run,bit,← apply_ite (run v),aa]
            · change r.times.length = r.log.length + 1 at l
              simp [put,Report.times,Report.used,Report.log,Report.reads,turn] at l ⊢
              omega
        · contradiction
    · rename_i skip
      rw [if_neg skip]
      obtain ⟨g,w,f,l⟩ := ih (post d s x) p bag endOk
      refine ⟨⟨time,event,live,by simp,g⟩,later _ _ _ _ _ w,f,?_⟩
      simp [put,Report.times,Report.used,Report.log,Report.reads,skip] at l ⊢
      exact l

end PulseRun
