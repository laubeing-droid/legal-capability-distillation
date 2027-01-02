import Std
import CustodyWindows

namespace Route4Custody533
open CustodyWindows

structure TaggedEdge where
  id : Nat
  edge : Edge

structure Slip where
  tagged : TaggedEdge
  prior : Nat
  depart : Nat
  arrived : Nat

def slip (e : TaggedEdge) (t : Nat) : Slip :=
  ⟨e,t,max t e.edge.early,e.edge.next t⟩

structure Witness where
  arrived : Nat
  steps : List Slip

def arrival (w : Option Witness) : Option Nat := w.map Witness.arrived

structure Bill where
  edgeReads : Nat
  appendedCells : Nat
  choices : Nat
  deriving Repr

def Bill.plus (a b : Bill) : Bill := ⟨a.edgeReads+b.edgeReads,a.appendedCells+b.appendedCells,a.choices+b.choices⟩
def zeroBill : Bill := ⟨0,0,0⟩

structure Search where
  result : Option Witness
  bill : Bill

def pick : Option Witness → Option Witness → Option Witness
  | none,b => b
  | some a,none => some a
  | some a,some b => if a.arrived ≤ b.arrived then some a else some b

theorem pick_arrival (a b : Option Witness) : arrival (pick a b) = omin (arrival a) (arrival b) := by
  cases a <;> cases b <;> simp [pick,arrival,omin]
  split <;> simp

theorem pick_member (a b : Option Witness) (w : Witness) (h : pick a b = some w) :
    a = some w ∨ b = some w := by
  cases a <;> cases b <;> simp [pick] at h ⊢
  all_goals first | assumption | (split at h <;> simp_all)

theorem equal_arrival_keeps_first (a b : Witness) (h : a.arrived = b.arrived) :
    pick (some a) (some b) = some a := by simp [pick,h]

def combined (a b : Search) : Search :=
  ⟨pick a.result b.result,(a.bill.plus b.bill).plus ⟨0,0,1⟩⟩

theorem combined_charge (a b : Search) :
    (combined a b).bill.edgeReads = a.bill.edgeReads+b.bill.edgeReads ∧
    (combined a b).bill.appendedCells = a.bill.appendedCells+b.bill.appendedCells ∧
    (combined a b).bill.choices = a.bill.choices+b.bill.choices+1 := by simp [combined,Bill.plus]

def cand (prev : Nat → Search) (v : Nat) (e : TaggedEdge) : Search :=
  if e.edge.dst = v then
    let p := prev e.edge.src
    match p.result with
    | none => ⟨none,p.bill.plus ⟨1,0,0⟩⟩
    | some w =>
      if e.edge.canB w.arrived = true then
        ⟨some ⟨e.edge.next w.arrived,w.steps++[slip e w.arrived]⟩,
         p.bill.plus ⟨1,w.steps.length+1,0⟩⟩
      else ⟨none,p.bill.plus ⟨1,0,0⟩⟩
  else ⟨none,⟨1,0,0⟩⟩

theorem cand_arrival (prev : Nat → Search) (v : Nat) (e : TaggedEdge) :
    arrival (cand prev v e).result = edgeCand (fun x => arrival (prev x).result) v e.edge := by
  unfold cand edgeCand
  split
  · rename_i hd
    cases h : (prev e.edge.src).result <;> simp [arrival,h]
    split <;> rfl
  · rfl

theorem candidate_charge (prev : Nat → Search) (v : Nat) (e : TaggedEdge) (w : Witness)
    (hd : e.edge.dst = v) (h : (prev e.edge.src).result = some w) (hc : e.edge.canB w.arrived = true) :
    (cand prev v e).bill.edgeReads = (prev e.edge.src).bill.edgeReads+1 ∧
    (cand prev v e).bill.appendedCells = (prev e.edge.src).bill.appendedCells+w.steps.length+1 := by
  simp [cand,hd,h,hc,Bill.plus,Nat.add_assoc]

def via (es : List TaggedEdge) (prev : Nat → Search) (v : Nat) : Search :=
  match es with
  | [] => ⟨none,zeroBill⟩
  | e::rest => combined (cand prev v e) (via rest prev v)

theorem via_arrival (es : List TaggedEdge) (prev : Nat → Search) (v : Nat) :
    arrival (via es prev v).result =
      viaEdges (es.map TaggedEdge.edge) (fun x => arrival (prev x).result) v := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [via,combined,viaEdges,pick_arrival,cand_arrival,ih]

def roundW (es : List TaggedEdge) (s t0 : Nat) : Nat → Nat → Search
  | 0,v => ⟨if v = s then some ⟨t0,[]⟩ else none,zeroBill⟩
  | k+1,v => combined (roundW es s t0 k v) (via es (roundW es s t0 k) v)

theorem roundW_arrival (es : List TaggedEdge) (s t0 k v : Nat) :
    arrival (roundW es s t0 k v).result = round (es.map TaggedEdge.edge) s t0 k v := by
  induction k generalizing v with
  | zero => simp [roundW,round,arrival]
  | succ k ih =>
    rw [roundW,round_succ,combined,pick_arrival,via_arrival,ih]
    rw [show (fun x => arrival (roundW es s t0 k x).result) = round (es.map TaggedEdge.edge) s t0 k from funext ih]

-- Actual delivered slips, not a mere witness of existence. The same edge,
-- exact waiting time and positive authorized arrival transition are retained.
inductive Replay (es : List TaggedEdge) (start t0 : Nat) : Nat → Nat → List Slip → Prop
  | empty : Replay es start t0 start t0 []
  | append {u t : Nat} {xs : List Slip} (prior : Replay es start t0 u t xs)
      (e : TaggedEdge) (mem : e ∈ es) (source : e.edge.src = u)
      (permit : e.edge.Can t) :
        Replay es start t0 e.edge.dst (e.edge.next t) (xs++[slip e t])

def GoodAt (es : List TaggedEdge) (s t0 k v : Nat) (w : Witness) : Prop :=
  w.steps.length ≤ k ∧ Replay es s t0 v w.arrived w.steps

theorem cand_good {es : List TaggedEdge} {s t0 k v : Nat} {prev : Nat → Search}
    {e : TaggedEdge} {w : Witness} (mem : e ∈ es)
    (ih : ∀ n y, (prev n).result = some y → GoodAt es s t0 k n y)
    (h : (cand prev v e).result = some w) :
    GoodAt es s t0 (k+1) v w := by
  simp only [cand] at h
  split at h
  · rename_i dst
    cases hh : (prev e.edge.src).result <;> simp [hh] at h
    rename_i prior
    split at h
    · rename_i he
      cases h
      obtain ⟨le,re⟩ := ih _ _ hh
      subst v
      exact ⟨by simp; omega,Replay.append re e mem rfl ((Edge.canB_eq_true _ _).mp he)⟩
    · contradiction
  · contradiction

theorem via_good {es : List TaggedEdge} {s t0 k v : Nat} {prev : Nat → Search}
    (ih : ∀ n y, (prev n).result = some y → GoodAt es s t0 k n y)
    (xs : List TaggedEdge) (inc : ∀ e ∈ xs, e ∈ es)
    (w : Witness) (h : (via xs prev v).result = some w) :
    GoodAt es s t0 (k+1) v w := by
  induction xs with
  | nil => simp [via] at h
  | cons e xs rec =>
    have h' : pick (cand prev v e).result (via xs prev v).result = some w := h
    rcases pick_member _ _ _ h' with hc | ht
    · exact cand_good (inc e List.mem_cons_self) ih hc
    · exact rec (fun f hf => inc f (List.mem_cons_of_mem _ hf)) ht

theorem roundW_good (es : List TaggedEdge) (s t0 k v : Nat) (w : Witness)
    (h : (roundW es s t0 k v).result = some w) : GoodAt es s t0 k v w := by
  induction k generalizing v w with
  | zero =>
    simp only [roundW] at h
    split at h
    · rename_i hv
      cases h
      subst v
      exact ⟨Nat.zero_le _,Replay.empty⟩
    · contradiction
  | succ k ih =>
    have h' : pick (roundW es s t0 k v).result (via es (roundW es s t0 k) v).result = some w := h
    rcases pick_member _ _ _ h' with old | new
    · obtain ⟨le,rep⟩ := ih v w old
      exact ⟨by omega,rep⟩
    · exact via_good (fun n y hy => ih n y hy) es (fun _ e => e) w new

theorem delivered_earliest (es : List TaggedEdge) (s t0 k v : Nat) (w : Witness)
    (h : (roundW es s t0 k v).result = some w) :
    GoodAt es s t0 k v w ∧
      ∀ T, ArrivesWithin (es.map TaggedEdge.edge) s t0 k v T → w.arrived ≤ T := by
  have a := roundW_arrival es s t0 k v
  rw [h] at a
  exact ⟨roundW_good es s t0 k v w h,round_some_is_earliest _ _ _ _ _ _ a.symm⟩

theorem none_iff_unreachable (es : List TaggedEdge) (s t0 k v : Nat) :
    (roundW es s t0 k v).result = none ↔
      ¬ ∃ T, ArrivesWithin (es.map TaggedEdge.edge) s t0 k v T := by
  rw [← round_none_iff_unreachable,← roundW_arrival]
  cases h : (roundW es s t0 k v).result <;> simp [arrival]

structure Receipt where
  edgeId : Nat
  fromHolder : Nat
  toHolder : Nat
  physicalTime : Nat
  acquiredAt : Nat
  evidenceHolder : Nat
  independentThirdParty : Bool
  maker : Nat
  checker : Nat
  noticeAt : Nat
  minimumLead : Nat
  authorityVerified : Bool
  evidenceIdentityVerified : Bool
  rightSecurityVerified : Bool
  isolationExitVerified : Bool
  deriving DecidableEq, Repr

def BoundReceipt (x : Slip) (r : Receipt) : Prop :=
  r.edgeId = x.tagged.id ∧
  r.fromHolder = x.tagged.edge.src ∧ r.toHolder = x.tagged.edge.dst ∧
  r.physicalTime = x.arrived ∧ r.acquiredAt = r.physicalTime ∧
  (r.evidenceHolder = r.toHolder ∨ r.independentThirdParty = true) ∧
  r.maker ≠ r.checker ∧ r.noticeAt+r.minimumLead ≤ r.physicalTime ∧
  r.authorityVerified = true ∧ r.evidenceIdentityVerified = true ∧
  r.rightSecurityVerified = true ∧ r.isolationExitVerified = true

instance (x : Slip) (r : Receipt) : Decidable (BoundReceipt x r) := by unfold BoundReceipt; infer_instance

def synchronized (receipts : List Receipt) (w : Witness) : Bool :=
  w.steps.all (fun x => receipts.any (fun r => decide (BoundReceipt x r)))

theorem synchronization_iff (receipts : List Receipt) (w : Witness) :
    synchronized receipts w = true ↔ ∀ x ∈ w.steps, ∃ r ∈ receipts, BoundReceipt x r := by
  simp [synchronized,List.all_eq_true,List.any_eq_true]

theorem late_evidence_not_bound (x : Slip) (r : Receipt) (h : x.arrived < r.acquiredAt) :
    ¬ BoundReceipt x r := by
  intro b; have a := b.2.2.2.1; have c := b.2.2.2.2.1
  omega

theorem same_maker_checker_not_bound (x : Slip) (r : Receipt) (h : r.maker = r.checker) :
    ¬ BoundReceipt x r := by intro b; exact b.2.2.2.2.2.2.1 h

def validate (receipts : List Receipt) (candidate : Search) : Option Witness :=
  candidate.result.bind (fun w => if synchronized receipts w then some w else none)

theorem validate_iff (receipts : List Receipt) (candidate : Search) (w : Witness) :
    validate receipts candidate = some w ↔ candidate.result = some w ∧ synchronized receipts w = true := by
  cases he : candidate.result with
  | none => simp [validate,he]
  | some x =>
    by_cases h : synchronized receipts x = true
    · simp [validate,he,h]; intro h'; subst w; exact h
    · simp [validate,he,h]; intro h'; subst w; cases hx : synchronized receipts x <;> simp_all

theorem validated_path (receipts : List Receipt) (es : List TaggedEdge) (s t0 k v : Nat) (w : Witness)
    (h : validate receipts (roundW es s t0 k v) = some w) :
    GoodAt es s t0 k v w ∧ (∀ x ∈ w.steps, ∃ r ∈ receipts, BoundReceipt x r) := by
  obtain ⟨path,hs⟩ := (validate_iff receipts _ w).mp h
  exact ⟨roundW_good es s t0 k v w path,(synchronization_iff receipts w).mp hs⟩

def e1 : TaggedEdge := ⟨10,⟨0,1,0,10,2,true⟩⟩
def e2 : TaggedEdge := ⟨11,⟨0,1,0,10,1,true⟩⟩

theorem example_arrival :
    arrival (roundW [e1,e2] 0 0 1 1).result = some 1 := by decide

def goodReceipt : Receipt := ⟨11,0,1,1,1,1,false,1,2,0,1,true,true,true,true⟩

theorem example_late_and_wrong_actor :
    synchronized [goodReceipt] ⟨1,[slip e2 0]⟩ = true ∧
    synchronized [{goodReceipt with acquiredAt := 2}] ⟨1,[slip e2 0]⟩ = false ∧
    synchronized [{goodReceipt with checker := 1}] ⟨1,[slip e2 0]⟩ = false := by decide

end Route4Custody533
