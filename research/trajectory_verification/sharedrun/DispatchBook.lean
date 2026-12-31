import EventOrder
import ReceiptGate

namespace DispatchBook
open ActionBank
open Protocol11 (Key)
open WorkUnion (bill)

def localTo (k : Key) (xs : List Event) :=
  xs.filter (fun e => decide (e.key = k))

-- Independent interleavings preserve the whole local decision trace,
-- with the original global serials retained. No renumbering.
theorem projection (k : Key) (m : Mark) (active : m ≠ .skip) (s : Slot) (xs : List Event) :
    stop k s (localTo k xs) = stop k s xs ∧
    picks k m s (localTo k xs) = picks k m s xs := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    by_cases h : e.key = k
    · have f : localTo k (e::es) = e :: localTo k es := by simp [localTo,h]
      have a := ih (next k s e)
      rw [f]
      refine ⟨a.1,?_⟩
      simp only [picks,a.2]
    · have a : decideStep k s e = .skip := by simp [decideStep,h]
      have t : next k s e = s := by simp [next,a]
      have f : localTo k (e::es) = localTo k es := by simp [localTo,h]
      rw [f,show stop k s (e::es) = stop k (next k s e) es from rfl,t,picks,a,t,
          if_neg (Ne.symm active)]
      exact ih s

theorem issued (k : Key) (s : Slot) (xs : List Event) :
    (picks k .send s xs).Sublist xs ∧
    ∀ e ∈ picks k .send s xs, e.key = k := by
  constructor
  · induction xs generalizing s with
    | nil => exact .slnil
    | cons e es ih =>
      rw [picks]
      split
      · exact .cons_cons _ (ih _)
      · exact .cons _ (ih _)
  · intro e m
    obtain ⟨_,_,_,h⟩ := (locate _ _ _ _ _).mp m
    exact ((dispatch _ _ _).mp h).1

def sends (ks : List Key) (xs : List Event) :=
  ks.flatMap fun k => picks k .send {} xs

theorem record (ks : List Key) (xs : List Event) (e : Event) :
    e ∈ sends ks xs ↔ e.key ∈ ks ∧
      ∃ pre post, xs = pre ++ e::post ∧
        decideStep e.key (stop e.key {} pre) e = .send := by
  rw [← locate,sends,List.mem_flatMap]
  constructor
  · rintro ⟨k,m,h⟩
    rwa [((issued _ _ _).2 e h),and_iff_right m]
  · rintro ⟨m,h⟩
    exact ⟨_,m,h⟩

private theorem unique (xs : List Event) (nd : (xs.map Event.serial).Nodup)
    (a : Event) (m : a ∈ xs) (b : Event) (n : b ∈ xs) (h : a.serial = b.serial) : a = b := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨fresh,t⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp m with rfl|ma <;> rcases List.mem_cons.mp n with rfl|nb
    · rfl
    · exact False.elim (fresh (List.mem_map.mpr ⟨b,nb,h.symm⟩))
    · exact False.elim (fresh (List.mem_map.mpr ⟨a,ma,h⟩))
    · exact ih t ma nb

theorem noDup (ks : List Key) (xs : List Event)
    (d : ks.Nodup) (n : (xs.map Event.serial).Nodup) :
    ((sends ks xs).map Event.serial).Nodup := by
  unfold sends
  rw [List.map_flatMap,List.Nodup,List.pairwise_flatMap]
  constructor
  · intro k _
    exact n.sublist ((issued k {} xs).1.map _)
  · apply List.Pairwise.imp _ d
    intro k j diff x a y b h
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp a
    obtain ⟨f,u,rfl⟩ := List.mem_map.mp b
    have p := issued k {} xs
    have q := issued j {} xs
    have z := unique xs n e (p.1.subset m) f (q.1.subset u) h
    exact diff ((p.2 e m).symm.trans ((congrArg Event.key z).trans (q.2 f u)))

def amount (e : Event) := match e.op with
  | .offer _ _ q => q
  | _ => 0

structure Line where
  serial : Nat
  worker : Nat
  key : Key
  gen : Nat
  paid : Nat
  deriving DecidableEq

def line (e : Event) : Line := ⟨e.serial,e.worker,e.key,e.gen,amount e⟩
def invoice (ks : List Key) (xs : List Event) := (sends ks xs).map line

-- Independent statement. Missing, duplicated and mis-priced calls fail
-- reconciliation even if their aggregate is identical.
def agrees (ks : List Key) (xs : List Event) (obs : List Line) :=
  decide (obs.Perm (invoice ks xs))

private theorem costPerm (a b : List Line) (h : a.Perm b) :
    bill Line.paid a = bill Line.paid b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [bill,List.map_cons,List.sum_cons] at *; omega
  | swap => simp [bill]; omega
  | trans _ _ h t => exact h.trans t

theorem reconcile (ks : List Key) (xs : List Event) (obs : List Line)
    (d : ks.Nodup) (n : (xs.map Event.serial).Nodup) (ok : agrees ks xs obs = true) :
    (obs.map Line.serial).Nodup ∧ bill Line.paid obs = bill amount (sends ks xs) ∧
    ∀ l, l ∈ obs ↔ ∃ e, line e = l ∧ e.key ∈ ks ∧
      ∃ pre post, xs = pre ++ e::post ∧
        decideStep e.key (stop e.key {} pre) e = .send := by
  have h := of_decide_eq_true ok
  refine ⟨(h.map Line.serial).nodup_iff.mpr ?_,(costPerm _ _ h).trans ?_,?_⟩
  · rw [invoice,List.map_map]
    exact noDup _ _ d n
  · unfold invoice bill
    rw [List.map_map]
    rfl
  · intro l
    simp only [h.mem_iff,invoice,List.mem_map,record]
    grind

-- Every recorded share is assigned to its issuing worker. No split
-- of one amount across a retry and its delayed predecessor.
theorem divide (obs : List Line) (who : Nat) :
    bill Line.paid obs =
      bill Line.paid (obs.filter (fun a => decide (a.worker = who))) +
      bill Line.paid (obs.filter (fun a => decide (a.worker ≠ who))) := by
  induction obs with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e.worker = who <;> simp [bill,h] at ih ⊢ <;> omega

end DispatchBook
