import GroundAuthorization226
namespace PartyTemporal227

structure Stay where
  debtor : Nat
  assetPool : Nat
  fromTime : Nat
  untilTime : Nat
  effective : Bool
deriving DecidableEq

structure Extension where
  debtor : Nat
  otherParty : Nat
  pool : Nat
  actuallyAuthorized : Bool
deriving DecidableEq

def applies (s : Stay) (party pool time : Nat) (ext : List Extension) : Bool :=
  s.effective && decide (s.fromTime ≤ time ∧ time < s.untilTime ∧ s.assetPool = pool) &&
    (decide (s.debtor = party) ||
      ext.any (fun e => e.actuallyAuthorized && decide (e.debtor = s.debtor ∧ e.otherParty = party ∧ e.pool = pool)))

theorem applies_iff (s : Stay) (party pool time : Nat) (ext : List Extension) :
    applies s party pool time ext = true ↔
    s.effective = true ∧ s.fromTime ≤ time ∧ time < s.untilTime ∧ s.assetPool = pool ∧
    (s.debtor = party ∨ ∃ e ∈ ext, e.actuallyAuthorized = true ∧
        e.debtor = s.debtor ∧ e.otherParty = party ∧ e.pool = pool) := by
  simp [applies,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true,and_assoc]

theorem other_party_not_automatically_stayed (s : Stay) (party pool time : Nat) (ext : List Extension)
    (h : s.debtor ≠ party)
    (noLink : ∀ e ∈ ext, ¬ (e.actuallyAuthorized = true ∧ e.debtor = s.debtor ∧
      e.otherParty = party ∧ e.pool = pool)) : applies s party pool time ext = false := by
  cases e : applies s party pool time ext
  · rfl
  · obtain ⟨_,_,_,_,p⟩ := (applies_iff s party pool time ext).mp e
    rcases p with p | ⟨x,hx,ok⟩
    · exact False.elim (h p)
    · exact False.elim (noLink x hx ok)

theorem unrelated_debtor_demo :
    applies ⟨1,5,10,20,true⟩ 1 5 11 [] = true ∧
    applies ⟨1,5,10,20,true⟩ 2 5 11 [] = false ∧
    applies ⟨1,5,10,20,true⟩ 2 5 11 [⟨1,2,6,true⟩] = false ∧
    applies ⟨1,5,10,20,true⟩ 2 5 11 [⟨1,2,5,true⟩] = true := by decide

inductive EventKind where
  | service | consent | filed | final | accepted | fundDelivered | signed
deriving DecidableEq

structure EventKey where
  actor : Nat
  matter : Nat
  version : Nat
  kind : EventKind
deriving DecidableEq

structure Event where
  key : EventKey
  time : Nat
  effective : Bool
deriving DecidableEq

def lookup (events : List Event) (key : EventKey) : Option Nat :=
  (events.find? (fun e => decide (e.key = key) && e.effective)).map Event.time

def allTimes (events : List Event) : List EventKey → Option (List Nat)
  | [] => some []
  | k::ks => match lookup events k,allTimes events ks with
    | some t,some ts => some (t::ts)
    | _,_ => none

def maxTime : List Nat → Nat
  | [] => 0
  | t::ts => max t (maxTime ts)

def completionAt (events : List Event) (keys : List EventKey) : Option Nat :=
  if keys ≠ [] ∧ keys.Nodup ∧ (events.map Event.key).Nodup
  then (allTimes events keys).map maxTime else none

theorem lookup_witness (events : List Event) (k : EventKey) (t : Nat) (h : lookup events k = some t) :
    ∃ e ∈ events, e.key = k ∧ e.effective = true ∧ e.time = t := by
  unfold lookup at h
  obtain ⟨e,he,ht⟩ := Option.map_eq_some_iff.mp h
  have f := List.find?_some he
  simp only [Bool.and_eq_true,decide_eq_true_eq] at f
  exact ⟨e,List.mem_of_find?_eq_some he,f.1,f.2,ht⟩

theorem times_witness (events : List Event) (keys : List EventKey) (ts : List Nat)
    (h : allTimes events keys = some ts) :
    ∀ k ∈ keys, ∃ t ∈ ts, lookup events k = some t := by
  induction keys generalizing ts with
  | nil => simp
  | cons k ks ih =>
    cases hk : lookup events k <;> cases ht : allTimes events ks <;> simp [allTimes,hk,ht] at h
    rename_i x xs
    subst ts
    intro q hq
    rcases List.mem_cons.mp hq with eq | tail
    · subst q; exact ⟨x,by simp,hk⟩
    · obtain ⟨t,hmem,hlook⟩ := ih xs ht q tail
      exact ⟨t,by simp [hmem],hlook⟩

theorem maxTime_upper (ts : List Nat) (now : Nat) :
    maxTime ts ≤ now ↔ ∀ t ∈ ts, t ≤ now := by
  induction ts with
  | nil => simp [maxTime]
  | cons t ts ih => simp [maxTime,Nat.max_le,ih]

theorem completion_requires_all_in_time (events : List Event) (keys : List EventKey)
    (endTime now : Nat) (h : completionAt events keys = some endTime) (hn : endTime ≤ now) :
    ∀ k ∈ keys, ∃ e ∈ events, e.key = k ∧ e.effective = true ∧ e.time ≤ now := by
  unfold completionAt at h
  split at h
  · obtain ⟨ts,ht,hmax⟩ := Option.map_eq_some_iff.mp h
    intro k hk
    obtain ⟨t,hmem,hlook⟩ := times_witness events keys ts ht k hk
    obtain ⟨e,he,key,eff,te⟩ := lookup_witness events k t hlook
    have hm : maxTime ts ≤ now := by rw [hmax]; exact hn
    exact ⟨e,he,key,eff,by rw [te]; exact (maxTime_upper ts now).mp hm t hmem⟩
  · contradiction

theorem no_event_no_completion (events : List Event) (keys : List EventKey) (k : EventKey)
    (hk : k ∈ keys) (hn : ∀ e ∈ events, e.key = k → e.effective = false) :
    completionAt events keys = none := by
  cases h : completionAt events keys
  · rfl
  · rename_i t
    obtain ⟨e,he,kEq,eff,_⟩ := completion_requires_all_in_time events keys t t h (Nat.le_refl _) k hk
    rw [hn e he kEq] at eff
    contradiction

def k1 : EventKey := ⟨1,2,3,.signed⟩
def k2 : EventKey := ⟨2,2,3,.fundDelivered⟩
def k3 : EventKey := ⟨1,2,3,.accepted⟩

theorem three_step_only_after_last :
    completionAt [⟨k1,4,true⟩,⟨k2,8,true⟩,⟨k3,12,true⟩] [k1,k2,k3] = some 12 ∧
    completionAt [⟨k1,4,true⟩,⟨k2,8,true⟩,⟨k3,12,false⟩] [k1,k2,k3] = none ∧
    completionAt [⟨k1,4,true⟩,⟨k2,8,true⟩] [k1,k2,k3] = none := by decide

theorem distinct_procedural_clocks :
    let events : List Event :=
      [⟨⟨1,2,3,.service⟩,4,true⟩,⟨⟨1,2,3,.filed⟩,7,true⟩,⟨⟨1,2,3,.final⟩,12,true⟩]
    lookup events ⟨1,2,3,.service⟩ = some 4 ∧
    lookup events ⟨1,2,3,.filed⟩ = some 7 ∧ lookup events ⟨1,2,3,.final⟩ = some 12 ∧
    lookup events ⟨2,2,3,.service⟩ = none := by decide

end PartyTemporal227
