import PulseRun

namespace ReceiptUse
open SeriesWatch
open Protocol11 (Key)

def marker (f : Input) : Option Key :=
  match f.change with
  | .byReceipt k _ => some k
  | _ => none

def used (xs : List Input) : List Key := xs.filterMap marker

-- A history records entire receipt keys. Message count, permission and
-- the current parent are checked separately by the event mechanism.
def check (seen : List Key) : List Input → Bool
  | [] => true
  | f::fs =>
    match marker f with
    | none => check seen fs
    | some k => if k ∈ seen then false else check (k::seen) fs

def clear (xs : List Input) : Bool := check [] xs

theorem fromHistory (seen : List Key) (xs : List Input) :
    check seen xs = true ↔
      (used xs).Nodup ∧ ∀ k ∈ used xs, k ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [check,used]
  | cons f fs ih =>
    have add : used (f::fs) = ((marker f).toList ++ used fs) := by
      simp [used,List.filterMap_cons]
      cases marker f <;> rfl
    cases e : marker f with
    | none => simp [check,add,e,ih]
    | some k =>
      simp only [check,add,e,Option.toList_some,List.singleton_append,List.nodup_cons,
        List.forall_mem_cons]
      split
      · simp_all
      · rw [ih]
        simp only [List.mem_cons]
        grind

theorem unique (xs : List Input) :
    clear xs = true ↔ (used xs).Nodup := by
  simp [clear,fromHistory]

theorem resume (xs ys : List Input) :
    clear (xs ++ ys) = (clear xs && check (used xs) ys) := by
  have splitKeys : used (xs ++ ys) = used xs ++ used ys := by simp [used]
  apply Bool.eq_iff_iff.mpr
  rw [unique,splitKeys,List.nodup_append,Bool.and_eq_true,unique,fromHistory]
  grind

private theorem first (seen : List Key) (xs : List Input)
    (h : check seen xs = false) :
    ∃ pre f rest k, xs = pre ++ f :: rest ∧ check seen pre = true ∧
      marker f = some k ∧ (k ∈ seen ∨ k ∈ used pre) := by
  induction xs generalizing seen with
  | nil => contradiction
  | cons x xs ih =>
    cases m : marker x with
    | none =>
      obtain ⟨pre,f,rest,k,e,p,q,a⟩ := ih seen (by simpa only [check,m] using h)
      exact ⟨x::pre,f,rest,k,by rw [e]; rfl,by simp [check,m,p],q,
        by simpa [used,List.filterMap_cons,m] using a⟩
    | some j =>
      by_cases old : j ∈ seen
      · exact ⟨[],x,xs,j,rfl,rfl,m,.inl old⟩
      obtain ⟨pre,f,rest,k,e,p,q,a⟩ := ih (j::seen) (by simpa [check,m,old] using h)
      refine ⟨x::pre,f,rest,k,by rw [e]; rfl,by simp [check,m,old,p],q,?_⟩
      simp only [used,List.filterMap_cons,m,List.mem_cons] at a ⊢
      grind

theorem firstReuse (xs : List Input) :
    clear xs = false ↔ ∃ pre f rest k, xs = pre ++ f :: rest ∧
      clear pre = true ∧ marker f = some k ∧
      ∃ prior ∈ pre, marker prior = some k := by
  constructor
  · intro h
    obtain ⟨pre,f,rest,k,e,p,q,a⟩ := first [] xs h
    exact ⟨pre,f,rest,k,e,p,q,List.mem_filterMap.mp (a.resolve_left (by simp))⟩
  · rintro ⟨pre,f,rest,k,rfl,p,q,w⟩
    have m : k ∈ used pre := List.mem_filterMap.mpr w
    simp [resume,p,check,q,m]

theorem distinctPair (x y : Input) (k j : Key)
    (a : marker x = some k) (b : marker y = some j) :
    clear [x,y] = true ↔ k ≠ j := by
  simp [clear,check,a,b,ne_comm]


open Watch19

-- The intake checks can be individually true on all three frames.
-- A new sequence number is a different key, not proof of new authority.
theorem replayAfterRestore :
    let key : Key := ⟨5,3,0,11,17⟩
    let other := {key with seq := 12}
    let a : Rule := ⟨1,7,.leaf ⟨0,[]⟩⟩
    let b : Rule := ⟨2,7,.leaf ⟨1,[1]⟩⟩
    let c : Rule := ⟨2,7,.leaf ⟨1,[]⟩⟩
    let d : Domain := ⟨[0],by decide,5,3,.atomic,
      fun k => if k = key ∨ k = other then some ⟨5,0,a,b⟩ else none,
      fun i => if i = 7 then some ⟨5,2,[⟨0,some c,some a⟩]⟩ else none⟩
    let s : Source := ⟨fun i => if i = 0 then some a else none,fun _ => none,0⟩
    let assign := fun (t : Nat) (k : Key) =>
      let msg := fun v => Protocol11.Msg.mk k true v
      (⟨t,[],by simp,.byReceipt k [msg (.dispatch 0),msg .arrive,msg (.notice .issued),
        msg (.notice .accepted),msg (.notice .effective)]⟩ : Input)
    let x := assign 1 key
    let y : Input := ⟨2,[],by simp,.externalSheet 7⟩
    let z := assign 3 key
    let w := assign 3 other
    let bogus : Input := ⟨3,[],by simp,.byReceipt other []⟩
    let u := (fullStep d s x).1
    let v := (fullStep d u y).1
    EventTrack.clear d s x = true ∧ EventTrack.clear d u y = true ∧
    EventTrack.clear d v z = true ∧ EventTrack.clear d v w = true ∧
    EventTrack.clear d v bogus = false ∧
    clear [x,y] = true ∧ clear [z] = true ∧
    check (used [x,y]) [z] = false ∧ clear [x,y,z] = false ∧
    clear [x,y,w] = true ∧ clear [x,y,bogus] = true := by
  decide +kernel

end ReceiptUse
