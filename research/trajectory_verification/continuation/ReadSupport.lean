import Watch19

namespace ReadSupport
open Watch19

-- Missing is a returned value here. An unavailable snapshot is not
-- licensed to be converted to a negative answer.
structure Visit where
  key : Nat
  test : Option Nat
  seen : Option Nat
  deriving DecidableEq

structure Frame where
  value : Result
  log : List Visit
  deriving DecidableEq

def prepend (v : Visit) (f : Frame) : Frame := ⟨f.value,v :: f.log⟩

def record (s : Env) : Tree → Frame
  | .leaf r => ⟨r,[]⟩
  | .test k v y n =>
    let a := s k
    prepend ⟨k,v,a⟩ (if a = v then record s y else record s n)

def keys (f : Frame) := f.log.map Visit.key

theorem fidelity (s : Env) (p : Tree) :
    (record s p).value = Watch19.read s p ∧
    (keys (record s p)).Sublist (refs p) ∧
    ∀ z ∈ (record s p).log, z.seen = s z.key := by
  induction p with
  | leaf => simp [record,Watch19.read,keys,refs]
  | test k v y n iy ineg =>
    by_cases h : s k = v
    · simp only [record,Watch19.read,if_pos h,prepend,refs,keys,List.map_cons]
      exact ⟨iy.1,List.Sublist.cons_cons _ (iy.2.1.trans (List.sublist_append_left _ _)),
        fun z m => (List.mem_cons.mp m).elim (fun e => e.symm ▸ rfl) (iy.2.2 z)⟩
    · simp only [record,Watch19.read,if_neg h,prepend,refs,keys,List.map_cons]
      exact ⟨ineg.1,List.Sublist.cons_cons _ (ineg.2.1.trans (List.sublist_append_right _ _)),
        fun z m => (List.mem_cons.mp m).elim (fun e => e.symm ▸ rfl) (ineg.2.2 z)⟩

-- External logs must be checked against a frozen tree and snapshot.
-- Consume the log in lockstep. Both truncation and padding fail.
def check (s : Env) (r : Result) : Tree → List Visit → Bool
  | .leaf a, xs => decide (a = r ∧ xs = [])
  | .test _ _ _ _, [] => false
  | .test k v y n, z::zs =>
    let a := s k
    decide (z = ⟨k,v,a⟩) &&
      (if a = v then check s r y zs else check s r n zs)

theorem checked (s : Env) (r : Result) (p : Tree) (xs : List Visit) :
    check s r p xs = true ↔ record s p = ⟨r,xs⟩ := by
  induction p generalizing xs with
  | leaf => simp [record,check]
  | test k v y n iy ineg =>
    cases xs with
    | nil => simp [record,prepend,check]
    | cons z zs =>
      by_cases h : s k = v
      · simp only [check,record,if_pos h,Bool.and_eq_true,decide_eq_true_eq,iy,prepend]
        cases record s y
        simp [and_assoc,and_comm,eq_comm]
      · simp only [check,record,if_neg h,Bool.and_eq_true,decide_eq_true_eq,ineg,prepend]
        cases record s n
        simp [and_assoc,and_comm,eq_comm]

-- Changing a value without changing a predicate outcome keeps the
-- route. Refill such records even though the old answer is reusable.
def bit (z : Visit) := decide (z.seen = z.test)
def liftLog (t : Env) (z : Visit) := {z with seen := t z.key}
def sameBranch (t : Env) (z : Visit) := decide (bit z = bit (liftLog t z))
def aligned (t : Env) (f : Frame) := f.log.all (sameBranch t)
def renewLog (t : Env) (f : Frame) := {f with log := f.log.map (liftLog t)}

theorem route (s t : Env) (p : Tree) :
    aligned t (record s p) = true ↔
    (record s p).log.map bit = (record t p).log.map bit := by
  induction p with
  | leaf => simp [aligned,record]
  | test k v y n iy ineg =>
    unfold aligned at *
    by_cases a : s k = v <;> by_cases b : t k = v <;>
      simp [record,prepend,sameBranch,bit,liftLog,a,b] at * <;> assumption

theorem refreshed (s t : Env) (p : Tree) (ok : aligned t (record s p) = true) :
    renewLog t (record s p) = record t p := by
  induction p with
  | leaf => rfl
  | test k v y n iy ineg =>
    unfold aligned at ok
    simp only [record,prepend,List.all_cons,Bool.and_eq_true] at ok
    have same : s k = v ↔ t k = v := by
      simpa [sameBranch,bit,liftLog] using ok.1
    by_cases h : s k = v
    · rw [if_pos h] at ok
      simp only [record,if_pos h,if_pos (same.mp h)]
      change prepend ⟨k,v,t k⟩ (renewLog t (record s y)) = _
      rw [iy ok.2]
    · rw [if_neg h] at ok
      simp only [record,if_neg h,if_neg (mt same.mpr h)]
      change prepend ⟨k,v,t k⟩ (renewLog t (record s n)) = _
      rw [ineg ok.2]

theorem exactLog (s t : Env) (p : Tree) :
    record s p = record t p ↔ ∀ k ∈ keys (record s p), s k = t k := by
  constructor
  · intro e k m
    obtain ⟨z,a,rfl⟩ := List.mem_map.mp m
    exact ((fidelity _ _).2.2 z a).symm.trans
      ((fidelity t p).2.2 z (e ▸ a))
  · intro same
    have stable (z : Visit) (m : z ∈ (record s p).log) : liftLog t z = z := by
      have h := ((fidelity _ _).2.2 z m).trans (same z.key (List.mem_map_of_mem m))
      simp [liftLog,← h]
    have ok : aligned t (record s p) = true :=
      List.all_eq_true.mpr fun z m => by simp [sameBranch,stable z m]
    rw [← refreshed _ _ _ ok]
    have e : (record s p).log.map (liftLog t) = (record s p).log :=
      (List.map_congr_left stable).trans (List.map_id _)
    simp [renewLog,e]


structure Entry where
  version : Nat
  family : Nat
  frame : Frame
  deriving DecidableEq

abbrev Memo := Nat → Option Entry

def compute (t : Env) (rule : Option Rule) :=
  rule.map fun r => Entry.mk r.version r.family (record t r.body)

def topics : Option Entry → List Nat
  | none => []
  | some e => e.family :: keys e.frame

def valid (ids : List Nat) (c : Memo) (b : Book) (s : Env) :=
  ∀ i ∈ ids, c i = compute s (b i)

def project (c : Memo) : Cache :=
  fun i => (c i).map fun e => (e.version,e.frame.value)

theorem compatible {ids : List Nat} {c : Memo} {b : Book} {t : Env}
    (h : valid ids c b t) (i : Nat) (m : i ∈ ids) :
    project c i = full b t i ∧ topics (c i) ⊆ inputs (b i) := by
  unfold project
  rw [h i m]
  cases e : b i with
  | none => simp [compute,topics,inputs,full,e]
  | some r =>
    have q := fidelity t r.body
    refine ⟨by simp [compute,full,e,q.1],?_⟩
    exact (List.Sublist.cons_cons r.family q.2.1).subset

def subscribed (ids : List Nat) (c : Memo) (x : Index) :=
  ∀ k i, i ∈ x k ↔ i ∈ ids ∧ k ∈ topics (c i)

def collect (ids : List Nat) (c : Memo) : Index :=
  fun k => ids.filter fun i => decide (k ∈ topics (c i))

theorem subscriptions (ids : List Nat) (c : Memo) : subscribed ids c (collect ids c) := by
  intro k i
  simp [collect]

-- Only changed OLD reads of unedited slots need be announced.
def announced (ids rows ks : List Nat) (c : Memo) (s t : Env) :=
  ∀ i ∈ ids, i ∉ rows → ∀ k ∈ topics (c i), s k ≠ t k → k ∈ ks

def poll (ids : List Nat) (c : Memo) (s t : Env) :=
  (ids.flatMap fun i => topics (c i)).filter fun k => decide (s k ≠ t k)

theorem completePoll (ids rows : List Nat) (c : Memo) (s t : Env) :
    announced ids rows (poll ids c s t) c s t :=
  fun i m _ _ d ne => List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨i,m,d⟩,decide_eq_true ne⟩

theorem fromStatic {ids rows ks : List Nat} {c : Memo} {a b : Book} {s t : Env}
    (cache : valid ids c a s) (delta : Covers ids a b s t ks) :
    announced ids rows ks c s t :=
  fun i m _ k d ne =>
    delta i m k (List.mem_append_left _ ((compatible cache i m).2 d)) ne

def schedule (x : Index) (rows ks : List Nat) :=
  Identity18.unique (rows ++ ks.flatMap x)

private theorem dedup (l : List Nat) :
    (Identity18.unique l).Nodup ∧ ∀ i, i ∈ Identity18.unique l ↔ i ∈ l := by
  have h : (Identity18.unique l).filter (fun _ => true) = Identity18.unique l :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  simpa [Identity18.support,Privacy16.people,h] using
    (Identity18.exactSupport l (fun _ => true) 0)

theorem selected {ids : List Nat} {x : Index} {c : Memo}
    (ready : subscribed ids c x) (rows ks : List Nat) (i : Nat) :
    i ∈ schedule x rows ks ↔ i ∈ rows ∨ (i ∈ ids ∧ ∃ k ∈ ks, k ∈ topics (c i)) := by
  rw [schedule,(dedup _).2,List.mem_append,List.mem_flatMap]
  unfold subscribed at ready
  simp only [ready]
  grind

def update (a b : Book) (t : Env) (c : Memo) (i : Nat) : Option Entry :=
  if a i = b i then
    match c i with
    | none => none
    | some e =>
      if aligned t e.frame then some {e with frame := renewLog t e.frame}
      else compute t (b i)
  else compute t (b i)

private theorem hot {ids : List Nat} {a : Book} {s : Env} {c : Memo}
    (cache : valid ids c a s) (b : Book) (t : Env) (i : Nat) (m : i ∈ ids) :
    update a b t c i = compute t (b i) := by
  unfold update
  split
  · rename_i e
    rw [cache i m,e]
    cases b i with
    | none => rfl
    | some r =>
      by_cases h : aligned t (record s r.body) = true
      · simp [compute,h,refreshed s t r.body h]
      · simp [compute,h]
  · rfl

def writes (a b : Book) (t : Env) (c : Memo) (hits : List Nat) :=
  hits.map fun i => (i,update a b t c i)

def commit (c : Memo) (ws : List (Nat × Option Entry)) : Memo :=
  fun i => (ws.lookup i).getD (c i)

private theorem committed (a b : Book) (t : Env) (c : Memo) (hits : List Nat) (i : Nat) :
    commit c (writes a b t c hits) i = if i ∈ hits then update a b t c i else c i := by
  induction hits with
  | nil => simp [commit,writes]
  | cons j js ih =>
    by_cases e : i = j
    · simp [commit,writes,e]
    · have h : (i == j) = false := by simp [e]
      simpa [commit,writes,List.lookup_cons,e,h] using ih

def redirect (x : Index) (hits : List Nat) (d : Memo) : Index :=
  fun k => ((x k).filter fun i => decide (i ∉ hits)) ++ collect hits d k

private theorem retarget {ids hits : List Nat} {c d : Memo} {x : Index}
    (old : subscribed ids c x) (sub : hits ⊆ ids)
    (keep : ∀ i, i ∉ hits → d i = c i) : subscribed ids d (redirect x hits d) := by
  intro k i
  simp only [redirect,List.mem_append,List.mem_filter,decide_eq_true_eq,
    old k i,subscriptions hits d k i]
  by_cases m : i ∈ hits
  · simp [m,sub m]
  · simp [m,keep i m]

-- Emit once per selected slot, without requiring a new global trace
-- table or a lookup in the new index before dispatch.
theorem rebuild {ids rows ks : List Nat} {a b : Book} {c : Memo} {s t : Env} {x : Index}
    (cache : valid ids c a s) (prev : subscribed ids c x) (chg : Changed ids a b rows)
    (delta : announced ids rows ks c s t) :
    let hits := schedule x rows ks
    let ws := writes a b t c hits
    let d := commit c ws
    hits.Nodup ∧ hits ⊆ ids ∧ ws.length = hits.length ∧
    valid ids d b t ∧ subscribed ids d (redirect x hits d) ∧
    ∀ i ∈ ids, project d i = full b t i := by
  let hits := schedule x rows ks
  let d := commit c (writes a b t c hits)
  have sub : hits ⊆ ids := fun i m =>
    ((selected prev rows ks i).mp m).elim (fun e => chg.1 e) And.left
  have keep : ∀ i, i ∉ hits → d i = c i := by
    intro i m
    exact (committed a b t c hits i).trans (if_neg m)
  have v : valid ids d b t := by
    intro i m
    by_cases h : i ∈ hits
    · exact (committed a b t c hits i).trans ((if_pos h).trans (hot cache b t i m))
    have no := mt (selected prev rows ks i).mpr h
    have untouched : i ∉ rows := fun g => no (.inl g)
    have eq : a i = b i := Classical.byContradiction fun ne => untouched (chg.2 i m ne)
    have stable : ∀ k ∈ topics (c i), s k = t k := by
      intro k mk
      exact Classical.byContradiction fun ne =>
        no (.inr ⟨m,k,delta i m untouched k mk ne,mk⟩)
    rw [keep i h,cache i m,← eq]
    rw [cache i m] at stable
    cases e : a i with
    | none => rfl
    | some r =>
      rw [e] at stable
      have ev := (exactLog s t r.body).mpr (fun k g =>
        stable k (List.mem_cons_of_mem r.family g))
      simp [compute,ev]
  exact ⟨(dedup _).1,sub,List.length_map _,v,retarget prev sub keep,
    fun i m => (compatible v i m).1⟩


abbrev Atom := Option Nat

def put (s : Env) (i : Nat) (v : Atom) : Env :=
  fun j => if j = i then v else s j

-- Pointwise minimality for an identical audit log, not for the
-- verdict alone. All single-key changes are legal on this product.
theorem forced (p : Tree) (s : Env) (ks : List Nat) :
    (∀ t : Env, (∀ j ∈ ks, s j = t j) → record s p = record t p) ↔
      keys (record s p) ⊆ ks := by
  refine ⟨?_,fun h t eq => (exactLog _ _ _).mpr (fun i hi => eq i (h hi))⟩
  intro preserve i m
  apply Classical.byContradiction
  intro out
  let v := some ((s i).getD 0 + 1)
  have eq : ∀ j ∈ ks, s j = put s i v j := by
    intro j hj
    have ne : j ≠ i := fun e => out (e ▸ hj)
    simp [put,ne]
  have impossible := (exactLog _ _ _).mp (preserve _ eq) i m
  cases h : s i <;> simp [put,v,h] at impossible

-- Result dependency on the unrestricted domain. In this language a
-- test is an equality to a literal. Use every literal and one fresh
-- value for all others, including the absence test when present.
def literals : Tree → List Atom
  | .leaf _ => []
  | .test _ v y n => v :: (literals y ++ literals n)

def height : List Atom → Nat
  | [] => 0
  | v::vs => max (v.getD 0 + 1) (height vs)

private theorem away (x : Nat) (xs : List Atom) (h : some x ∈ xs) :
    x < height xs := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    rw [height]
    rcases List.mem_cons.mp h with rfl|m
    · exact Nat.le_max_left _ _
    · exact Nat.lt_of_lt_of_le (ih m) (Nat.le_max_right _ _)

def rep (vs : List Atom) (a : Atom) :=
  if a ∈ vs then a else some (height vs)

def alphabet (vs : List Atom) := some (height vs) :: vs

private theorem coded (vs : List Atom) (a : Atom) : rep vs a ∈ alphabet vs := by
  unfold rep
  split <;> simp_all [alphabet]

private theorem sameTest (vs : List Atom) (v a : Atom) (h : v ∈ vs) :
    rep vs a = v ↔ a = v := by
  unfold rep
  split
  · rfl
  · rename_i out
    constructor
    · intro e
      have f := away (height vs) vs (e.symm ▸ h)
      exact False.elim ((Nat.lt_irrefl _) f)
    · intro eq
      exact False.elim (out (eq.symm ▸ h))

theorem quotient (p : Tree) (s t : Env) (vs : List Atom)
    (cover : literals p ⊆ vs)
    (rel : ∀ i ∈ refs p, t i = rep vs (s i)) :
    Watch19.read t p = Watch19.read s p := by
  induction p with
  | leaf => rfl
  | test k v y n iy ineg =>
    have e : t k = v ↔ s k = v := by
      rw [rel k (by simp [refs])]
      exact sameTest _ _ _ (cover (by simp [literals]))
    have a := iy (fun z h => cover (by simp [literals,h]))
      (fun i m => rel i (by simp [refs,m]))
    have b := ineg (fun z h => cover (by simp [literals,h]))
      (fun i m => rel i (by simp [refs,m]))
    simp only [Watch19.read,e,a,b]

def grid (vs : List Atom) : List Nat → List Env
  | [] => [fun _ => none]
  | k::ks => (grid vs ks).flatMap fun s => vs.map fun a => put s k a

theorem sampleCount (vs : List Atom) (ks : List Nat) :
    (grid vs ks).length = vs.length ^ ks.length := by
  induction ks with
  | nil => simp [grid]
  | cons k ks ih =>
    simp only [grid,List.length_flatMap,List.length_map,List.length_cons,Nat.pow_succ]
    rw [show ((grid vs ks).map fun _ => vs.length) =
      List.replicate (grid vs ks).length vs.length from List.map_const]
    rw [List.sum_replicate_nat,ih]

private theorem gridCovers (ks : List Nat) (vs : List Atom) (s : Env) :
    ∃ t ∈ grid (alphabet vs) ks, ∀ k ∈ ks, t k = rep vs (s k) := by
  induction ks with
  | nil => exact ⟨_,List.mem_cons_self,by simp⟩
  | cons k ks ih =>
    obtain ⟨t,m,h⟩ := ih
    refine ⟨put t k (rep vs (s k)),List.mem_flatMap.mpr ⟨t,m,
      List.mem_map.mpr ⟨_,coded vs (s k),rfl⟩⟩,?_⟩
    intro i hi
    by_cases same : i = k
    · simp [put,same]
    · have rest := (List.mem_cons.mp hi).resolve_left same
      simp [put,same,h i rest]

def critical (p : Tree) (i : Nat) :=
  ∃ s v, Watch19.read s p ≠ Watch19.read (put s i v) p

def trials (p : Tree) :=
  let vs := alphabet (literals p)
  (grid vs (Identity18.unique (refs p))).flatMap fun s => vs.map (Prod.mk s)

def witness (p : Tree) (i : Nat) :=
  (trials p).find? fun z => decide (Watch19.read z.1 p ≠ Watch19.read (put z.1 i z.2) p)

theorem concrete (p : Tree) (i : Nat) (s : Env) (v : Atom)
    (found : witness p i = some (s,v)) :
    Watch19.read s p ≠ Watch19.read (put s i v) p ∧
    (∀ j : Nat, j ≠ i → s j = put s i v j) ∧ s i ≠ v := by
  unfold witness at found
  have f := List.find?_some found
  have ne : Watch19.read s p ≠ Watch19.read (put s i v) p :=
    of_decide_eq_true f
  refine ⟨ne,fun j h => by simp [put,h],?_⟩
  intro e
  have eq : s = put s i v := by
    funext j
    by_cases same : j = i <;> simp [put,same,e]
  exact ne (congrArg (fun z => Watch19.read z p) eq)

theorem separation (p : Tree) (i : Nat) :
    (witness p i).isSome = true ↔ critical p i := by
  cases f : witness p i with
  | some pair =>
    rcases pair with ⟨s,v⟩
    exact ⟨fun _ => ⟨s,v,(concrete _ _ _ _ f).1⟩,fun _ => rfl⟩
  | none =>
    refine ⟨fun h => by contradiction,?_⟩
    rintro ⟨s,v,ne⟩
    obtain ⟨t,mt,r⟩ := gridCovers (Identity18.unique (refs p)) (literals p) s
    have rel (k : Nat) (m : k ∈ refs p) := r k (((dedup _).2 k).mpr m)
    have a := quotient p s t (literals p) (fun _ m => m) rel
    let u := rep (literals p) v
    have b := quotient p (put s i v) (put t i u) (literals p) (fun _ m => m)
      (fun k m => by by_cases e : k = i <;> simp [put,e,u,rel k m])
    have mem : (t,u) ∈ trials p := List.mem_flatMap.mpr ⟨t,mt,
      List.mem_map.mpr ⟨u,coded _ _,rfl⟩⟩
    exact False.elim ((List.find?_eq_none.mp f _ mem) (decide_eq_true (by
      change Watch19.read t p ≠ Watch19.read (put t i u) p
      rw [a,b]; exact ne)))


def minimal (p : Tree) :=
  (Identity18.unique (refs p)).filter fun i => (witness p i).isSome

def determines (p : Tree) (ks : List Nat) :=
  ∀ s t : Env, (∀ k ∈ ks, s k = t k) → Watch19.read s p = Watch19.read t p

private theorem required (p : Tree) (ks : List Nat)
    (ok : determines p ks) (i : Nat) (ne : critical p i) : i ∈ ks := by
  apply Classical.byContradiction
  intro no
  obtain ⟨s,v,bad⟩ := ne
  apply bad
  apply ok
  intro j m
  have diff : j ≠ i := fun e => no (e ▸ m)
  simp [put,diff]

theorem member (p : Tree) (i : Nat) : i ∈ minimal p ↔ critical p i := by
  rw [minimal,List.mem_filter,(dedup _).2,separation]
  exact ⟨And.right,fun h => ⟨required p (refs p)
    (fun s t eq => Watch19.projection s t p eq) i h,h⟩⟩

-- Move between arbitrary environments by single-field interventions.
-- The intermediate assignments must all belong to the legal domain.
private theorem interpolate (p : Tree) (ks : List Nat) (all : minimal p ⊆ ks)
    (todo : List Nat) (s t : Env) (same : ∀ k ∈ ks, s k = t k)
    (pending : ∀ i ∈ refs p, s i ≠ t i → i ∈ todo) :
    Watch19.read s p = Watch19.read t p := by
  induction todo generalizing s with
  | nil =>
    apply Watch19.projection
    intro i m
    exact Classical.byContradiction (fun h => by have z := pending i m h; contradiction)
  | cons i rest ih =>
    have move : Watch19.read s p = Watch19.read (put s i (t i)) p := by
      apply Classical.byContradiction
      intro ne
      have key := all ((member p i).mpr ⟨s,t i,ne⟩)
      have eq : s = put s i (t i) := by
        funext j
        by_cases h : j = i <;> simp [put,h,same i key]
      exact ne (congrArg (fun a => Watch19.read a p) eq)
    refine move.trans (ih _ ?_ ?_)
    · intro k mk
      by_cases h : k = i
      · simp [put,h]
      · simp [put,h,same k mk]
    · intro k mk ne
      have diff : k ≠ i := by intro h; simp [put,h] at ne
      exact (List.mem_cons.mp (pending k mk (by simpa [put,diff] using ne))).resolve_left diff

theorem least (p : Tree) (ks : List Nat) :
    determines p ks ↔ minimal p ⊆ ks := by
  constructor
  · intro ok i m
    exact required p ks ok i ((member p i).mp m)
  · exact fun all s t same => interpolate p ks all (refs p) s t same (fun _ m _ => m)

theorem trialCount (p : Tree) :
    (trials p).length = ((literals p).length + 1) ^ ((Identity18.unique (refs p)).length + 1) := by
  let vs := alphabet (literals p)
  let xs := grid vs (Identity18.unique (refs p))
  change (xs.flatMap (fun s => vs.map (Prod.mk s))).length = _
  simp only [List.length_flatMap,List.length_map]
  rw [show (xs.map fun _ => vs.length) =
    List.replicate xs.length vs.length from List.map_const,List.sum_replicate_nat]
  simp only [xs,sampleCount,vs,alphabet,List.length_cons,Nat.pow_succ]

-- A witness against a proposed result-only support. Returned functions
-- have finite observable projections on refs p.
def challenge (p : Tree) (ks : List Nat) :=
  (minimal p).find? (fun i => decide (i ∉ ks)) |>.bind fun i =>
    (witness p i).map fun z => (i,z.1,put z.1 i z.2)

theorem verdict (p : Tree) (ks : List Nat) :
    (challenge p ks = none ↔ determines p ks) ∧
    ∀ i s t, challenge p ks = some (i,s,t) →
      i ∉ ks ∧ (∀ j, j ≠ i → s j = t j) ∧ (∀ j ∈ ks, s j = t j) ∧
      Watch19.read s p ≠ Watch19.read t p := by
  unfold challenge
  rw [least]
  cases m : (minimal p).find? (fun i => decide (i ∉ ks)) with
  | none =>
    have sub : minimal p ⊆ ks := by
      intro j e
      simpa using (List.find?_eq_none.mp m j e)
    simp [sub]
  | some i =>
    have f := List.find?_some m
    have missing : i ∉ ks := of_decide_eq_true f
    have present := List.mem_of_find?_eq_some m
    have existsW := (separation p i).mpr ((member p i).mp present)
    cases h : witness p i with
    | none => simp [h] at existsW
    | some w =>
      obtain ⟨s,v⟩ := w
      obtain ⟨ne,remote,_⟩ := concrete p i s v h
      have notSub : ¬ minimal p ⊆ ks := fun inc => missing (inc present)
      simp only [Option.bind_some,h,Option.map_some]
      refine ⟨by simp [notSub],?_⟩
      intro j x y e
      have id : (i,s,put s i v) = (j,x,y) := Option.some.inj e
      cases id
      exact ⟨missing,remote,fun j mj => remote j (fun eq => missing (eq ▸ mj)),ne⟩


private def short := Result.mk 4 [11]
private def long := Result.mk 4 [22]
private def forked : Tree :=
  .test 0 none (.leaf short) (.test 1 (some 9) (.leaf long) (.leaf short))
private def a : Env := fun _ => none
private def b := put a 0 (some 8)
private def c := put b 1 (some 9)
private def single (p : Tree) : Book := fun _ => some ⟨7,10,p⟩

-- The answer does not change on the first edit. Keeping the old
-- subscriptions then misses the second edit. Logging successes only
-- would not even catch the first edit.
theorem switch :
    let src := single forked
    let old : Memo := fun i => compute a (src i)
    let x := collect [3] old
    let hits := schedule x [] [0]
    let fresh := commit old (writes src src b old hits)
    let y := redirect x hits fresh
    keys (record a forked) = [0] ∧
    (record a forked).log = [⟨0,none,none⟩] ∧
    check a short forked [] = false ∧
    check a short forked [⟨0,none,none⟩,⟨1,some 9,none⟩] = false ∧
    ((record a forked).log.filter fun z => z.seen.isSome) = [] ∧
    Watch19.read a forked ≠ Watch19.read c forked ∧
    hits = [3] ∧ full src a 3 = full src b 3 ∧
    keys (record b forked) = [0,1] ∧
    schedule x [] [1] = [] ∧ schedule y [] [1] = [3] ∧
    project fresh 3 ≠ full src c 3 ∧
    project (commit fresh (writes src src c fresh (schedule y [] [1]))) 3 =
      some (7,long) ∧
    redirect y [3] old 1 = [] := by
  decide +kernel

theorem guardOnly :
    let t := put b 0 (some 7)
    aligned t (record b forked) = true ∧
    record b forked ≠ record t forked ∧
    renewLog t (record b forked) = record t forked ∧
    check t short forked (record b forked).log = false ∧
    aligned c (record b forked) = false ∧
    keys (record b forked) = keys (record c forked) ∧
    Watch19.read b forked ≠ Watch19.read c forked := by
  decide +kernel

-- Same version, family, and reads. The leaf itself was edited.
theorem newRule :
    let alt := Tree.test 0 none (.leaf long) (.leaf short)
    let src := single forked
    let dst := single alt
    let old : Memo := fun i => compute a (src i)
    let x := collect [3] old
    let ks := poll [3] old a a
    let changed := edits [3] src dst
    ks = [] ∧ changed = [3] ∧
    (record a alt).log = (record a forked).log ∧
    check a short alt (record a forked).log = false ∧
    project (commit old (writes src dst a old (schedule x [] ks))) 3 = some (7,short) ∧
    project (commit old (writes src dst a old (schedule x changed ks))) 3 = some (7,long) := by
  decide +kernel

-- An unreachable contradictory branch carries a static key. A
-- reachable but redundant test changes its log only. A dormant key
-- absent from another snapshot is essential globally.
theorem distinction :
    let p := Tree.test 0 none
      (.test 0 (some 3) (.test 2 none (.leaf long) (.leaf short))
        (.test 3 none (.leaf short) (.leaf short)))
      (.test 1 (some 9) (.leaf long) (.leaf short))
    refs p = [0,0,2,3,1] ∧ keys (record a p) = [0,0,3] ∧
    record a p ≠ record (put a 3 (some 0)) p ∧
    (∀ s, Watch19.read s p = Watch19.read s forked) ∧
    minimal forked = [0,1] ∧
    (challenge forked [0]).map (fun z => z.1) = some 1 ∧
    (challenge forked [0,1]).isNone = true ∧
    (witness (.test 3 none (.leaf short) (.leaf short)) 3).isNone = true := by
  refine ⟨rfl,rfl,by decide +kernel,?_,by decide +kernel⟩
  intro s
  by_cases h : s 0 = none
  · by_cases q : s 3 = none <;> simp [Watch19.read,forked,h,q]
  · simp [Watch19.read,forked,h]

end ReadSupport
