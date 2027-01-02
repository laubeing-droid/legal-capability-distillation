import Std
import TwoClockIndexCore

namespace TwoClockIndexCost
open TwoClockIndexCore

-- An explicit full-scan comparison/visit model. Each Meter result is computed
-- by its traversal; the second component is the number of charged operations.
abbrev Meter (α : Type) := α × Nat

def anyM (p : α → Bool) : List α → Meter Bool
  | [] => (false,0)
  | x :: xs => let r := anyM p xs
               (p x || r.1,r.2+1)

theorem anyM_value (p : α → Bool) (xs : List α) :
    (anyM p xs).1 = xs.any p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [anyM,ih]

theorem anyM_cost (p : α → Bool) (xs : List α) :
    (anyM p xs).2 = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [anyM,ih]

def allM (p : α → Meter Bool) : List α → Meter Bool
  | [] => (true,0)
  | x :: xs => let a := p x; let r := allM p xs
               (a.1 && r.1, a.2+r.2+1)

theorem allM_value (p : α → Meter Bool) (xs : List α) :
    (allM p xs).1 = xs.all (fun x => (p x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [allM,ih]

theorem allM_constant_cost (p : α → Meter Bool) (xs : List α) (c : Nat)
    (h : ∀ x ∈ xs, (p x).2 = c) :
    (allM p xs).2 = xs.length * (c+1) := by
  induction xs with
  | nil => simp [allM]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp [allM,hx,ht,Nat.add_mul]; omega

def filterM (p : α → Meter Bool) : List α → Meter (List α)
  | [] => ([],0)
  | x::xs => let a := p x; let r := filterM p xs
              (if a.1 then x::r.1 else r.1, a.2+r.2+1)

theorem filterM_value (p : α → Meter Bool) (xs : List α) :
    (filterM p xs).1 = xs.filter (fun x => (p x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [filterM,List.filter_cons,ih]

theorem filterM_constant_cost (p : α → Meter Bool) (xs : List α) (c : Nat)
    (h : ∀ x ∈ xs, (p x).2 = c) :
    (filterM p xs).2 = xs.length * (c+1) := by
  induction xs with
  | nil => simp [filterM]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp [filterM,hx,ht,Nat.add_mul]; omega

def mapM (f : α → Meter β) : List α → Meter (List β)
  | [] => ([],0)
  | x::xs => let a := f x; let r := mapM f xs
              (a.1::r.1,a.2+r.2+1)

theorem mapM_value (f : α → Meter β) (xs : List α) :
    (mapM f xs).1 = xs.map (fun x => (f x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [mapM,ih]

theorem mapM_cost (f : α → Meter β) (xs : List α) :
    (mapM f xs).2 = (xs.map (fun x => (f x).2+1)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [mapM,ih]; omega

-- First occurrence retained; compares each retained head with all remaining
-- elements and recursively processes the resulting shorter tail.
def dedupM [BEq α] (xs : List α) : Meter (List α) :=
  match xs with
  | [] => ([],0)
  | x::xs =>
    let ys := xs.filter (fun y => !(y == x))
    let r := dedupM ys
    (x::r.1, xs.length+r.2+1)
termination_by xs.length
decreasing_by
  simp only [List.length_unattach]
  apply Nat.lt_succ_of_le
  calc
    _ ≤ xs.attach.length := List.length_filter_le _ _
    _ = xs.length := List.length_attach

theorem dedupM_value [BEq α] (xs : List α) : (dedupM xs).1 = xs.eraseDups := by
  cases xs with
  | nil => rw [dedupM]; rfl
  | cons x xs =>
    rw [dedupM,List.eraseDups_cons]
    simp only
    rw [dedupM_value]
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem dedupM_cost_bound [BEq α] (xs : List α) : (dedupM xs).2 ≤ xs.length * (xs.length+1) := by
  cases xs with
  | nil => rw [dedupM]; simp
  | cons x xs =>
    let ys := xs.filter (fun y => !(y == x))
    have hlen : ys.length ≤ xs.length := List.length_filter_le _ _
    have h := dedupM_cost_bound ys
    have hm : ys.length*(ys.length+1) ≤ xs.length*(xs.length+1) :=
      Nat.mul_le_mul hlen (Nat.succ_le_succ hlen)
    rw [dedupM]
    change xs.length+(dedupM ys).2+1 ≤ (xs.length+1)*(xs.length+1+1)
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at h hm ⊢
    omega
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

-- Group installation computes a list of keys, measured deduplication, and
-- explicitly scans the original group for each distinct key.
def groupM [BEq β] (key : α → β) (xs : List α) : Meter (List (β × List α)) :=
  let d := dedupM (xs.map key)
  let b := mapM (fun k =>
    let g := filterM (fun x => (key x == k,0)) xs
    ((k,g.1),g.2)) d.1
  (b.1,xs.length+d.2+b.2)

theorem groupM_value [BEq β] (key : α → β) (xs : List α) :
    (groupM key xs).1 = group key xs := by
  simp [groupM,group,mapM_value,filterM_value,dedupM_value]

theorem groupM_cost_exact [BEq β] (key : α → β) (xs : List α) :
    (groupM key xs).2 = xs.length + (dedupM (xs.map key)).2 +
      (xs.map key).eraseDups.length * (xs.length+1) := by
  simp [groupM,mapM_cost,filterM_constant_cost,dedupM_value,List.map_const',List.sum_replicate_nat]

-- Explicit traversal of each frozen endpoint-key list and charged emission of
-- every candidate row (including the rows which later fail the intersection).
def selectM (p : β → Bool) : List (β × List α) → Meter (List α)
  | [] => ([],0)
  | (k,rs)::gs => let r := selectM p gs
                    if p k then (rs++r.1,1+rs.length+r.2)
                    else (r.1,1+r.2)

theorem selectM_value (p : β → Bool) (gs : List (β × List α)) :
    (selectM p gs).1 = selectGroups gs p := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rcases g with ⟨k,rs⟩
    rw [selectGroups,List.flatMap_cons]
    change (selectM p ((k,rs)::gs)).1 = (if p k then rs else []) ++ selectGroups gs p
    by_cases h : p k = true <;> simp [selectM,h,ih]

theorem selectM_cost (p : β → Bool) (gs : List (β × List α)) :
    (selectM p gs).2 = gs.length + (selectGroups gs p).length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rcases g with ⟨k,rs⟩
    by_cases h : p k = true <;> simp [selectM,selectGroups,h,ih] <;> omega

def jointM (a b : List (Entry w)) : Meter (List (Entry w)) :=
  filterM (fun e => anyM (fun y => decide (e=y)) b) a

theorem jointM_value (a b : List (Entry w)) :
    (jointM a b).1 = joint a b := by
  have h : ∀ e : Entry w, (anyM (fun y => decide (e=y)) b).1 = decide (e ∈ b) := by
    intro e
    rw [anyM_value,List.any_eq]
    by_cases hm : e ∈ b
    · simp [hm]
    · simp [hm]
  simp [jointM,joint,filterM_value,h]

theorem jointM_cost (a b : List (Entry w)) :
    (jointM a b).2 = a.length * (b.length+1) := by
  exact filterM_constant_cost _ _ _ (by simp [anyM_cost])

-- Freeze actual masks via exhaustive comparison over the required items.
def maskM (hash : Nat → Fin w) (xs : List Nat) : Meter (Vector Bool w) :=
  let v := Vector.ofFn (fun j => anyM (fun x => hash x == j) xs)
  (v.map Prod.fst, (v.toList.map (fun x => x.2+1)).sum)

theorem maskM_value (hash : Nat → Fin w) (xs : List Nat) :
    (maskM hash xs).1 = mask hash xs := by
  apply Vector.ext
  intro i hi
  simp [maskM,mask,anyM_value]

theorem maskM_cost (hash : Nat → Fin w) (xs : List Nat) :
    (maskM hash xs).2 = w*(xs.length+1) := by
  simp only [maskM,Vector.toList_ofFn,List.map_ofFn,Function.comp_def,anyM_cost]
  have hc (n c : Nat) : (List.ofFn (fun _ : Fin n => c)).sum = n*c := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.ofFn_succ,List.sum_cons,ih,Nat.succ_mul]; omega
  exact hc _ _

def freezeM (hash : Nat → Fin w) (r : Row) : Meter (Entry w) :=
  let m := maskM hash r.req
  (⟨r,m.1⟩,m.2)

theorem freezeM_value (hash : Nat → Fin w) (r : Row) :
    (freezeM hash r).1 = freeze hash r := by simp [freezeM,freeze,maskM_value]

def bucketM (g : Cat × List (Entry w)) : Meter (Bucket w) :=
  let a := groupM (fun e => e.row.w1) g.2
  let b := groupM (fun e => e.row.w2) g.2
  (⟨g.1,a.1,b.1⟩,a.2+b.2)

theorem bucketM_value (g : Cat × List (Entry w)) :
    (bucketM g).1 = makeBucket g := by simp [bucketM,makeBucket,groupM_value]

def buildM (hash : Nat → Fin (w+1)) (rows : List Row) : Meter (List (Bucket (w+1))) :=
  let es := mapM (freezeM hash) rows
  let gs := groupM (fun e => e.row.cat) es.1
  let bs := mapM bucketM gs.1
  (bs.1,es.2+gs.2+bs.2)

theorem buildM_value (hash : Nat → Fin (w+1)) (rows : List Row) :
    (buildM hash rows).1 = build hash rows := by
  simp [buildM,build,mapM_value,freezeM_value,groupM_value,bucketM_value]

theorem buildM_cost_exact (hash : Nat → Fin (w+1)) (rows : List Row) :
    (buildM hash rows).2 =
      (rows.map (fun r => (w+1)*(r.req.length+1)+1)).sum +
      (groupM (fun e => e.row.cat) (rows.map (freeze hash))).2 +
      ((group (fun e => e.row.cat) (rows.map (freeze hash))).map
        (fun g => (groupM (fun e => e.row.w1) g.2).2 + (groupM (fun e => e.row.w2) g.2).2 + 1)).sum := by
  have f (r : Row) : (freezeM hash r).2 = (w+1)*(r.req.length+1) := by simp [freezeM,maskM_cost]
  simp [buildM,mapM_cost,mapM_value,freezeM_value,f,groupM_value,bucketM]

-- Both axes are computed before intersection, even for a zero-size result.
def bucketHitsM (b : Bucket w) (q : Query) : Meter (List (Entry w)) :=
  if b.cat.isPrefixOf q.cat then
    let a := selectM (fun k => active k q.t1) b.axis1
    let c := selectM (fun k => active k q.t2) b.axis2
    let j := jointM a.1 c.1
    (j.1,1+a.2+c.2+j.2)
  else ([],1)

theorem bucketHitsM_value (b : Bucket w) (q : Query) :
    (bucketHitsM b q).1 = bucketHits b q := by
  by_cases h : b.cat.isPrefixOf q.cat = true <;>
    simp [bucketHitsM,bucketHits,h,axisHits,selectM_value,jointM_value]

theorem bucketHitsM_match_cost (b : Bucket w) (q : Query) (hp : b.cat.isPrefixOf q.cat = true) :
    (bucketHitsM b q).2 = 1+b.axis1.length+(axisHits b.axis1 q.t1).length+
      b.axis2.length+(axisHits b.axis2 q.t2).length+
      (axisHits b.axis1 q.t1).length*((axisHits b.axis2 q.t2).length+1) := by
  simp [bucketHitsM,hp,selectM_cost,jointM_cost,selectM_value,axisHits]; omega

-- Bucket result append copies its hits; accumulated candidates are not
-- rescanned through full rows. Its cost explicitly charges the concatenation.
def candidatesM (q : Query) : List (Bucket w) → Meter (List (Entry w))
  | [] => ([],0)
  | b::bs => let a := bucketHitsM b q; let r := candidatesM q bs
              (a.1++r.1,a.2+a.1.length+r.2)

theorem candidatesM_value (bs : List (Bucket w)) (q : Query) :
    (candidatesM q bs).1 = candidates bs q := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (candidatesM q (b::bs)).1 = bucketHits b q ++ candidates bs q
    simp [candidatesM,ih,bucketHitsM_value]

theorem candidatesM_cost (bs : List (Bucket w)) (q : Query) :
    (candidatesM q bs).2 = (bs.map (fun b => (bucketHitsM b q).2+(bucketHits b q).length)).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [candidatesM,bucketHitsM_value,ih]

-- The full comparison count for an exact pass uses every required item and
-- every denied item; no premature success from a hash collision.
def exactM (req deny : List Nat) : Meter Bool :=
  allM (fun x => let a := anyM (fun y => x == y) deny; (!a.1,a.2)) req

theorem exactM_value (req deny : List Nat) : (exactM req deny).1 = exactOK req deny := by
  simp only [exactM,exactOK,allM_value,anyM_value,List.contains_eq_any_beq]

theorem exactM_cost (req deny : List Nat) :
    (exactM req deny).2 = req.length*(deny.length+1) := by
  exact allM_constant_cost _ _ _ (by simp [anyM_cost])

def fastM (e : Entry w) (deny : List Nat) (db : Vector Bool w) : Meter Bool :=
  let a := anyM (fun j : Fin w => e.bitmap[j.val] && db[j.val]) (List.finRange w)
  if a.1 then let r := exactM e.row.req deny; (r.1,a.2+r.2+1)
  else (true,a.2+1)

theorem fastM_value (e : Entry w) (deny : List Nat) (db : Vector Bool w) :
    (fastM e deny db).1 = fastOK e deny db := by
  have h : (anyM (fun j : Fin w => e.bitmap[j.val] && db[j.val]) (List.finRange w)).1 = bitsOverlap e.bitmap db := anyM_value _ _
  simp only [fastM,fastOK,h]
  split <;> simp [exactM_value]

theorem fastM_cost (e : Entry w) (deny : List Nat) (db : Vector Bool w) :
    (fastM e deny db).2 = w+1 +
      (if bitsOverlap e.bitmap db then e.row.req.length*(deny.length+1) else 0) := by
  have he : (anyM (fun j : Fin w => e.bitmap[j.val] && db[j.val]) (List.finRange w)).1 = bitsOverlap e.bitmap db := anyM_value _ _
  simp only [fastM,he,anyM_cost,List.length_finRange]
  split <;> simp [exactM_cost] <;> omega

def queryM (hash : Nat → Fin (w+1)) (bs : List (Bucket (w+1))) (q : Query) : Meter (List Nat) :=
  let d := maskM hash q.deny
  let cs := candidatesM q bs
  let f := filterM (fun e => fastM e q.deny d.1) cs.1
  let o := dedupM (f.1.map (fun e => e.row.id))
  (o.1,d.2+cs.2+f.2+f.1.length+o.2)

theorem queryM_value (hash : Nat → Fin (w+1)) (bs : List (Bucket (w+1))) (q : Query) :
    (queryM hash bs q).1 = query hash bs q := by
  simp [queryM,query,dedupM_value,filterM_value,fastM_value,candidatesM_value,maskM_value]

theorem metered_query_equiv (hash : Nat → Fin (w+1)) (rows : List Row) (q : Query) (id : Nat) :
    id ∈ (queryM hash (buildM hash rows).1 q).1 ↔ id ∈ baseline rows q := by
  rw [buildM_value,queryM_value,query_equiv]

-- Exact expression for the implementation's complete charge under the above
-- primitives; this is a statement about the metered pipeline, not CPU time.
theorem queryM_cost_exact (hash : Nat → Fin (w+1)) (bs : List (Bucket (w+1))) (q : Query) :
    let cs := candidates bs q
    let db := mask hash q.deny
    let final := cs.filter (fun e => fastOK e q.deny db)
    (queryM hash bs q).2 = (w+1)*(q.deny.length+1) + (candidatesM q bs).2 +
      (filterM (fun e => fastM e q.deny db) cs).2 + final.length +
      (dedupM (final.map (fun e => e.row.id))).2 := by
  simp [queryM,maskM_cost,maskM_value,candidatesM_value,filterM_value,fastM_value]

end TwoClockIndexCost
