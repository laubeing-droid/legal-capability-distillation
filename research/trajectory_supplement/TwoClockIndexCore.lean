import Std

namespace TwoClockIndexCore

abbrev Cat := List Nat
abbrev Window := Int × Int

structure Row where
  id : Nat
  cat : Cat
  w1 : Window
  w2 : Window
  req : List Nat
  deriving DecidableEq

structure Query where
  cat : Cat
  t1 : Int
  t2 : Int
  deny : List Nat

def active (w : Window) (t : Int) : Bool := decide (w.1 ≤ t ∧ t < w.2)

theorem left_endpoint (e l : Int) (h : e < l) : active (e,l) e = true := by
  simp [active,h]

theorem right_endpoint (e l : Int) : active (e,l) l = false := by simp [active]

theorem empty_window (e l t : Int) (h : l ≤ e) : active (e,l) t = false := by
  simp [active]; omega

def exactOK (req deny : List Nat) : Bool := req.all (fun x => !deny.contains x)

theorem exactOK_iff (req deny : List Nat) :
    exactOK req deny = true ↔ ∀ x ∈ req, x ∉ deny := by
  simp [exactOK,List.all_eq_true]

def baseline (rows : List Row) (q : Query) : List Nat :=
  ((rows.filter (fun r => r.cat.isPrefixOf q.cat && active r.w1 q.t1 &&
    active r.w2 q.t2 && exactOK r.req q.deny)).map Row.id).eraseDups

-- Frozen finite bitmap; actual lookup uses Vector cells.
def mask (hash : Nat → Fin w) (xs : List Nat) : Vector Bool w :=
  Vector.ofFn (fun j => xs.any (fun x => hash x == j))

def bitsOverlap (a b : Vector Bool w) : Bool :=
  (List.finRange w).any (fun j => a[j.val] && b[j.val])

theorem common_item_sets_bits (hash : Nat → Fin w) (xs ys : List Nat)
    (x : Nat) (hx : x ∈ xs) (hy : x ∈ ys) :
    bitsOverlap (mask hash xs) (mask hash ys) = true := by
  apply List.any_eq_true.mpr
  refine ⟨hash x,List.mem_finRange _,?_⟩
  simp only [mask,Vector.getElem_ofFn,Bool.and_eq_true]
  exact ⟨List.any_eq_true.mpr ⟨x,hx,by simp⟩,List.any_eq_true.mpr ⟨x,hy,by simp⟩⟩

theorem zero_bits_no_common (hash : Nat → Fin w) (xs ys : List Nat)
    (h : bitsOverlap (mask hash xs) (mask hash ys) = false) :
    exactOK xs ys = true := by
  apply (exactOK_iff xs ys).mpr
  intro x hx hy
  have hb := common_item_sets_bits hash xs ys x hx hy
  simp [h] at hb

structure Entry (w : Nat) where
  row : Row
  bitmap : Vector Bool w
  deriving DecidableEq

def freeze (hash : Nat → Fin w) (r : Row) : Entry w := ⟨r,mask hash r.req⟩

def fastOK (entry : Entry w) (deny : List Nat) (denyBits : Vector Bool w) : Bool :=
  if bitsOverlap entry.bitmap denyBits then exactOK entry.row.req deny else true

theorem positive_bits_recheck (e : Entry w) (deny : List Nat) (db : Vector Bool w)
    (h : bitsOverlap e.bitmap db = true) : fastOK e deny db = exactOK e.row.req deny := by
  simp [fastOK,h]

theorem frozen_fast_exact (hash : Nat → Fin w) (r : Row) (deny : List Nat) :
    fastOK (freeze hash r) deny (mask hash deny) = exactOK r.req deny := by
  unfold fastOK freeze
  dsimp
  cases h : bitsOverlap (mask hash r.req) (mask hash deny) with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, if_false]
    exact (zero_bits_no_common hash r.req deny h).symm

-- An immutable index keyed by distinct exact prefixes or distinct interval endpoints.
-- The query examines key entries, not the original rows.
def group [BEq β] (key : α → β) (xs : List α) : List (β × List α) :=
  (xs.map key).eraseDups |>.map (fun k => (k,xs.filter (fun x => key x == k)))

def selectGroups (groups : List (β × List α)) (p : β → Bool) : List α :=
  groups.flatMap (fun g => if p g.1 then g.2 else [])

theorem group_select_mem [BEq β] [LawfulBEq β] (key : α → β) (xs : List α)
    (p : β → Bool) (x : α) :
    x ∈ selectGroups (group key xs) p ↔ x ∈ xs ∧ p (key x) = true := by
  constructor
  · intro h
    obtain ⟨g,hg,hx⟩ := List.mem_flatMap.mp h
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hg
    by_cases hk : p k = true
    · simp only [hk,if_true,List.mem_filter,beq_iff_eq] at hx
      obtain ⟨hx,he⟩ := hx
      exact ⟨hx,he ▸ hk⟩
    · simp [hk] at hx
  · rintro ⟨hx,hp⟩
    apply List.mem_flatMap.mpr
    refine ⟨(key x,xs.filter (fun y => key y == key x)), ?_, ?_⟩
    · exact List.mem_map.mpr ⟨key x,List.mem_eraseDups.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩),rfl⟩
    · simp [hp,hx]

structure Bucket (w : Nat) where
  cat : Cat
  axis1 : List (Window × List (Entry w))
  axis2 : List (Window × List (Entry w))

def makeBucket (g : Cat × List (Entry w)) : Bucket w :=
  ⟨g.1,group (fun e => e.row.w1) g.2,group (fun e => e.row.w2) g.2⟩

def build (hash : Nat → Fin (w+1)) (rows : List Row) : List (Bucket (w+1)) :=
  (group (fun e => e.row.cat) (rows.map (freeze hash))).map makeBucket

def axisHits (index : List (Window × List (Entry w))) (t : Int) : List (Entry w) :=
  selectGroups index (fun k => active k t)

def joint (a b : List (Entry w)) : List (Entry w) :=
  a.filter (fun e => decide (e ∈ b))

def bucketHits (bucket : Bucket w) (q : Query) : List (Entry w) :=
  if bucket.cat.isPrefixOf q.cat then joint (axisHits bucket.axis1 q.t1) (axisHits bucket.axis2 q.t2) else []

def candidates (index : List (Bucket w)) (q : Query) : List (Entry w) :=
  index.flatMap (fun g => bucketHits g q)

theorem candidate_mem (hash : Nat → Fin (w+1)) (rows : List Row) (q : Query) (e : Entry (w+1)) :
    e ∈ candidates (build hash rows) q ↔
    e ∈ rows.map (freeze hash) ∧ e.row.cat.isPrefixOf q.cat = true ∧
      active e.row.w1 q.t1 = true ∧ active e.row.w2 q.t2 = true := by
  constructor
  · intro h
    obtain ⟨b,hb,he⟩ := List.mem_flatMap.mp h
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hb
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hg
    unfold bucketHits makeBucket at he
    dsimp at he
    by_cases hk : k.isPrefixOf q.cat = true
    · simp only [hk,if_true,joint,List.mem_filter,decide_eq_true_eq] at he
      have h1 := (group_select_mem (fun e : Entry (w+1) => e.row.w1) _ (fun k => active k q.t1) e).mp he.1
      have h2 := (group_select_mem (fun e : Entry (w+1) => e.row.w2) _ (fun k => active k q.t2) e).mp he.2
      have hrow := List.mem_filter.mp h1.1
      exact ⟨hrow.1,(beq_iff_eq.mp hrow.2) ▸ hk,h1.2,h2.2⟩
    · simp [hk] at he
  · rintro ⟨he,hp,h1,h2⟩
    let k := e.row.cat
    let g := (k,(rows.map (freeze hash)).filter (fun x => x.row.cat == k))
    have hg : g ∈ group (fun x : Entry (w+1) => x.row.cat) (rows.map (freeze hash)) :=
      List.mem_map.mpr ⟨k,List.mem_eraseDups.mpr (List.mem_map.mpr ⟨e,he,rfl⟩),rfl⟩
    have hem : e ∈ g.2 := List.mem_filter.mpr ⟨he,by simp [k]⟩
    apply List.mem_flatMap.mpr
    refine ⟨makeBucket g,List.mem_map.mpr ⟨g,hg,rfl⟩,?_⟩
    have ha := (group_select_mem (fun e : Entry (w+1) => e.row.w1) g.2 (fun k => active k q.t1) e).mpr ⟨hem,h1⟩
    have hb := (group_select_mem (fun e : Entry (w+1) => e.row.w2) g.2 (fun k => active k q.t2) e).mpr ⟨hem,h2⟩
    simp only [bucketHits,makeBucket,g,k,hp,if_true,joint,List.mem_filter,decide_eq_true_eq]
    exact ⟨ha,hb⟩

def query (hash : Nat → Fin (w+1)) (index : List (Bucket (w+1))) (q : Query) : List Nat :=
  let db := mask hash q.deny
  (((candidates index q).filter (fun e => fastOK e q.deny db)).map (fun e => e.row.id)).eraseDups

theorem query_equiv (hash : Nat → Fin (w+1)) (rows : List Row) (q : Query) (id : Nat) :
    id ∈ query hash (build hash rows) q ↔ id ∈ baseline rows q := by
  simp only [query,baseline,List.mem_eraseDups,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨e,⟨he,hf⟩,hid⟩
    obtain ⟨hm,hp,h1,h2⟩ := (candidate_mem hash rows q e).mp he
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
    rw [frozen_fast_exact] at hf
    exact ⟨r,⟨hr,by simp [freeze] at *; simp [hp,h1,h2,hf]⟩,hid⟩
  · rintro ⟨r,⟨hr,h⟩,hid⟩
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hp,h1⟩,h2⟩,hf⟩ := h
    refine ⟨freeze hash r,⟨?_,?_⟩,hid⟩
    · exact (candidate_mem hash rows q _).mpr ⟨List.mem_map.mpr ⟨r,hr,rfl⟩,hp,h1,h2⟩
    · rwa [frozen_fast_exact]

-- Rebuild and query structural operation accounting (comparison budgets,
-- not CPU time). Both axis key tables are scanned separately and the
-- intermediate hits are charged before intersection.
def groupCost (xs : List α) (groups : List (β × List α)) : Nat :=
  xs.length * xs.length + xs.length * groups.length

def rebuildCost (hash : Nat → Fin (w+1)) (rows : List Row) : Nat :=
  let es := rows.map (freeze hash)
  let gs := group (fun e => e.row.cat) es
  (w+1) * (rows.map (fun r => r.req.length)).sum + groupCost es gs +
  (gs.map (fun g => groupCost g.2 (group (fun e => e.row.w1) g.2) +
    groupCost g.2 (group (fun e => e.row.w2) g.2))).sum

def queryCost (hash : Nat → Fin (w+1)) (index : List (Bucket (w+1))) (q : Query) : Nat :=
  let db := mask hash q.deny
  let activeBuckets := index.filter (fun b => b.cat.isPrefixOf q.cat)
  let cs := candidates index q
  (w+1)*q.deny.length + index.length +
  (activeBuckets.map (fun b =>
    let a1 := axisHits b.axis1 q.t1
    let a2 := axisHits b.axis2 q.t2
    b.axis1.length + b.axis2.length + a1.length + a2.length + a1.length*a2.length)).sum +
  (w+1)*cs.length +
  ((cs.filter (fun e => bitsOverlap e.bitmap db)).map (fun e => e.row.req.length*q.deny.length)).sum +
  cs.length*cs.length

-- Both axes can each hit n rows and still have no joint result.
def familyA (n : Nat) : List Row := (List.range n).map (fun i => ⟨i,[],(0,1),(1,2),[]⟩)
def familyB (n : Nat) : List Row := (List.range n).map (fun i => ⟨n+i,[],(1,2),(0,1),[]⟩)
def family (n : Nat) := familyA n ++ familyB n
def q0 : Query := ⟨[],0,0,[]⟩

theorem family_axis_counts (n : Nat) :
    ((family n).filter (fun r => active r.w1 0)).length = n ∧
    ((family n).filter (fun r => active r.w2 0)).length = n := by
  have ht : (List.range n).filter (fun _ => true) = List.range n := List.filter_eq_self.mpr (by simp)
  have hf : (List.range n).filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
  simp [family,familyA,familyB,List.filter_append,List.filter_map,Function.comp_def,active,ht,hf]

theorem family_no_joint (n : Nat) (r : Row) (h : r ∈ family n) :
    ¬(active r.w1 0 = true ∧ active r.w2 0 = true) := by
  simp only [family,List.mem_append,familyA,familyB,List.mem_map] at h
  rcases h with ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩ <;> simp [active]

theorem family_query_empty (hash : Nat → Fin (w+1)) (n : Nat) :
    query hash (build hash (family n)) q0 = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro id h
  have hb := (query_equiv hash (family n) q0 id).mp h
  simp only [baseline,List.mem_eraseDups,List.mem_map,List.mem_filter,Bool.and_eq_true] at hb
  obtain ⟨r,⟨hr,⟨⟨⟨_,h1⟩,h2⟩,_⟩⟩,_⟩ := hb
  exact family_no_joint n r hr ⟨h1,h2⟩

theorem collision_requires_exact :
    bitsOverlap (mask (fun _ => (0 : Fin 1)) [1]) (mask (fun _ => (0 : Fin 1)) [2]) = true ∧
    fastOK (freeze (fun _ => (0 : Fin 1)) ⟨0,[],(0,1),(0,1),[1]⟩)
      [2] (mask (fun _ => (0 : Fin 1)) [2]) = true := by decide

end TwoClockIndexCore
