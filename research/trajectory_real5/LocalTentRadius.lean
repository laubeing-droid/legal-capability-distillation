import SharedTent

namespace LocalTentRadius
open SharedTent

-- Per-query certificate; no globally bounded cover of positive-dimensional Z^d.
def localNear {d} (t : Table d) (r : Nat) (q : Point d) : Prop :=
  ∃ p∈t.samples.points, Point.dist q p≤r

def tableCheck {d} (t : Table d) : Bool :=
  t.outputs.columns.all fun c =>
    decide (c.values.length=t.samples.points.length) && checkColumn t.samples.points c.values

theorem checked_aligned {d} (t : Table d) (h : tableCheck t=true) : WellAligned t := by
  intro c hc
  exact of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.1 h c hc)).1

theorem checked_no_conflict {d} (t : Table d) (h : tableCheck t=true) (c : OutputColumn)
    (hc : c∈t.outputs.columns) {p q : Point d} {a b : Int}
    (ha : (p,a)∈List.zip t.samples.points c.values) (hb : (q,b)∈List.zip t.samples.points c.values)
    (hs : p.coords=q.coords) : a=b :=
  checkColumn_sound _ _ ((Bool.and_eq_true _ _).mp (List.all_eq_true.1 h c hc)).2 ha hb hs

def nearScan (r : Nat) : List Nat → Option Nat × Nat
  | [] => (none,0)
  | x::xs =>
    if x≤r then (some 0,1)
    else let y := nearScan r xs
         (y.1.map Nat.succ,y.2+1)

theorem near_found_iff (r : Nat) (xs : List Nat) :
    (nearScan r xs).1.isSome=true ↔ ∃ m∈xs, m≤r := by
  induction xs with
  | nil => simp [nearScan]
  | cons x xs ih =>
    by_cases hx : x≤r
    · simp [nearScan,hx]
    · simp only [nearScan,if_neg hx,Option.isSome_map,ih,List.mem_cons]
      constructor
      · rintro ⟨m,hm,hb⟩; exact ⟨m,Or.inr hm,hb⟩
      · rintro ⟨m,hm,hb⟩; rcases hm with rfl|hm
        · exact absurd hb hx
        · exact ⟨m,hm,hb⟩

theorem near_index_sound (r : Nat) (xs : List Nat) (i : Nat) (h : (nearScan r xs).1=some i) :
    ∃ m, xs[i]?=some m ∧ m≤r := by
  induction xs generalizing i with
  | nil => simp [nearScan] at h
  | cons x xs ih =>
    by_cases hx : x≤r
    · simp [nearScan,hx] at h
      subst i; exact ⟨x,rfl,hx⟩
    · simp only [nearScan,if_neg hx] at h
      cases he : (nearScan r xs).1 with
      | none => simp [he] at h
      | some j =>
        simp [he] at h
        subst i
        obtain ⟨m,hm,hr⟩ := ih j he
        exact ⟨m,by simpa using hm,hr⟩

theorem near_scan_count (r : Nat) (xs : List Nat) : (nearScan r xs).2≤xs.length := by
  induction xs with
  | nil => simp [nearScan]
  | cons x xs ih =>
    by_cases hx : x≤r <;> simp [nearScan,hx] <;> omega

theorem near_scan_exact {d} (t : Table d) (r : Nat) (q : Point d) :
    (nearScan r (t.sharedDistances q)).1.isSome=true ↔ localNear t r q := by
  rw [near_found_iff]
  simp only [Table.sharedDistances,distances,localNear,List.mem_map]
  constructor
  · rintro ⟨m,⟨p,hp,rfl⟩,hm⟩; exact ⟨p,hp,hm⟩
  · rintro ⟨p,hp,hm⟩; exact ⟨_,⟨p,hp,rfl⟩,hm⟩

def guardedQuery {d} (t : Table d) (r : Nat) (q : Point d) : Option (List Int) :=
  if tableCheck t && (nearScan r (t.sharedDistances q)).1.isSome then some (t.readout q) else none

theorem query_acceptance_exact {d} (t : Table d) (r : Nat) (q : Point d) :
    guardedQuery t r q = some (t.readout q) ↔ tableCheck t=true ∧ localNear t r q := by
  unfold guardedQuery
  by_cases ht : tableCheck t=true
  · rw [←near_scan_exact]
    cases (nearScan r (t.sharedDistances q)).1 <;> simp [ht]
  · have hf : tableCheck t=false := Bool.eq_false_iff.2 ht
    simp [hf]

theorem query_rejects_uncovered {d} (t : Table d) (r : Nat) (q : Point d) (h : ¬localNear t r q) :
    guardedQuery t r q=none := by
  have hn : (nearScan r (t.sharedDistances q)).1.isSome=false :=
    Bool.eq_false_iff.2 (fun hh => h ((near_scan_exact t r q).1 hh))
  simp [guardedQuery,hn]

-- Direct application of old per-row score lemmas, replacing only impossible global
-- coverage premise by the actual accepted query witness.
theorem local_target_sandwich {d} (t : Table d) (c : OutputColumn) (hc : c∈t.outputs.columns)
    (r : Nat) (f : Point d→Int)
    (hmatch : MatchesOnSamples t.samples.points c.values f) (hlip : GlobalLipschitz c.L f)
    (q : Point d) (haccept : guardedQuery t r q=some (t.readout q)) :
    t.readoutColumn c q≤f q ∧ f q-t.readoutColumn c q≤2*((c.L:Int)*(r:Int)) := by
  have ha := (query_acceptance_exact t r q).1 haccept
  have hlen := checked_aligned t ha.1 c hc
  let S := List.zipWith (fun (v:Int) (m:Nat)=>v-(c.L:Int)*(m:Int)) c.values (distances q t.samples.points)
  let R := maxList S
  have hne : S≠[] := zipWith_distances_ne_nil q c.L t.samples.points c.values t.samples.nonempty hlen
  have hu : R≤f q := by
    apply maxList_le_of_all_le hne
    intro z hz
    obtain ⟨p,v,hpv,hzEq⟩ := mem_zip_of_score_mem_zipWith q c.L t.samples.points c.values hz
    have hd : f p - f q ≤ (c.L:Int)*(Point.dist p q:Int) := by
      simpa [Int.natCast_mul] using int_le_of_natAbs_le (hlip p q)
    rw [hzEq]
    change v-(c.L:Int)*(Point.dist q p:Int)≤f q
    rw [Point.dist_comm q p,←hmatch hpv]
    omega
  obtain ⟨p,hp,hd⟩ := ha.2
  obtain ⟨v,hpv⟩ := exists_zip_of_mem_left hlen.symm hp
  have hs : scoreEntry c.L q (p,v)≤R :=
    maxList_ge_of_mem (score_mem_zipWith_of_mem_zip q c.L t.samples.points c.values hpv)
  have hs' : v-(c.L:Int)*(Point.dist q p:Int)≤R := by simpa [scoreEntry] using hs
  rw [←hmatch hpv] at hs'
  have hf : f q-f p ≤ (c.L:Int)*(Point.dist q p:Int) := by
    simpa [Int.natCast_mul] using int_le_of_natAbs_le (hlip q p)
  have hm : (c.L:Int)*(Point.dist q p:Int)≤(c.L:Int)*(r:Int) := int_mul_le_of_nat_le hd
  exact ⟨hu,by change f q-R≤_; omega⟩

def headBound {d} (points : List (Point d)) : Nat :=
  (points.map fun p=>p.coords.headD 0 |>.natAbs).sum

theorem head_abs_le {d} (points : List (Point d)) (p : Point d) (hp : p∈points) :
    (p.coords.headD 0).natAbs≤headBound points := by
  induction points with
  | nil => simp at hp
  | cons x xs ih =>
    rcases List.mem_cons.1 hp with rfl|hx
    · simp [headBound]
    · simp only [headBound,List.map_cons,List.sum_cons]
      have h := ih hx
      unfold headBound at h
      omega

theorem global_positive_dim_cover_impossible (d r : Nat) (points : List (Point (d+1))) :
    ¬ WithinRadius points r := by
  intro h
  let b := headBound points
  let q : Point (d+1) := ⟨((b+r+1 : Nat):Int)::List.replicate d 0,by simp⟩
  obtain ⟨p,hp,hd⟩ := h q
  have hb := head_abs_le points p hp
  cases he : p.coords with
  | nil => have hh := p.len_eq; rw [he] at hh; simp at hh
  | cons x xs =>
    rw [he] at hb
    simp only [List.headD_cons] at hb
    change cheb q.coords p.coords≤r at hd
    rw [he] at hd
    change max (Int.natAbs (((b+r+1:Nat):Int)-x)) (cheb (List.replicate d 0) xs)≤r at hd
    have hA := Nat.le_trans (Nat.le_max_left _ _) hd
    have hB := (natAbs_le_iff_int.1 hA).2
    have hC := (natAbs_le_iff_int.1 hb).2
    change x ≤ (b:Int) at hC
    omega

def p1 (x : Int) : Point 1 := ⟨[x],rfl⟩
def demoTable : Table 1 :=
  ⟨⟨[p1 0,p1 2],by decide,by decide⟩,⟨[⟨1,[0,2]⟩]⟩⟩

theorem finite_domain_nonempty_and_rejects_outside :
    guardedQuery demoTable 1 (p1 1)=some [1] ∧ guardedQuery demoTable 1 (p1 5)=none := by decide

-- Measured coordinate reduction: subtraction, absolute value, maximum each time.
def measuredCheb : List Int→List Int→Nat×Nat
  | [],_ => (0,0)
  | _::_,[] => (0,0)
  | x::xs,y::ys =>
    let z := measuredCheb xs ys
    (max (Int.natAbs (x-y)) z.1,z.2+3)

theorem measured_cheb_value (xs ys : List Int) : (measuredCheb xs ys).1=cheb xs ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih => cases ys <;> simp [measuredCheb,cheb,ih]

theorem measured_cheb_cost (xs ys : List Int) (h : xs.length=ys.length) :
    (measuredCheb xs ys).2=3*xs.length := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have he : xs.length=ys.length := by simpa using h
      simp [measuredCheb,ih ys he]
      omega

def measuredDistances {d} (q : Point d) : List (Point d)→List Nat×Nat
  | [] => ([],0)
  | p::ps =>
    let a := measuredCheb q.coords p.coords
    let b := measuredDistances q ps
    (a.1::b.1,a.2+b.2)

theorem measured_distances_values {d} (q : Point d) (ps : List (Point d)) :
    (measuredDistances q ps).1=distances q ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [measuredDistances,distances,Point.dist,measured_cheb_value,ih]

theorem measured_distances_cost {d} (q : Point d) (ps : List (Point d)) :
    (measuredDistances q ps).2=ps.length*(3*d) := by
  induction ps with
  | nil => simp [measuredDistances]
  | cons p ps ih =>
    simp only [measuredDistances,measured_cheb_cost _ _ (q.len_eq.trans p.len_eq.symm),q.len_eq,ih,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

-- Actual per-column score generation and maximum reduction with explicit cost.
def measuredScores (L : Nat) : List Int→List Nat→List Int×Nat
  | [],_ => ([],0)
  | _::_,[] => ([],0)
  | v::vs,m::ms =>
    let s := measuredScores L vs ms
    ((v-(L:Int)*(m:Int))::s.1,s.2+2)

theorem scores_value (L : Nat) (vs : List Int) (ds : List Nat) :
    (measuredScores L vs ds).1=List.zipWith (fun (v:Int) (m:Nat)=>v-(L:Int)*(m:Int)) vs ds := by
  induction vs generalizing ds with
  | nil => rfl
  | cons v vs ih => cases ds <;> simp [measuredScores,ih]

theorem scores_cost (L : Nat) (vs : List Int) (ds : List Nat) (h : vs.length=ds.length) :
    (measuredScores L vs ds).2=2*vs.length := by
  induction vs generalizing ds with
  | nil => rfl
  | cons v vs ih =>
    cases ds with
    | nil => simp at h
    | cons x ds =>
      have he : vs.length=ds.length := by simpa using h
      simp [measuredScores,ih ds he]
      omega

def measuredMaximum (acc : Int) : List Int→Int×Nat
  | [] => (acc,0)
  | x::xs => let r:=measuredMaximum (max acc x) xs; (r.1,r.2+1)

theorem measured_max_value (acc : Int) (xs : List Int) : (measuredMaximum acc xs).1=maxListAcc acc xs := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp [measuredMaximum,maxListAcc,ih]

theorem measured_max_cost (acc : Int) (xs : List Int) : (measuredMaximum acc xs).2=xs.length := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp [measuredMaximum,ih]

def measuredColumn (c : OutputColumn) (ds : List Nat) : Int×Nat :=
  let s := measuredScores c.L c.values ds
  match s.1 with
  | [] => (0,s.2)
  | x::xs =>
    let m := measuredMaximum x xs
    (m.1,s.2+m.2)

theorem measured_column_exact (c : OutputColumn) (ds : List Nat) :
    (measuredColumn c ds).1=columnReadout c.L c.values ds := by
  unfold measuredColumn columnReadout
  rw [←scores_value]
  dsimp only
  cases he : (measuredScores c.L c.values ds).1 <;> simp [he,maxList,measured_max_value]

theorem measured_column_cost (c : OutputColumn) (ds : List Nat) (h : c.values.length=ds.length) :
    (measuredColumn c ds).2=2*ds.length+(ds.length-1) := by
  have hv : (measuredScores c.L c.values ds).1.length=ds.length := by
    rw [scores_value,List.length_zipWith,h,Nat.min_self]
  have hs := scores_cost c.L c.values ds h
  unfold measuredColumn
  simp only [hs,h]
  split
  next he => rw [he] at hv; simp at hv; simp [←hv]
  next he => rw [he] at hv; simp only [List.length_cons] at hv; rw [measured_max_cost]; omega

def meterColumns (ds : List Nat) : List OutputColumn→List Int×Nat
  | [] => ([],0)
  | c::cs =>
    let a:=measuredColumn c ds
    let b:=meterColumns ds cs
    (a.1::b.1,a.2+b.2)

theorem metered_columns_exact (ds : List Nat) (cs : List OutputColumn) :
    (meterColumns ds cs).1=cs.map (fun c=>columnReadout c.L c.values ds) := by
  induction cs with
  | nil => rfl
  | cons c cs ih=> simp [meterColumns,measured_column_exact,ih]

theorem metered_columns_cost (ds : List Nat) (cs : List OutputColumn)
    (h : ∀ c∈cs,c.values.length=ds.length) :
    (meterColumns ds cs).2=cs.length*(2*ds.length+(ds.length-1)) := by
  induction cs with
  | nil => simp [meterColumns]
  | cons c cs ih=>
    simp only [meterColumns,measured_column_cost _ _ (h c List.mem_cons_self),
      ih (fun c hc=>h c (List.mem_cons_of_mem _ hc)),List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

structure QueryMeter where
  distanceOps : Nat
  nearOps : Nat
  readoutOps : Nat
  distanceStorage : Nat
  scoreStorageCumulative : Nat
  outputStorage : Nat
  deriving Repr

-- Widths are independently supplied exact representation bounds; the actual
-- costed run exposes count of retained distances, allocated score rows and outputs.
def measuredQuery {d} (t : Table d) (q : Point d) (r distWidth scoreWidth outWidth : Nat) :
    Option (List Int)×QueryMeter :=
  let ds:=measuredDistances q t.samples.points
  let scan:=nearScan r ds.1
  let result:=if scan.1.isSome then some (meterColumns ds.1 t.outputs.columns) else none
  (result.map Prod.fst,
   ⟨ds.2,scan.2,result.map Prod.snd |>.getD 0,
    ds.1.length*distWidth,(if scan.1.isSome then ds.1.length*t.outputs.columns.length*scoreWidth else 0),
    (result.map fun x=>x.1.length*outWidth).getD 0⟩)

theorem measured_query_value {d} (t : Table d) (q : Point d) (r wδ wσ wo : Nat)
    (hc : tableCheck t=true) :
    (measuredQuery t q r wδ wσ wo).1 = guardedQuery t r q := by
  unfold measuredQuery guardedQuery Table.readout Table.sharedDistances
  simp only [measured_distances_values,hc,Bool.true_and]
  split <;> simp [*,metered_columns_exact]

theorem measured_query_counts {d} (t : Table d) (q : Point d) (r wδ wσ wo : Nat)
    (hc : tableCheck t=true) (hn : localNear t r q) :
    let m:=(measuredQuery t q r wδ wσ wo).2
    let n:=t.samples.points.length
    let k:=t.outputs.columns.length
    m.distanceOps=n*(3*d) ∧
    m.nearOps≤n ∧
    m.readoutOps=k*(2*n+(n-1)) ∧
    m.distanceStorage=n*wδ ∧ m.scoreStorageCumulative=n*k*wσ ∧ m.outputStorage=k*wo := by
  have hds : (distances q t.samples.points).length=t.samples.points.length := by simp [distances]
  have hcols : ∀ c∈t.outputs.columns,c.values.length=(distances q t.samples.points).length := by
    intro c h; rw [hds]; exact checked_aligned t hc c h
  have hh := (near_scan_exact t r q).2 hn
  unfold Table.sharedDistances at hh
  have hscan := near_scan_count r (distances q t.samples.points)
  rw [hds] at hscan
  simp [measuredQuery,measured_distances_values,measured_distances_cost,hh,
    metered_columns_cost _ _ hcols,metered_columns_exact,hds,hscan]

-- Unshared schedule literally regenerates distances independently for each
-- column. Sharing only wins on distance construction if coordinates and metric
-- are exactly identical, with positive dimension and at least two output columns.
def unsharedCost (n d k : Nat) : Nat := k*(n*(3*d))
def sharedCost (n d : Nat) : Nat := n*(3*d)

-- An actual separate-recompute implementation, for comparison, not a hypothetical
-- multiplication of old work. Readout values coincide with the shared implementation.
def unsharedRun {d} (q : Point d) (ps : List (Point d)) : List OutputColumn→List Int×Nat
  | [] => ([],0)
  | c::cs =>
    let ds := measuredDistances q ps
    let v := measuredColumn c ds.1
    let r := unsharedRun q ps cs
    (v.1::r.1,ds.2+v.2+r.2)

theorem unshared_run_exact {d} (q : Point d) (ps : List (Point d)) (cs : List OutputColumn) :
    (unsharedRun q ps cs).1=(meterColumns (measuredDistances q ps).1 cs).1 := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [unsharedRun,meterColumns,ih]

theorem unshared_run_cost {d} (q : Point d) (ps : List (Point d)) (cs : List OutputColumn) :
    (unsharedRun q ps cs).2=unsharedCost ps.length d cs.length+
      (meterColumns (measuredDistances q ps).1 cs).2 := by
  induction cs with
  | nil => simp [unsharedRun,unsharedCost,meterColumns]
  | cons c cs ih =>
    simp only [unsharedRun,measured_distances_cost,meterColumns,ih,unsharedCost,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

-- One shared distance array vs k independent allocations, only cumulative
-- allocation (a serial recomputing algorithm may recycle its one buffer).
theorem shared_distance_allocation_saved (n k w : Nat) (hn:0<n) (hk:1<k) (hw:0<w) :
    n*w<k*(n*w) := by
  have h := Nat.mul_lt_mul_of_pos_right hk (Nat.mul_pos hn hw)
  simpa using h

theorem replicated_distance_cost_saved (n d k : Nat) (hn : n>0) (hd : d>0) (hk : k>1) :
    sharedCost n d < unsharedCost n d k := by
  have hp : 0<n*(3*d) := Nat.mul_pos hn (by omega)
  unfold sharedCost unsharedCost
  have h := Nat.mul_lt_mul_of_pos_right hk hp
  simpa using h

theorem no_sharing_no_saving (n d : Nat) : sharedCost n d=unsharedCost n d 1 := by simp [sharedCost,unsharedCost]
theorem incompatible_distance_substitution_changes_output :
    columnReadout 1 [10] [0] ≠ columnReadout 1 [10] [2] := by decide
theorem high_dim_shared_distance_can_dominate :
    sharedCost 10 100 > unsharedCost 10 1 10 := by decide

end LocalTentRadius
