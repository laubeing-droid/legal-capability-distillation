import Std

namespace PhaseMeter471

/-! Exact logical operation meter for actual scalar-expanded array DAG routines.
One index/read/write primitive counted per actual call; machine costs use the
explicit word/address bounds, not actual wall-clock claims. -/
structure Meter where
  add : Nat
  mul : Nat
  div : Nat
  cmp : Nat
  read : Nat
  write : Nat
  addr : Nat
 deriving DecidableEq, Repr

def Meter.zero : Meter := ⟨0,0,0,0,0,0,0⟩
def Meter.plus (a b : Meter) : Meter :=
  ⟨a.add+b.add,a.mul+b.mul,a.div+b.div,a.cmp+b.cmp,
   a.read+b.read,a.write+b.write,a.addr+b.addr⟩

def Meter.total (a : Meter) : Nat := a.add+a.mul+a.div+a.cmp+a.read+a.write+a.addr
def Meter.bits (a : Meter) (w acc addrWidth : Nat) : Nat :=
  a.add*acc + a.mul*w*acc + a.div*acc*acc + a.cmp*acc +
    (a.read+a.write)*acc + a.addr*addrWidth

def traversal (n : Nat) : Meter := ⟨0,0,0,0,n,n,n⟩
theorem traversal_total (n : Nat) : (traversal n).total = 3*n := by
  change 0+0+0+0+n+n+n=3*n
  omega

theorem meter_total_add (a b : Meter) : (a.plus b).total = a.total+b.total := by
  cases a; cases b
  simp [Meter.total,Meter.plus]
  omega

theorem meter_bits_add (a b : Meter) (w acc aw : Nat) :
    (a.plus b).bits w acc aw = a.bits w acc aw+b.bits w acc aw := by
  cases a; cases b
  simp [Meter.bits,Meter.plus]
  grind

-- Generic transactional traversal counts calls actually executed by its body.
def walk {S A : Type} (step : S → A → S × Meter) : (s : S) → List A → S × Meter
  | s, [] => (s,Meter.zero)
  | s, x::xs =>
    let one := step s x
    let rest := walk step one.1 xs
    (rest.1,one.2.plus rest.2)

theorem walk_bound {S A : Type} (step : S → A → S × Meter) (price : A → Nat)
    (h : ∀ s x, (step s x).2.total ≤ price x) (s : S) (xs : List A) :
    (walk step s xs).2.total ≤ (xs.map price).sum := by
  induction xs generalizing s with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    change ((step s x).2.plus (walk step (step s x).1 xs).2).total ≤ price x+(xs.map price).sum
    rw [meter_total_add]
    exact Nat.add_le_add (h s x) (ih (step s x).1)

theorem walk_exact {S A : Type} (step : S → A → S × Meter) (price : A → Nat)
    (h : ∀ s x, (step s x).2.total = price x) (s : S) (xs : List A) :
    (walk step s xs).2.total = (xs.map price).sum := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    change ((step s x).2.plus (walk step (step s x).1 xs).2).total = price x+(xs.map price).sum
    rw [meter_total_add,h,ih]

theorem constant_price_sum {A : Type} (xs : List A) (k : Nat) :
    (xs.map fun _ => k).sum = k*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.mul_add,Nat.mul_one]
    omega

structure Edge where
  parent : Nat
  weight : Int
 deriving Repr

structure Row where
  index : Nat
  bias : Int
  parents : List Edge
  knots : List Int
  step : Nat
 deriving Repr

-- Offline stores original parent ports and adjacent slope numerator. The
-- separately checked duplicate/malformed/word-range conditions are explicit.
structure Segment where
  base : Int
  delta : Int
 deriving Repr

def compileKnots : List Int → Array Segment × Meter
  | [] => (#[],Meter.zero)
  | x::xs =>
    let step := fun (s : Int × Array Segment) (y : Int) =>
       ((y,s.2.push ⟨s.1,y-s.1⟩), (⟨1,0,0,0,2,1,1⟩ : Meter))
    let work := walk step (x,#[]) xs
    (work.1.2,work.2)

theorem knot_compile_count (xs : List Int) :
    (compileKnots xs).2.total ≤ 5*xs.length := by
  cases xs with
  | nil => exact Nat.le_refl _
  | cons x xs =>
    unfold compileKnots
    have h := walk_exact
      (fun (s : Int × Array Segment) (y : Int) =>
        ((y,s.2.push ⟨s.1,y-s.1⟩),(⟨1,0,0,0,2,1,1⟩ : Meter)))
      (fun _ => 5) (by intro s x; rfl) (x,#[]) xs
    rw [constant_price_sum] at h
    change (walk _ (x,#[]) xs).2.total ≤ 5*(xs.length+1)
    rw [h]
    omega

structure CompiledRow where
  idx : Nat
  bias : Int
  parents : Array Edge
  table : Array Segment
  step : Nat
  valid : Bool

def parentBuildStep (s : Array Edge × Bool) (e : Edge) (rowIdx : Nat) :
    (Array Edge × Bool) × Meter :=
  ((s.1.push e,s.2 && (e.parent < rowIdx)),⟨0,0,0,1,1,1,1⟩)

def compileRow (r : Row) : CompiledRow × Meter :=
  let parents := walk (fun s e => parentBuildStep s e r.index) (#[],true) r.parents
  let knots := compileKnots r.knots
  (⟨r.index,r.bias,parents.1.1,knots.1,r.step,parents.1.2 && (0<r.step)⟩,
   (parents.2.plus knots.2).plus ⟨0,0,0,1,1,1,1⟩)

theorem parent_build_count (r : Row) :
    (walk (fun s e => parentBuildStep s e r.index) (#[],true) r.parents).2.total =
      4*r.parents.length := by
  rw [walk_exact _ (fun _ => 4) (by intro s e; rfl),constant_price_sum]

def rowBuildPrice (r : Row) : Nat := 4*r.parents.length+5*r.knots.length+4
theorem compile_row_bound (r : Row) : (compileRow r).2.total ≤ rowBuildPrice r := by
  unfold compileRow rowBuildPrice
  simp only [meter_total_add,parent_build_count]
  have hk := knot_compile_count r.knots
  change 4*r.parents.length+(compileKnots r.knots).2.total+4 ≤ _
  omega

def build (rs : List Row) : List CompiledRow × Meter :=
  let out := walk (fun s r => let p := compileRow r; (p.1::s,p.2)) [] rs
  (out.1.reverse,out.2.plus (traversal rs.length))

theorem build_bound (rs : List Row) :
    (build rs).2.total ≤ (rs.map rowBuildPrice).sum + 3*rs.length := by
  unfold build
  rw [meter_total_add,traversal_total]
  have h := walk_bound (fun s r => let p := compileRow r; (p.1::s,p.2))
    rowBuildPrice (by intro s r; exact compile_row_bound r) [] rs
  omega

private theorem compiled_acc (rs : List Row) (acc : List CompiledRow) :
    (walk (fun s r => let p := compileRow r; (p.1::s,p.2)) acc rs).1 =
      (rs.map fun r => (compileRow r).1).reverse ++ acc := by
  induction rs generalizing acc with
  | nil => rfl
  | cons r rs ih =>
    change (walk _ ((compileRow r).1::acc) rs).1 = _
    rw [ih]
    simp [List.reverse_cons,List.append_assoc]

theorem build_order (rs : List Row) : (build rs).1 = rs.map fun r => (compileRow r).1 := by
  unfold build
  dsimp only
  rw [compiled_acc]
  simp

def dotStep (vals : Array Int) (s : Int) (e : Edge) : Int × Meter :=
  (s+vals[e.parent]?.getD 0*e.weight,⟨1,1,0,0,2,0,1⟩)
def dot (vals : Array Int) (bias : Int) (es : List Edge) : Int × Meter :=
  walk (dotStep vals) bias es

theorem dot_exact (vals : Array Int) (bias : Int) (es : List Edge) :
    (dot vals bias es).2.total = 5*es.length := by
  unfold dot
  rw [walk_exact _ (fun _ => 5) (by intro s e; rfl),constant_price_sum]

-- Actual equal-step direct indexing. Invalid step/negative/out-of-table
-- input produces none; no scan of all knots. Interior arithmetic cost fixed.
def directSegment (table : Array Segment) (step : Nat) (z : Int) : Option Int × Meter :=
  if step = 0 || z < 0 then (none,⟨0,0,0,2,0,0,0⟩) else
    let i := z.toNat / step
    let r := z.toNat % step
    match table[i]? with
    | none => (none,⟨0,0,2,3,1,0,1⟩)
    | some segment =>
      (some ((segment.base*(step : Int) + segment.delta*(r : Int))/(step : Int)),
        ⟨1,2,3,3,1,1,1⟩)

theorem direct_segment_bound (table : Array Segment) (step : Nat) (z : Int) :
    (directSegment table step z).2.total ≤ 12 := by
  unfold directSegment
  split
  · decide
  · dsimp only
    cases table[z.toNat / step]? <;> simp [Meter.total]

def processOnline (s : Array Int) (r : CompiledRow) : Array Int × Meter :=
  let d := dot s r.bias r.parents.toList
  let a := directSegment r.table r.step d.1
  let v := if r.valid then a.1.getD 0 else 0
  (s.push v,((d.2.plus a.2).plus ⟨0,0,0,1,0,1,1⟩).plus (traversal r.parents.size))

def rowOnlinePrice (r : CompiledRow) : Nat := 8*r.parents.size+15
theorem online_row_bound (s : Array Int) (r : CompiledRow) :
    (processOnline s r).2.total ≤ rowOnlinePrice r := by
  unfold processOnline rowOnlinePrice
  rw [meter_total_add,meter_total_add,meter_total_add,traversal_total,dot_exact]
  simp only [Array.length_toList]
  have ha := direct_segment_bound r.table r.step (dot s r.bias r.parents.toList).1
  change 5*r.parents.size + _ + 3 + 3*r.parents.size ≤ _
  omega

def online (rs : List CompiledRow) : Array Int × Meter := walk processOnline #[] rs

theorem online_bound (rs : List CompiledRow) :
    (online rs).2.total ≤ (rs.map rowOnlinePrice).sum := by
  exact walk_bound processOnline rowOnlinePrice online_row_bound #[] rs

-- Real reverse accumulation through each ordered parent port, explicit edge
-- visits and local multiplications. Valid topological identity externally checked.
def reverseEdge (factor : Int) (s : Array Int) (e : Edge) : Array Int × Meter :=
  let old := s[e.parent]?.getD 0
  (s.set! e.parent (old+factor*e.weight),⟨1,1,0,1,2,1,2⟩)

def reverseRow (s : Array Int) (r : CompiledRow) : Array Int × Meter :=
  let factor := s[r.idx]?.getD 0
  let ps := walk (reverseEdge factor) s r.parents.toList
  (ps.1,(ps.2.plus ⟨0,0,0,0,1,0,1⟩).plus (traversal r.parents.size))

def reverseRowPrice (r : CompiledRow) : Nat := 11*r.parents.size+2
theorem reverse_row_count (s : Array Int) (r : CompiledRow) :
    (reverseRow s r).2.total = reverseRowPrice r := by
  unfold reverseRow reverseRowPrice
  rw [meter_total_add,meter_total_add,traversal_total,walk_exact _ (fun _ => 8) (by intro s e; rfl),constant_price_sum]
  simp [Meter.total]
  omega

def reversePass (rs : List CompiledRow) (s : Array Int) : Array Int × Meter :=
  let p := walk reverseRow s rs.reverse
  (p.1,p.2.plus (traversal rs.length))

theorem reverse_bound (rs : List CompiledRow) (s : Array Int) :
    (reversePass rs s).2.total = (rs.map reverseRowPrice).sum+3*rs.length := by
  unfold reversePass
  rw [meter_total_add,traversal_total,walk_exact _ reverseRowPrice reverse_row_count]
  simp [List.map_reverse,List.sum_reverse]

-- One reverse pass per registered root. Initializing each independent
-- adjoint buffer and adding its actual outputs is charged separately.
def headStep (rs : List CompiledRow) (out : List (Array Int)) (head : Nat) :
    List (Array Int) × Meter :=
  let s := (Array.replicate rs.length (0:Int)).set! head 1
  let rev := reversePass rs s
  (rev.1::out,rev.2.plus ⟨0,0,0,1,rs.length,rs.length+2,rs.length+1⟩)
def heads (rs : List CompiledRow) (hs : List Nat) : List (Array Int) × Meter :=
  walk (headStep rs) [] hs

theorem all_heads_exact (rs : List CompiledRow) (hs : List Nat) :
    (heads rs hs).2.total = ((rs.map reverseRowPrice).sum+6*rs.length+4)*hs.length := by
  unfold heads
  rw [walk_exact _ (fun _ => (rs.map reverseRowPrice).sum+6*rs.length+4),constant_price_sum]
  intro s h
  unfold headStep
  rw [meter_total_add,reverse_bound]
  simp [Meter.total]
  omega

-- Actual one-pass mark. A cut vertex is itself reexamined but does not
-- propagate; another path may still mark its descendants.
def markEdge (marks : Array Bool) (seen : Bool) (e : Edge) : Bool × Meter :=
  (seen || marks[e.parent]?.getD false,⟨0,0,0,1,1,0,1⟩)

def markStep (s : Array Bool × List CompiledRow) (input : CompiledRow × Bool × Bool) :
   (Array Bool × List CompiledRow) × Meter :=
  let r := input.1
  let seed := input.2.1
  let cut := input.2.2
  let p := walk (markEdge s.1) false r.parents.toList
  let hit := seed || p.1
  let active := if hit then r::s.2 else s.2
  ((s.1.push (hit && !cut),active),(p.2.plus ⟨0,0,0,3,0,2,1⟩).plus (traversal r.parents.size))

def markPrice (x : CompiledRow × Bool × Bool) : Nat := 6*x.1.parents.size+6
theorem mark_row_exact (s : Array Bool × List CompiledRow) (x : CompiledRow × Bool × Bool) :
    (markStep s x).2.total = markPrice x := by
  unfold markStep markPrice
  rw [meter_total_add,meter_total_add,traversal_total,walk_exact _ (fun _ => 3) (by intro s e; rfl),constant_price_sum]
  simp [Meter.total]
  omega

def mark (xs : List (CompiledRow × Bool × Bool)) : (Array Bool × List CompiledRow) × Meter :=
  walk markStep (#[],[]) xs

theorem mark_exact (xs : List (CompiledRow × Bool × Bool)) :
    (mark xs).2.total = (xs.map markPrice).sum :=
  walk_exact _ markPrice mark_row_exact (#[],[]) xs

-- Re-evaluation updates old value slots, rather than appending and changing
-- node IDs. Reads kept old indices. Only returned active rows are visited.
def editRow (s : Array Int) (r : CompiledRow) : Array Int × Meter :=
  let d := dot s r.bias r.parents.toList
  let a := directSegment r.table r.step d.1
  let v := if r.valid then a.1.getD 0 else 0
  (s.set! r.idx v,((d.2.plus a.2).plus ⟨0,0,0,1,0,1,1⟩).plus (traversal r.parents.size))

theorem edit_row_bound (s : Array Int) (r : CompiledRow) :
    (editRow s r).2.total ≤ rowOnlinePrice r := by
  unfold editRow rowOnlinePrice
  rw [meter_total_add,meter_total_add,meter_total_add,traversal_total,dot_exact]
  simp only [Array.length_toList]
  have ha := direct_segment_bound r.table r.step (dot s r.bias r.parents.toList).1
  change 5*r.parents.size+_+3+3*r.parents.size ≤ _
  omega

def incremental (xs : List (CompiledRow × Bool × Bool)) (old : Array Int) : Array Int × Meter :=
  let marks := mark xs
  let changed := walk editRow old marks.1.2.reverse
  (changed.1,(marks.2.plus changed.2).plus (traversal marks.1.2.length))

theorem incremental_bound (xs : List (CompiledRow × Bool × Bool)) (old : Array Int) :
    (incremental xs old).2.total ≤
      (xs.map markPrice).sum + (((mark xs).1.2).map rowOnlinePrice).sum + 3*(mark xs).1.2.length := by
  unfold incremental
  rw [meter_total_add,meter_total_add,traversal_total,mark_exact]
  have h := walk_bound editRow rowOnlinePrice edit_row_bound old (mark xs).1.2.reverse
  simp only [List.map_reverse,List.sum_reverse] at h
  omega

-- All primitive logical operations are bounded by a conservative schoolbook
-- charge B, with widths/addresses explicitly counted, not by unit MACs.
theorem primitive_bits_bound (m : Meter) (w acc aw : Nat)
    (hw : w ≤ acc) (ha : aw ≤ acc) (hp : 0 < acc) :
    m.bits w acc aw ≤ m.total*(acc*acc) := by
  unfold Meter.bits Meter.total
  have hadd : m.add*acc ≤ m.add*(acc*acc) := Nat.mul_le_mul_left _ (by have h := Nat.mul_le_mul_right acc (show 1 ≤ acc by omega); simpa using h)
  have hmul : m.mul*w*acc ≤ m.mul*(acc*acc) := by
    have h := Nat.mul_le_mul_left m.mul hw
    have hh := Nat.mul_le_mul_right acc h
    simpa [Nat.mul_assoc] using hh
  have hc : m.cmp*acc ≤ m.cmp*(acc*acc) := Nat.mul_le_mul_left _ (by have h := Nat.mul_le_mul_right acc (show 1 ≤ acc by omega); simpa using h)
  have hio : (m.read+m.write)*acc ≤ (m.read+m.write)*(acc*acc) :=
    Nat.mul_le_mul_left _ (by have h := Nat.mul_le_mul_right acc (show 1 ≤ acc by omega); simpa using h)
  have haw : m.addr*aw ≤ m.addr*(acc*acc) :=
    Nat.mul_le_mul_left _ (Nat.le_trans ha (by have h := Nat.mul_le_mul_right acc (show 1 ≤ acc by omega); simpa using h))
  simp only [Nat.add_mul,Nat.mul_assoc] at *
  omega

end PhaseMeter471
