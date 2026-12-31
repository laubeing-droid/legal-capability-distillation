import Mat8Calc

namespace Mat8Gauge
open Mat8Calc
variable {m n r : Nat}

def column (A : Mat m r) (k : Fin r) :=
  (List.finRange m).filter (fun i => decide (A i k ≠ 0))

def row (B : Mat r n) (k : Fin r) :=
  (List.finRange n).filter (fun j => decide (B k j ≠ 0))

-- Each emitted record performs exactly one rational multiplication.
def emit (A : Mat m r) (z : Vec r) (k : Fin r) : List (Fin m × Rat) :=
  if z k = 0 then [] else
    (column A k).map (fun i => (i,A i k * z k))

def products (A : Mat m r) (z : Vec r) :=
  (List.finRange r).flatMap (emit A z)

def work (A : Mat m r) (z : Vec r) :=
  ((List.finRange r).map (fun k => if z k = 0 then 0 else (column A k).length)).sum

theorem counted (A : Mat m r) (z : Vec r) : (products A z).length = work A z := by
  simp only [products,List.length_flatMap,work]
  congr 1
  apply List.map_inj_left.mpr
  intro k _
  by_cases h : z k = 0 <;> simp [emit,h]

def collect (terms : List (Fin m × Rat)) : Vec m :=
  fun i => total (fun t => if t.1 = i then t.2 else 0) terms

private theorem unique (m : Nat) : (List.finRange m).Nodup := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ,List.nodup_cons]
    refine ⟨by simp; exact fun i => Fin.succ_ne_zero i,?_⟩
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact ih.imp (fun a h => a (Fin.succ_inj.mp h))

private theorem readOne (i : Fin m) (f : Vec m) (s : List (Fin m)) (nd : s.Nodup) :
    collect (s.map (fun j => (j,f j))) i = if i ∈ s then f i else 0 := by
  induction s with
  | nil => simp [collect,total]
  | cons j s ih =>
    rw [List.nodup_cons] at nd
    have u := ih nd.2
    unfold collect at *
    by_cases h : j = i
    · subst j
      simp [total,u,nd.1,Rat.add_zero]
    · simp [total,u,h,Ne.symm h,Rat.zero_add]

private theorem readCol (A : Mat m r) (z : Vec r) (k : Fin r) (i : Fin m) :
    collect (emit A z k) i = A i k * z k := by
  by_cases h : z k = 0
  · simp [emit,h,collect,total]
  · rw [emit,if_neg h,readOne i (fun j => A j k * z k) (column A k)
      ((unique m).sublist (List.filter_sublist))]
    by_cases b : A i k = 0 <;> simp [column,b]

private theorem combine (i : Fin m) (xs ys : List (Fin m × Rat)) :
    collect (xs++ys) i = collect xs i + collect ys i := by
  induction xs with
  | nil => simp [collect,total,Rat.zero_add]
  | cons x xs ih =>
    simp only [collect,List.cons_append,total] at *
    rw [ih,Rat.add_assoc]

theorem sparse (A : Mat m r) (z : Vec r) : collect (products A z) = mv A z := by
  funext i
  unfold products mv
  induction List.finRange r with
  | nil => rfl
  | cons k s ih => rw [List.flatMap_cons,combine,readCol,ih,total]

-- New index k reads old index src k. The diagonal is indexed before reordering.
structure Gauge (r : Nat) where
  src : Fin r → Fin r
  back : Fin r → Fin r
  backSrc : ∀ k, back (src k) = k
  srcBack : ∀ k, src (back k) = k
  perm : ((List.finRange r).map src).Perm (List.finRange r)
  D : Vec r
  nonzero : ∀ k, D k ≠ 0

def applyG (g : Gauge r) (z : Vec r) : Vec r :=
  fun k => g.D (g.src k) * z (g.src k)

def undoG (g : Gauge r) (z : Vec r) : Vec r :=
  fun k => z (g.back k) / g.D k

def left (g : Gauge r) (A : Mat m r) : Mat m r :=
  fun i k => A i (g.src k) / g.D (g.src k)

def right (g : Gauge r) (B : Mat r n) : Mat r n :=
  fun k j => g.D (g.src k) * B (g.src k) j

private theorem cancel (a d : Rat) (h : d ≠ 0) : d * a / d = a := by
  rw [Rat.mul_comm,Rat.mul_div_cancel h]

theorem inverse (g : Gauge r) (z : Vec r) :
    undoG g (applyG g z) = z ∧ applyG g (undoG g z) = z := by
  constructor
  · funext k
    simp only [applyG,undoG,g.srcBack,cancel _ _ (g.nonzero _)]
  · funext k
    simp only [applyG,undoG,g.backSrc]
    rw [Rat.mul_comm,Rat.div_mul_cancel (g.nonzero _)]

private theorem permTotal (f : Vec r) (xs ys : List (Fin r)) (h : xs.Perm ys) :
    total f xs = total f ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [total,ih]
  | swap => simp only [total]; grind
  | trans _ _ p q => exact p.trans q

private theorem remap (g : Gauge r) (f : Vec r) :
    total (fun i => f (g.src i)) (List.finRange r) = total f (List.finRange r) := by
  rw [← permTotal f _ _ g.perm]
  induction List.finRange r with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,total,total,ih]

theorem invariant (g : Gauge r) (A : Mat m r) (B : Mat r n) :
    mm (left g A) (right g B) = mm A B := by
  funext i j
  simp only [mm,left,right,← Rat.mul_assoc,Rat.div_mul_cancel (g.nonzero _)]
  exact remap g (fun k => A i k * B k j)

private theorem scaleSum (a : Rat) (f : Vec n) (s : List (Fin n)) :
    total (fun j => a * f j) s = a * total f s := by
  induction s with
  | nil => simp [total]
  | cons j s ih => rw [total,total,Rat.mul_add,ih]

theorem transported (g : Gauge r) (B : Mat r n) (x : Vec n) :
    mv (right g B) x = applyG g (mv B x) := by
  funext k
  simp only [mv,applyG,right,Rat.mul_assoc]
  exact scaleSum _ (fun j => B (g.src k) j * x j) _

theorem composed (g : Gauge r) (A : Mat m r) (B : Mat r n) (x : Vec n) :
    mv (left g A) (mv (right g B) x) = mv A (mv B x) := by
  rw [product,product,invariant]

private theorem divZero (a d : Rat) (p : d ≠ 0) : (a / d = 0) ↔ a = 0 := by
  have h := Rat.mul_eq_zero (a := a/d) (b := d)
  rw [Rat.div_mul_cancel p,or_iff_left p] at h
  exact h.symm

theorem support (g : Gauge r) (A : Mat m r) (B : Mat r n) (z : Vec r) (k : Fin r) :
    column (left g A) k = column A (g.src k) ∧
    row (right g B) k = row B (g.src k) ∧
    (applyG g z k = 0 ↔ z (g.src k) = 0) := by
  simp only [column,left,row,right,applyG,ne_eq,divZero _ _ (g.nonzero _),
    Rat.mul_eq_zero,or_iff_right (g.nonzero _),and_self]

private theorem sumEq (xs ys : List Nat) (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ p q => exact p.trans q

theorem dynamic (g : Gauge r) (A : Mat m r) (B : Mat r n) (x : Vec n) :
    work (left g A) (mv (right g B) x) = work A (mv B x) := by
  rw [transported]
  have z := g.perm.map (fun k => if mv B x k = 0 then 0 else (column A k).length)
  rw [List.map_map] at z
  have p := support g A B (mv B x)
  simp only [work,(p _).1,(p _).2.2]
  exact sumEq _ _ z

-- A nonlinear internal map must also be carried into the new coordinates.
def transport (g : Gauge r) (h : Vec r → Vec r) (x : Vec r) :=
  applyG g (h (undoG g x))

theorem localMap (g : Gauge r) (A : Mat m r) (B : Mat r n)
    (h : Vec r → Vec r) (x : Vec n) :
    mv (left g A) (transport g h (mv (right g B) x)) = mv A (h (mv B x)) := by
  rw [transport,transported,(inverse g _).1]
  funext i
  simp only [mv,left,applyG,← Rat.mul_assoc,Rat.div_mul_cancel (g.nonzero _)]
  exact remap g (fun k => A i k * h (mv B x) k)

def cycle : Gauge 3 where
  src := fun i => ⟨(i.val+1)%3,by omega⟩
  back := fun i => ⟨(i.val+2)%3,by omega⟩
  backSrc := by decide +kernel
  srcBack := by decide +kernel
  perm := by decide +kernel
  D := fun k => if k = 0 then 2 else if k = 1 then 3 else -5
  nonzero := by decide +kernel

def sampleA : Mat 2 3 := fun i k =>
  if i = 0 then (if k = 1 then 0 else 1) else (if k = 2 then 4 else 0)
def sampleB : Mat 3 2 := fun k j =>
  if j = 0 then (if k = 1 then 0 else 1) else (if k = 1 then 2 else 0)
def sampleX : Vec 2 := fun i => if i = 0 then 1 else 0
def positive (x : Vec 3) : Vec 3 := fun i => if x i < 0 then 0 else x i

theorem rotation :
    (List.finRange 3).map cycle.src = [1,2,0] ∧
    (List.finRange 3).map (fun k => (column sampleA k).length) = [1,0,2] ∧
    (List.finRange 3).map (fun k => (column (left cycle sampleA) k).length) = [0,2,1] ∧
    (List.finRange 3).map (mv (right cycle sampleB) sampleX) = [0,-5,2] ∧
    mv (left cycle sampleA) (mv (right cycle sampleB) sampleX) 0 = 2 ∧
    mv sampleA (positive (mv sampleB sampleX)) 0 = 2 ∧
    mv (left cycle sampleA) (positive (mv (right cycle sampleB) sampleX)) 0 = 1 ∧
    work (left cycle sampleA) (mv (right cycle sampleB) sampleX) = 3 := by
  decide +kernel

theorem imbalance :
    let A : Mat 100 2 := fun i k => if k = 0 ∨ i = 0 then 1 else 0
    let u : Vec 2 := fun k => if k = 0 then 1 else 0
    let v : Vec 2 := fun k => if k = 0 then 0 else 1
    (column A 0).length = 100 ∧ (column A 1).length = 1 ∧
    work A u = 100 ∧ work A v = 1 ∧ (101:Rat)/2 < 100 := by
  decide +kernel

end Mat8Gauge
