import ProjectionGuard263
namespace ProjectionMeter263
open ProjectionRebuildBill ProjectionGuard263

-- Actual list indexing follows bitAt's zero/cons recursion.
def bitVisits (bits : List Bool) (i : Nat) : Nat := min (i+1) bits.length
def extractionVisits (proj : List Nat) (bits : List Bool) : Nat :=
  (proj.map (bitVisits bits)).sum

theorem valid_extraction_visits (proj : List Nat) (bits : List Bool)
    (h : ∀ p ∈ proj, p < bits.length) :
    extractionVisits proj bits = (proj.map (fun i=>i+1)).sum := by
  unfold extractionVisits
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  exact Nat.min_eq_left (h i hi)

-- Number of compared bit pairs under short-circuit structural equality.
def eqBits : List Bool → List Bool → Nat
  | a::as,b::bs => 1 + if a=b then eqBits as bs else 0
  | _,_ => 0

theorem eqBits_le_left (a b : List Bool) : eqBits a b ≤ a.length := by
  induction a generalizing b with
  | nil => simp [eqBits]
  | cons x xs ih =>
    cases b with
    | nil => simp [eqBits]
    | cons y ys =>
      have hy := ih ys
      by_cases h : x=y <;> simp [eqBits,h] <;> omega

def rowsCount (bs : List Bucket) : Nat := (bs.map fun b => b.rows.length).sum

def insertComparisons (key : List Bool) : List Bucket → Nat
  | [] => 0
  | b::bs => 1+if key=b.key then 0 else insertComparisons key bs

def insertBits (key : List Bool) : List Bucket → Nat
  | [] => 0
  | b::bs => eqBits key b.key + if key=b.key then 0 else insertBits key bs

def insertAppend (key : List Bool) : List Bucket → Nat
  | [] => 0
  | b::bs => if key=b.key then b.rows.length else insertAppend key bs

theorem insert_cmp_bound (key : List Bool) (bs : List Bucket) :
    insertComparisons key bs ≤ bs.length := by
  induction bs with
  | nil => simp [insertComparisons]
  | cons b bs ih => by_cases h : key=b.key <;> simp [insertComparisons,h] <;> omega

theorem insert_bits_bound (key : List Bool) (bs : List Bucket) :
    insertBits key bs ≤ bs.length * key.length := by
  induction bs with
  | nil => simp [insertBits]
  | cons b bs ih =>
    have v := eqBits_le_left key b.key
    by_cases h : key=b.key
    · subst key
      simp [insertBits,Nat.add_mul]
      omega
    · simp [insertBits,h,Nat.add_mul]
      omega

theorem insert_append_bound (key : List Bool) (bs : List Bucket) :
    insertAppend key bs ≤ rowsCount bs := by
  induction bs with
  | nil => simp [insertAppend,rowsCount]
  | cons b bs ih => by_cases h : key=b.key <;> simp [insertAppend,h,rowsCount] at * <;> omega

theorem add_rows_once (key : List Bool) (c : Candidate) (bs : List Bucket) :
    rowsCount (addToBuckets key c bs) = rowsCount bs+1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    by_cases h : key=b.key
    · have e := Eq.symm h
      simp [addToBuckets,e,rowsCount]; omega
    · have e : b.key ≠ key := Ne.symm h
      simp [addToBuckets,e,rowsCount] at *; omega

theorem add_bucket_bound (key : List Bool) (c : Candidate) (bs : List Bucket) :
    (addToBuckets key c bs).length ≤ bs.length+1 := by
  induction bs with
  | nil => simp [addToBuckets]
  | cons b bs ih =>
    by_cases h : b.key = key <;> simp [addToBuckets,h] <;> omega

-- Exact source-row count, key extraction, key comparisons and prior row append cells.
structure BuildBill where
  sourceChecks : Nat
  extraction : Nat
  bucketComparisons : Nat
  keyBits : Nat
  appendCells : Nat
  rowWrites : Nat
deriving DecidableEq

def BuildBill.plus (a b : BuildBill) : BuildBill :=
  ⟨a.sourceChecks+b.sourceChecks,a.extraction+b.extraction,
    a.bucketComparisons+b.bucketComparisons,a.keyBits+b.keyBits,
    a.appendCells+b.appendCells,a.rowWrites+b.rowWrites⟩

def billBuild (proj : List Nat) (src : Nat) : List Candidate → List Bucket → BuildBill
  | [],_ => ⟨0,0,0,0,0,0⟩
  | c::cs,acc =>
    if c.src = src then
      let key := extract proj c.bits
      (BuildBill.mk 1 (extractionVisits proj c.bits) (insertComparisons key acc)
        (insertBits key acc) (insertAppend key acc) 1).plus
          (billBuild proj src cs (addToBuckets key c acc))
    else (BuildBill.mk 1 0 0 0 0 0).plus (billBuild proj src cs acc)

def sameSource (src : Nat) (cs : List Candidate) := cs.filter fun c => decide (c.src = src)

theorem extract_length_exact (p : List Nat) (b : List Bool) :
    (extract p b).length = p.length := by induction p <;> simp_all [extract]

theorem build_exact_rows (p : List Nat) (src : Nat) (cs : List Candidate) (acc : List Bucket) :
    (billBuild p src cs acc).sourceChecks = cs.length ∧
    (billBuild p src cs acc).rowWrites = (sameSource src cs).length ∧
    (billBuild p src cs acc).extraction =
      ((sameSource src cs).map fun c => extractionVisits p c.bits).sum := by
  induction cs generalizing acc with
  | nil => simp [billBuild,sameSource]
  | cons c cs ih =>
    by_cases h : c.src = src
    · obtain ⟨u,v,w⟩ := ih (addToBuckets (extract p c.bits) c acc)
      simp [billBuild,h,BuildBill.plus,sameSource] at *; omega
    · obtain ⟨u,v,w⟩ := ih acc
      simp [billBuild,h,BuildBill.plus,sameSource] at *; omega

def tri : Nat → Nat
  | 0 => 0
  | n+1 => n+tri n

theorem build_cost_general (p : List Nat) (src : Nat) (cs : List Candidate) (acc : List Bucket) :
    let n := (sameSource src cs).length
    let bill := billBuild p src cs acc
    bill.bucketComparisons ≤ n*acc.length+tri n ∧
    bill.keyBits ≤ (n*acc.length+tri n)*p.length ∧
    bill.appendCells ≤ n*rowsCount acc+tri n := by
  induction cs generalizing acc with
  | nil => simp [billBuild,sameSource,tri]
  | cons c cs ih =>
    by_cases h : c.src = src
    · let key := extract p c.bits
      let n := (sameSource src cs).length
      let next := addToBuckets key c acc
      obtain ⟨bc,kb,ap⟩ := ih next
      have bn := add_bucket_bound key c acc
      have rn := add_rows_once key c acc
      change next.length ≤ acc.length+1 at bn
      change rowsCount next = rowsCount acc+1 at rn
      have c0 := insert_cmp_bound key acc
      have b0 := insert_bits_bound key acc
      have ap0 := insert_append_bound key acc
      have ml : n*next.length ≤ n*(acc.length+1) := Nat.mul_le_mul_left n bn
      have mb : (n*next.length+tri n)*p.length ≤ (n*(acc.length+1)+tri n)*p.length :=
        Nat.mul_le_mul_right p.length (Nat.add_le_add_right ml (tri n))
      have kl : key.length = p.length := extract_length_exact p c.bits
      change (billBuild p src cs next).bucketComparisons ≤ n*next.length+tri n at bc
      change (billBuild p src cs next).keyBits ≤ (n*next.length+tri n)*p.length at kb
      change (billBuild p src cs next).appendCells ≤ n*rowsCount next+tri n at ap
      rw [rn] at ap
      rw [kl] at b0
      have sh : (sameSource src (c::cs)).length = n+1 := by simp [sameSource,h,n]
      simp only [billBuild,h,if_true,BuildBill.plus]
      rw [sh]
      change insertComparisons key acc + (billBuild p src cs next).bucketComparisons ≤
        (n+1)*acc.length+tri (n+1) ∧
        insertBits key acc + (billBuild p src cs next).keyBits ≤
        ((n+1)*acc.length+tri (n+1))*p.length ∧
        insertAppend key acc + (billBuild p src cs next).appendCells ≤
        (n+1)*rowsCount acc+tri (n+1)
      simp only [tri,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at ml mb ap kb ⊢
      exact ⟨by omega,by omega,by omega⟩
    · have sh : (sameSource src (c::cs)).length = (sameSource src cs).length := by simp [sameSource,h]
      simpa [billBuild,h,BuildBill.plus,sh] using ih acc

theorem one_build_bound (p : List Nat) (src : Nat) (cs : List Candidate) :
    let n := (sameSource src cs).length
    let bill := billBuild p src cs []
    bill.bucketComparisons ≤ tri n ∧ bill.keyBits ≤ tri n*p.length ∧ bill.appendCells ≤ tri n := by
  simpa [rowsCount] using build_cost_general p src cs []

-- Lookup has the same sequential tests as the insertion key search.
def lookupComparisons := insertComparisons
def lookupBits := insertBits

def maskVisits : List Bool → List Bool → List Bool → List Nat → Nat
  | b::bs,a::as,w::ws,_::cs => 1 + if a && !(decide (b=w)) then 0 else maskVisits bs as ws cs
  | _,_,_,_ => 0

def comparisonCharges : List Bool → List Bool → List Bool → List Nat → Nat
  | b::bs,a::as,w::ws,c::cs =>
    (if a then c else 0) + if a && !(decide (b=w)) then 0 else comparisonCharges bs as ws cs
  | _,_,_,_ => 0

theorem mask_visits_bound (b a w : List Bool) (c : List Nat) :
    maskVisits b a w c ≤ b.length := by
  induction b generalizing a w c with
  | nil => simp [maskVisits]
  | cons x xs ih =>
    cases a <;> cases w <;> cases c <;> simp [maskVisits]
    rename_i av as wv ws cv cs
    have h := ih as ws cs
    split <;> omega

def lookupBill (tbl : List Candidate) (q : Query) :
    Nat × Nat × Nat × Nat × Nat :=
  let idx := buildIndex tbl q.proj q.src
  let rows := lookupBuckets q.key idx
  (lookupComparisons q.key idx,lookupBits q.key idx,
    (rows.map fun c => maskVisits c.bits c.allow q.want q.cost).sum,
    (rows.map fun c => comparisonCharges c.bits c.allow q.want q.cost).sum,
    (keepRemaining q rows).length)

theorem lookup_real_bucket (tbl : List Candidate) (q : Query) :
    (lookupBill tbl q).2.2.1 =
      ((filterRows q.proj q.src q.key tbl).map fun c => maskVisits c.bits c.allow q.want q.cost).sum ∧
    (lookupBill tbl q).2.2.2.2 = (evalQueryFull tbl q).length := by
  simp [lookupBill,lookup_buildIndex,evalQueryFull_eq_filter]

theorem lookup_cost_bound (tbl : List Candidate) (q : Query) :
    let idx := buildIndex tbl q.proj q.src
    (lookupBill tbl q).1 ≤ idx.length ∧
    (lookupBill tbl q).2.1 ≤ idx.length*q.key.length := by
  exact ⟨insert_cmp_bound _ _,insert_bits_bound _ _⟩

def lateBitsFamily (n : Nat) : List Bool := List.replicate n true
theorem actual_index_visit_example :
    extractionVisits [0,1,2,3] (lateBitsFamily 4) = 10 ∧
    let rows : List Candidate := [⟨1,1,[],[]⟩,⟨2,1,[],[]⟩,⟨3,1,[],[]⟩]
    (billBuild [] 1 rows []).appendCells = 3 ∧
    (billBuild [] 1 rows []).bucketComparisons = 2 := by decide
end ProjectionMeter263
