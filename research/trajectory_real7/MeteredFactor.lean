import CertifiedFactor

open scoped BigOperators Matrix
namespace MeteredFactor
open CertifiedFactor

-- Logical counts on the algorithm's explicit operations. The units are
-- separate; bit length of operands is not a claim of measured bit operations.
structure Meter where
  multiplications : Nat
  additions : Nat
  operandReads : Nat
  sparseAddressReads : Nat
  operandBits : Nat
  pairBuilds : Nat
  materializedWrites : Nat
  deriving DecidableEq, Repr

def Meter.zero : Meter := ⟨0,0,0,0,0,0,0⟩
def Meter.add (a b : Meter) : Meter :=
  ⟨a.multiplications+b.multiplications,a.additions+b.additions,
    a.operandReads+b.operandReads,a.sparseAddressReads+b.sparseAddressReads,
    a.operandBits+b.operandBits,a.pairBuilds+b.pairBuilds,
    a.materializedWrites+b.materializedWrites⟩

structure Counted where
  value : ℚ
  meter : Meter

def bits (q : ℚ) : Nat :=
  Nat.log2 q.num.natAbs + 1 + (Nat.log2 q.den+1)

-- Every pair corresponds to one actual executed multiplication and one fold
-- addition. Both operands are loaded. Sparse terms additionally load a stored index.
def evalPairs (sparse : Bool) : List (ℚ×ℚ) → Counted
  | [] => ⟨0,Meter.zero⟩
  | p::ps =>
      let tail := evalPairs sparse ps
      ⟨p.1*p.2+tail.value,
        Meter.add ⟨1,1,2,if sparse then 1 else 0,bits p.1+bits p.2,1,0⟩ tail.meter⟩

theorem pair_value_exact (sparse : Bool) (ps : List (ℚ×ℚ)) :
    (evalPairs sparse ps).value = pairsDot ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [evalPairs,pairsDot] at *; rw [ih]

theorem pair_meter_exact (sparse : Bool) (ps : List (ℚ×ℚ)) :
    let m := (evalPairs sparse ps).meter
    m.multiplications = ps.length ∧ m.additions = ps.length ∧
      m.operandReads = 2*ps.length ∧
      m.sparseAddressReads = (if sparse then ps.length else 0) ∧
      m.operandBits = (ps.map fun p => bits p.1+bits p.2).sum ∧ m.pairBuilds = ps.length := by
  induction ps with
  | nil => simp [evalPairs,Meter.zero]
  | cons p ps ih =>
      simp only [evalPairs,Meter.add,List.length_cons,List.map_cons,List.sum_cons]
      dsimp only at ih
      rcases ih with ⟨hm,ha,hr,hs,hb,hp⟩
      cases sparse <;> simp_all <;> omega

def denseMeter (row x : Vector n) : Counted :=
  evalPairs false (List.ofFn fun j => (row j,x j))

def sparseMeter (row : List (Fin n×ℚ)) (x : Vector n) : Counted :=
  evalPairs true (row.map (fun e => (e.2,x e.1)))

theorem dense_meter_value (row x : Vector n) :
    (denseMeter row x).value = denseProduct row x := pair_value_exact _ _

theorem sparse_meter_value (row : List (Fin n×ℚ)) (x : Vector n) :
    (sparseMeter row x).value = sparseProduct row x := by
  rw [sparseMeter,pair_value_exact]
  simp [pairsDot,sparseProduct,List.map_map,Function.comp_def]

theorem dense_count_exact (row x : Vector n) :
    (denseMeter row x).meter.multiplications = n ∧
      (denseMeter row x).meter.operandReads = 2*n ∧
      (denseMeter row x).meter.sparseAddressReads = 0 := by
  have h := pair_meter_exact false (List.ofFn fun j => (row j,x j))
  exact ⟨by simpa [denseMeter] using h.1,by simpa [denseMeter] using h.2.2.1,by simpa [denseMeter] using h.2.2.2.1⟩

theorem sparse_count_exact (row : List (Fin n×ℚ)) (x : Vector n) :
    (sparseMeter row x).meter.multiplications = row.length ∧
      (sparseMeter row x).meter.operandReads = 2*row.length ∧
      (sparseMeter row x).meter.sparseAddressReads = row.length := by
  have h := pair_meter_exact true (row.map fun e => (e.2,x e.1))
  exact ⟨by simpa [sparseMeter] using h.1,by simpa [sparseMeter] using h.2.2.1,by simpa [sparseMeter] using h.2.2.2.1⟩

def combine (a b : Counted) : Counted :=
  ⟨a.value+b.value, Meter.add (a.meter.add b.meter) ⟨0,1,2,0,0,0,0⟩⟩

def tally : List Counted → Meter
  | [] => Meter.zero
  | a::as => a.meter.add (tally as)

theorem tally_muls (xs : List Counted) :
    (tally xs).multiplications = (xs.map (fun a => a.meter.multiplications)).sum := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [tally,Meter.add,ih]

theorem tally_reads (xs : List Counted) :
    (tally xs).operandReads = (xs.map (fun a => a.meter.operandReads)).sum := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [tally,Meter.add,ih]

theorem tally_indexes (xs : List Counted) :
    (tally xs).sparseAddressReads = (xs.map (fun a => a.meter.sparseAddressReads)).sum := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [tally,Meter.add,ih]

def inner (v : Mat r n) (x : Vector n) : List Counted :=
  List.ofFn fun i => denseMeter (v i) x

def innerArray (ys : List Counted) : Array ℚ :=
  (ys.map Counted.value).toArray

def resultRows (s : Sparse m n) (u : Mat m r) (v : Mat r n) (x : Vector n)
    (ys : List Counted) (hy : ys.length = r) : List Counted :=
  let a := innerArray ys
  List.ofFn fun i =>
    combine (sparseMeter (s i) x) (denseMeter (u i)
      (fun j => a[j.val]'(by simp [a,innerArray,hy])))

def run (s : Sparse m n) (u : Mat m r) (v : Mat r n) (x : Vector n) : Array ℚ × Meter :=
  let ys := inner v x
  let rows := resultRows s u v x ys (by simp [ys,inner])
  let actual := (tally ys).add (tally rows)
  ((rows.map Counted.value).toArray,
   actual.add ⟨0,0,0,0,0,0,ys.length+rows.length⟩)

theorem metered_middle_exact (v : Mat r n) (x : Vector n) :
    innerArray (inner v x) = middle v x := by
  simp [innerArray,inner,middle,List.map_ofFn,Function.comp_def,dense_meter_value]

theorem run_values_exact (s : Sparse m n) (u : Mat m r) (v : Mat r n) (x : Vector n) :
    (run s u v x).1 = (List.ofFn (program s u v x)).toArray := by
  simp [run,resultRows,List.map_ofFn,Function.comp_def,combine,dense_meter_value,
    sparse_meter_value,metered_middle_exact,program]

theorem middle_mul_exact (v : Mat r n) (x : Vector n) :
    (tally (inner v x)).multiplications = r*n := by
  rw [tally_muls]
  simp [inner,List.map_ofFn,List.sum_ofFn,Function.comp_def,dense_count_exact]

theorem output_mul_exact (s : Sparse m n) (u : Mat m r) (v : Mat r n)
    (x : Vector n) (ys : List Counted) (hy : ys.length = r) :
    (tally (resultRows s u v x ys hy)).multiplications =
      (∑ i : Fin m, (s i).length) + m*r := by
  rw [tally_muls]
  simp [resultRows,List.map_ofFn,List.sum_ofFn,Function.comp_def,combine,Meter.add,
    dense_count_exact,sparse_count_exact,Finset.sum_add_distrib]

theorem exact_shared_mul_count (s : Sparse m n) (u : Mat m r) (v : Mat r n) (x : Vector n) :
    (run s u v x).2.multiplications = r*n + (∑ i : Fin m, (s i).length) + m*r := by
  simp [run,Meter.add,middle_mul_exact,output_mul_exact]
  omega

theorem middle_read_exact_count (v : Mat r n) (x : Vector n) :
    (tally (inner v x)).operandReads = r*(2*n) := by
  rw [tally_reads]
  simp [inner,List.map_ofFn,List.sum_ofFn,Function.comp_def,dense_count_exact]

theorem actual_operand_read_count (s : Sparse m n) (u : Mat m r) (v : Mat r n) (x : Vector n) :
    (run s u v x).2.operandReads =
      r*(2*n) + (∑ i : Fin m, (2*(s i).length + 2*r + 2)) := by
  simp only [run,Meter.add,middle_read_exact_count,Nat.add_zero,tally_reads,
    resultRows,List.map_ofFn,List.sum_ofFn,Function.comp_def,combine,dense_count_exact,sparse_count_exact]
  rw [← tally_reads,middle_read_exact_count]

theorem actual_sparse_address_count (s : Sparse m n) (u : Mat m r) (v : Mat r n) (x : Vector n) :
    (run s u v x).2.sparseAddressReads = ∑ i : Fin m, (s i).length := by
  simp [run,Meter.add,tally_indexes,inner,resultRows,List.map_ofFn,List.sum_ofFn,Function.comp_def,
    combine,dense_count_exact,sparse_count_exact]

-- A typed zero-row shape performs only the actually built Vx; no extra U
-- row is evaluated by a formula for a missing S row.
theorem empty_output_actual_muls (v : Mat 1 1) (x : Vector 1) :
    (run (fun i : Fin 0 => Fin.elim0 i) (fun i : Fin 0 => Fin.elim0 i) v x).2.multiplications = 1 := by
  rw [exact_shared_mul_count]
  simp

end MeteredFactor
