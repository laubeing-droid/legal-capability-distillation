import SparseLoadBudget
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators Matrix
namespace CertifiedFactor

abbrev Mat (m n : Nat) := Matrix (Fin m) (Fin n) ℚ
abbrev Vector (n : Nat) := Fin n → ℚ
abbrev Sparse (m n : Nat) := Fin m → List (Fin n × ℚ)

def denseShape (m n : Nat) (rows : List (List ℚ)) : Prop :=
  rows.length = m ∧ ∀ row ∈ rows, row.length = n

instance (m n : Nat) (rows : List (List ℚ)) : Decidable (denseShape m n rows) := by
  unfold denseShape; infer_instance

def decodeDense (m n : Nat) (rows : List (List ℚ)) : Option (Mat m n) :=
  if h : denseShape m n rows then
    some (fun i j =>
      let row := rows[i.val]'(by rw [h.1]; exact i.isLt)
      row[j.val]'(by have hr := h.2 row (List.getElem_mem _); rw [hr]; exact j.isLt))
  else none

theorem dense_decode_exact_rejection (m n : Nat) (rows : List (List ℚ)) :
    decodeDense m n rows = none ↔ ¬ denseShape m n rows := by
  by_cases h : denseShape m n rows <;> simp [decodeDense,h]

theorem dense_decoded_cell (m n : Nat) (rows : List (List ℚ)) (mat : Mat m n)
    (h : decodeDense m n rows = some mat) (i : Fin m) (j : Fin n) :
    ∃ row ∈ rows, rows[i.val]? = some row ∧ row[j.val]? = some (mat i j) := by
  by_cases hs : denseShape m n rows
  · simp [decodeDense,hs] at h
    subst mat
    let hi : i.val < rows.length := by rw [hs.1]; exact i.isLt
    let row := rows[i.val]'hi
    have hj : j.val < row.length := by rw [hs.2 row (List.getElem_mem hi)]; exact j.isLt
    exact ⟨row,List.getElem_mem hi,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj⟩
  · simp [decodeDense,hs] at h

def sparseShape (m n : Nat) (rows : List (List (Nat×ℚ))) : Prop :=
  rows.length = m ∧ ∀ row ∈ rows, ∀ e ∈ row, e.1 < n

instance (m n : Nat) (rows : List (List (Nat×ℚ))) : Decidable (sparseShape m n rows) := by
  unfold sparseShape; infer_instance

def decodeRow (n : Nat) (xs : List (Nat×ℚ)) : List (Fin n×ℚ) :=
  xs.filterMap fun e => if h : e.1 < n then some (⟨e.1,h⟩,e.2) else none

def decodeSparse (m n : Nat) (rows : List (List (Nat×ℚ))) : Option (Sparse m n) :=
  if h : sparseShape m n rows then some
    (fun i => decodeRow n (rows[i.val]'(by rw [h.1]; exact i.isLt)))
  else none

theorem sparse_decode_exact_rejection (m n : Nat) (rows : List (List (Nat×ℚ))) :
    decodeSparse m n rows = none ↔ ¬ sparseShape m n rows := by
  by_cases h : sparseShape m n rows <;> simp [decodeSparse,h]

theorem decoded_row_replays_raw (n : Nat) (row : List (Nat×ℚ))
    (h : ∀ e ∈ row, e.1 < n) :
    (decodeRow n row).map (fun e => (e.1.val,e.2)) = row := by
  induction row with
  | nil => rfl
  | cons e es ih =>
      have he := h e (by simp)
      have ht : ∀ e' ∈ es, e'.1 < n := fun e' hh => h e' (by simp [hh])
      simp only [decodeRow,List.filterMap_cons,dif_pos he,List.map_cons]
      exact congrArg (List.cons e) (ih ht)

theorem sparse_decoded_row (m n : Nat) (rows : List (List (Nat×ℚ))) (s : Sparse m n)
    (h : decodeSparse m n rows = some s) (i : Fin m) :
    rows[i.val]? = some ((s i).map fun e => (e.1.val,e.2)) := by
  by_cases hs : sparseShape m n rows
  · simp [decodeSparse,hs] at h
    subst s
    have hi : i.val < rows.length := by rw [hs.1]; exact i.isLt
    have he := hs.2 rows[i.val] (List.getElem_mem hi)
    simp [List.getElem?_eq_getElem hi,decoded_row_replays_raw n rows[i.val] he]
  · simp [decodeSparse,hs] at h

def sparseCoeff (row : List (Fin n×ℚ)) (j : Fin n) : ℚ :=
  (row.map fun e => if e.1 = j then e.2 else 0).sum

def sparseMatrix (s : Sparse m n) : Mat m n :=
  fun i j => sparseCoeff (s i) j

def sparseProduct (row : List (Fin n×ℚ)) (x : Vector n) : ℚ :=
  (row.map fun e => e.2*x e.1).sum

theorem sparse_product_coeff_exact (row : List (Fin n×ℚ)) (x : Vector n) :
    sparseProduct row x = ∑ j : Fin n, sparseCoeff row j * x j := by
  induction row with
  | nil => simp [sparseProduct,sparseCoeff]
  | cons e es ih =>
      have hx : (∑ j : Fin n, (if e.1 = j then e.2 else 0) * x j) = e.2*x e.1 := by
        rw [Finset.sum_eq_single e.1]
        · simp
        · intro b _ hb
          simp [Ne.symm hb]
        · simp
      simp only [sparseProduct,sparseCoeff,List.map_cons,List.sum_cons] at *
      rw [ih]
      simp_rw [add_mul]
      rw [Finset.sum_add_distrib,hx]

-- The actual program materializes the middle Vx once; row evaluation uses
-- only that materialized finite family, not a fresh Vx for each output row.
def pairsDot (ps : List (ℚ×ℚ)) : ℚ :=
  (ps.map fun p => p.1*p.2).sum

def denseProduct (row : Vector n) (x : Vector n) : ℚ :=
  pairsDot (List.ofFn fun j => (row j,x j))

def middle (v : Mat r n) (x : Vector n) : Array ℚ :=
  (List.ofFn fun i => denseProduct (v i) x).toArray

def middleRead (v : Mat r n) (x : Vector n) (j : Fin r) : ℚ :=
  (middle v x)[j.val]'(by simp [middle])

theorem dense_product_exact (row : Vector n) (x : Vector n) :
    denseProduct row x = ∑ j : Fin n, row j*x j := by
  simp [denseProduct,pairsDot,List.map_ofFn,List.sum_ofFn]

theorem middle_read_exact (v : Mat r n) (x : Vector n) (j : Fin r) :
    middleRead v x j = (v.mulVec x) j := by
  simp [middleRead,middle,dense_product_exact,Matrix.mulVec,dotProduct]

def program (s : Sparse m n) (u : Mat m r) (v : Mat r n) (x : Vector n) : Vector m :=
  let y := middle v x
  fun i => sparseProduct (s i) x + denseProduct (u i)
    (fun j => y[j.val]'(by simp [y,middle]))

theorem program_exact (s : Sparse m n) (u : Mat m r) (v : Mat r n) (x : Vector n) :
    program s u v x = (sparseMatrix s + u*v).mulVec x := by
  rw [Matrix.add_mulVec,← Matrix.mulVec_mulVec]
  funext i
  have hy : ∀ j : Fin r, middleRead v x j = (v.mulVec x) j := middle_read_exact v x
  simp only [program,sparse_product_coeff_exact,dense_product_exact,Matrix.mulVec,dotProduct,Pi.add_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change u i j * middleRead v x j = u i j * (v.mulVec x) j
  rw [hy j]

-- An independently supplied W must pass EVERY cell check.
def certificate (w : Mat m n) (s : Sparse m n) (u : Mat m r) (v : Mat r n)
    (e : Mat m n) : Prop :=
  ∀ i j, w i j = (sparseMatrix s + u*v + e) i j

instance (w : Mat m n) (s : Sparse m n) (u : Mat m r) (v : Mat r n) (e : Mat m n) : Decidable (certificate w s u v e) := by
  unfold certificate; infer_instance

def verify (w : Mat m n) (s : Sparse m n) (u : Mat m r) (v : Mat r n)
    (e : Mat m n) : Bool := decide (certificate w s u v e)

theorem verify_exact (w : Mat m n) (s : Sparse m n) (u : Mat m r) (v : Mat r n)
    (e : Mat m n) :
    verify w s u v e = true ↔ certificate w s u v e := by simp [verify]

theorem independently_certified_error_identity (w : Mat m n) (s : Sparse m n)
    (u : Mat m r) (v : Mat r n) (e : Mat m n) (x : Vector n)
    (h : verify w s u v e = true) :
    w.mulVec x = program s u v x + e.mulVec x := by
  have hc := (verify_exact w s u v e).mp h
  have hw : w = sparseMatrix s + u*v + e := by ext i j; exact hc i j
  rw [hw,Matrix.add_mulVec,program_exact]

-- Bridge to old exact residual-box theorem rather than reprove its bound.
theorem old_dot_exact (a b : Vector n) :
    SparseLoadBudget.vdot (List.ofFn a) (List.ofFn b) = ∑ j : Fin n, a j*b j := by
  induction n with
  | zero => simp [SparseLoadBudget.vdot]
  | succ n ih =>
      rw [List.ofFn_succ,List.ofFn_succ,Fin.sum_univ_succ]
      simp [SparseLoadBudget.vdot,ih]

theorem old_box_exact (cap x : Vector n) (h : ∀ j, SparseLoadBudget.qabs (x j) ≤ cap j) :
    SparseLoadBudget.BoxOK (List.ofFn cap) (List.ofFn x) := by
  induction n with
  | zero => simp [SparseLoadBudget.BoxOK]
  | succ n ih =>
      rw [List.ofFn_succ,List.ofFn_succ]
      exact ⟨h 0,ih _ _ (fun j => h j.succ)⟩

theorem independently_certified_box_bound (w : Mat m n) (s : Sparse m n)
    (u : Mat m r) (v : Mat r n) (e : Mat m n) (x cap : Vector n) (i : Fin m)
    (h : verify w s u v e = true)
    (hx : ∀ j, SparseLoadBudget.qabs (x j) ≤ cap j) :
    SparseLoadBudget.qabs ((w.mulVec x) i - program s u v x i) ≤
      ∑ j : Fin n, SparseLoadBudget.qabs (e i j)*cap j := by
  have hw := congrFun (independently_certified_error_identity w s u v e x h) i
  change w.mulVec x i = program s u v x i + e.mulVec x i at hw
  have hd : w.mulVec x i - program s u v x i = e.mulVec x i := by rw [hw]; simp
  rw [hd]
  have ht := SparseLoadBudget.abs_dot_le_weightedAbs (List.ofFn (e i)) (List.ofFn cap)
     (List.ofFn x) (by simp) (old_box_exact cap x hx)
  rw [old_dot_exact] at ht
  rw [List.map_ofFn,old_dot_exact] at ht
  exact ht

theorem short_and_out_of_range_rejected :
    decodeDense 1 1 [[]] = none ∧ decodeSparse 1 1 [[(1,1)]] = none ∧
    decodeSparse 1 1 [] = none := by
  constructor
  · exact (dense_decode_exact_rejection _ _ _).mpr (by decide)
  · exact ⟨(sparse_decode_exact_rejection _ _ _).mpr (by decide),
      (sparse_decode_exact_rejection _ _ _).mpr (by decide)⟩

end CertifiedFactor
