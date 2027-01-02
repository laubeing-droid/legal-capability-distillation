import RigidityBound

open scoped BigOperators Matrix
namespace IntegerWitness
open RigidityBound
noncomputable section

def denominator (d : Nat) : Nat := (2*d).factorial

def integerHilbert (d : Nat) : Matrix (Fin d) (Fin d) Nat :=
  fun i j => denominator d / (i.val+j.val+1)

def rationalized (d : Nat) : Square d :=
  fun i j => (integerHilbert d i j : ℚ)

theorem common_denominator_dvd (d : Nat) (i j : Fin d) :
    i.val+j.val+1 ∣ denominator d := by
  apply Nat.dvd_factorial
  · omega
  · have hi := i.isLt
    have hj := j.isLt
    omega

theorem common_denominator_positive (d : Nat) : 0 < denominator d :=
  Nat.factorial_pos _

theorem integer_witness_scaling (d : Nat) :
    rationalized d = (denominator d : ℚ) • hilbert d := by
  ext i j
  have h := Nat.div_mul_cancel (common_denominator_dvd d i j)
  have hq : ((integerHilbert d i j : Nat) : ℚ) * ((i.val+j.val+1 : Nat) : ℚ) =
      (denominator d : ℚ) := by
    exact_mod_cast h
  have hn : (((i.val+j.val+1 : Nat) : ℚ)) ≠ 0 := by positivity
  have he := (eq_div_iff hn).2 hq
  change ((integerHilbert d i j : Nat) : ℚ) =
    (denominator d : ℚ) * (((i.val : ℚ)+1)+(j.val : ℚ))⁻¹
  rw [he]
  simp only [div_eq_mul_inv,Nat.cast_add,Nat.cast_one]
  rw [add_right_comm]

theorem integer_minor_full_rank (d k : Nat) (I J : Fin k → Fin d)
    (hI : Function.Injective I) (hJ : Function.Injective J) :
    ((rationalized d).submatrix I J).rank = k := by
  have hbase := every_hilbert_minor_injective d k I J hI hJ
  have hd : (denominator d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (common_denominator_positive d))
  have hscalar : (rationalized d).submatrix I J =
      (denominator d : ℚ) • ((hilbert d).submatrix I J) := by
    rw [integer_witness_scaling]
    ext i j
    rfl
  have hinj : Function.Injective (((rationalized d).submatrix I J).mulVec) := by
    intro a b h
    rw [hscalar,Matrix.smul_mulVec,Matrix.smul_mulVec] at h
    apply hbase
    funext i
    have hh := congrFun h i
    exact mul_left_cancel₀ hd hh
  simpa using Matrix.rank_of_isUnit ((rationalized d).submatrix I J)
    (Matrix.mulVec_injective_iff_isUnit.mp hinj)

theorem integer_matrix_nonuniversal (d c r : Nat) (hd : (c+1)*(r+1) ≤ d)
    (s a : Square d) (hs : nonzeroCount s ≤ c*d) (hr : a.rank ≤ r) :
    rationalized d ≠ s+a :=
  all_full_minors_preclude_exact_sparse_lowrank d c r hd (rationalized d) s a hs hr
    (integer_minor_full_rank d (r+1))

theorem integer_matrix_no_exact_width_r (d c r : Nat) (hd : (c+1)*(r+1) ≤ d)
    (s : Square d) (u : Matrix (Fin d) (Fin r) ℚ) (v : Matrix (Fin r) (Fin d) ℚ)
    (hs : nonzeroCount s ≤ c*d) :
    rationalized d ≠ s+u*v :=
  integer_matrix_nonuniversal d c r hd s (u*v) hs
    ((Matrix.rank_mul_le_left u v).trans (Matrix.rank_le_width u))

end
end IntegerWitness
