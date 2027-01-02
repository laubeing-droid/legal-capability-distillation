import CauchyRigidity
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp

open scoped BigOperators Matrix
namespace RigidityBound
noncomputable section

abbrev Square (d : Nat) := Matrix (Fin d) (Fin d) ℚ

def support (s : Square d) (i : Fin d) : Finset (Fin d) :=
  Finset.univ.filter (fun j => s i j ≠ 0)

def nonzeroCount (s : Square d) : Nat :=
  ∑ i : Fin d, (support s i).card

theorem many_sparse_rows (s : Square d) (c k : Nat)
    (hd : (c+1)*k ≤ d) (hs : nonzeroCount s ≤ c*d) :
    k ≤ (Finset.univ.filter (fun i => (support s i).card ≤ c)).card := by
  let good := Finset.univ.filter (fun i => (support s i).card ≤ c)
  let bad := Finset.univ.filter (fun i => ¬ (support s i).card ≤ c)
  have hcard : good.card + bad.card = d := by
    simpa [good,bad] using (Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin d))) (fun i => (support s i).card ≤ c))
  have hb : ∀ i ∈ bad, c+1 ≤ (support s i).card := by
    intro i hi
    have hh := (Finset.mem_filter.mp hi).2
    omega
  have hsum : bad.card*(c+1) ≤ ∑ i ∈ bad, (support s i).card := by
    simpa using (Finset.sum_le_sum (s := bad) (f := fun _ => c+1) (g := fun i => (support s i).card) hb)
  have hsubset : (∑ i ∈ bad, (support s i).card) ≤ nonzeroCount s := by
    unfold nonzeroCount
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hall := le_trans hsum (le_trans hsubset hs)
  have hall' : bad.card*(c+1) ≤ c*(good.card+bad.card) := hall.trans (le_of_eq (congrArg (fun n => c*n) hcard.symm))
  rw [Nat.mul_add c good.card bad.card] at hall'
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm bad.card c] at hall'
  have hbg : bad.card ≤ c*good.card := by omega
  have hdg : d ≤ (c+1)*good.card := by rw [Nat.add_mul,Nat.one_mul]; omega
  by_contra hn
  have hlt : good.card < k := Nat.lt_of_not_ge hn
  have hm := Nat.mul_lt_mul_of_pos_left hlt (by omega : 0 < c+1)
  omega

theorem clean_square_exists (s : Square d) (c k : Nat)
    (hd : (c+1)*k ≤ d) (hs : nonzeroCount s ≤ c*d) :
    ∃ rows cols : Finset (Fin d), rows.card = k ∧ cols.card = k ∧
      ∀ i ∈ rows, ∀ j ∈ cols, s i j = 0 := by
  obtain ⟨rows,hr,hcard⟩ := Finset.exists_subset_card_eq (many_sparse_rows s c k hd hs)
  let blocked := rows.biUnion (support s)
  have hb : blocked.card ≤ k*c := by
    have h := Finset.card_biUnion_le_card_mul rows (support s) c
      (fun i hi => (Finset.mem_filter.mp (hr hi)).2)
    simpa [blocked,hcard] using h
  let free := Finset.univ \ blocked
  have hfree : free.card + blocked.card = d := by
    simpa [free] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ blocked)
  have hmul : (c+1)*k = k*c+k := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm c k]
  have hgood : k ≤ free.card := by omega
  obtain ⟨cols,hcols,hc⟩ := Finset.exists_subset_card_eq hgood
  refine ⟨rows,cols,hcard,hc,?_⟩
  intro i hi j hj
  have hjfree := (Finset.mem_sdiff.mp (hcols hj)).2
  by_contra hn
  apply hjfree
  exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩

def embed (s : Finset (Fin d)) (hc : s.card = k) : Fin k → Fin d :=
  fun j => ((Fintype.equivFinOfCardEq (show Fintype.card s = k by simpa using hc)).symm j).val

theorem embed_injective (s : Finset (Fin d)) (hc : s.card = k) :
    Function.Injective (embed s hc) := by
  intro a b h
  apply (Fintype.equivFinOfCardEq (show Fintype.card s = k by simpa using hc)).symm.injective
  exact Subtype.ext h

theorem embed_mem (s : Finset (Fin d)) (hc : s.card = k) (j : Fin k) :
    embed s hc j ∈ s :=
  ((Fintype.equivFinOfCardEq (show Fintype.card s = k by simpa using hc)).symm j).property

def hilbert (d : Nat) : Square d :=
  fun i j => (((i.val : ℚ)+1)+(j.val : ℚ))⁻¹

theorem every_hilbert_minor_injective (d k : Nat) (I J : Fin k → Fin d)
    (hI : Function.Injective I) (hJ : Function.Injective J) :
    Function.Injective (((hilbert d).submatrix I J).mulVec) := by
  let x : Fin k → ℚ := fun i => (I i).val+1
  let y : Fin k → ℚ := fun j => (J j).val
  have hx : Function.Injective x := by
    intro i j h
    apply hI
    apply Fin.ext
    have hh : ((I i).val : ℚ) = ((I j).val : ℚ) := by
      change ((I i).val : ℚ)+1 = ((I j).val : ℚ)+1 at h
      exact add_right_cancel h
    exact_mod_cast hh
  have hy : Function.Injective y := by
    intro i j h
    apply hJ
    apply Fin.ext
    change ((J i).val : ℚ) = ((J j).val : ℚ) at h
    exact_mod_cast h
  have hn : ∀ i j, x i+y j ≠ 0 := by
    intro i j
    have hp : 0 < x i+y j := by dsimp [x,y]; positivity
    exact ne_of_gt hp
  have he : (hilbert d).submatrix I J = CauchyRigidity.cauchy x y := by
    ext i j
    rfl
  rw [he]
  exact CauchyRigidity.cauchy_mulVec_injective x y hx hy hn

theorem every_hilbert_minor_full (d k : Nat) (I J : Fin k → Fin d)
    (hI : Function.Injective I) (hJ : Function.Injective J) :
    ((hilbert d).submatrix I J).rank = k := by
  simpa using Matrix.rank_of_isUnit ((hilbert d).submatrix I J)
    (Matrix.mulVec_injective_iff_isUnit.mp (every_hilbert_minor_injective d k I J hI hJ))

theorem all_full_minors_preclude_exact_sparse_lowrank (d c r : Nat)
    (hd : (c+1)*(r+1) ≤ d)
    (w s a : Square d) (hs : nonzeroCount s ≤ c*d) (ha : a.rank ≤ r)
    (hW : ∀ I J : Fin (r+1) → Fin d, Function.Injective I → Function.Injective J →
      (w.submatrix I J).rank = r+1) : w ≠ s+a := by
  intro h
  obtain ⟨rows,cols,hr,hc,hzero⟩ := clean_square_exists s c (r+1) hd hs
  let I := embed rows hr
  let J := embed cols hc
  have hfull := hW I J (embed_injective rows hr) (embed_injective cols hc)
  have he : w.submatrix I J = a.submatrix I J := by
    ext i j
    rw [h]
    change s (I i) (J j)+a (I i) (J j) = a (I i) (J j)
    rw [hzero _ (embed_mem rows hr _) _ (embed_mem cols hc _),zero_add]
  rw [he] at hfull
  have hbound := Matrix.rank_submatrix_le a I J
  omega

theorem no_universal_exact_sparse_lowrank (d c r : Nat)
    (hd : (c+1)*(r+1) ≤ d)
    (s a : Square d) (hs : nonzeroCount s ≤ c*d) (ha : a.rank ≤ r) :
    hilbert d ≠ s+a :=
  all_full_minors_preclude_exact_sparse_lowrank d c r hd (hilbert d) s a hs ha
    (every_hilbert_minor_full d (r+1))

theorem no_exact_width_r_factor (d c r : Nat) (hd : (c+1)*(r+1) ≤ d)
    (s : Square d) (u : Matrix (Fin d) (Fin r) ℚ) (v : Matrix (Fin r) (Fin d) ℚ)
    (hs : nonzeroCount s ≤ c*d) :
    hilbert d ≠ s+u*v :=
  no_universal_exact_sparse_lowrank d c r hd s (u*v) hs
    ((Matrix.rank_mul_le_left u v).trans (Matrix.rank_le_width u))

end
end RigidityBound
