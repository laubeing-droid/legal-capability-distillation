import Std

namespace EnvelopeE07

-- The reused strict cost-accounting identity is not re-proved here.
-- A positive integer batch is checked using the rational ceiling/floor interface.
theorem weak_div_threshold (f d : Rat) (n : Int) (hd : 0 < d) :
    f ≤ (n : Rat) * d ↔ (f / d).ceil ≤ n := by
  rw [Rat.ceil_le_iff, ← Rat.not_lt, ← Rat.not_lt, Rat.lt_div_iff hd]

theorem strict_floor_threshold (f d : Rat) (n : Int) (hd : 0 < d) :
    f < (n : Rat) * d ↔ (f / d).floor + 1 ≤ n := by
  rw [← Rat.div_lt_iff hd, ← Rat.floor_lt_iff]
  omega

theorem weak_positive_cases (f d : Rat) (n : Int)
    (hn : 1 ≤ n) (hf : 0 ≤ f) :
    f ≤ (n : Rat) * d ↔
      (0 < d ∧ max 1 (f / d).ceil ≤ n) ∨ (d = 0 ∧ f = 0) := by
  have hp : (0 : Rat) < (n : Rat) := Rat.intCast_lt_intCast.mpr (show (0 : Int) < n by omega)
  by_cases h : 0 < d
  · rw [weak_div_threshold f d n h]
    have nz : d ≠ 0 := Rat.ne_of_gt h
    simp [h,nz,hn, Int.max_le]
  · have nonpos : d ≤ 0 := Rat.not_lt.mp h
    by_cases hz : d = 0
    · subst d
      simp only [Rat.mul_zero, Rat.lt_irrefl, false_and, true_and, false_or]
      exact ⟨fun ff => Rat.le_antisymm ff hf, fun ff => ff ▸ Rat.le_refl⟩
    · have hneg : d < 0 := Rat.lt_of_le_of_ne nonpos hz
      have prodneg : (n : Rat) * d < 0 := (Rat.mul_neg_iff_of_pos_left hp).2 hneg
      have no : ¬ f ≤ (n : Rat) * d := by
        intro le
        exact (Rat.not_lt.mpr (Rat.le_trans hf le)) prodneg
      simp [no,h,hz]

structure Plan where
  fixed : Rat
  perTask : Rat
deriving DecidableEq

def bill (n : Int) (p : Plan) : Rat := p.fixed + (n : Rat) * p.perTask

def weak100 (n : Int) (c0 : Rat) (p : Plan) : Prop :=
  bill n p ≤ (n : Rat) * (c0 / 100)

theorem weak100_rearrange (n : Int) (c0 : Rat) (p : Plan) :
    weak100 n c0 p ↔ p.fixed ≤ (n : Rat) * (c0 / 100 - p.perTask) := by
  unfold weak100 bill
  rw [Rat.add_le_iff_le_sub, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg]

theorem weak100_complete (n : Int) (c0 : Rat) (p : Plan)
    (hn : 1 ≤ n) (hf : 0 ≤ p.fixed) :
    weak100 n c0 p ↔
      (0 < c0 / 100 - p.perTask ∧
        max 1 (p.fixed / (c0 / 100 - p.perTask)).ceil ≤ n) ∨
      (c0 / 100 - p.perTask = 0 ∧ p.fixed = 0) := by
  rw [weak100_rearrange]
  exact weak_positive_cases p.fixed _ n hn hf

theorem weak100_equal_zero_fixed (n : Int) (c0 : Rat) :
    weak100 n c0 ⟨0,c0 / 100⟩ := by
  simp [weak100,bill,Rat.zero_add]

-- Select all minima, never discard a tie or assume a sequence of transitions.
def modes : List (Fin 3) := [0,1,2]
def bestModes (n : Int) (p : Fin 3 → Plan) : List (Fin 3) :=
  modes.filter (fun i => decide (bill n (p i) ≤ bill n (p 0) ∧
      bill n (p i) ≤ bill n (p 1) ∧ bill n (p i) ≤ bill n (p 2)))

theorem mode_mem (i : Fin 3) : i ∈ modes := by
  have hv : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases hv with h | h | h
  · have e : i = 0 := Fin.ext h
    simp [modes,e]
  · have e : i = 1 := Fin.ext h
    simp [modes,e]
  · have e : i = 2 := Fin.ext h
    simp [modes,e]

theorem best_iff (n : Int) (p : Fin 3 → Plan) (i : Fin 3) :
    i ∈ bestModes n p ↔ ∀ j : Fin 3, bill n (p i) ≤ bill n (p j) := by
  simp only [bestModes,List.mem_filter,decide_eq_true_eq,mode_mem,true_and]
  constructor
  · intro h j
    have hv : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
    rcases hv with h0 | h1 | h2
    · rw [show j = 0 from Fin.ext h0]; exact h.1
    · rw [show j = 1 from Fin.ext h1]; exact h.2.1
    · rw [show j = 2 from Fin.ext h2]; exact h.2.2
  · intro h; exact ⟨h 0,h 1,h 2⟩

theorem nonempty_best (n : Int) (p : Fin 3 → Plan) :
    ∃ i, i ∈ bestModes n p := by
  rcases (Rat.le_total : bill n (p 0) ≤ bill n (p 1) ∨ _) with a | a
  · rcases (Rat.le_total : bill n (p 0) ≤ bill n (p 2) ∨ _) with b | b
    · refine ⟨0,?_⟩
      simp [bestModes,modes,a,b]
    · refine ⟨2,?_⟩
      simp [bestModes,modes,b,Rat.le_trans b a]
  · rcases (Rat.le_total : bill n (p 1) ≤ bill n (p 2) ∨ _) with b | b
    · refine ⟨1,?_⟩
      simp [bestModes,modes,a,b]
    · refine ⟨2,?_⟩
      simp [bestModes,modes,b,Rat.le_trans b a]

theorem ties_kept (n : Int) (p : Fin 3 → Plan) (i j : Fin 3)
    (h : i ∈ bestModes n p) (ht : bill n (p i) = bill n (p j)) :
    j ∈ bestModes n p := by
  apply (best_iff n p j).mpr
  intro k
  rw [← ht]
  exact (best_iff n p i).mp h k

def jump : Fin 3 → Plan := fun i =>
  if i = 0 then ⟨0,100⟩ else if i = 1 then ⟨100,90⟩ else ⟨110,0⟩

theorem original_jump_counterexample :
    (2 : Int) < ((100 : Rat) / (100-90)).floor+1 ∧
    bill 2 (jump 2) < bill 2 (jump 0) ∧
    bill 2 (jump 0) < bill 2 (jump 1) ∧
    bestModes 2 jump = [2] := by
  decide +kernel

def tiePlans : Fin 3 → Plan := fun i =>
  if i = 0 then ⟨0,10⟩ else if i = 1 then ⟨5,5⟩ else ⟨20,0⟩

theorem original_tie_counterexample :
    (1 : Int) < ((5 : Rat) / (10-5)).floor+1 ∧
    bill 1 (tiePlans 0) = bill 1 (tiePlans 1) ∧
    bestModes 1 tiePlans = [0,1] := by
  decide +kernel

theorem strictly_dominated_high_fixed (n : Int) (p q : Plan)
    (hn : 1 ≤ n) (hf : p.fixed < q.fixed) (hc : p.perTask ≤ q.perTask) :
    bill n p < bill n q := by
  have h0 : (0 : Rat) ≤ (n : Rat) := Rat.intCast_le_intCast.mpr (show (0 : Int) ≤ n by omega)
  have hc' := Rat.mul_le_mul_of_nonneg_left hc h0
  unfold bill
  have ha : p.fixed + (n : Rat) * p.perTask <
      q.fixed + (n : Rat) * p.perTask := Rat.add_lt_add_right.mpr hf
  have hb : q.fixed + (n : Rat) * p.perTask ≤
      q.fixed + (n : Rat) * q.perTask := Rat.add_le_add_left.mpr hc'
  exact Rat.lt_of_le_of_ne (Rat.le_trans (Rat.le_of_lt ha) hb) (by
    intro e
    rw [← e] at hb
    exact (Rat.not_lt.mpr hb) ha)

end EnvelopeE07
