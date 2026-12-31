import Probe34

namespace Domain78
open Probe34

theorem domainError :
    (∀ a b : Int, b ≤ a → a-b = max 0 (a-b)) ∧
    ((3:Int)-5 ≠ max 0 (3-5)) ∧ ((2:Int)-5 ≠ max 0 (2-5)) := by
  refine ⟨?_,by decide,by decide⟩
  intro a b h
  omega

variable {C X Y : Type} [DecidableEq Y]

-- Use only eligible cases for selection. The nonempty table contains
-- the target by hypothesis. Membership cannot be learned from the replies.
def same (f : C → X → Y) (xs : List X) (a b : C) :=
  xs.all (fun x => decide (f a x = f b x))

theorem effectiveDomain (f : C → X → Y) (xs : List X) (a b : C)
    (D : X → Prop) (exactly : ∀ x, x ∈ xs ↔ D x) :
    same f xs a b = true ↔ ∀ x, D x → f a x = f b x := by
  simp [same,List.all_eq_true,exactly]

def bucket (f : C → X → Y) (xs : List X) (obs : X → Y) (cs : List C) :=
  cs.filter (fun c => xs.all fun x => decide (f c x = obs x))

theorem best (f : C → X → Y) (xs : List X) (obs : X → Y)
    (cs : List C) (t : C) (cost : C → Nat) (mem : t ∈ cs)
    (valid : ∀ x ∈ xs, obs x = f t x) :
    ∃ h : bucket f xs obs cs ≠ [],
      let r := (bucket f xs obs cs).minOn cost h
      r ∈ cs ∧ (∀ x ∈ xs, f r x = f t x) ∧
        ∀ c ∈ cs, (∀ x ∈ xs, f c x = f t x) → cost r ≤ cost c := by
  have ok : ∀ c, c ∈ bucket f xs obs cs ↔ c ∈ cs ∧ ∀ x ∈ xs, f c x = f t x := by
    intro c
    simp only [bucket,List.mem_filter,List.all_eq_true,decide_eq_true_eq]
    exact and_congr_right fun _ =>
      ⟨fun e x hx => (e x hx).trans (valid x hx),
       fun e x hx => (e x hx).trans (valid x hx).symm⟩
  have hit := (ok t).mpr ⟨mem,fun _ _ => rfl⟩
  have ne : bucket f xs obs cs ≠ [] := List.ne_nil_of_mem hit
  refine ⟨ne,?_⟩
  have z := (ok _).mp (List.minOn_mem (h:=ne) (f:=cost))
  exact ⟨z.1,z.2,fun c hc eq => List.apply_minOn_le_of_mem ((ok c).mpr ⟨hc,eq⟩)⟩

-- Integer version of m' ≤ ceil(a*m/b). At small counts an independent
-- progress check is essential. Post-stop counts may stay at one.
def regular (a b : Nat) (m : Nat → Nat) : Prop :=
  ∀ i, m (i+1)*b < m i*a + b ∧ m (i+1) ≤ m i ∧
    (1 < m i → m (i+1) < m i)

private theorem shift (a b m n : Nat) (lt : a < b) (round : n*b < m*a+b)
    : (n-b)*b ≤ (m-b)*a := by
  by_cases h : b ≤ n
  · have h1 := Nat.mul_le_mul_left b (show a+1 ≤ b from lt)
    rw [Nat.mul_add,Nat.mul_one] at h1
    rw [Nat.sub_mul,Nat.sub_mul]
    omega
  · rw [Nat.sub_eq_zero_of_le (by omega),Nat.zero_mul]
    exact Nat.zero_le _

theorem logBudget (a b k : Nat) (m : Nat → Nat)
    (lt : a < b) (h : regular a b m) (enough : (m 0 - b)*a^k < b^k) :
    m (k+b-1) ≤ 1 := by
  have geometric : ∀ j, (m j-b)*b^j ≤ (m 0-b)*a^j := by
    intro j
    induction j with
    | zero => exact Nat.le_refl _
    | succ j ih =>
      have t := shift a b (m j) (m (j+1)) lt (h j).1
      rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc]
      calc
        _ = (m (j+1)-b)*b*b^j := by rw [Nat.mul_right_comm]
        _ ≤ (m j-b)*a*b^j := Nat.mul_le_mul_right _ t
        _ = (m j-b)*b^j*a := by rw [Nat.mul_right_comm]
        _ ≤ _ := Nat.mul_le_mul_right _ ih
  have small : m k ≤ b := by
    have le := Nat.lt_of_le_of_lt (geometric k) enough
    apply Nat.le_of_not_gt
    intro bad
    have one : 1 ≤ m k - b := by omega
    have x := Nat.mul_le_mul_right (b^k) one
    rw [Nat.one_mul] at x
    omega
  have finish : ∀ j, m (k+j) ≤ max 1 (b-j) := by
    intro j
    induction j with
    | zero => simpa using Nat.le_trans small (Nat.le_max_right 1 b)
    | succ j ih =>
      have ⟨_,down,strict⟩ := h (k+j)
      rw [← Nat.add_assoc]
      omega
  have step := finish (b-1)
  rw [show k+b-1 = k+(b-1) by omega]
  omega

theorem ceilingAlone :
    (∀ j : Nat, (fun _ : Nat => 2) (j+1)*3 < 2*2+3) ∧
    ¬ regular 2 3 (fun _ => 2) := by
  exact ⟨fun _ => (show 2*3 < 2*2+3 by decide), fun h => Nat.lt_irrefl 2 ((h 0).2.2 (by decide))⟩

-- One group query, then either a linear scan on k labels or the old
-- binary tree on 2^k labels. Every query is almost constant on the
-- reachable small group, whose size itself tends to infinity.
def mixed (k i : Nat) : Nat → Bool
  | 0 => decide (i ≤ k)
  | z+1 => if i ≤ k then spike i z else threshold i z

def scan : Nat → Tree
  | 0 => .stop 0
  | k+1 => .ask (k+1) (.stop (k+1)) (scan k)

def lift : Tree → Tree
  | .stop i => .stop i
  | .ask z l r => .ask (z+1) (lift l) (lift r)

private theorem lifted (t : Tree) (k i : Nat) :
    depth (lift t) = depth t ∧
    play (mixed k i) (lift t) = play (if i ≤ k then spike i else threshold i) t := by
  induction t with
  | stop => exact ⟨rfl,rfl⟩
  | ask z l r ih jh =>
    by_cases h : i ≤ k <;> simp [depth,lift,play,mixed,h,ih.1,jh.1,ih.2,jh.2]

private theorem scanned (k : Nat) : depth (scan k) = k ∧ Solves k spike (scan k) := by
  induction k with
  | zero => exact ⟨rfl,fun _ a b => by omega⟩
  | succ n h =>
    constructor
    · simp [depth,scan,h.1]
    · intro i lo hi
      by_cases e : i = n+1
      · simp [e,play,scan,spike]
      · rw [scan,play, if_neg (by simp [spike,e])]
        exact h.2 i lo (by omega)

theorem logarithmicWithoutBalance (k : Nat) :
    (∃ t, Solves (2^k) (mixed k) t ∧ depth t ≤ k+1) ∧
    (∀ i, mixed k i 0 = true ↔ i ≤ k) ∧
    ∀ z, ∃ ys : List Nat, ys.Nodup ∧ k-1 ≤ ys.length ∧
      ∀ i ∈ ys, 1 ≤ i ∧ i ≤ k ∧ mixed k i z = decide (z = 0) := by
  obtain ⟨ok,d,_⟩ := optimalThreshold (2^k) (by exact Nat.pow_pos (by decide))
  let t := splitTree (bits (2^k)) 1 (2^k)
  refine ⟨⟨.ask 0 (lift (scan k)) (lift t),?_,?_⟩,by simp [mixed],?_⟩
  · intro i lo hi
    by_cases h : i ≤ k
    · rw [play, if_pos (by simp [mixed,h]),(lifted _ _ _).2,if_pos h]
      exact (scanned k).2 i lo h
    · rw [play, if_neg (by simp [mixed,h]),(lifted _ _ _).2,if_neg h]
      exact ok i lo hi
  · have a := (bitsIff (2^k) k).mpr (Nat.le_refl _)
    rw [depth,(lifted (scan k) k 0).1,(lifted t k 0).1,(scanned k).1]
    change max k (depth t) + 1 ≤ _
    unfold t
    omega
  · intro z
    have nd : (List.range' 1 k).Nodup := List.nodup_range'
    refine ⟨(List.range' 1 k).erase (z-1),List.erase_sublist.nodup nd,?_,?_⟩
    · rw [List.length_erase,List.length_range']
      split <;> omega
    · intro i hi
      have mem := List.erase_sublist.subset hi
      have ne : i ≠ z-1 := fun eq => nd.not_mem_erase (eq ▸ hi)
      obtain ⟨lo,up⟩ := List.mem_range'_1.mp mem
      have top : i ≤ k := by omega
      refine ⟨lo,top,?_⟩
      cases z <;> simp [mixed,top,spike] at ne ⊢
      exact ne

end Domain78
