import Std

namespace RelativeGridRotations

/-- inner product on integer vectors -/
def ip (u v : Int × Int) : Int := u.1 * v.1 + u.2 * v.2

/-- transform of position `p` acting on a vector -/
def T (p : Int × Int) (u : Int × Int) : Int × Int :=
  (p.1 * u.1 - p.2 * u.2, p.2 * u.1 + p.1 * u.2)

/-- coefficient combination `(cᵢcⱼ+sᵢsⱼ, cᵢsⱼ−sᵢcⱼ)` of an ordered pair `(i, j)` -/
def Rel (p q : Int × Int) : Int × Int :=
  (p.1 * q.1 + p.2 * q.2, p.1 * q.2 - p.2 * q.1)

/-- coefficients of position `i` in the list -/
def atL (cs : List (Int × Int)) (i : Nat) : Int × Int := cs.getD i (0, 0)

/-- squared norm factor `c²+s²` -/
def normSq (p : Int × Int) : Int := p.1 * p.1 + p.2 * p.2

/-- the finite check: same integer difference `j - i` forces the same `Rel` -/
def CheckPasses (cs : List (Int × Int)) : Prop :=
  ∀ i j i' j' : Nat, i < cs.length → j < cs.length → i' < cs.length → j' < cs.length →
    ((j : Int) - (i : Int)) = ((j' : Int) - (i' : Int)) →
    Rel (atL cs i) (atL cs j) = Rel (atL cs i') (atL cs j')

theorem mulLC (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← Int.mul_assoc, Int.mul_comm a b, Int.mul_assoc]

/-- bilinear expansion: the inner product of transformed vectors depends on the
positions only through `Rel p q` -/
theorem ip_T (p q u v : Int × Int) :
    ip (T p u) (T q v) =
      (Rel p q).1 * ip u v + (Rel p q).2 * (u.2 * v.1 - u.1 * v.2) := by
  have hraw : ip (T p u) (T q v) =
      (p.1 * u.1 - p.2 * u.2) * (q.1 * v.1 - q.2 * v.2) +
        (p.2 * u.1 + p.1 * u.2) * (q.2 * v.1 + q.1 * v.2) := rfl
  have hR1 : (Rel p q).1 = p.1 * q.1 + p.2 * q.2 := rfl
  have hR2 : (Rel p q).2 = p.1 * q.2 - p.2 * q.1 := rfl
  have hip : ip u v = u.1 * v.1 + u.2 * v.2 := rfl
  have hsub1 : p.1 * u.1 - p.2 * u.2 = p.1 * u.1 + (-1 : Int) * (p.2 * u.2) := by omega
  have hsub2 : q.1 * v.1 - q.2 * v.2 = q.1 * v.1 + (-1 : Int) * (q.2 * v.2) := by omega
  have hsub3 : p.1 * q.2 - p.2 * q.1 = p.1 * q.2 + (-1 : Int) * (p.2 * q.1) := by omega
  have hsub4 : u.2 * v.1 - u.1 * v.2 = u.2 * v.1 + (-1 : Int) * (u.1 * v.2) := by omega
  rw [hraw, hR1, hR2, hip]
  first
  | (simp only [Int.mul_sub, Int.mul_add, Int.mul_comm, mulLC]; omega)
  | (rw [hsub1, hsub2, hsub3, hsub4];
      simp only [Int.mul_add, Int.add_mul, Int.mul_comm, mulLC, Int.mul_assoc]; omega)

/-- the two basis vectors -/
def e1 : Int × Int := (1, 0)
def e2 : Int × Int := (0, 1)

/-- basis-pair input `(e1, e1)` reads off the first component -/
theorem ip_T_e1e1 (p q : Int × Int) : ip (T p e1) (T q e1) = (Rel p q).1 := by
  rw [ip_T p q e1 e1]
  have hip : ip e1 e1 = 1 := rfl
  have hz : e1.2 * e1.1 - e1.1 * e1.2 = 0 := rfl
  rw [hip, hz]
  omega

/-- basis-pair input `(e1, e2)` reads off the second component -/
theorem ip_T_e1e2 (p q : Int × Int) : ip (T p e1) (T q e2) = -(Rel p q).2 := by
  rw [ip_T p q e1 e2]
  have hip : ip e1 e2 = 0 := rfl
  have hz : e1.2 * e2.1 - e1.1 * e2.2 = -1 := rfl
  rw [hip, hz]
  omega

/-- check passes iff for arbitrary integer vectors the transformed inner product
depends only on the position difference -/
theorem check_iff (cs : List (Int × Int)) :
    CheckPasses cs ↔
      ∀ (u v : Int × Int) (i j i' j' : Nat),
        i < cs.length → j < cs.length → i' < cs.length → j' < cs.length →
          ((j : Int) - (i : Int)) = ((j' : Int) - (i' : Int)) →
          ip (T (atL cs i) u) (T (atL cs j) v) =
            ip (T (atL cs i') u) (T (atL cs j') v) := by
  constructor
  · intro h u v i j i' j' hi hj hi' hj' hd
    rw [ip_T (atL cs i) (atL cs j) u v, ip_T (atL cs i') (atL cs j') u v]
    rw [h i j i' j' hi hj hi' hj' hd]
  · intro h i j i' j' hi hj hi' hj' hd
    have h11 := h e1 e1 i j i' j' hi hj hi' hj' hd
    have h12 := h e1 e2 i j i' j' hi hj hi' hj' hd
    rw [ip_T_e1e1, ip_T_e1e1] at h11
    rw [ip_T_e1e2, ip_T_e1e2] at h12
    have h1 : (Rel (atL cs i) (atL cs j)).1 = (Rel (atL cs i') (atL cs j')).1 := h11
    have h2 : (Rel (atL cs i) (atL cs j)).2 = (Rel (atL cs i') (atL cs j')).2 := by omega
    have eX : Rel (atL cs i) (atL cs j) =
        ((Rel (atL cs i) (atL cs j)).1, (Rel (atL cs i) (atL cs j)).2) := rfl
    have eY : Rel (atL cs i') (atL cs j') =
        ((Rel (atL cs i') (atL cs j')).1, (Rel (atL cs i') (atL cs j')).2) := rfl
    rw [eX, eY, Prod.mk.injEq]
    exact ⟨h1, h2⟩

/-- the full check is already witnessed by the two kinds of basis-vector input pairs
`(e1, e1)` and `(e1, e2)` -/
theorem check_iff_basis (cs : List (Int × Int)) :
    CheckPasses cs ↔
      ∀ i j i' j' : Nat,
        i < cs.length → j < cs.length → i' < cs.length → j' < cs.length →
          ((j : Int) - (i : Int)) = ((j' : Int) - (i' : Int)) →
          ip (T (atL cs i) e1) (T (atL cs j) e1) = ip (T (atL cs i') e1) (T (atL cs j') e1) ∧
          ip (T (atL cs i) e1) (T (atL cs j) e2) = ip (T (atL cs i') e1) (T (atL cs j') e2) := by
  constructor
  · intro h i j i' j' hi hj hi' hj' hd
    exact ⟨(check_iff cs).1 h e1 e1 i j i' j' hi hj hi' hj' hd,
      (check_iff cs).1 h e1 e2 i j i' j' hi hj hi' hj' hd⟩
  · intro h i j i' j' hi hj hi' hj' hd
    obtain ⟨h11, h12⟩ := h i j i' j' hi hj hi' hj' hd
    rw [ip_T_e1e1, ip_T_e1e1] at h11
    rw [ip_T_e1e2, ip_T_e1e2] at h12
    have h2 : (Rel (atL cs i) (atL cs j)).2 = (Rel (atL cs i') (atL cs j')).2 := by omega
    have eX : Rel (atL cs i) (atL cs j) =
        ((Rel (atL cs i) (atL cs j)).1, (Rel (atL cs i) (atL cs j)).2) := rfl
    have eY : Rel (atL cs i') (atL cs j') =
        ((Rel (atL cs i') (atL cs j')).1, (Rel (atL cs i') (atL cs j')).2) := rfl
    rw [eX, eY, Prod.mk.injEq]
    exact ⟨h11, h2⟩

theorem andE1 (a b : Bool) (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

theorem andE2 (a b : Bool) (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

theorem allIntro (f : Nat → Bool) (l : List Nat) (h : ∀ x, x ∈ l → f x = true) :
    l.all f = true := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    show (f a && t.all f) = true
    rw [h a (List.mem_cons.mpr (Or.inl rfl)),
        ih (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)))]
    rfl

theorem allElim (f : Nat → Bool) (l : List Nat) (h : l.all f = true) :
    ∀ x, x ∈ l → f x = true := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    intro x hx
    have h' : (f a && t.all f) = true := h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact andE1 _ _ h'
    · exact ih (andE2 _ _ h') x hx'

/-- executable finite check over all ordered position pairs -/
def checkB (cs : List (Int × Int)) : Bool :=
  (List.range cs.length).all fun i =>
    (List.range cs.length).all fun j =>
      (List.range cs.length).all fun i' =>
        (List.range cs.length).all fun j' =>
          if ((j : Int) - (i : Int)) = ((j' : Int) - (i' : Int)) then
            if (Rel (atL cs i) (atL cs j)).1 = (Rel (atL cs i') (atL cs j')).1 then
              if (Rel (atL cs i) (atL cs j)).2 = (Rel (atL cs i') (atL cs j')).2 then true
              else false
            else false
          else true

/-- the executable check passes exactly when `CheckPasses` holds -/
theorem checkB_iff (cs : List (Int × Int)) : checkB cs = true ↔ CheckPasses cs := by
  constructor
  · intro h i j i' j' hi hj hi' hj' hd
    have q1 := allElim _ _ h i (List.mem_range.mpr hi)
    have q2 := allElim _ _ q1 j (List.mem_range.mpr hj)
    have q3 := allElim _ _ q2 i' (List.mem_range.mpr hi')
    have q4 := allElim _ _ q3 j' (List.mem_range.mpr hj')
    by_cases hc1 : (Rel (atL cs i) (atL cs j)).1 = (Rel (atL cs i') (atL cs j')).1
    · by_cases hc2 : (Rel (atL cs i) (atL cs j)).2 = (Rel (atL cs i') (atL cs j')).2
      · have eX : Rel (atL cs i) (atL cs j) =
            ((Rel (atL cs i) (atL cs j)).1, (Rel (atL cs i) (atL cs j)).2) := rfl
        have eY : Rel (atL cs i') (atL cs j') =
            ((Rel (atL cs i') (atL cs j')).1, (Rel (atL cs i') (atL cs j')).2) := rfl
        rw [eX, eY, Prod.mk.injEq]
        exact ⟨hc1, hc2⟩
      · rw [if_pos hd, if_pos hc1, if_neg hc2] at q4
        exact Bool.noConfusion q4
    · rw [if_pos hd, if_neg hc1] at q4
      exact Bool.noConfusion q4
  · intro h
    apply allIntro
    intro i hi
    apply allIntro
    intro j hj
    apply allIntro
    intro i' hi'
    apply allIntro
    intro j' hj'
    by_cases hd : ((j : Int) - (i : Int)) = ((j' : Int) - (i' : Int))
    · rw [if_pos hd, if_pos (congrArg Prod.fst (h i j i' j' (List.mem_range.mp hi) (List.mem_range.mp hj) (List.mem_range.mp hi') (List.mem_range.mp hj') hd)),
        if_pos (congrArg Prod.snd (h i j i' j' (List.mem_range.mp hi) (List.mem_range.mp hj) (List.mem_range.mp hi') (List.mem_range.mp hj') hd))]
    · rw [if_neg hd]

/-- three positions with identical norm factors on which relativity fails -/
def cs3 : List (Int × Int) := [(1, 0), (0, 1), (0, -1)]

theorem cs3_norms :
    normSq (atL cs3 0) = normSq (atL cs3 1) ∧ normSq (atL cs3 1) = normSq (atL cs3 2) :=
  ⟨rfl, rfl⟩

theorem cs3_pair01 :
    (Rel (atL cs3 0) (atL cs3 1)).1 = 0 ∧ (Rel (atL cs3 0) (atL cs3 1)).2 = 1 :=
  ⟨rfl, rfl⟩

theorem cs3_pair12 :
    (Rel (atL cs3 1) (atL cs3 2)).1 = (-1 : Int) ∧ (Rel (atL cs3 1) (atL cs3 2)).2 = 0 :=
  ⟨rfl, rfl⟩

theorem cs3_fails : ¬ CheckPasses cs3 := by
  intro h
  have hp := h 0 1 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 := congrArg Prod.fst hp
  have h2 := congrArg Prod.snd hp
  rw [cs3_pair01.1, cs3_pair12.1] at h1
  rw [cs3_pair01.2, cs3_pair12.2] at h2
  omega

/-- the cs3 failure is already witnessed by the basis-vector input pairs -/
theorem cs3_basisWitness :
    ip (T (atL cs3 0) e1) (T (atL cs3 1) e1) ≠ ip (T (atL cs3 1) e1) (T (atL cs3 2) e1) ∧
      ((1 : Int) - (0 : Int)) = ((2 : Int) - (1 : Int)) :=
  ⟨by decide, rfl⟩

theorem cs3_checkB : checkB cs3 = false := by decide

/-- a genuinely relative family: the checker accepts it -/
theorem rot3_passes : CheckPasses [(1, 0), (0, 1), (-1, 0)] := by
  apply (checkB_iff [(1, 0), (0, 1), (-1, 0)]).mp
  decide

end RelativeGridRotations
