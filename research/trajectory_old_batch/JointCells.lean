import Std

namespace JointCells

inductive Field where
  | intField (lo hi : Int)
  | enumField (vals : List Int)

def Field.Nonempty : Field → Prop
  | Field.intField lo hi => lo ≤ hi
  | Field.enumField vals => vals ≠ []

def Field.InDomain : Field → Int → Prop
  | Field.intField lo hi, x => lo ≤ x ∧ x ≤ hi
  | Field.enumField vals, x => x ∈ vals

def FieldsNonempty (fields : List Field) : Prop :=
  ∀ f ∈ fields, f.Nonempty

theorem decide_eq_of_iff {p q : Prop} [Decidable p] [Decidable q]
    (h : p ↔ q) : decide p = decide q := by
  by_cases hp : p
  · have hq : q := h.mp hp
    simp [hp, hq]
  · have hq : ¬ q := fun hq => hp (h.mpr hq)
    simp [hp, hq]

inductive Test where
  | intLe (k : Int)
  | enumEq (v : Int)

def Test.holds : Test → Int → Bool
  | Test.intLe k, x => decide (x ≤ k)
  | Test.enumEq v, x => decide (x = v)

def Field.Agree (f : Field) (ts : List Test) (x y : Int) : Prop :=
  match f with
  | Field.intField _ _ =>
      ∀ t, t ∈ ts →
        (match t with
         | Test.intLe k => decide (x ≤ k) = decide (y ≤ k)
         | Test.enumEq _ => True)
  | Field.enumField _ =>
      ∀ t, t ∈ ts →
        (match t with
         | Test.intLe _ => True
         | Test.enumEq v => decide (x = v) = decide (y = v))

structure Outcome where
  result : Nat
  needs : List Nat

def eqNatB (a b : Nat) : Bool :=
  if a = b then true else false

theorem eqNatB_true_iff (a b : Nat) : eqNatB a b = true ↔ a = b := by
  by_cases h : a = b <;> simp [eqNatB, h]

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x = y then true else memNat x ys

theorem memNat_true_iff (x : Nat) (xs : List Nat) :
    memNat x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [memNat]
  | cons y ys ih =>
      by_cases h : x = y <;> simp [memNat, h, ih]

def allMemNat (ys : List Nat) : List Nat → Bool
  | [] => true
  | x :: rest => memNat x ys && allMemNat ys rest

theorem allMemNat_true_iff (xs ys : List Nat) :
    allMemNat ys xs = true ↔ ∀ x ∈ xs, x ∈ ys := by
  induction xs with
  | nil => simp [allMemNat]
  | cons x xs ih =>
      simp [allMemNat, memNat_true_iff, ih]

def sameNeeds (a b : List Nat) : Bool :=
  allMemNat b a && allMemNat a b

theorem sameNeeds_true_iff (a b : List Nat) :
    sameNeeds a b = true ↔ ∀ x, x ∈ a ↔ x ∈ b := by
  simp [sameNeeds, allMemNat_true_iff]
  constructor
  · intro h x
    exact ⟨h.1 x, h.2 x⟩
  · intro h
    exact ⟨fun x hx => (h x).mp hx, fun x hx => (h x).mpr hx⟩

def Outcome.same (o1 o2 : Outcome) : Prop :=
  o1.result = o2.result ∧ ∀ x, x ∈ o1.needs ↔ x ∈ o2.needs

def Outcome.sameB (o1 o2 : Outcome) : Bool :=
  eqNatB o1.result o2.result && sameNeeds o1.needs o2.needs

theorem Outcome.sameB_true_iff (o1 o2 : Outcome) :
    o1.sameB o2 = true ↔ o1.same o2 := by
  simp [Outcome.sameB, Outcome.same, eqNatB_true_iff, sameNeeds_true_iff]

inductive Tree where
  | leaf (result : Nat) (needs : List Nat)
  | intLe (coord : Nat) (k : Int) (yes no : Tree)
  | enumEq (coord : Nat) (v : Int) (yes no : Tree)

def Tree.eval (env : Nat → Int) : Tree → Outcome
  | Tree.leaf result needs => ⟨result, needs⟩
  | Tree.intLe coord k yes no =>
      match Test.holds (Test.intLe k) (env coord) with
      | true => Tree.eval env yes
      | false => Tree.eval env no
  | Tree.enumEq coord v yes no =>
      match Test.holds (Test.enumEq v) (env coord) with
      | true => Tree.eval env yes
      | false => Tree.eval env no

def Tree.testsFor (coord : Nat) : Tree → List Test
  | Tree.leaf _ _ => []
  | Tree.intLe c k yes no =>
      (if c = coord then [Test.intLe k] else []) ++
        Tree.testsFor coord yes ++ Tree.testsFor coord no
  | Tree.enumEq c v yes no =>
      (if c = coord then [Test.enumEq v] else []) ++
        Tree.testsFor coord yes ++ Tree.testsFor coord no

def getField : List Field → Nat → Option Field
  | [], _ => none
  | f :: _, 0 => some f
  | _ :: fs, Nat.succ i => getField fs i

inductive Tree.WF (fields : List Field) : Tree → Prop where
  | leaf (result : Nat) (needs : List Nat) :
      Tree.WF fields (Tree.leaf result needs)
  | intLe {coord : Nat} {k : Int} {yes no : Tree} (lo hi : Int)
      (hf : getField fields coord = some (Field.intField lo hi))
      (hy : Tree.WF fields yes) (hn : Tree.WF fields no) :
      Tree.WF fields (Tree.intLe coord k yes no)
  | enumEq {coord : Nat} {v : Int} {yes no : Tree} (vals : List Int)
      (hf : getField fields coord = some (Field.enumField vals))
      (hy : Tree.WF fields yes) (hn : Tree.WF fields no) :
      Tree.WF fields (Tree.enumEq coord v yes no)

theorem mem_of_getField_some (fields : List Field) (i : Nat) (f : Field)
    (h : getField fields i = some f) : f ∈ fields := by
  induction fields generalizing i with
  | nil =>
      have hnone : getField ([] : List Field) i = none := rfl
      rw [hnone] at h
      cases h
  | cons g gs ih =>
      cases i with
      | zero =>
          have h' : (some g : Option Field) = some f := by
            simpa [getField] using h
          injection h' with hgf
          rw [hgf]
          simp
      | succ i =>
          have htail : getField gs i = some f := by
            simpa [getField] using h
          have hmem : f ∈ gs := ih i htail
          simp [hmem]

def intThresholds : List Test → List Int
  | [] => []
  | Test.intLe k :: rest => k :: intThresholds rest
  | Test.enumEq _ :: rest => intThresholds rest

def enumTests : List Test → List Int
  | [] => []
  | Test.enumEq v :: rest => v :: enumTests rest
  | Test.intLe _ :: rest => enumTests rest

theorem mem_intThresholds_iff (k : Int) (ts : List Test) :
    k ∈ intThresholds ts ↔ Test.intLe k ∈ ts := by
  induction ts with
  | nil => simp [intThresholds]
  | cons t ts ih =>
      cases t with
      | intLe k' => simp [intThresholds, ih]
      | enumEq v => simp [intThresholds, ih]

theorem mem_enumTests_iff (v : Int) (ts : List Test) :
    v ∈ enumTests ts ↔ Test.enumEq v ∈ ts := by
  induction ts with
  | nil => simp [enumTests]
  | cons t ts ih =>
      cases t with
      | intLe k => simp [enumTests, ih]
      | enumEq v' => simp [enumTests, ih]

def intSplitPoints (lo hi : Int) : List Int → List Int
  | [] => []
  | k :: ks =>
      if lo ≤ k ∧ k < hi then k :: intSplitPoints lo hi ks
      else intSplitPoints lo hi ks

theorem mem_intSplitPoints_iff (lo hi k : Int) (ks : List Int) :
    k ∈ intSplitPoints lo hi ks ↔ k ∈ ks ∧ lo ≤ k ∧ k < hi := by
  induction ks with
  | nil => simp [intSplitPoints]
  | cons y ys ih =>
      by_cases hy : lo ≤ y ∧ y < hi <;> by_cases hky : k = y <;>
        simp [intSplitPoints, hy, hky, ih] <;> grind

def insertInt (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys => if x = y then y :: ys else y :: insertInt x ys

theorem mem_insertInt (x z : Int) (xs : List Int) :
    z ∈ insertInt x xs ↔ z = x ∨ z ∈ xs := by
  induction xs with
  | nil => simp [insertInt]
  | cons y ys ih =>
      by_cases h : x = y
      · simp [insertInt, h]
      · simp [insertInt, h, ih, or_left_comm]

def dedupInt : List Int → List Int
  | [] => []
  | x :: xs => insertInt x (dedupInt xs)

theorem mem_dedupInt (z : Int) (xs : List Int) :
    z ∈ dedupInt xs ↔ z ∈ xs := by
  induction xs with
  | nil => simp [dedupInt]
  | cons x xs ih =>
      simp [dedupInt, mem_insertInt, ih]

def keepIn (domain : List Int) : List Int → List Int
  | [] => []
  | x :: xs =>
      if x ∈ domain then x :: keepIn domain xs else keepIn domain xs

theorem mem_keepIn (domain xs : List Int) (z : Int) :
    z ∈ keepIn domain xs ↔ z ∈ xs ∧ z ∈ domain := by
  induction xs with
  | nil => simp [keepIn]
  | cons x xs ih =>
      by_cases hx : x ∈ domain <;> by_cases hzx : z = x <;>
        simp [keepIn, hx, hzx, ih] <;> grind

def firstNotIn (tested : List Int) : List Int → Option Int
  | [] => none
  | x :: xs => if x ∈ tested then firstNotIn tested xs else some x

theorem firstNotIn_some (tested xs : List Int) (u : Int)
    (h : firstNotIn tested xs = some u) :
    u ∈ xs ∧ u ∉ tested := by
  induction xs with
  | nil =>
      simp [firstNotIn] at h
  | cons x xs ih =>
      by_cases hx : x ∈ tested
      · have h' : firstNotIn tested xs = some u := by
          simpa [firstNotIn, hx] using h
        have hrec := ih h'
        exact ⟨by simp [hrec.1], hrec.2⟩
      · have h' : (some x : Option Int) = some u := by
          simpa [firstNotIn, hx] using h
        injection h' with hxu
        subst u
        exact ⟨by simp, hx⟩

theorem firstNotIn_none (tested xs : List Int)
    (h : firstNotIn tested xs = none) :
    ∀ x ∈ xs, x ∈ tested := by
  induction xs with
  | nil =>
      intro x hx
      cases hx
  | cons y ys ih =>
      by_cases hy : y ∈ tested
      · have h' : firstNotIn tested ys = none := by
          simpa [firstNotIn, hy] using h
        intro z hz
        rcases (List.mem_cons.mp hz) with rfl | hzs
        · exact hy
        · exact ih h' z hzs
      · simp [firstNotIn, hy] at h

theorem firstNotIn_exists (tested vals : List Int) (x : Int)
    (hx : x ∈ vals) (hxt : x ∉ tested) :
    ∃ u, firstNotIn tested vals = some u := by
  cases h : firstNotIn tested vals with
  | none =>
      have hall := firstNotIn_none tested vals h
      exact (hxt (hall x hx)).elim
  | some u => exact ⟨u, rfl⟩

def Field.reps (f : Field) (ts : List Test) : List Int :=
  match f with
  | Field.intField lo hi =>
      dedupInt (hi :: intSplitPoints lo hi (intThresholds ts))
  | Field.enumField vals =>
      dedupInt (keepIn vals (enumTests ts)) ++
        (match firstNotIn (enumTests ts) vals with
         | none => []
         | some u => [u])

theorem Field.reps_int (lo hi : Int) (ts : List Test) :
    (Field.intField lo hi).reps ts =
      dedupInt (hi :: intSplitPoints lo hi (intThresholds ts)) := rfl

theorem Field.reps_enum (vals : List Int) (ts : List Test) :
    (Field.enumField vals).reps ts =
      dedupInt (keepIn vals (enumTests ts)) ++
        (match firstNotIn (enumTests ts) vals with
         | none => []
         | some u => [u]) := rfl

def minGE (x : Int) : List Int → Option Int
  | [] => none
  | y :: ys =>
      match minGE x ys with
      | none => if x ≤ y then some y else none
      | some m =>
          if x ≤ y then
            (if y ≤ m then some y else some m)
          else some m

theorem minGE_none_spec (x : Int) (ks : List Int)
    (h : minGE x ks = none) : ∀ y ∈ ks, ¬ x ≤ y := by
  induction ks with
  | nil =>
      intro y hy
      cases hy
  | cons y ys ih =>
      cases hrec : minGE x ys with
      | none =>
          by_cases hx : x ≤ y
          · simp [minGE, hrec, hx] at h
          · intro z hz hzx
            rcases (List.mem_cons.mp hz) with rfl | hzs
            · exact hx hzx
            · exact ih hrec z hzs hzx
      | some m =>
          by_cases hx : x ≤ y
          · by_cases hym : y ≤ m
            · simp [minGE, hrec, hx, hym] at h
            · simp [minGE, hrec, hx, hym] at h
          · simp [minGE, hrec, hx] at h

theorem minGE_some_spec (x : Int) (ks : List Int) (m : Int)
    (h : minGE x ks = some m) :
    x ≤ m ∧ m ∈ ks ∧ ∀ y ∈ ks, x ≤ y → m ≤ y := by
  induction ks generalizing m with
  | nil =>
      simp [minGE] at h
  | cons y ys ih =>
      cases hrec : minGE x ys with
      | none =>
          by_cases hx : x ≤ y
          · have hm : m = y := by
              have h' : (some y : Option Int) = some m := by
                simpa [minGE, hrec, hx] using h
              injection h' with hy
              exact hy.symm
            subst m
            refine ⟨hx, ?_, ?_⟩
            · simp
            · intro z hz hzx
              rcases (List.mem_cons.mp hz) with rfl | hzs
              · omega
              · have hnone := minGE_none_spec x ys hrec z hzs
                exact (hnone hzx).elim
          · simp [minGE, hrec, hx] at h
      | some m0 =>
          have hspec0 := ih m0 hrec
          by_cases hx : x ≤ y
          · by_cases hym : y ≤ m0
            · have hm : m = y := by
                have h' : (some y : Option Int) = some m := by
                  simpa [minGE, hrec, hx, hym] using h
                injection h' with hy
                exact hy.symm
              subst m
              refine ⟨hx, ?_, ?_⟩
              · simp
              · intro z hz hzx
                rcases (List.mem_cons.mp hz) with rfl | hzs
                · omega
                · have h0 := hspec0.2.2 z hzs hzx
                  exact Int.le_trans hym h0
            · have hm : m = m0 := by
                have h' : (some m0 : Option Int) = some m := by
                  simpa [minGE, hrec, hx, hym] using h
                injection h' with hm0
                exact hm0.symm
              subst m
              refine ⟨hspec0.1, ?_, ?_⟩
              · simp [hspec0.2.1]
              · intro z hz hzx
                rcases (List.mem_cons.mp hz) with rfl | hzs
                · omega
                · exact hspec0.2.2 z hzs hzx
          · have hm : m = m0 := by
              have h' : (some m0 : Option Int) = some m := by
                simpa [minGE, hrec, hx] using h
              injection h' with hm0
              exact hm0.symm
            subst m
            refine ⟨hspec0.1, ?_, ?_⟩
            · simp [hspec0.2.1]
            · intro z hz hzx
              rcases (List.mem_cons.mp hz) with rfl | hzs
              · exact (hx hzx).elim
              · exact hspec0.2.2 z hzs hzx

theorem intCell_cover (lo hi : Int) (ks : List Int) (x : Int)
    (hxlo : lo ≤ x) (hxhi : x ≤ hi) :
    ∃ r, r ∈ hi :: intSplitPoints lo hi ks ∧
      ∀ k ∈ ks, (x ≤ k ↔ r ≤ k) := by
  cases hmin : minGE x ks with
  | none =>
      have hnone := minGE_none_spec x ks hmin
      refine ⟨hi, ?_, ?_⟩
      · simp
      · intro k hk
        have hxk : ¬ x ≤ k := hnone k hk
        constructor
        · intro h
          exact (hxk h).elim
        · intro hhi
          exact (hxk (Int.le_trans hxhi hhi)).elim
  | some m =>
      have hspec := minGE_some_spec x ks m hmin
      by_cases hmhi : m < hi
      · have hmlo : lo ≤ m := Int.le_trans hxlo hspec.1
        have hmsplit : m ∈ intSplitPoints lo hi ks :=
          (mem_intSplitPoints_iff lo hi m ks).mpr
            (And.intro hspec.2.1 (And.intro hmlo hmhi))
        refine ⟨m, ?_, ?_⟩
        · rw [List.mem_cons]
          exact Or.inr hmsplit
        · intro k hk
          constructor
          · intro hxk
            exact hspec.2.2 k hk hxk
          · intro hmk
            exact Int.le_trans hspec.1 hmk
      · refine ⟨hi, ?_, ?_⟩
        · simp
        · intro k hk
          constructor
          · intro hxk
            have h1 := hspec.2.2 k hk hxk
            omega
          · intro hhi
            exact Int.le_trans hxhi hhi

theorem Field.reps_in_domain (f : Field) (hf : f.Nonempty)
    (ts : List Test) (r : Int) (hr : r ∈ f.reps ts) :
    f.InDomain r := by
  cases f with
  | intField lo hi =>
      have hlo : lo ≤ hi := by simpa [Field.Nonempty] using hf
      rw [Field.reps_int] at hr
      have hraw : r ∈ hi :: intSplitPoints lo hi (intThresholds ts) :=
        (mem_dedupInt r (hi :: intSplitPoints lo hi (intThresholds ts))).mp hr
      rcases (List.mem_cons.mp hraw) with hEq | hsplit
      · rw [hEq]
        show lo ≤ hi ∧ hi ≤ hi
        omega
      · have hs := (mem_intSplitPoints_iff lo hi r (intThresholds ts)).mp hsplit
        rcases hs with ⟨_, hlow, hhigh⟩
        show lo ≤ r ∧ r ≤ hi
        omega
  | enumField vals =>
      rw [Field.reps_enum] at hr
      rw [List.mem_append] at hr
      rcases hr with hleft | hright
      · have hk := (mem_dedupInt r (keepIn vals (enumTests ts))).mp hleft
        have hk' := (mem_keepIn vals (enumTests ts) r).mp hk
        show r ∈ vals
        exact hk'.2
      · cases hfopt : firstNotIn (enumTests ts) vals with
        | none =>
            simp [hfopt] at hright
        | some u =>
            have hru : r = u := by simpa [hfopt] using hright
            show r ∈ vals
            rw [hru]
            exact (firstNotIn_some (enumTests ts) vals u hfopt).1

theorem Field.reps_cover (f : Field) (ts : List Test) (x : Int)
    (hx : f.InDomain x) :
    ∃ r, r ∈ f.reps ts ∧ f.Agree ts x r := by
  cases f with
  | intField lo hi =>
      have hx' : lo ≤ x ∧ x ≤ hi := by simpa [Field.InDomain] using hx
      rcases intCell_cover lo hi (intThresholds ts) x hx'.1 hx'.2 with
        ⟨r, hmem, hiff⟩
      refine ⟨r, ?_, ?_⟩
      · rw [Field.reps_int]
        exact (mem_dedupInt r (hi :: intSplitPoints lo hi (intThresholds ts))).mpr hmem
      · intro t ht
        cases t with
        | intLe k =>
            have hk : k ∈ intThresholds ts := (mem_intThresholds_iff k ts).mpr ht
            exact decide_eq_of_iff (hiff k hk)
        | enumEq v => trivial
  | enumField vals =>
      have hxmem : x ∈ vals := by simpa [Field.InDomain] using hx
      by_cases hxt : x ∈ enumTests ts
      · refine ⟨x, ?_, ?_⟩
        · rw [Field.reps_enum]
          rw [List.mem_append]
          left
          exact (mem_dedupInt x (keepIn vals (enumTests ts))).mpr
            ((mem_keepIn vals (enumTests ts) x).mpr ⟨hxt, hxmem⟩)
        · intro t ht
          cases t with
          | intLe k => trivial
          | enumEq v => rfl
      · rcases firstNotIn_exists (enumTests ts) vals x hxmem hxt with ⟨u, hfirst⟩
        have hu := firstNotIn_some (enumTests ts) vals u hfirst
        refine ⟨u, ?_, ?_⟩
        · rw [Field.reps_enum]
          rw [List.mem_append]
          right
          simp [hfirst]
        · intro t ht
          cases t with
          | intLe k => trivial
          | enumEq v =>
              have hvtested : v ∈ enumTests ts := (mem_enumTests_iff v ts).mpr ht
              have hxv : ¬ x = v := by
                intro h
                apply hxt
                rw [h]
                exact hvtested
              have huv : ¬ u = v := by
                intro h
                apply hu.2
                rw [h]
                exact hvtested
              apply decide_eq_of_iff
              constructor
              · intro h
                exact (hxv h).elim
              · intro h
                exact (huv h).elim

def setAt (env : Nat → Int) (i : Nat) (v : Int) : Nat → Int :=
  fun j => if j = i then v else env j

theorem setAt_self (env : Nat → Int) (i : Nat) (v : Int) :
    setAt env i v i = v := by
  simp [setAt]

theorem setAt_ne (env : Nat → Int) (i : Nat) (v : Int) (j : Nat)
    (h : j ≠ i) : setAt env i v j = env j := by
  simp [setAt, h]

def buildEnvs : Nat → List (List Int) → List (Nat → Int)
  | _, [] => [fun _ => 0]
  | i, c :: cs =>
      c.flatMap (fun v =>
        (buildEnvs (i + 1) cs).map (fun env => setAt env i v))

theorem mem_buildEnvs_cons {i : Nat} {c : List Int} {cs : List (List Int)}
    {env : Nat → Int} :
    env ∈ buildEnvs i (c :: cs) ↔
      ∃ v, v ∈ c ∧ ∃ e, e ∈ buildEnvs (i + 1) cs ∧ setAt e i v = env := by
  simp [buildEnvs, List.mem_flatMap, List.mem_map]

def makeChoices (tests : Nat → List Test) :
    Nat → List Field → List (List Int)
  | _, [] => []
  | i, f :: fs => f.reps (tests i) :: makeChoices tests (i + 1) fs

def fieldTests (t1 t2 : Tree) : Nat → List Test :=
  fun i => (Tree.testsFor i t1) ++ (Tree.testsFor i t2)

def allRepEnvs (fields : List Field) (t1 t2 : Tree) : List (Nat → Int) :=
  buildEnvs 0 (makeChoices (fieldTests t1 t2) 0 fields)

theorem length_bind_const (xs : List Int)
    (g : Int → List (Nat → Int)) (n : Nat)
    (hg : ∀ v, (g v).length = n) :
    (xs.flatMap g).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hstep : List.flatMap g (x :: xs) =
        g x ++ List.flatMap g xs := rfl
      rw [hstep, List.length_append, hg x, ih]
      change n + xs.length * n = Nat.succ xs.length * n
      rw [Nat.succ_mul]
      exact Nat.add_comm n (xs.length * n)

def prodNat : List Nat → Nat
  | [] => 1
  | x :: xs => x * prodNat xs

theorem buildEnvs_length (i : Nat) (choices : List (List Int)) :
    (buildEnvs i choices).length = prodNat (choices.map List.length) := by
  induction choices generalizing i with
  | nil => simp [buildEnvs, prodNat]
  | cons c cs ih =>
      have hlen : (buildEnvs i (c :: cs)).length =
          c.length * (buildEnvs (i + 1) cs).length := by
        have hdef : buildEnvs i (c :: cs) =
            c.flatMap (fun v =>
              (buildEnvs (i + 1) cs).map (fun env => setAt env i v)) := rfl
        rw [hdef]
        exact length_bind_const c
          (fun v => (buildEnvs (i + 1) cs).map (fun env => setAt env i v))
          (buildEnvs (i + 1) cs).length
          (by intro v; simp)
      rw [hlen, ih (i + 1)]
      simp [prodNat]

noncomputable def chosenValue (f : Field) (ts : List Test) (x : Int) : Int := by
  classical
  exact if h : ∃ r, r ∈ f.reps ts ∧ f.Agree ts x r then
    Classical.choose h
  else 0

theorem chosenValue_spec {f : Field} {ts : List Test} {x : Int}
    (h : ∃ r, r ∈ f.reps ts ∧ f.Agree ts x r) :
    chosenValue f ts x ∈ f.reps ts ∧ f.Agree ts x (chosenValue f ts x) := by
  classical
  have hc := Classical.choose_spec h
  unfold chosenValue
  rw [dif_pos h]
  exact hc

noncomputable def chosenEnvAux (x : Nat → Int) (tests : Nat → List Test) :
    Nat → List Field → (Nat → Int)
  | _, [] => fun _ => 0
  | i, f :: fs =>
      setAt (chosenEnvAux x tests (i + 1) fs) i
        (chosenValue f (tests i) (x i))

theorem chosenEnvAux_agree (x : Nat → Int) (tests : Nat → List Test) :
    ∀ (i : Nat) (fields : List Field),
      (∀ d f, getField fields d = some f →
        ∃ r, r ∈ f.reps (tests (i + d)) ∧
          f.Agree (tests (i + d)) (x (i + d)) r) →
      ∀ d f, getField fields d = some f →
        f.Agree (tests (i + d)) (x (i + d))
          ((chosenEnvAux x tests i fields) (i + d)) := by
  intro i fields
  induction fields generalizing i with
  | nil =>
      intro hcov d f hf
      cases hf
  | cons g gs ih =>
      intro hcov d f hf
      cases d with
      | zero =>
          have hfg : g = f := by
            have h' : (some g : Option Field) = some f := by
              simpa [getField] using hf
            exact Option.some.inj h'
          subst f
          have hget0 : getField (g :: gs) 0 = some g := rfl
          have hex := hcov 0 g hget0
          have hspec := chosenValue_spec hex
          have hgoal : g.Agree (tests i) (x i)
              (chosenValue g (tests i) (x i)) := by
            simpa [Nat.add_zero] using hspec.2
          simpa [chosenEnvAux, setAt, Nat.add_zero] using hgoal
      | succ d =>
          have hf_tail : getField gs d = some f := by
            simpa [getField] using hf
          have hcovTail : ∀ d' f', getField gs d' = some f' →
              ∃ r, r ∈ f'.reps (tests ((i + 1) + d')) ∧
                f'.Agree (tests ((i + 1) + d')) (x ((i + 1) + d')) r := by
            intro d' f' hf'
            have hfcons : getField (g :: gs) (d' + 1) = some f' := by
              simpa [getField] using hf'
            have hh := hcov (d' + 1) f' hfcons
            have hidx : i + (d' + 1) = (i + 1) + d' := by omega
            rwa [hidx] at hh
          have htail := ih (i + 1) hcovTail d f hf_tail
          have hidx : i + (d + 1) = (i + 1) + d := by omega
          have hval : (chosenEnvAux x tests i (g :: gs)) (i + (d + 1)) =
              (chosenEnvAux x tests (i + 1) gs) ((i + 1) + d) := by
            have hneq : i + 1 + d ≠ i := by omega
            simp [chosenEnvAux, setAt, hidx, hneq]
          rw [hval, hidx]
          exact htail

theorem chosenEnvAux_mem_makeChoices (x : Nat → Int) (tests : Nat → List Test) :
    ∀ (i : Nat) (fields : List Field),
      (∀ d f, getField fields d = some f →
        chosenValue f (tests (i + d)) (x (i + d)) ∈
          f.reps (tests (i + d))) →
      chosenEnvAux x tests i fields ∈
        buildEnvs i (makeChoices tests i fields) := by
  intro i fields
  induction fields generalizing i with
  | nil =>
      intro hcond
      simp [chosenEnvAux, makeChoices, buildEnvs]
  | cons g gs ih =>
      intro hcond
      have hhead0 := hcond 0 g (by rfl)
      have hhead : chosenValue g (tests i) (x i) ∈ g.reps (tests i) := by
        simpa [Nat.add_zero] using hhead0
      have htailCond : ∀ d f, getField gs d = some f →
          chosenValue f (tests ((i + 1) + d)) (x ((i + 1) + d)) ∈
            f.reps (tests ((i + 1) + d)) := by
        intro d f hf
        have hfcons : getField (g :: gs) (d + 1) = some f := by
          simpa [getField] using hf
        have hh := hcond (d + 1) f hfcons
        have hidx : i + (d + 1) = (i + 1) + d := by omega
        rwa [hidx] at hh
      have htailMem := ih (i + 1) htailCond
      apply mem_buildEnvs_cons.mpr
      refine ⟨chosenValue g (tests i) (x i), ?_⟩
      refine ⟨hhead, ?_⟩
      refine ⟨chosenEnvAux x tests (i + 1) gs, ?_⟩
      exact ⟨htailMem, rfl⟩

theorem buildEnvs_valid_fields (tests : Nat → List Test) :
    ∀ (i : Nat) (fields : List Field) (env : Nat → Int),
      FieldsNonempty fields →
      env ∈ buildEnvs i (makeChoices tests i fields) →
      ∀ d f, getField fields d = some f →
        f.InDomain (env (i + d)) := by
  intro i fields
  induction fields generalizing i with
  | nil =>
      intro env hne hmem d f hf
      have hnone : getField ([] : List Field) d = none := rfl
      rw [hnone] at hf
      cases hf
  | cons g gs ih =>
      intro env hne hmem d f hf
      have hg_ne : g.Nonempty := hne g (by simp)
      have hgs_ne : FieldsNonempty gs := by
        intro x hx
        exact hne x (by simp [hx])
      have hmem' : env ∈ buildEnvs i
          (g.reps (tests i) :: makeChoices tests (i + 1) gs) := by
        simpa [makeChoices] using hmem
      rcases mem_buildEnvs_cons.mp hmem' with ⟨v, hv, rest⟩
      rcases rest with ⟨e, he, hEq⟩
      cases d with
      | zero =>
          have hgf : g = f := by
            have h' : (some g : Option Field) = some f := by
              simpa [getField] using hf
            exact Option.some.inj h'
          subst f
          have henv : env i = v := by
            rw [← hEq]
            simp [setAt]
          rw [Nat.add_zero, henv]
          exact Field.reps_in_domain g hg_ne (tests i) v hv
      | succ d =>
          have hf_tail : getField gs d = some f := by
            simpa [getField] using hf
          have hres := ih (i + 1) e hgs_ne he d f hf_tail
          have hval : env (i + (d + 1)) = e ((i + 1) + d) := by
            have hneq : i + (d + 1) ≠ i := by omega
            have hidx : i + (d + 1) = (i + 1) + d := by omega
            rw [← hEq]
            rw [setAt_ne e i v (i + (d + 1)) hneq]
            rw [hidx]
          rw [hval]
          exact hres

theorem Tree.eval_congr_tests (fields : List Field) (t : Tree) :
    t.WF fields →
    ∀ (x y : Nat → Int) (tests : Nat → List Test),
      (∀ c τ, τ ∈ t.testsFor c → τ ∈ tests c) →
      (∀ i f, getField fields i = some f →
        Field.Agree f (tests i) (x i) (y i)) →
      Tree.eval x t = Tree.eval y t := by
  induction t with
  | leaf result needs =>
      intro hwf x y tests hc ha
      rfl
  | intLe coord k yes no ihy ihn =>
      intro hwf x y tests hc ha
      cases hwf with
      | intLe lo hi hf hy hn =>
          have htest : Test.intLe k ∈ (Tree.intLe coord k yes no).testsFor coord := by
            simp [Tree.testsFor]
          have htest2 : Test.intLe k ∈ tests coord := hc coord (Test.intLe k) htest
          have hfield : ∀ t, t ∈ tests coord →
              (match t with
               | Test.intLe k' => decide (x coord ≤ k') = decide (y coord ≤ k')
               | Test.enumEq _ => True) := by
            simpa [Field.Agree] using ha coord (Field.intField lo hi) hf
          have hk := hfield (Test.intLe k) htest2
          have hbool : Test.holds (Test.intLe k) (x coord) =
              Test.holds (Test.intLe k) (y coord) := by
            simpa [Test.holds] using hk
          have hcy : ∀ c τ, τ ∈ yes.testsFor c → τ ∈ tests c := by
            intro c τ hτ
            apply hc c τ
            simp [Tree.testsFor, hτ]
          have hcn : ∀ c τ, τ ∈ no.testsFor c → τ ∈ tests c := by
            intro c τ hτ
            apply hc c τ
            simp [Tree.testsFor, hτ]
          have hyEq := ihy hy x y tests hcy ha
          have hnEq := ihn hn x y tests hcn ha
          cases hb : Test.holds (Test.intLe k) (x coord) with
          | true =>
              have hyb : Test.holds (Test.intLe k) (y coord) = true := by
                rw [← hbool]
                exact hb
              simp [Tree.eval, hb, hyb, hyEq]
          | false =>
              have hyb : Test.holds (Test.intLe k) (y coord) = false := by
                rw [← hbool]
                exact hb
              simp [Tree.eval, hb, hyb, hnEq]
  | enumEq coord v yes no ihy ihn =>
      intro hwf x y tests hc ha
      cases hwf with
      | enumEq vals hf hy hn =>
          have htest : Test.enumEq v ∈ (Tree.enumEq coord v yes no).testsFor coord := by
            simp [Tree.testsFor]
          have htest2 : Test.enumEq v ∈ tests coord := hc coord (Test.enumEq v) htest
          have hfield : ∀ t, t ∈ tests coord →
              (match t with
               | Test.intLe _ => True
               | Test.enumEq v' => decide (x coord = v') = decide (y coord = v')) := by
            simpa [Field.Agree] using ha coord (Field.enumField vals) hf
          have hk := hfield (Test.enumEq v) htest2
          have hbool : Test.holds (Test.enumEq v) (x coord) =
              Test.holds (Test.enumEq v) (y coord) := by
            simpa [Test.holds] using hk
          have hcy : ∀ c τ, τ ∈ yes.testsFor c → τ ∈ tests c := by
            intro c τ hτ
            apply hc c τ
            simp [Tree.testsFor, hτ]
          have hcn : ∀ c τ, τ ∈ no.testsFor c → τ ∈ tests c := by
            intro c τ hτ
            apply hc c τ
            simp [Tree.testsFor, hτ]
          have hyEq := ihy hy x y tests hcy ha
          have hnEq := ihn hn x y tests hcn ha
          cases hb : Test.holds (Test.enumEq v) (x coord) with
          | true =>
              have hyb : Test.holds (Test.enumEq v) (y coord) = true := by
                rw [← hbool]
                exact hb
              simp [Tree.eval, hb, hyb, hyEq]
          | false =>
              have hyb : Test.holds (Test.enumEq v) (y coord) = false := by
                rw [← hbool]
                exact hb
              simp [Tree.eval, hb, hyb, hnEq]

def checkOne (t1 t2 : Tree) (env : Nat → Int) : Bool :=
  (Tree.eval env t1).sameB (Tree.eval env t2)

def allCheck (t1 t2 : Tree) : List (Nat → Int) → Bool
  | [] => true
  | env :: rest => checkOne t1 t2 env && allCheck t1 t2 rest

def check (fields : List Field) (t1 t2 : Tree) : Bool :=
  allCheck t1 t2 (allRepEnvs fields t1 t2)

def EnvValid (fields : List Field) (env : Nat → Int) : Prop :=
  ∀ i f, getField fields i = some f → f.InDomain (env i)

def PointwiseSame (fields : List Field) (t1 t2 : Tree) : Prop :=
  ∀ env, EnvValid fields env →
    Outcome.same (Tree.eval env t1) (Tree.eval env t2)

theorem allCheck_true_iff (t1 t2 : Tree) (envs : List (Nat → Int)) :
    allCheck t1 t2 envs = true ↔
      ∀ env ∈ envs, checkOne t1 t2 env = true := by
  induction envs with
  | nil => simp [allCheck]
  | cons env envs ih =>
      cases hb : checkOne t1 t2 env <;> simp [allCheck, hb, ih]

theorem allCheck_false_witness (t1 t2 : Tree) (envs : List (Nat → Int))
    (h : allCheck t1 t2 envs = false) :
    ∃ env, env ∈ envs ∧ checkOne t1 t2 env = false := by
  induction envs with
  | nil =>
      simp [allCheck] at h
  | cons env envs ih =>
      cases hb : checkOne t1 t2 env with
      | false => exact ⟨env, by simp, hb⟩
      | true =>
          have hrest : allCheck t1 t2 envs = false := by
            simpa [allCheck, hb] using h
          rcases ih hrest with ⟨e, he, hf⟩
          exact ⟨e, by simp [he], hf⟩

theorem check_true_implies_pointwise (fields : List Field)
    (t1 t2 : Tree) (hwf1 : Tree.WF fields t1) (hwf2 : Tree.WF fields t2)
    (hcheck : check fields t1 t2 = true) :
    PointwiseSame fields t1 t2 := by
  intro x hxvalid
  let tests : Nat → List Test := fieldTests t1 t2
  have hcov : ∀ d f, getField fields d = some f →
      ∃ r, r ∈ f.reps (tests (0 + d)) ∧
        f.Agree (tests (0 + d)) (x (0 + d)) r := by
    intro d f hf
    have hxdom : f.InDomain (x (0 + d)) := by
      apply hxvalid (0 + d) f
      simpa using hf
    exact Field.reps_cover f (tests (0 + d)) (x (0 + d)) hxdom
  let rEnv : Nat → Int := chosenEnvAux x tests 0 fields
  have hagree0 := chosenEnvAux_agree x tests 0 fields hcov
  have hagree : ∀ i f, getField fields i = some f →
      Field.Agree f (tests i) (x i) (rEnv i) := by
    intro i f hf
    have h := hagree0 i f hf
    simpa [rEnv, Nat.zero_add] using h
  have hmemcond : ∀ d f, getField fields d = some f →
      chosenValue f (tests (0 + d)) (x (0 + d)) ∈
        f.reps (tests (0 + d)) := by
    intro d f hf
    exact (chosenValue_spec (hcov d f hf)).1
  have hrepMem0 := chosenEnvAux_mem_makeChoices x tests 0 fields hmemcond
  have hrepMem : rEnv ∈ allRepEnvs fields t1 t2 := by
    simpa [rEnv, tests, allRepEnvs] using hrepMem0
  have hcheckAll : allCheck t1 t2 (allRepEnvs fields t1 t2) = true := by
    simpa [check] using hcheck
  have hpass : checkOne t1 t2 rEnv = true :=
    (allCheck_true_iff t1 t2 (allRepEnvs fields t1 t2)).mp
      hcheckAll rEnv hrepMem
  have hsameRep : Outcome.same (Tree.eval rEnv t1) (Tree.eval rEnv t2) :=
    (Outcome.sameB_true_iff (Tree.eval rEnv t1) (Tree.eval rEnv t2)).mp hpass
  have hcont1 : ∀ c τ, τ ∈ t1.testsFor c → τ ∈ tests c := by
    intro c τ hτ
    simp [tests, fieldTests, hτ]
  have hcont2 : ∀ c τ, τ ∈ t2.testsFor c → τ ∈ tests c := by
    intro c τ hτ
    simp [tests, fieldTests, hτ]
  have he1 := Tree.eval_congr_tests fields t1 hwf1 x rEnv tests hcont1 hagree
  have he2 := Tree.eval_congr_tests fields t2 hwf2 x rEnv tests hcont2 hagree
  rw [he1, he2]
  exact hsameRep

theorem pointwise_implies_check_true (fields : List Field)
    (hne : FieldsNonempty fields) (t1 t2 : Tree)
    (hp : PointwiseSame fields t1 t2) :
    check fields t1 t2 = true := by
  have hcheckAll : allCheck t1 t2 (allRepEnvs fields t1 t2) = true := by
    apply (allCheck_true_iff t1 t2 (allRepEnvs fields t1 t2)).mpr
    intro env hmem
    have hmem' : env ∈ buildEnvs 0
        (makeChoices (fieldTests t1 t2) 0 fields) := by
      simpa [allRepEnvs] using hmem
    have hvalid : EnvValid fields env := by
      intro i f hf
      have hv := buildEnvs_valid_fields (fieldTests t1 t2) 0 fields env
        hne hmem' i f hf
      simpa using hv
    have hsame := hp env hvalid
    exact (Outcome.sameB_true_iff _ _).mpr hsame
  simpa [check] using hcheckAll

theorem check_iff_pointwise (fields : List Field) (hne : FieldsNonempty fields)
    (t1 t2 : Tree) (hwf1 : Tree.WF fields t1) (hwf2 : Tree.WF fields t2) :
    check fields t1 t2 = true ↔ PointwiseSame fields t1 t2 :=
  ⟨check_true_implies_pointwise fields t1 t2 hwf1 hwf2,
   pointwise_implies_check_true fields hne t1 t2⟩

theorem check_false_witness (fields : List Field) (hne : FieldsNonempty fields)
    (t1 t2 : Tree) (hfail : check fields t1 t2 = false) :
    ∃ env, env ∈ allRepEnvs fields t1 t2 ∧ EnvValid fields env ∧
      ¬ Outcome.same (Tree.eval env t1) (Tree.eval env t2) := by
  have hfailAll : allCheck t1 t2 (allRepEnvs fields t1 t2) = false := by
    simpa [check] using hfail
  rcases allCheck_false_witness t1 t2 (allRepEnvs fields t1 t2) hfailAll with
    ⟨env, hmem, hfalse⟩
  have hmem' : env ∈ buildEnvs 0
      (makeChoices (fieldTests t1 t2) 0 fields) := by
    simpa [allRepEnvs] using hmem
  have hvalid : EnvValid fields env := by
    intro i f hf
    have hv := buildEnvs_valid_fields (fieldTests t1 t2) 0 fields env
      hne hmem' i f hf
    simpa using hv
  have hnot : ¬ Outcome.same (Tree.eval env t1) (Tree.eval env t2) := by
    intro hs
    have ht : checkOne t1 t2 env = true :=
      (Outcome.sameB_true_iff _ _).mpr hs
    rw [ht] at hfalse
    simp at hfalse
  refine ⟨env, ?_⟩
  exact And.intro hmem (And.intro hvalid hnot)

theorem check_false_pointwise_counterexample (fields : List Field)
    (hne : FieldsNonempty fields) (t1 t2 : Tree)
    (hfail : check fields t1 t2 = false) :
    ∃ env, EnvValid fields env ∧
      ¬ Outcome.same (Tree.eval env t1) (Tree.eval env t2) := by
  rcases check_false_witness fields hne t1 t2 hfail with ⟨env, _, hv, hns⟩
  exact ⟨env, hv, hns⟩

theorem check_false_not_pointwise (fields : List Field)
    (hne : FieldsNonempty fields) (t1 t2 : Tree)
    (hwf1 : Tree.WF fields t1) (hwf2 : Tree.WF fields t2)
    (hfail : check fields t1 t2 = false) :
    ¬ PointwiseSame fields t1 t2 := by
  intro hp
  have ht : check fields t1 t2 = true :=
    (check_iff_pointwise fields hne t1 t2 hwf1 hwf2).mpr hp
  rw [hfail] at ht
  simp at ht

def dimensionGroupCounts (fields : List Field) (t1 t2 : Tree) : List Nat :=
  (makeChoices (fieldTests t1 t2) 0 fields).map List.length

def totalCombinationCount (fields : List Field) (t1 t2 : Tree) : Nat :=
  (allRepEnvs fields t1 t2).length

def fieldGroupCount (fields : List Field) (t1 t2 : Tree) (i : Nat) : Nat :=
  match getField fields i with
  | none => 0
  | some f => (f.reps (fieldTests t1 t2 i)).length

theorem totalCombinationCount_eq_prod_dimensionCounts
    (fields : List Field) (t1 t2 : Tree) :
    totalCombinationCount fields t1 t2 =
      prodNat (dimensionGroupCounts fields t1 t2) := by
  simpa [totalCombinationCount, dimensionGroupCounts, allRepEnvs] using
    buildEnvs_length 0 (makeChoices (fieldTests t1 t2) 0 fields)

-- The two-coordinate example: the only difference is at (1,1), which is not
-- reached by changing one coordinate's boundary while fixing the other at 0.

def exFields : List Field :=
  [Field.intField 0 1, Field.intField 0 1]

def exTreeA : Tree :=
  Tree.leaf 0 []

def exTreeB : Tree :=
  Tree.intLe 0 0 (Tree.leaf 0 [])
    (Tree.intLe 1 0 (Tree.leaf 0 []) (Tree.leaf 1 []))

def zeroEnv : Nat → Int :=
  fun _ => 0

def exEnv10 : Nat → Int :=
  setAt zeroEnv 0 1

def exEnv01 : Nat → Int :=
  setAt zeroEnv 1 1

def exEnv11 : Nat → Int :=
  setAt (setAt zeroEnv 0 1) 1 1

def boundaryOnlyEnvs : List (Nat → Int) :=
  [zeroEnv, exEnv10, exEnv01]

def boundaryOnlyCheck : Bool :=
  allCheck exTreeA exTreeB boundaryOnlyEnvs

theorem getField_exFields_zero :
    getField exFields 0 = some (Field.intField 0 1) := rfl

theorem getField_exFields_one :
    getField exFields 1 = some (Field.intField 0 1) := rfl

theorem exFields_nonempty : FieldsNonempty exFields := by
  intro f hf
  rw [exFields] at hf
  rcases (List.mem_cons.mp hf) with hf | hf
  · rw [hf]
    simp only [Field.Nonempty]
    omega
  · rcases (List.mem_cons.mp hf) with hf | hf
    · rw [hf]
      simp only [Field.Nonempty]
      omega
    · cases hf

theorem exTreeA_wf : Tree.WF exFields exTreeA :=
  Tree.WF.leaf 0 []

theorem exTreeB_wf : Tree.WF exFields exTreeB := by
  unfold exTreeB
  apply Tree.WF.intLe 0 1
  · exact getField_exFields_zero
  · exact Tree.WF.leaf 0 []
  · apply Tree.WF.intLe 0 1
    · exact getField_exFields_one
    · exact Tree.WF.leaf 0 []
    · exact Tree.WF.leaf 1 []

theorem exEnv11_zero : exEnv11 0 = 1 := by
  simp [exEnv11, setAt]

theorem exEnv11_one : exEnv11 1 = 1 := by
  simp [exEnv11, setAt]

theorem exEnv11_valid : EnvValid exFields exEnv11 := by
  intro i f hf
  cases i with
  | zero =>
      rw [getField_exFields_zero] at hf
      have hft : Field.intField 0 1 = f := by injection hf
      rw [← hft]
      show 0 ≤ exEnv11 0 ∧ exEnv11 0 ≤ 1
      rw [exEnv11_zero]
      omega
  | succ i =>
      cases i with
      | zero =>
          rw [getField_exFields_one] at hf
          have hft : Field.intField 0 1 = f := by injection hf
          rw [← hft]
          show 0 ≤ exEnv11 1 ∧ exEnv11 1 ≤ 1
          rw [exEnv11_one]
          omega
      | succ j =>
          have hnone : getField exFields (Nat.succ (Nat.succ j)) = none := rfl
          rw [hnone] at hf
          cases hf

theorem exEnv11_changes_result :
    (Tree.eval exEnv11 exTreeA).result = 0 ∧
      (Tree.eval exEnv11 exTreeB).result = 1 := by
  decide

theorem exEnv11_counterexample :
    EnvValid exFields exEnv11 ∧
      ¬ Outcome.same (Tree.eval exEnv11 exTreeA) (Tree.eval exEnv11 exTreeB) := by
  refine ⟨exEnv11_valid, ?_⟩
  intro hs
  have hr : (Tree.eval exEnv11 exTreeA).result =
      (Tree.eval exEnv11 exTreeB).result := hs.1
  rcases exEnv11_changes_result with ⟨h0, h1⟩
  rw [h0, h1] at hr
  omega

theorem boundaryOnlyCheck_true : boundaryOnlyCheck = true := by
  decide

theorem example_full_check_false :
    check exFields exTreeA exTreeB = false := by
  decide

theorem example_not_pointwise :
    ¬ PointwiseSame exFields exTreeA exTreeB :=
  check_false_not_pointwise exFields exFields_nonempty
    exTreeA exTreeB exTreeA_wf exTreeB_wf example_full_check_false

theorem example_dimension_counts :
    dimensionGroupCounts exFields exTreeA exTreeB = [2, 2] := by
  decide

theorem example_total_combinations :
    totalCombinationCount exFields exTreeA exTreeB = 4 := by
  decide

theorem example_boundary_env_count :
    boundaryOnlyEnvs.length = 3 := rfl

theorem example_boundary_check_misses_difference :
    boundaryOnlyCheck = true ∧
      (check exFields exTreeA exTreeB = false ∧
        ¬ PointwiseSame exFields exTreeA exTreeB)
  := And.intro boundaryOnlyCheck_true
       (And.intro example_full_check_false example_not_pointwise)

end JointCells
