import Std

namespace TaggedRecovery

inductive Mode where
  | fill
  | fixed
  deriving DecidableEq, Repr

structure Row where
  tag : Nat
  target : Nat
  amount : Nat
  mode : Mode
  deriving DecidableEq, Repr

abbrev Limits := Nat → Nat

def setAt (f : Nat → Nat) (i v : Nat) : Nat → Nat :=
  fun j => if j = i then v else f j

@[simp] theorem setAt_same (f : Nat → Nat) (i v : Nat) :
    setAt f i v i = v := by
  simp [setAt]

@[simp] theorem setAt_ne (f : Nat → Nat) (i v j : Nat) (h : j ≠ i) :
    setAt f i v j = f j := by
  simp [setAt, h]

theorem setAt_idem (f : Nat → Nat) (i v w : Nat) :
    setAt (setAt f i v) i w = setAt f i w := by
  funext j
  by_cases h : j = i <;> simp [setAt, h]

theorem setAt_comm (f : Nat → Nat) (i j v w : Nat) (h : i ≠ j) :
    setAt (setAt f i v) j w = setAt (setAt f j w) i v := by
  funext k
  by_cases hki : k = i
  · subst k
    simp [setAt, h]
  · by_cases hkj : k = j
    · subst k
      simp [setAt, Ne.symm h]
    · simp [setAt, hki, hkj]

structure Acc where
  fills : Nat → Nat
  overflow : Nat
  fixed : Nat

def initAcc : Acc :=
  { fills := fun _ => 0, overflow := 0, fixed := 0 }

def fillUpdate (L t a : Nat) (s : Acc) : Acc :=
  let T := s.fills t
  let U := T + a
  { fills := setAt s.fills t U
    overflow := s.overflow + ((U - L) - (T - L))
    fixed := s.fixed }

def step (limits : Limits) (s : Acc) (r : Row) : Acc :=
  match r.mode with
  | Mode.fixed =>
      { fills := s.fills, overflow := s.overflow, fixed := s.fixed + r.amount }
  | Mode.fill =>
      fillUpdate (limits r.target) r.target r.amount s

def stepRows (limits : Limits) (s : Acc) : List Row → Acc
  | [] => s
  | r :: rs => stepRows limits (step limits s r) rs

theorem acc_ext (s t : Acc) (hf : s.fills = t.fills)
    (ho : s.overflow = t.overflow) (hx : s.fixed = t.fixed) : s = t := by
  cases s
  cases t
  simp_all

theorem nat_sub_telescope (x y z : Nat) (h1 : x ≤ y) (h2 : y ≤ z) :
    (y - x) + (z - y) = z - x := by
  omega

theorem overflow_fill_comm (L T A B : Nat) :
    ((T + A - L) - (T - L)) + ((T + A + B - L) - (T + A - L)) =
    ((T + B - L) - (T - L)) + ((T + B + A - L) - (T + B - L)) := by
  have h1 : T - L ≤ T + A - L := by omega
  have h2 : T + A - L ≤ T + A + B - L := by omega
  have h3 : T - L ≤ T + B - L := by omega
  have h4 : T + B - L ≤ T + B + A - L := by omega
  have e1 := nat_sub_telescope (T - L) (T + A - L) (T + A + B - L) h1 h2
  have e2 := nat_sub_telescope (T - L) (T + B - L) (T + B + A - L) h3 h4
  calc
    ((T + A - L) - (T - L)) + ((T + A + B - L) - (T + A - L))
        = (T + A + B - L) - (T - L) := e1
    _ = (T + B + A - L) - (T - L) := by
          have hc : T + A + B = T + B + A := by omega
          simp [hc]
    _ = ((T + B - L) - (T - L)) + ((T + B + A - L) - (T + B - L)) := e2.symm

theorem overflow_fill_comm_add (L T A B O : Nat) :
    (O + ((T + A - L) - (T - L))) + ((T + A + B - L) - (T + A - L)) =
    (O + ((T + B - L) - (T - L))) + ((T + B + A - L) - (T + B - L)) := by
  calc
    (O + ((T + A - L) - (T - L))) + ((T + A + B - L) - (T + A - L))
        = O + (((T + A - L) - (T - L)) + ((T + A + B - L) - (T + A - L))) :=
          Nat.add_assoc O _ _
    _ = O + (((T + B - L) - (T - L)) + ((T + B + A - L) - (T + B - L))) := by
          exact congrArg (fun z => O + z) (overflow_fill_comm L T A B)
    _ = (O + ((T + B - L) - (T - L))) + ((T + B + A - L) - (T + B - L)) :=
          (Nat.add_assoc O _ _).symm

theorem fillUpdate_comm_same (L t A B : Nat) (s : Acc) :
    fillUpdate L t B (fillUpdate L t A s) =
    fillUpdate L t A (fillUpdate L t B s) := by
  have hT : s.fills t + A + B = s.fills t + B + A := by omega
  apply acc_ext
  · simp only [fillUpdate, setAt_idem, setAt_same]
    exact congrArg (setAt s.fills t) hT
  · simp only [fillUpdate, setAt_same]
    exact overflow_fill_comm_add L (s.fills t) A B s.overflow
  · rfl

theorem fillUpdate_comm_ne (L1 t1 A L2 t2 B : Nat) (s : Acc) (ht : t1 ≠ t2) :
    fillUpdate L2 t2 B (fillUpdate L1 t1 A s) =
    fillUpdate L1 t1 A (fillUpdate L2 t2 B s) := by
  have ht' : t2 ≠ t1 := fun h => ht h.symm
  apply acc_ext
  · simp only [fillUpdate]
    rw [setAt_ne s.fills t1 (s.fills t1 + A) t2 ht',
        setAt_ne s.fills t2 (s.fills t2 + B) t1 ht]
    exact setAt_comm s.fills t1 t2 (s.fills t1 + A) (s.fills t2 + B) ht
  · simp only [fillUpdate]
    rw [setAt_ne s.fills t1 (s.fills t1 + A) t2 ht',
        setAt_ne s.fills t2 (s.fills t2 + B) t1 ht]
    omega
  · rfl

theorem step_comm (limits : Limits) (s : Acc) (a b : Row) :
    step limits (step limits s a) b = step limits (step limits s b) a := by
  cases hma : a.mode with
  | fixed =>
      cases hmb : b.mode with
      | fixed =>
          simp [step, hma, hmb, Nat.add_comm, Nat.add_left_comm]
      | fill =>
          simp [step, hma, hmb, fillUpdate]
  | fill =>
      cases hmb : b.mode with
      | fixed =>
          simp [step, hma, hmb, fillUpdate]
      | fill =>
          have hA : step limits s a = fillUpdate (limits a.target) a.target a.amount s := by
            simp [step, hma]
          have hB : step limits s b = fillUpdate (limits b.target) b.target b.amount s := by
            simp [step, hmb]
          have hAB : step limits (step limits s a) b =
              fillUpdate (limits b.target) b.target b.amount
                (fillUpdate (limits a.target) a.target a.amount s) := by
            rw [hA]
            simp [step, hmb]
          have hBA : step limits (step limits s b) a =
              fillUpdate (limits a.target) a.target a.amount
                (fillUpdate (limits b.target) b.target b.amount s) := by
            rw [hB]
            simp [step, hma]
          rw [hAB, hBA]
          by_cases ht : a.target = b.target
          · rw [ht]
            exact fillUpdate_comm_same (limits b.target) b.target a.amount b.amount s
          · exact fillUpdate_comm_ne (limits a.target) a.target a.amount
                (limits b.target) b.target b.amount s ht

theorem stepRows_move_front (limits : Limits) :
    ∀ (pre : List Row) (a : Row) (post : List Row) (s : Acc),
      stepRows limits s (pre ++ a :: post) =
      stepRows limits (step limits s a) (pre ++ post) := by
  intro pre
  induction pre with
  | nil =>
      intro a post s
      rfl
  | cons b bs ih =>
      intro a post s
      change stepRows limits (step limits s b) (bs ++ a :: post) =
             stepRows limits (step limits s a) (b :: (bs ++ post))
      rw [ih a post (step limits s b)]
      exact congrArg (fun st : Acc => stepRows limits st (bs ++ post))
                     (step_comm limits s b a)

def DistinctTags : List Row → Prop
  | [] => True
  | r :: rs => DistinctTags rs ∧ ∀ s ∈ rs, s.tag ≠ r.tag

theorem distinctTags_append_remove (pre : List Row) (a : Row) (post : List Row) :
    DistinctTags (pre ++ a :: post) →
    DistinctTags (pre ++ post) ∧ a ∉ pre ++ post := by
  induction pre with
  | nil =>
      intro h
      change DistinctTags (a :: post) at h
      have htail : DistinctTags post := h.1
      have hno : ∀ s ∈ post, s.tag ≠ a.tag := h.2
      constructor
      · exact htail
      · intro ha
        have hc := hno a ha
        exact hc rfl
  | cons b bs ih =>
      intro h
      change DistinctTags (b :: (bs ++ a :: post)) at h
      have htail : DistinctTags (bs ++ a :: post) := h.1
      have hb : ∀ s ∈ bs ++ a :: post, s.tag ≠ b.tag := h.2
      obtain ⟨hdist, hanot⟩ := ih htail
      constructor
      · constructor
        · exact hdist
        · intro s hs
          apply hb s
          change s ∈ bs ++ post at hs
          rw [List.mem_append] at hs ⊢
          cases hs with
          | inl hbs => exact Or.inl hbs
          | inr hp => exact Or.inr (by simp [hp])
      · intro ha
        change a ∈ b :: (bs ++ post) at ha
        rw [List.mem_cons] at ha
        cases ha with
        | inl haEq =>
            have haIn : a ∈ bs ++ a :: post := by simp
            have hc := hb a haIn
            exact hc (by rw [haEq])
        | inr hrest => exact hanot hrest

theorem mem_append_decomp (a : Row) (l : List Row) (h : a ∈ l) :
    ∃ pre post, l = pre ++ a :: post := by
  revert h
  induction l with
  | nil =>
      intro h
      simp at h
  | cons b bs ih =>
      intro h
      simp only [List.mem_cons] at h
      cases h with
      | inl hEq =>
          refine ⟨[], bs, ?_⟩
          simp [hEq]
      | inr htail =>
          obtain ⟨pre, post, heq⟩ := ih htail
          refine ⟨b :: pre, post, ?_⟩
          simp [heq]

theorem stepRows_congr_of_distinct_mem (limits : Limits) :
    ∀ (ds dt : List Row) (s : Acc),
      DistinctTags ds →
      DistinctTags dt →
      (∀ r, r ∈ ds ↔ r ∈ dt) →
      stepRows limits s ds = stepRows limits s dt := by
  intro ds
  induction ds with
  | nil =>
      intro dt s hds hdt hmem
      cases dt with
      | nil => rfl
      | cons b bs =>
          have hb : b ∈ ([] : List Row) := (hmem b).mpr (by simp)
          simp at hb
  | cons a as ih =>
      intro dt s hds hdt hmem
      have ha_dt : a ∈ dt := (hmem a).mp (by simp)
      obtain ⟨pre, post, hdtEq⟩ := mem_append_decomp a dt ha_dt
      have hdecomp : DistinctTags (pre ++ a :: post) := by
        rw [← hdtEq]
        exact hdt
      obtain ⟨hdistRem, haNotRem⟩ := distinctTags_append_remove pre a post hdecomp
      have hmem' : ∀ r, r ∈ as ↔ r ∈ pre ++ post := by
        intro r
        have hEqMem : r ∈ a :: as ↔ r ∈ pre ++ a :: post := by
          rw [hmem r, hdtEq]
        have haNotAs : a ∉ as := by
          intro haas
          exact hds.2 a haas rfl
        by_cases hra : r = a
        · subst r
          constructor
          · intro h
            exact False.elim (haNotAs h)
          · intro h
            exact False.elim (haNotRem h)
        · simp only [List.mem_cons, List.mem_append] at hEqMem
          simp [hra] at hEqMem
          simpa [List.mem_append] using hEqMem
      rw [hdtEq]
      change stepRows limits (step limits s a) as =
             stepRows limits s (pre ++ a :: post)
      rw [stepRows_move_front limits pre a post s]
      exact ih (pre ++ post) (step limits s a) hds.1 hdistRem hmem'

def rowFillAmount (id : Nat) (r : Row) : Nat :=
  match r.mode with
  | Mode.fixed => 0
  | Mode.fill => if r.target = id then r.amount else 0

def fillSum (id : Nat) : List Row → Nat
  | [] => 0
  | r :: rs => rowFillAmount id r + fillSum id rs

def rowFixedAmount (r : Row) : Nat :=
  match r.mode with
  | Mode.fixed => r.amount
  | Mode.fill => 0

def fixedSum : List Row → Nat
  | [] => 0
  | r :: rs => rowFixedAmount r + fixedSum rs

theorem stepRows_fills (limits : Limits) :
    ∀ (rows : List Row) (s : Acc) (id : Nat),
      (stepRows limits s rows).fills id = s.fills id + fillSum id rows := by
  intro rows
  induction rows with
  | nil =>
      intro s id
      simp [stepRows, fillSum]
  | cons r rs ih =>
      intro s id
      change (stepRows limits (step limits s r) rs).fills id =
             s.fills id + (rowFillAmount id r + fillSum id rs)
      rw [ih (step limits s r) id]
      have hstep : (step limits s r).fills id = s.fills id + rowFillAmount id r := by
        cases hm : r.mode with
        | fixed =>
            simp [step, hm, rowFillAmount]
        | fill =>
            by_cases ht : r.target = id
            · simp [step, hm, fillUpdate, rowFillAmount, setAt_same, ht]
            · have hne : id ≠ r.target := fun h => ht h.symm
              simp [step, hm, fillUpdate, rowFillAmount, setAt_ne, hne, ht]
      rw [hstep]
      omega

theorem stepRows_init_fills (limits : Limits) (rows : List Row) (id : Nat) :
    (stepRows limits initAcc rows).fills id = fillSum id rows := by
  have h := stepRows_fills limits rows initAcc id
  simpa [initAcc] using h

theorem stepRows_fixed (limits : Limits) :
    ∀ (rows : List Row) (s : Acc),
      (stepRows limits s rows).fixed = s.fixed + fixedSum rows := by
  intro rows
  induction rows with
  | nil =>
      intro s
      simp [stepRows, fixedSum]
  | cons r rs ih =>
      intro s
      change (stepRows limits (step limits s r) rs).fixed =
             s.fixed + (rowFixedAmount r + fixedSum rs)
      rw [ih (step limits s r)]
      have hstep : (step limits s r).fixed = s.fixed + rowFixedAmount r := by
        cases hm : r.mode with
        | fixed => simp [step, hm, rowFixedAmount]
        | fill => simp [step, hm, fillUpdate, rowFixedAmount]
      rw [hstep]
      omega

def Consistent (xs : List Row) : Prop :=
  ∀ r ∈ xs, ∀ s ∈ xs, r.tag = s.tag → r = s

def lookupRow (tag : Nat) : List Row → Option Row
  | [] => none
  | r :: rs => if r.tag = tag then some r else lookupRow tag rs

def insertChecked (seen : List Row) (r : Row) : Option (List Row) :=
  match lookupRow r.tag seen with
  | none => some (r :: seen)
  | some s => if s = r then some seen else none

def checkAux : List Row → List Row → Option (List Row)
  | [], seen => some seen
  | r :: rs, seen =>
      match insertChecked seen r with
      | none => none
      | some seen' => checkAux rs seen'

def check (xs : List Row) : Option (List Row) := checkAux xs []

theorem lookupRow_some_mem (tag : Nat) (l : List Row) (r : Row)
    (h : lookupRow tag l = some r) : r ∈ l ∧ r.tag = tag := by
  revert r
  induction l with
  | nil =>
      intro r h
      cases h
  | cons s ss ih =>
      intro r h
      unfold lookupRow at h
      split at h
      · rename_i htag
        cases h
        exact ⟨by simp, htag⟩
      · rename_i hne
        have hrec := ih r h
        exact ⟨by simp [hrec.1], hrec.2⟩

theorem lookupRow_none_iff (tag : Nat) (l : List Row) :
    lookupRow tag l = none ↔ ∀ r ∈ l, r.tag ≠ tag := by
  induction l with
  | nil =>
      constructor
      · intro h r hr
        simp at hr
      · intro h
        rfl
  | cons s ss ih =>
      by_cases h : s.tag = tag
      · have hlook : lookupRow tag (s :: ss) = some s := by
          simp [lookupRow, h]
        rw [hlook]
        constructor
        · intro hnone
          cases hnone
        · intro hall
          have hs : s.tag ≠ tag := hall s (by simp)
          exact False.elim (hs h)
      · have hlook : lookupRow tag (s :: ss) = lookupRow tag ss := by
          simp [lookupRow, h]
        rw [hlook, ih]
        constructor
        · intro hall r hr
          simp only [List.mem_cons] at hr
          cases hr with
          | inl hrEq =>
              subst r
              exact h
          | inr hmem => exact hall r hmem
        · intro hall r hr
          exact hall r (List.mem_cons_of_mem _ hr)

theorem consistent_tail (a : Row) (as : List Row) (h : Consistent (a :: as)) :
    Consistent as := by
  intro r hr s hs htag
  exact h r (by simp [hr]) s (by simp [hs]) htag

theorem consistent_cons_of_cross (a : Row) (seen : List Row)
    (hseen : Consistent seen)
    (hcross : ∀ s ∈ seen, a.tag = s.tag → a = s) :
    Consistent (a :: seen) := by
  intro r hr s hs htag
  simp only [List.mem_cons] at hr hs
  cases hr with
  | inl hrEq =>
      subst r
      cases hs with
      | inl hsEq =>
          subst s
          rfl
      | inr hsMem =>
          exact hcross s hsMem htag
  | inr hrMem =>
      cases hs with
      | inl hsEq =>
          subst s
          exact (hcross r hrMem htag.symm).symm
      | inr hsMem =>
          exact hseen r hrMem s hsMem htag

theorem checkAux_spec :
    ∀ (xs seen : List Row),
      Consistent xs →
      Consistent seen →
      DistinctTags seen →
      (∀ r ∈ xs, ∀ s ∈ seen, r.tag = s.tag → r = s) →
      ∃ out : List Row,
        checkAux xs seen = some out ∧
        Consistent out ∧
        DistinctTags out ∧
        (∀ r, r ∈ out ↔ r ∈ xs ∨ r ∈ seen) := by
  intro xs
  induction xs with
  | nil =>
      intro seen hxs hseen hdist hcross
      refine ⟨seen, rfl, hseen, hdist, ?_⟩
      intro r
      simp
  | cons a as ih =>
      intro seen hxs hseen hdist hcross
      have has : Consistent as := consistent_tail a as hxs
      have hcross_as : ∀ r ∈ as, ∀ s ∈ seen, r.tag = s.tag → r = s := by
        intro r hr s hs htag
        exact hcross r (by simp [hr]) s hs htag
      cases hlook : lookupRow a.tag seen with
      | none =>
          have hins : insertChecked seen a = some (a :: seen) := by
            simp [insertChecked, hlook]
          have hdist' : DistinctTags (a :: seen) := by
            constructor
            · exact hdist
            · intro s hs
              exact (lookupRow_none_iff a.tag seen).mp hlook s hs
          have hseen' : Consistent (a :: seen) := by
            exact consistent_cons_of_cross a seen hseen (by
              intro s hs htag
              exact hcross a (by simp) s hs htag)
          have hcross' : ∀ r ∈ as, ∀ s ∈ a :: seen, r.tag = s.tag → r = s := by
            intro r hr s hs htag
            simp only [List.mem_cons] at hs
            cases hs with
            | inl hsEq =>
                subst s
                exact hxs r (by simp [hr]) a (by simp) htag
            | inr hsMem =>
                exact hcross_as r hr s hsMem htag
          obtain ⟨out, houtEq, houtCons, houtDist, houtMem⟩ :=
            ih (a :: seen) has hseen' hdist' hcross'
          refine ⟨out, ?_, houtCons, houtDist, ?_⟩
          · change (match insertChecked seen a with
                       | none => none
                       | some seen' => checkAux as seen') = some out
            rw [hins]
            exact houtEq
          · intro r
            rw [houtMem r]
            simp only [List.mem_cons]
            grind
      | some s =>
          have hs_spec := lookupRow_some_mem a.tag seen s hlook
          have hsa : a = s := hcross a (by simp) s hs_spec.1 hs_spec.2.symm
          have hins : insertChecked seen a = some seen := by
            unfold insertChecked
            rw [hlook]
            simp [hsa]
          obtain ⟨out, houtEq, houtCons, houtDist, houtMem⟩ :=
            ih seen has hseen hdist hcross_as
          refine ⟨out, ?_, houtCons, houtDist, ?_⟩
          · change (match insertChecked seen a with
                       | none => none
                       | some seen' => checkAux as seen') = some out
            rw [hins]
            exact houtEq
          · intro r
            rw [houtMem r]
            have haSeen : a ∈ seen := by
              rw [hsa]
              exact hs_spec.1
            simp only [List.mem_cons]
            grind

theorem check_spec (xs : List Row) (hxs : Consistent xs) :
    ∃ out, check xs = some out ∧ Consistent out ∧ DistinctTags out ∧
      (∀ r, r ∈ out ↔ r ∈ xs) := by
  have hempty_cons : Consistent ([] : List Row) := by
    intro r hr s hs htag
    simp at hr
  have hempty_dist : DistinctTags ([] : List Row) := by
    simp [DistinctTags]
  have hcross_empty : ∀ r ∈ xs, ∀ s ∈ ([] : List Row), r.tag = s.tag → r = s := by
    intro r hr s hs
    simp at hs
  obtain ⟨out, hEq, hCons, hDist, hMem⟩ :=
    checkAux_spec xs [] hxs hempty_cons hempty_dist hcross_empty
  refine ⟨out, hEq, hCons, hDist, ?_⟩
  intro r
  have hr := hMem r
  simpa using hr

theorem check_rejects_same_tag_different_body (a b : Row)
    (htag : a.tag = b.tag) (hne : a ≠ b) :
    check (a :: b :: []) = none := by
  unfold check
  change (match insertChecked [] a with
          | none => none
          | some seen' => checkAux (b :: []) seen') = none
  have h1 : insertChecked [] a = some (a :: []) := by
    simp [insertChecked, lookupRow]
  rw [h1]
  change checkAux (b :: []) (a :: []) = none
  change (match insertChecked (a :: []) b with
          | none => none
          | some seen' => checkAux [] seen') = none
  have hlook : lookupRow b.tag (a :: []) = some a := by
    simp [lookupRow, htag]
  have h2 : insertChecked (a :: []) b = none := by
    simp [insertChecked, hlook, hne]
  rw [h2]

theorem consistent_of_perm {xs ys : List Row} (hperm : xs.Perm ys)
    (hcons : Consistent xs) : Consistent ys := by
  intro r hr s hs htag
  have hmemr : r ∈ xs ↔ r ∈ ys := hperm.mem_iff
  have hmems : s ∈ xs ↔ s ∈ ys := hperm.mem_iff
  exact hcons r (hmemr.mpr hr) s (hmems.mpr hs) htag

def run (limits : Limits) (xs : List Row) : Option Acc :=
  match check xs with
  | none => none
  | some rows => some (stepRows limits initAcc rows)

def deductedOf (limits : Limits) (s : Acc) (id : Nat) : Nat :=
  min (limits id) (s.fills id)

theorem runRows_deducted_eq_min_fillSum (limits : Limits) (ds : List Row) (id : Nat) :
    deductedOf limits (stepRows limits initAcc ds) id =
      min (limits id) (fillSum id ds) := by
  simp only [deductedOf]
  exact congrArg (fun x : Nat => min (limits id) x) (stepRows_init_fills limits ds id)

theorem run_deducted_eq_min_fillSum (limits : Limits) (xs : List Row) (s : Acc)
    (hrun : run limits xs = some s) :
    ∃ ds, check xs = some ds ∧
      ∀ id, deductedOf limits s id = min (limits id) (fillSum id ds) := by
  cases hc : check xs with
  | none =>
      unfold run at hrun
      rw [hc] at hrun
      change (none : Option Acc) = some s at hrun
      cases hrun
  | some ds =>
      refine ⟨ds, rfl, ?_⟩
      unfold run at hrun
      rw [hc] at hrun
      change some (stepRows limits initAcc ds) = some s at hrun
      injection hrun with hsEq
      intro id
      simp only [deductedOf]
      rw [← hsEq]
      exact congrArg (fun x : Nat => min (limits id) x)
        (stepRows_init_fills limits ds id)

theorem run_perm_invariant (limits : Limits) (xs ys : List Row)
    (hcons : Consistent xs) (hperm : xs.Perm ys) :
    run limits xs = run limits ys := by
  have hconsY : Consistent ys := consistent_of_perm hperm hcons
  obtain ⟨dx, hdxCheck, hdxCons, hdxDist, hdxMem⟩ := check_spec xs hcons
  obtain ⟨dy, hdyCheck, hdyCons, hdyDist, hdyMem⟩ := check_spec ys hconsY
  have hmemAll : ∀ r, r ∈ dx ↔ r ∈ dy := by
    intro r
    have hX : r ∈ dx ↔ r ∈ xs := hdxMem r
    have hY : r ∈ dy ↔ r ∈ ys := hdyMem r
    have hP : r ∈ xs ↔ r ∈ ys := hperm.mem_iff
    exact hX.trans (hP.trans hY.symm)
  have hstep : stepRows limits initAcc dx = stepRows limits initAcc dy :=
    stepRows_congr_of_distinct_mem limits dx dy initAcc hdxDist hdyDist hmemAll
  have hrunX : run limits xs = some (stepRows limits initAcc dx) := by
    simp [run, hdxCheck]
  have hrunY : run limits ys = some (stepRows limits initAcc dy) := by
    simp [run, hdyCheck]
  rw [hrunX, hrunY]
  exact congrArg some hstep

theorem outputs_perm_invariant (limits : Limits) (xs ys : List Row) (sx sy : Acc)
    (hcons : Consistent xs) (hperm : xs.Perm ys)
    (hx : run limits xs = some sx) (hy : run limits ys = some sy) :
    (∀ id, deductedOf limits sx id = deductedOf limits sy id) ∧
    sx.overflow = sy.overflow ∧
    sx.fixed = sy.fixed := by
  have hrun := run_perm_invariant limits xs ys hcons hperm
  rw [hx, hy] at hrun
  injection hrun with hsEq
  subst sy
  exact ⟨fun _ => rfl, rfl, rfl⟩

def demoFixedA : Row :=
  { tag := 1, target := 10, amount := 5, mode := Mode.fixed }

def demoFixedB : Row :=
  { tag := 2, target := 10, amount := 5, mode := Mode.fixed }

def demoFillDup : Row :=
  { tag := 3, target := 7, amount := 6, mode := Mode.fill }

def demoFillConflict : Row :=
  { tag := 3, target := 7, amount := 7, mode := Mode.fill }

def demoLimits : Limits := fun _ => 4

theorem same_amount_different_tag_example :
    (match run demoLimits [demoFixedA, demoFixedB] with
     | some s => s.fixed
     | none => 0) = 10 := by
  decide

theorem duplicate_same_tag_example :
    check [demoFillDup, demoFillDup] = some [demoFillDup] ∧
    (match run demoLimits [demoFillDup, demoFillDup] with
     | some s => s.overflow
     | none => 0) = 2 := by
  constructor
  · decide
  · decide

theorem same_tag_different_body_rejected_example :
    check [demoFillDup, demoFillConflict] = none := by
  decide

end TaggedRecovery
