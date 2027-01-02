import Std

namespace SuspensionClockUnion

def mn (a b : Nat) : Nat :=
  if a ≤ b then a else b

def mx (a b : Nat) : Nat :=
  if a ≤ b then b else a

theorem mn_le_left (a b : Nat) : mn a b ≤ a := by
  unfold mn
  by_cases h : a ≤ b <;> simp [h] <;> omega

theorem mn_le_right (a b : Nat) : mn a b ≤ b := by
  unfold mn
  by_cases h : a ≤ b <;> simp [h] <;> omega

theorem le_mn {c a b : Nat} (ha : c ≤ a) (hb : c ≤ b) : c ≤ mn a b := by
  unfold mn
  by_cases h : a ≤ b <;> simp [h] <;> omega

theorem le_mx_left (a b : Nat) : a ≤ mx a b := by
  unfold mx
  by_cases h : a ≤ b <;> simp [h] <;> omega

theorem le_mx_right (a b : Nat) : b ≤ mx a b := by
  unfold mx
  by_cases h : a ≤ b <;> simp [h] <;> omega

theorem mx_le {c a b : Nat} (ha : a ≤ c) (hb : b ≤ c) : mx a b ≤ c := by
  unfold mx
  by_cases h : a ≤ b <;> simp [h] <;> omega

theorem mx_le_iff (a b d : Nat) (ha : a ≤ d) : (mx a b ≤ d ↔ b ≤ d) := by
  unfold mx
  by_cases h : a ≤ b
  · rw [if_pos h]
  · rw [if_neg h]
    constructor
    · intro hd
      omega
    · intro hd
      omega

theorem lt_mn_iff (a b d : Nat) (ha : d < a) : (d < mn a b ↔ d < b) := by
  unfold mn
  by_cases h : a ≤ b
  · rw [if_pos h]
    constructor
    · intro hd
      omega
    · intro hd
      omega
  · rw [if_neg h]

structure Interval where
  start : Nat
  stop : Nat

structure Suspension where
  matter : Nat
  procedure : Nat
  start : Nat
  stop : Nat

abbrev clip (ws we : Nat) (s : Suspension) : Interval :=
  { start := mx ws s.start, stop := mn we s.stop }

abbrev asInterval (s : Suspension) : Interval :=
  { start := s.start, stop := s.stop }

def clipAll (ws we : Nat) : List Suspension → List Interval
  | [] => []
  | s :: rest => clip ws we s :: clipAll ws we rest

theorem clipAll_nil (ws we : Nat) : clipAll ws we [] = [] := rfl

theorem clipAll_cons (ws we : Nat) (s : Suspension) (rest : List Suspension) :
    clipAll ws we (s :: rest) = clip ws we s :: clipAll ws we rest := rfl

def rawAll : List Suspension → List Interval
  | [] => []
  | s :: rest => asInterval s :: rawAll rest

theorem rawAll_nil : rawAll [] = [] := rfl

theorem rawAll_cons (s : Suspension) (rest : List Suspension) :
    rawAll (s :: rest) = asInterval s :: rawAll rest := rfl

def selectApproved (approves : Nat → Nat → Bool) : List Suspension → List Suspension
  | [] => []
  | s :: rest =>
      if approves s.matter s.procedure = true then
        s :: selectApproved approves rest
      else
        selectApproved approves rest

theorem selectApproved_nil (approves : Nat → Nat → Bool) :
    selectApproved approves [] = [] := rfl

theorem selectApproved_cons (approves : Nat → Nat → Bool)
    (s : Suspension) (rest : List Suspension) :
    selectApproved approves (s :: rest) =
      if approves s.matter s.procedure = true then
        s :: selectApproved approves rest
      else
        selectApproved approves rest := rfl

def inIntervalBool (iv : Interval) (d : Nat) : Bool :=
  if iv.start ≤ d ∧ d < iv.stop then true else false

def coveredBool : List Interval → Nat → Bool
  | [], _ => false
  | iv :: rest, d => inIntervalBool iv d || coveredBool rest d

theorem coveredBool_nil (d : Nat) : coveredBool [] d = false := rfl

theorem coveredBool_cons (iv : Interval) (rest : List Interval) (d : Nat) :
    coveredBool (iv :: rest) d = (inIntervalBool iv d || coveredBool rest d) := rfl

theorem bool_or_eq_true_iff (a b : Bool) :
    (a || b) = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> simp

theorem bool_eq_of_iff_true {a b : Bool} (h : (a = true) ↔ (b = true)) : a = b := by
  cases a <;> cases b <;> simp_all

theorem bool_or_swap (a b c : Bool) :
    (a || (b || c)) = (b || (a || c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bool_or_assoc' (a b c : Bool) :
    ((a || b) || c) = (a || (b || c)) := by
  cases a <;> cases b <;> cases c <;> rfl

def bnot : Bool → Bool
  | true => false
  | false => true

theorem inIntervalBool_true_bounds {iv : Interval} {d : Nat}
    (h : inIntervalBool iv d = true) :
    iv.start ≤ d ∧ d < iv.stop := by
  unfold inIntervalBool at h
  by_cases hc : iv.start ≤ d ∧ d < iv.stop
  · exact hc
  · rw [if_neg hc] at h
    cases h

theorem inIntervalBool_true_of_mem (iv : Interval) (d : Nat)
    (h1 : iv.start ≤ d) (h2 : d < iv.stop) :
    inIntervalBool iv d = true := by
  unfold inIntervalBool
  rw [if_pos ⟨h1, h2⟩]

theorem inIntervalBool_false_of_lt_start (iv : Interval) (d : Nat)
    (h : d < iv.start) :
    inIntervalBool iv d = false := by
  unfold inIntervalBool
  have hc : ¬ (iv.start ≤ d ∧ d < iv.stop) := by omega
  rw [if_neg hc]

theorem inIntervalBool_false_of_le_stop (iv : Interval) (d : Nat)
    (h : iv.stop ≤ d) :
    inIntervalBool iv d = false := by
  unfold inIntervalBool
  have hc : ¬ (iv.start ≤ d ∧ d < iv.stop) := by omega
  rw [if_neg hc]

theorem inIntervalBool_mono {big small : Interval} {d : Nat}
    (hsub : big.start ≤ small.start ∧ small.stop ≤ big.stop)
    (h : inIntervalBool small d = true) :
    inIntervalBool big d = true := by
  have hb := inIntervalBool_true_bounds h
  apply inIntervalBool_true_of_mem
  · omega
  · omega

theorem inIntervalBool_eq_of_iff {a b : Interval} {d : Nat}
    (h : (a.start ≤ d ∧ d < a.stop) ↔ (b.start ≤ d ∧ d < b.stop)) :
    inIntervalBool a d = inIntervalBool b d := by
  unfold inIntervalBool
  by_cases hc : a.start ≤ d ∧ d < a.stop
  · have hc2 : b.start ≤ d ∧ d < b.stop := h.mp hc
    rw [if_pos hc, if_pos hc2]
  · have hc2 : ¬ (b.start ≤ d ∧ d < b.stop) := by
      intro h2
      exact hc (h.mpr h2)
    rw [if_neg hc, if_neg hc2]

theorem coveredBool_false_of_all_start_gt :
    ∀ (xs : List Interval) (d : Nat),
      (∀ iv, iv ∈ xs → d < iv.start) →
      coveredBool xs d = false := by
  intro xs d
  induction xs with
  | nil =>
      intro h
      rfl
  | cons a rest ih =>
      intro h
      rw [coveredBool_cons]
      have ha : inIntervalBool a d = false :=
        inIntervalBool_false_of_lt_start a d (h a (by simp))
      have hrest : coveredBool rest d = false := by
        apply ih
        intro iv hmem
        exact h iv (by simp [hmem])
      rw [ha, hrest] <;> rfl

def keepNonempty : List Interval → List Interval
  | [] => []
  | iv :: rest =>
      if iv.start < iv.stop then
        iv :: keepNonempty rest
      else
        keepNonempty rest

theorem keepNonempty_nil : keepNonempty [] = [] := rfl

theorem keepNonempty_cons (iv : Interval) (rest : List Interval) :
    keepNonempty (iv :: rest) =
      if iv.start < iv.stop then iv :: keepNonempty rest else keepNonempty rest := rfl

theorem coveredBool_keepNonempty (xs : List Interval) (d : Nat) :
    coveredBool (keepNonempty xs) d = coveredBool xs d := by
  induction xs with
  | nil => rfl
  | cons iv rest ih =>
      rw [keepNonempty_cons]
      by_cases h : iv.start < iv.stop
      · rw [if_pos h]
        simp only [coveredBool_cons]
        rw [ih]
      · rw [if_neg h]
        have hc : ¬ (iv.start ≤ d ∧ d < iv.stop) := by omega
        have hin : inIntervalBool iv d = false := by
          unfold inIntervalBool
          rw [if_neg hc]
        rw [ih]
        simp only [coveredBool_cons]
        rw [hin] <;> rfl

abbrev mergeIv (x y : Interval) : Interval :=
  { start := mn x.start y.start, stop := mx x.stop y.stop }

theorem mergeIv_strict_left (x y : Interval) (hx : x.start < x.stop) :
    (mergeIv x y).start < (mergeIv x y).stop := by
  change mn x.start y.start < mx x.stop y.stop
  exact Nat.lt_of_le_of_lt (mn_le_left x.start y.start)
    (Nat.lt_of_lt_of_le hx (le_mx_left x.stop y.stop))

def insertMerged (iv : Interval) : List Interval → List Interval
  | [] => [iv]
  | a :: rest =>
      if iv.stop < a.start then
        iv :: a :: rest
      else if a.stop < iv.start then
        a :: insertMerged iv rest
      else
        insertMerged (mergeIv iv a) rest

theorem insertMerged_nil (iv : Interval) : insertMerged iv [] = [iv] := rfl

theorem insertMerged_cons (iv : Interval) (a : Interval) (rest : List Interval) :
    insertMerged iv (a :: rest) =
      if iv.stop < a.start then
        iv :: a :: rest
      else if a.stop < iv.start then
        a :: insertMerged iv rest
      else
        insertMerged (mergeIv iv a) rest := rfl

def normalize : List Interval → List Interval
  | [] => []
  | iv :: rest => insertMerged iv (normalize rest)

theorem normalize_nil : normalize [] = [] := rfl

theorem normalize_cons (iv : Interval) (rest : List Interval) :
    normalize (iv :: rest) = insertMerged iv (normalize rest) := rfl

def intervalLen (iv : Interval) : Nat := iv.stop - iv.start

def totalLen : List Interval → Nat
  | [] => 0
  | iv :: rest => intervalLen iv + totalLen rest

theorem totalLen_nil : totalLen [] = 0 := rfl

theorem totalLen_cons (iv : Interval) (rest : List Interval) :
    totalLen (iv :: rest) = intervalLen iv + totalLen rest := rfl

def AllStrict : List Interval → Prop
  | [] => True
  | iv :: rest => iv.start < iv.stop ∧ AllStrict rest

def Ordered : List Interval → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.stop ≤ b.start ∧ Ordered (b :: rest)

abbrev LowerBound (lo : Nat) (xs : List Interval) : Prop :=
  ∀ iv, iv ∈ xs → lo ≤ iv.start

theorem allStrict_keepNonempty : ∀ (xs : List Interval), AllStrict (keepNonempty xs) := by
  intro xs
  induction xs with
  | nil => exact True.intro
  | cons iv rest ih =>
      rw [keepNonempty_cons]
      by_cases h : iv.start < iv.stop
      · rw [if_pos h]
        exact ⟨h, ih⟩
      · rw [if_neg h]
        exact ih

theorem ordered_tail (a : Interval) (rest : List Interval)
    (h : Ordered (a :: rest)) : Ordered rest := by
  cases rest with
  | nil => exact True.intro
  | cons b more => exact h.2

theorem ordered_cons_of_lowerBound (a : Interval) (res : List Interval)
    (hord : Ordered res) (hlb : LowerBound a.stop res) :
    Ordered (a :: res) := by
  cases res with
  | nil => exact True.intro
  | cons b bs =>
      exact ⟨hlb b (by simp), hord⟩

theorem allStrict_insertMerged :
    ∀ (iv : Interval) (xs : List Interval),
      iv.start < iv.stop → AllStrict xs → AllStrict (insertMerged iv xs) := by
  intro iv xs
  induction xs generalizing iv with
  | nil =>
      intro hiv hxs
      rw [insertMerged_nil]
      exact ⟨hiv, True.intro⟩
  | cons a rest ih =>
      intro hiv hxs
      have ha : a.start < a.stop := hxs.1
      have hrest : AllStrict rest := hxs.2
      rw [insertMerged_cons]
      by_cases h1 : iv.stop < a.start
      · rw [if_pos h1]
        exact ⟨hiv, hxs⟩
      · rw [if_neg h1]
        by_cases h2 : a.stop < iv.start
        · rw [if_pos h2]
          exact ⟨ha, ih iv hiv hrest⟩
        · rw [if_neg h2]
          exact ih (mergeIv iv a) (mergeIv_strict_left iv a hiv) hrest

theorem lowerBound_of_ordered_tail :
    ∀ (a : Interval) (rest : List Interval),
      AllStrict (a :: rest) → Ordered (a :: rest) → LowerBound a.stop rest := by
  intro a rest
  induction rest generalizing a with
  | nil =>
      intro hs ho x hx
      cases hx
  | cons b more ih =>
      intro hs ho x hx
      simp only [List.mem_cons] at hx
      rcases hx with hxb | hxmore
      · rw [hxb]
        exact ho.1
      · have hbLower : LowerBound b.stop more := ih b hs.2 ho.2
        have h1 : a.stop ≤ b.start := ho.1
        have h2 : b.start < b.stop := hs.2.1
        have h3 : b.stop ≤ x.start := hbLower x hxmore
        omega

theorem lowerBound_insertMerged :
    ∀ (lo : Nat) (xs : List Interval) (iv : Interval),
      lo ≤ iv.start → LowerBound lo xs → LowerBound lo (insertMerged iv xs) := by
  intro lo xs
  induction xs with
  | nil =>
      intro iv hiv hxs x hx
      rw [insertMerged_nil] at hx
      simp only [List.mem_cons] at hx
      rcases hx with hxEq | hxNil
      · rw [hxEq]
        exact hiv
      · cases hxNil
  | cons a rest ih =>
      intro iv hiv hxs x hx
      have hlo_a : lo ≤ a.start := hxs a (by simp)
      have hlo_rest : LowerBound lo rest := by
        intro y hy
        exact hxs y (by simp [hy])
      rw [insertMerged_cons] at hx
      by_cases h1 : iv.stop < a.start
      · rw [if_pos h1] at hx
        simp only [List.mem_cons] at hx
        rcases hx with hxEq | hxTail
        · rw [hxEq]
          exact hiv
        · rcases hxTail with hxEqA | hxRest
          · rw [hxEqA]
            exact hlo_a
          · exact hlo_rest x hxRest
      · rw [if_neg h1] at hx
        by_cases h2 : a.stop < iv.start
        · rw [if_pos h2] at hx
          simp only [List.mem_cons] at hx
          rcases hx with hxEq | hxTail
          · rw [hxEq]
            exact hlo_a
          · exact ih iv hiv hlo_rest x hxTail
        · rw [if_neg h2] at hx
          have hmerged : lo ≤ (mergeIv iv a).start := by
            change lo ≤ mn iv.start a.start
            exact le_mn hiv hlo_a
          exact ih (mergeIv iv a) hmerged hlo_rest x hx

theorem ordered_insertMerged :
    ∀ (iv : Interval) (xs : List Interval),
      iv.start < iv.stop → AllStrict xs → Ordered xs → Ordered (insertMerged iv xs) := by
  intro iv xs
  induction xs generalizing iv with
  | nil =>
      intro hiv hstrict hord
      rw [insertMerged_nil]
      exact True.intro
  | cons a rest ih =>
      intro hiv hstrict hord
      have hrestS : AllStrict rest := hstrict.2
      have hrestO : Ordered rest := ordered_tail a rest hord
      rw [insertMerged_cons]
      by_cases h1 : iv.stop < a.start
      · rw [if_pos h1]
        exact ⟨by omega, hord⟩
      · rw [if_neg h1]
        by_cases h2 : a.stop < iv.start
        · rw [if_pos h2]
          have hresOrd : Ordered (insertMerged iv rest) := ih iv hiv hrestS hrestO
          have hlbRest : LowerBound a.stop rest :=
            lowerBound_of_ordered_tail a rest hstrict hord
          have hlbRes : LowerBound a.stop (insertMerged iv rest) :=
            lowerBound_insertMerged a.stop rest iv (by omega) hlbRest
          exact ordered_cons_of_lowerBound a (insertMerged iv rest) hresOrd hlbRes
        · rw [if_neg h2]
          exact ih (mergeIv iv a) (mergeIv_strict_left iv a hiv) hrestS hrestO

theorem allStrict_normalize :
    ∀ (xs : List Interval), AllStrict xs → AllStrict (normalize xs) := by
  intro xs
  induction xs with
  | nil =>
      intro h
      rw [normalize_nil]
      exact True.intro
  | cons iv rest ih =>
      intro h
      rw [normalize_cons]
      exact allStrict_insertMerged iv (normalize rest) h.1 (ih h.2)

theorem ordered_normalize :
    ∀ (xs : List Interval), AllStrict xs → Ordered (normalize xs) := by
  intro xs
  induction xs with
  | nil =>
      intro h
      rw [normalize_nil]
      exact True.intro
  | cons iv rest ih =>
      intro h
      rw [normalize_cons]
      exact ordered_insertMerged iv (normalize rest) h.1
        (allStrict_normalize rest h.2) (ih h.2)

theorem mem_mergeIv_iff (x y : Interval) (d : Nat)
    (hx : x.start < x.stop) (hy : y.start < y.stop)
    (h1 : y.start ≤ x.stop) (h2 : x.start ≤ y.stop) :
    ((mergeIv x y).start ≤ d ∧ d < (mergeIv x y).stop) ↔
      (x.start ≤ d ∧ d < x.stop) ∨ (y.start ≤ d ∧ d < y.stop) := by
  let _ := hx
  let _ := hy
  change (mn x.start y.start ≤ d ∧ d < mx x.stop y.stop) ↔
    (x.start ≤ d ∧ d < x.stop) ∨ (y.start ≤ d ∧ d < y.stop)
  unfold mn mx
  by_cases hs : x.start ≤ y.start <;> by_cases he : x.stop ≤ y.stop <;> simp [hs, he] <;> omega

theorem inIntervalBool_merge (x y : Interval) (d : Nat)
    (hx : x.start < x.stop) (hy : y.start < y.stop)
    (h1 : y.start ≤ x.stop) (h2 : x.start ≤ y.stop) :
    inIntervalBool (mergeIv x y) d =
      (inIntervalBool x d || inIntervalBool y d) := by
  have hmem := mem_mergeIv_iff x y d hx hy h1 h2
  by_cases hxmem : x.start ≤ d ∧ d < x.stop
  · have hmm : (mergeIv x y).start ≤ d ∧ d < (mergeIv x y).stop := hmem.mpr (Or.inl hxmem)
    unfold inIntervalBool
    rw [if_pos hmm, if_pos hxmem] <;> rfl
  · by_cases hymem : y.start ≤ d ∧ d < y.stop
    · have hmm : (mergeIv x y).start ≤ d ∧ d < (mergeIv x y).stop := hmem.mpr (Or.inr hymem)
      unfold inIntervalBool
      rw [if_pos hmm, if_neg hxmem, if_pos hymem] <;> rfl
    · have hmm : ¬ ((mergeIv x y).start ≤ d ∧ d < (mergeIv x y).stop) := by
        intro h
        rcases hmem.mp h with h' | h'
        · exact hxmem h'
        · exact hymem h'
      unfold inIntervalBool
      rw [if_neg hmm, if_neg hxmem, if_neg hymem] <;> rfl

theorem coveredBool_insertMerged :
    ∀ (iv : Interval) (xs : List Interval) (d : Nat),
      iv.start < iv.stop → AllStrict xs →
      coveredBool (insertMerged iv xs) d =
        (inIntervalBool iv d || coveredBool xs d) := by
  intro iv xs d
  induction xs generalizing iv with
  | nil =>
      intro hiv hxs
      rfl
  | cons a rest ih =>
      intro hiv hxs
      have ha : a.start < a.stop := hxs.1
      have hrest : AllStrict rest := hxs.2
      rw [insertMerged_cons]
      by_cases h1 : iv.stop < a.start
      · rw [if_pos h1]
        simp [coveredBool_cons]
      · rw [if_neg h1]
        by_cases h2 : a.stop < iv.start
        · rw [if_pos h2]
          simp only [coveredBool_cons]
          rw [ih iv hiv hrest]
          exact bool_or_swap (inIntervalBool a d) (inIntervalBool iv d) (coveredBool rest d)
        · rw [if_neg h2]
          have hAstart : a.start ≤ iv.stop := by omega
          have hIstart : iv.start ≤ a.stop := by omega
          rw [ih (mergeIv iv a) (mergeIv_strict_left iv a hiv) hrest]
          rw [coveredBool_cons]
          rw [inIntervalBool_merge iv a d hiv ha hAstart hIstart]
          exact bool_or_assoc' (inIntervalBool iv d) (inIntervalBool a d) (coveredBool rest d)

theorem coveredBool_normalize :
    ∀ (xs : List Interval) (d : Nat),
      AllStrict xs → coveredBool (normalize xs) d = coveredBool xs d := by
  intro xs d
  induction xs with
  | nil =>
      intro h
      rfl
  | cons iv rest ih =>
      intro h
      rw [normalize_cons]
      rw [coveredBool_insertMerged iv (normalize rest) d h.1
        (allStrict_normalize rest h.2)]
      rw [ih h.2]
      rw [coveredBool_cons]

def countDays (p : Nat → Bool) (start : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (if p start = true then 1 else 0) + countDays p (start + 1) n

theorem countDays_zero (p : Nat → Bool) (start : Nat) :
    countDays p start 0 = 0 := rfl

theorem countDays_succ (p : Nat → Bool) (start n : Nat) :
    countDays p start (n + 1) =
      (if p start = true then 1 else 0) + countDays p (start + 1) n := rfl

theorem countDays_all_true (p : Nat → Bool) :
    ∀ (start fuel : Nat),
      (∀ i, i < fuel → p (start + i) = true) →
      countDays p start fuel = fuel := by
  intro start fuel
  induction fuel generalizing start with
  | zero =>
      intro h
      rw [countDays_zero]
  | succ n ih =>
      intro h
      rw [countDays_succ]
      have h0 : p start = true := by
        have hh := h 0 (by omega)
        simpa using hh
      have htail : ∀ i, i < n → p ((start + 1) + i) = true := by
        intro i hi
        have hh := h (i + 1) (by omega)
        have harg : start + (i + 1) = (start + 1) + i := by omega
        rw [harg] at hh
        exact hh
      rw [if_pos h0]
      rw [ih (start + 1) htail]
      omega

theorem countDays_all_false (p : Nat → Bool) :
    ∀ (start fuel : Nat),
      (∀ i, i < fuel → p (start + i) = false) →
      countDays p start fuel = 0 := by
  intro start fuel
  induction fuel generalizing start with
  | zero =>
      intro h
      rw [countDays_zero]
  | succ n ih =>
      intro h
      rw [countDays_succ]
      have h0 : p start = false := by
        have hh := h 0 (by omega)
        simpa using hh
      have hnot : ¬ (p start = true) := by
        intro ht
        rw [h0] at ht
        cases ht
      have htail : ∀ i, i < n → p ((start + 1) + i) = false := by
        intro i hi
        have hh := h (i + 1) (by omega)
        have harg : start + (i + 1) = (start + 1) + i := by omega
        rw [harg] at hh
        exact hh
      rw [if_neg hnot]
      rw [ih (start + 1) htail]

theorem countDays_add (p : Nat → Bool) :
    ∀ (a b start : Nat),
      countDays p start (a + b) =
        countDays p start a + countDays p (start + a) b := by
  intro a
  induction a with
  | zero =>
      intro b start
      simp [countDays_zero]
  | succ a ih =>
      intro b start
      have hfuel : (a + 1) + b = (a + b) + 1 := by omega
      rw [hfuel]
      simp only [countDays_succ]
      rw [ih b (start + 1)]
      rw [← Nat.add_assoc]
      have harg : (start + 1) + a = start + (a + 1) := by omega
      rw [harg]

theorem countDays_congr (p q : Nat → Bool) :
    ∀ (start fuel : Nat),
      (∀ i, i < fuel → p (start + i) = q (start + i)) →
      countDays p start fuel = countDays q start fuel := by
  intro start fuel
  induction fuel generalizing start with
  | zero =>
      intro h
      simp [countDays_zero]
  | succ n ih =>
      intro h
      simp only [countDays_succ]
      have h0 : p start = q start := by
        have hh := h 0 (by omega)
        simpa using hh
      have htail : ∀ i, i < n → p ((start + 1) + i) = q ((start + 1) + i) := by
        intro i hi
        have hh := h (i + 1) (by omega)
        have harg : start + (i + 1) = (start + 1) + i := by omega
        rw [harg] at hh
        exact hh
      rw [h0]
      rw [ih (start + 1) htail]

theorem countDays_complement (p : Nat → Bool) :
    ∀ (start fuel : Nat),
      countDays (fun d => bnot (p d)) start fuel + countDays p start fuel = fuel := by
  intro start fuel
  induction fuel generalizing start with
  | zero =>
      simp [countDays_zero]
  | succ n ih =>
      simp only [countDays_succ]
      have hrec := ih (start + 1)
      cases p start <;> simp [bnot] at hrec ⊢ <;> omega

theorem countDays_coveredBool_ordered :
    ∀ (xs : List Interval) (ws we : Nat),
      AllStrict xs → Ordered xs →
      (∀ iv, iv ∈ xs → ws ≤ iv.start) →
      (∀ iv, iv ∈ xs → iv.stop ≤ we) →
      countDays (coveredBool xs) ws (we - ws) = totalLen xs := by
  intro xs
  induction xs with
  | nil =>
      intro ws we hstrict hord hlo hhi
      have hzero : countDays (coveredBool []) ws (we - ws) = 0 := by
        apply countDays_all_false
        intro i hi
        rfl
      exact Eq.trans hzero totalLen_nil.symm
  | cons a rest ih =>
      intro ws we hstrict hord hlo hhi
      have ha : a.start < a.stop := hstrict.1
      have hrestS : AllStrict rest := hstrict.2
      have hrestO : Ordered rest := ordered_tail a rest hord
      have hlo_a : ws ≤ a.start := hlo a (by simp)
      have hhi_a : a.stop ≤ we := hhi a (by simp)
      have hhi_rest : ∀ iv, iv ∈ rest → iv.stop ≤ we := by
        intro iv hmem
        exact hhi iv (by simp [hmem])
      have hlbRest : LowerBound a.stop rest :=
        lowerBound_of_ordered_tail a rest hstrict hord
      have hsplit : we - ws = (a.start - ws) + (a.stop - a.start) + (we - a.stop) := by omega
      rw [hsplit]
      rw [countDays_add (coveredBool (a :: rest))
        ((a.start - ws) + (a.stop - a.start)) (we - a.stop) ws]
      rw [countDays_add (coveredBool (a :: rest))
        (a.start - ws) (a.stop - a.start) ws]
      have hstart1 : ws + (a.start - ws) = a.start := by omega
      have hstart2 : ws + ((a.start - ws) + (a.stop - a.start)) = a.stop := by omega
      have hc1 : countDays (coveredBool (a :: rest)) (ws + (a.start - ws))
            (a.stop - a.start) =
          countDays (coveredBool (a :: rest)) a.start (a.stop - a.start) := by
        rw [hstart1]
      have hc2 : countDays (coveredBool (a :: rest))
            (ws + ((a.start - ws) + (a.stop - a.start))) (we - a.stop) =
          countDays (coveredBool (a :: rest)) a.stop (we - a.stop) := by
        rw [hstart2]
      rw [hc1, hc2]
      have hzero : countDays (coveredBool (a :: rest)) ws (a.start - ws) = 0 := by
        apply countDays_all_false
        intro i hi
        have hd_lt : ws + i < a.start := by omega
        have hall : ∀ iv, iv ∈ (a :: rest) → ws + i < iv.start := by
          intro iv hmem
          simp only [List.mem_cons] at hmem
          rcases hmem with hEq | hRest
          · rw [hEq]
            exact hd_lt
          · have hle : a.stop ≤ iv.start := hlbRest iv hRest
            omega
        exact coveredBool_false_of_all_start_gt (a :: rest) (ws + i) hall
      have hmid : countDays (coveredBool (a :: rest)) a.start (a.stop - a.start) =
          a.stop - a.start := by
        apply countDays_all_true
        intro i hi
        have h1 : a.start ≤ a.start + i := by omega
        have h2 : a.start + i < a.stop := by omega
        have hin : inIntervalBool a (a.start + i) = true :=
          inIntervalBool_true_of_mem a (a.start + i) h1 h2
        rw [coveredBool_cons, hin] <;> rfl
      have hpost1 : countDays (coveredBool (a :: rest)) a.stop (we - a.stop) =
          countDays (coveredBool rest) a.stop (we - a.stop) := by
        apply countDays_congr
        intro i hi
        change coveredBool (a :: rest) (a.stop + i) = coveredBool rest (a.stop + i)
        have hin : inIntervalBool a (a.stop + i) = false :=
          inIntervalBool_false_of_le_stop a (a.stop + i) (by omega)
        rw [coveredBool_cons, hin] <;> rfl
      have hpost2 : countDays (coveredBool rest) a.stop (we - a.stop) = totalLen rest :=
        ih a.stop we hrestS hrestO hlbRest hhi_rest
      have hpost : countDays (coveredBool (a :: rest)) a.stop (we - a.stop) =
          totalLen rest := by
        rw [hpost1, hpost2]
      rw [hzero, hmid, hpost]
      simp [totalLen_cons, intervalLen]

theorem inIntervalBool_clip_eq_raw (ws we : Nat) (s : Suspension) (d : Nat)
    (hws : ws ≤ d) (hwe : d < we) :
    inIntervalBool (clip ws we s) d = inIntervalBool (asInterval s) d := by
  have hstart : (mx ws s.start ≤ d) ↔ (s.start ≤ d) := mx_le_iff ws s.start d hws
  have hstop : (d < mn we s.stop) ↔ (d < s.stop) := lt_mn_iff we s.stop d hwe
  apply inIntervalBool_eq_of_iff
  constructor
  · intro h
    exact ⟨hstart.mp h.1, hstop.mp h.2⟩
  · intro h
    exact ⟨hstart.mpr h.1, hstop.mpr h.2⟩

theorem coveredBool_clipAll_eq_rawAll (ws we : Nat) :
    ∀ (ss : List Suspension) (d : Nat),
      ws ≤ d → d < we →
      coveredBool (clipAll ws we ss) d = coveredBool (rawAll ss) d := by
  intro ss
  induction ss with
  | nil =>
      intro d hws hwe
      rfl
  | cons s rest ih =>
      intro d hws hwe
      rw [clipAll_cons, rawAll_cons]
      simp only [coveredBool_cons]
      rw [inIntervalBool_clip_eq_raw ws we s d hws hwe]
      rw [ih d hws hwe]

theorem coveredBool_selected_true_iff (approves : Nat → Nat → Bool) :
    ∀ (xs : List Suspension) (d : Nat),
      coveredBool (rawAll (selectApproved approves xs)) d = true ↔
        ∃ s, s ∈ xs ∧ approves s.matter s.procedure = true ∧
          inIntervalBool (asInterval s) d = true := by
  intro xs
  induction xs with
  | nil =>
      intro d
      rw [selectApproved_nil, rawAll_nil, coveredBool_nil]
      constructor
      · intro h
        cases h
      · intro h
        rcases h with ⟨s, hs, happ, hin⟩
        cases hs
  | cons s rest ih =>
      intro d
      rw [selectApproved_cons]
      by_cases happ : approves s.matter s.procedure = true
      · rw [if_pos happ]
        rw [rawAll_cons]
        simp only [coveredBool_cons]
        rw [bool_or_eq_true_iff]
        constructor
        · intro h
          rcases h with hin | htail
          · exact ⟨s, by simp, happ, hin⟩
          · rcases (ih d).mp htail with ⟨t, ht, happt, hint⟩
            exact ⟨t, by simp [ht], happt, hint⟩
        · intro h
          rcases h with ⟨t, ht, happt, hint⟩
          simp only [List.mem_cons] at ht
          rcases ht with hts | htr
          · rw [hts] at hint
            exact Or.inl hint
          · exact Or.inr ((ih d).mpr ⟨t, htr, happt, hint⟩)
      · rw [if_neg happ]
        rw [ih d]
        constructor
        · intro h
          rcases h with ⟨t, ht, happt, hint⟩
          exact ⟨t, by simp [ht], happt, hint⟩
        · intro h
          rcases h with ⟨t, ht, happt, hint⟩
          simp only [List.mem_cons] at ht
          rcases ht with hts | htr
          · rw [hts] at happt
            exact False.elim (happ happt)
          · exact ⟨t, htr, happt, hint⟩

theorem coveredBool_selected_eq_of_mem_iff (approves : Nat → Nat → Bool)
    (xs ys : List Suspension) (hmem : ∀ s, s ∈ xs ↔ s ∈ ys) (d : Nat) :
    coveredBool (rawAll (selectApproved approves xs)) d =
    coveredBool (rawAll (selectApproved approves ys)) d := by
  apply bool_eq_of_iff_true
  rw [coveredBool_selected_true_iff approves xs d]
  rw [coveredBool_selected_true_iff approves ys d]
  constructor
  · intro h
    rcases h with ⟨s, hs, happ, hin⟩
    exact ⟨s, (hmem s).mp hs, happ, hin⟩
  · intro h
    rcases h with ⟨s, hs, happ, hin⟩
    exact ⟨s, (hmem s).mpr hs, happ, hin⟩

theorem coveredBool_selected_cons_nested_eq (approves : Nat → Nat → Bool)
    (xs : List Suspension) (s big : Suspension)
    (hmem : big ∈ xs)
    (happBig : approves big.matter big.procedure = true)
    (hsub : big.start ≤ s.start ∧ s.stop ≤ big.stop) (d : Nat) :
    coveredBool (rawAll (selectApproved approves (s :: xs))) d =
    coveredBool (rawAll (selectApproved approves xs)) d := by
  apply bool_eq_of_iff_true
  rw [coveredBool_selected_true_iff approves (s :: xs) d]
  rw [coveredBool_selected_true_iff approves xs d]
  constructor
  · intro h
    rcases h with ⟨t, ht, happt, hint⟩
    rw [List.mem_cons] at ht
    rcases ht with hts | htx
    · rw [hts] at hint
      refine ⟨big, hmem, happBig, ?_⟩
      exact inIntervalBool_mono (big := asInterval big) (small := asInterval s) hsub hint
    · exact ⟨t, htx, happt, hint⟩
  · intro h
    rcases h with ⟨t, htx, happt, hint⟩
    exact ⟨t, by simp [htx], happt, hint⟩

abbrev Within (ws we : Nat) (iv : Interval) : Prop :=
  ws ≤ iv.start ∧ iv.stop ≤ we

theorem clip_within (ws we : Nat) (s : Suspension) :
    Within ws we (clip ws we s) := by
  constructor
  · exact le_mx_left ws s.start
  · exact mn_le_left we s.stop

theorem clipAll_within (ws we : Nat) :
    ∀ (ss : List Suspension), ∀ iv, iv ∈ clipAll ws we ss → Within ws we iv := by
  intro ss
  induction ss with
  | nil =>
      intro iv hmem
      cases hmem
  | cons s rest ih =>
      intro iv hmem
      rw [clipAll_cons] at hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with hEq | hRest
      · rw [hEq]
        exact clip_within ws we s
      · exact ih iv hRest

theorem within_keepNonempty (ws we : Nat) :
    ∀ (xs : List Interval),
      (∀ x, x ∈ xs → Within ws we x) →
      ∀ x, x ∈ keepNonempty xs → Within ws we x := by
  intro xs
  induction xs with
  | nil =>
      intro h x hx
      cases hx
  | cons a rest ih =>
      intro h x hx
      have ha : Within ws we a := h a (by simp)
      have hrest : ∀ y, y ∈ rest → Within ws we y := by
        intro y hy
        exact h y (by simp [hy])
      rw [keepNonempty_cons] at hx
      by_cases hlt : a.start < a.stop
      · rw [if_pos hlt] at hx
        simp only [List.mem_cons] at hx
        rcases hx with hEq | hTail
        · rw [hEq]
          exact ha
        · exact ih hrest x hTail
      · rw [if_neg hlt] at hx
        exact ih hrest x hx

theorem within_insertMerged (ws we : Nat) :
    ∀ (iv : Interval) (xs : List Interval),
      Within ws we iv →
      (∀ x, x ∈ xs → Within ws we x) →
      ∀ x, x ∈ insertMerged iv xs → Within ws we x := by
  intro iv xs
  induction xs generalizing iv with
  | nil =>
      intro hiv hxs x hx
      rw [insertMerged_nil] at hx
      simp only [List.mem_cons] at hx
      rcases hx with hEq | hNil
      · rw [hEq]
        exact hiv
      · cases hNil
  | cons a rest ih =>
      intro hiv hxs x hx
      have haWithin : Within ws we a := hxs a (by simp)
      have hrestWithin : ∀ y, y ∈ rest → Within ws we y := by
        intro y hy
        exact hxs y (by simp [hy])
      rw [insertMerged_cons] at hx
      by_cases h1 : iv.stop < a.start
      · rw [if_pos h1] at hx
        simp only [List.mem_cons] at hx
        rcases hx with hEq | hTail
        · rw [hEq]
          exact hiv
        · rcases hTail with hEqA | hRestMem
          · rw [hEqA]
            exact haWithin
          · exact hrestWithin x hRestMem
      · rw [if_neg h1] at hx
        by_cases h2 : a.stop < iv.start
        · rw [if_pos h2] at hx
          simp only [List.mem_cons] at hx
          rcases hx with hEq | hTail
          · rw [hEq]
            exact haWithin
          · exact ih iv hiv hrestWithin x hTail
        · rw [if_neg h2] at hx
          have hmerged : Within ws we (mergeIv iv a) := by
            constructor
            · change ws ≤ mn iv.start a.start
              exact le_mn hiv.1 haWithin.1
            · change mx iv.stop a.stop ≤ we
              exact mx_le hiv.2 haWithin.2
          exact ih (mergeIv iv a) hmerged hrestWithin x hx

theorem within_normalize (ws we : Nat) :
    ∀ (xs : List Interval),
      (∀ x, x ∈ xs → Within ws we x) →
      ∀ x, x ∈ normalize xs → Within ws we x := by
  intro xs
  induction xs with
  | nil =>
      intro h x hx
      cases hx
  | cons iv rest ih =>
      intro h x hx
      have hiv : Within ws we iv := h iv (by simp)
      have hrest : ∀ y, y ∈ rest → Within ws we y := by
        intro y hy
        exact h y (by simp [hy])
      have hNormRest : ∀ y, y ∈ normalize rest → Within ws we y := ih hrest
      rw [normalize_cons] at hx
      exact within_insertMerged ws we iv (normalize rest) hiv hNormRest x hx

def rawIntervals (approves : Nat → Nat → Bool) (xs : List Suspension) : List Interval :=
  rawAll (selectApproved approves xs)

def clippedIntervals (ws we : Nat) (approves : Nat → Nat → Bool)
    (xs : List Suspension) : List Interval :=
  clipAll ws we (selectApproved approves xs)

def mergedIntervals (ws we : Nat) (approves : Nat → Nat → Bool)
    (xs : List Suspension) : List Interval :=
  normalize (keepNonempty (clippedIntervals ws we approves xs))

def effectiveDays (ws we : Nat) (approves : Nat → Nat → Bool)
    (xs : List Suspension) : Nat :=
  (we - ws) - totalLen (mergedIntervals ws we approves xs)

def dayByDayEffective (ws we : Nat) (approves : Nat → Nat → Bool)
    (xs : List Suspension) : Nat :=
  countDays (fun d => bnot (coveredBool (rawIntervals approves xs) d)) ws (we - ws)

theorem allStrict_merged (ws we : Nat) (approves : Nat → Nat → Bool)
    (xs : List Suspension) :
    AllStrict (mergedIntervals ws we approves xs) := by
  unfold mergedIntervals clippedIntervals
  exact allStrict_normalize
    (keepNonempty (clipAll ws we (selectApproved approves xs)))
    (allStrict_keepNonempty (clipAll ws we (selectApproved approves xs)))

theorem ordered_merged (ws we : Nat) (approves : Nat → Nat → Bool)
    (xs : List Suspension) :
    Ordered (mergedIntervals ws we approves xs) := by
  unfold mergedIntervals clippedIntervals
  exact ordered_normalize
    (keepNonempty (clipAll ws we (selectApproved approves xs)))
    (allStrict_keepNonempty (clipAll ws we (selectApproved approves xs)))

theorem within_merged (ws we : Nat) (approves : Nat → Nat → Bool)
    (xs : List Suspension) :
    ∀ iv, iv ∈ mergedIntervals ws we approves xs → Within ws we iv := by
  unfold mergedIntervals clippedIntervals
  intro iv hmem
  have hclip : ∀ x, x ∈ clipAll ws we (selectApproved approves xs) → Within ws we x :=
    clipAll_within ws we (selectApproved approves xs)
  have hkeep : ∀ x, x ∈ keepNonempty (clipAll ws we (selectApproved approves xs)) →
      Within ws we x :=
    within_keepNonempty ws we (clipAll ws we (selectApproved approves xs)) hclip
  exact within_normalize ws we
    (keepNonempty (clipAll ws we (selectApproved approves xs))) hkeep iv hmem

theorem coveredBool_merged_eq_raw (ws we : Nat) (approves : Nat → Nat → Bool)
    (xs : List Suspension) (d : Nat)
    (hws : ws ≤ d) (hwe : d < we) :
    coveredBool (mergedIntervals ws we approves xs) d =
    coveredBool (rawIntervals approves xs) d := by
  unfold mergedIntervals clippedIntervals rawIntervals
  rw [coveredBool_normalize
        (keepNonempty (clipAll ws we (selectApproved approves xs))) d
        (allStrict_keepNonempty (clipAll ws we (selectApproved approves xs)))]
  rw [coveredBool_keepNonempty (clipAll ws we (selectApproved approves xs)) d]
  rw [coveredBool_clipAll_eq_rawAll ws we (selectApproved approves xs) d hws hwe]

theorem effectiveDays_eq_dayByDay (ws we : Nat) (hwin : ws ≤ we)
    (approves : Nat → Nat → Bool) (xs : List Suspension) :
    effectiveDays ws we approves xs = dayByDayEffective ws we approves xs := by
  unfold effectiveDays dayByDayEffective
  have hstrictM : AllStrict (mergedIntervals ws we approves xs) :=
    allStrict_merged ws we approves xs
  have hordM : Ordered (mergedIntervals ws we approves xs) :=
    ordered_merged ws we approves xs
  have hwithM := within_merged ws we approves xs
  have hloM : ∀ iv, iv ∈ mergedIntervals ws we approves xs → ws ≤ iv.start := by
    intro iv hmem
    exact (hwithM iv hmem).1
  have hhiM : ∀ iv, iv ∈ mergedIntervals ws we approves xs → iv.stop ≤ we := by
    intro iv hmem
    exact (hwithM iv hmem).2
  have hlen : totalLen (mergedIntervals ws we approves xs) =
      countDays (coveredBool (mergedIntervals ws we approves xs)) ws (we - ws) := by
    exact (countDays_coveredBool_ordered (mergedIntervals ws we approves xs) ws we
      hstrictM hordM hloM hhiM).symm
  have hpoint : ∀ i, i < we - ws →
      coveredBool (mergedIntervals ws we approves xs) (ws + i) =
      coveredBool (rawIntervals approves xs) (ws + i) := by
    intro i hi
    exact coveredBool_merged_eq_raw ws we approves xs (ws + i) (by omega) (by omega)
  have hrawEq : countDays (coveredBool (mergedIntervals ws we approves xs)) ws (we - ws) =
      countDays (coveredBool (rawIntervals approves xs)) ws (we - ws) := by
    apply countDays_congr
    intro i hi
    exact hpoint i hi
  have hcountCovered : countDays (coveredBool (rawIntervals approves xs)) ws (we - ws) =
      totalLen (mergedIntervals ws we approves xs) := by
    rw [← hrawEq]
    exact hlen.symm
  have hcomp := countDays_complement (coveredBool (rawIntervals approves xs)) ws (we - ws)
  rw [hcountCovered] at hcomp
  omega

theorem effectiveDays_congr_of_mem_iff (ws we : Nat) (hwin : ws ≤ we)
    (approves : Nat → Nat → Bool) (xs ys : List Suspension)
    (hmem : ∀ s, s ∈ xs ↔ s ∈ ys) :
    effectiveDays ws we approves xs = effectiveDays ws we approves ys := by
  rw [effectiveDays_eq_dayByDay ws we hwin approves xs]
  rw [effectiveDays_eq_dayByDay ws we hwin approves ys]
  unfold dayByDayEffective
  apply countDays_congr
  intro i hi
  change bnot (coveredBool (rawIntervals approves xs) (ws + i)) =
      bnot (coveredBool (rawIntervals approves ys) (ws + i))
  have hcov : coveredBool (rawIntervals approves xs) (ws + i) =
      coveredBool (rawIntervals approves ys) (ws + i) := by
    unfold rawIntervals
    exact coveredBool_selected_eq_of_mem_iff approves xs ys hmem (ws + i)
  rw [hcov]

inductive Reorder {α : Type} : List α → List α → Prop
  | nil : Reorder [] []
  | cons (x : α) (xs ys : List α) : Reorder xs ys → Reorder (x :: xs) (x :: ys)
  | swap (x y : α) (rest : List α) : Reorder (x :: y :: rest) (y :: x :: rest)
  | trans (xs ys zs : List α) : Reorder xs ys → Reorder ys zs → Reorder xs zs

theorem mem_iff_of_reorder {α : Type} {xs ys : List α} (h : Reorder xs ys) :
    ∀ a : α, a ∈ xs ↔ a ∈ ys := by
  induction h with
  | nil =>
      intro a
      simp
  | cons x xs ys hstep ih =>
      intro a
      simp only [List.mem_cons]
      rw [ih a]
  | swap x y rest =>
      intro a
      simp only [List.mem_cons]
      constructor
      · intro h
        rcases h with hx | htail
        · exact Or.inr (Or.inl hx)
        · rcases htail with hy | hr
          · exact Or.inl hy
          · exact Or.inr (Or.inr hr)
      · intro h
        rcases h with hy | htail
        · exact Or.inr (Or.inl hy)
        · rcases htail with hx | hr
          · exact Or.inl hx
          · exact Or.inr (Or.inr hr)
  | trans xs ys zs h1 h2 ih1 ih2 =>
      intro a
      exact Iff.trans (ih1 a) (ih2 a)

theorem effectiveDays_reorder (ws we : Nat) (hwin : ws ≤ we)
    (approves : Nat → Nat → Bool) {xs ys : List Suspension} (h : Reorder xs ys) :
    effectiveDays ws we approves xs = effectiveDays ws we approves ys := by
  apply effectiveDays_congr_of_mem_iff ws we hwin approves xs ys
  intro s
  exact mem_iff_of_reorder h s

theorem effectiveDays_duplicate (ws we : Nat) (hwin : ws ≤ we)
    (approves : Nat → Nat → Bool) (s : Suspension) (xs : List Suspension) :
    effectiveDays ws we approves (s :: xs) =
    effectiveDays ws we approves (s :: s :: xs) := by
  apply effectiveDays_congr_of_mem_iff ws we hwin approves (s :: xs) (s :: s :: xs)
  intro t
  simp only [List.mem_cons]
  constructor
  · intro h
    rcases h with hts | htx
    · exact Or.inl hts
    · exact Or.inr (Or.inr htx)
  · intro h
    rcases h with hts | htail
    · exact Or.inl hts
    · rcases htail with hts2 | htx
      · exact Or.inl hts2
      · exact Or.inr htx

theorem effectiveDays_duplicate_any (ws we : Nat) (hwin : ws ≤ we)
    (approves : Nat → Nat → Bool) (pre post : List Suspension)
    (s : Suspension) :
    effectiveDays ws we approves (pre ++ s :: post) =
    effectiveDays ws we approves (pre ++ s :: s :: post) := by
  apply effectiveDays_congr_of_mem_iff ws we hwin approves
    (pre ++ s :: post) (pre ++ s :: s :: post)
  intro t
  have h1 : t ∈ pre ++ s :: post ↔ (t ∈ pre ∨ t = s ∨ t ∈ post) := by
    simp [List.mem_append, List.mem_cons]
  have h2 : t ∈ pre ++ s :: s :: post ↔ (t ∈ pre ∨ t = s ∨ t ∈ post) := by
    simp only [List.mem_append, List.mem_cons]
    constructor
    · intro h
      rcases h with hpre | hrest
      · exact Or.inl hpre
      · rcases hrest with hts | hrest2
        · exact Or.inr (Or.inl hts)
        · rcases hrest2 with hts2 | hpost
          · exact Or.inr (Or.inl hts2)
          · exact Or.inr (Or.inr hpost)
    · intro h
      rcases h with hpre | hrest
      · exact Or.inl hpre
      · rcases hrest with hts | hpost
        · exact Or.inr (Or.inl hts)
        · exact Or.inr (Or.inr (Or.inr hpost))
  exact Iff.trans h1 h2.symm

theorem effectiveDays_nested (ws we : Nat) (hwin : ws ≤ we)
    (approves : Nat → Nat → Bool) (xs : List Suspension)
    (big s : Suspension)
    (hmem : big ∈ xs)
    (happBig : approves big.matter big.procedure = true)
    (hsub : big.start ≤ s.start ∧ s.stop ≤ big.stop) :
    effectiveDays ws we approves (s :: xs) = effectiveDays ws we approves xs := by
  rw [effectiveDays_eq_dayByDay ws we hwin approves (s :: xs)]
  rw [effectiveDays_eq_dayByDay ws we hwin approves xs]
  unfold dayByDayEffective rawIntervals
  apply countDays_congr
  intro i hi
  change bnot (coveredBool (rawAll (selectApproved approves (s :: xs))) (ws + i)) =
      bnot (coveredBool (rawAll (selectApproved approves xs)) (ws + i))
  have hcov := coveredBool_selected_cons_nested_eq approves xs s big hmem happBig hsub (ws + i)
  rw [hcov]

structure Disposition where
  reasons : Nat
  payment : Nat

def reasonsChanged (before after : Disposition) : Bool :=
  decide (before.reasons ≠ after.reasons)

def paymentChanged (before after : Disposition) : Bool :=
  decide (before.payment ≠ after.payment)

def dispositionResultChanged (before after : Disposition) : Bool :=
  paymentChanged before after

structure ReviewCase where
  windowStart : Nat
  windowEnd : Nat
  discoveredAt : Nat
  before : Disposition
  after : Disposition

def discoveryWithinWindow (r : ReviewCase) : Bool :=
  decide (r.windowStart ≤ r.discoveredAt ∧ r.discoveredAt < r.windowEnd)

def reviewHandlingDays (r : ReviewCase) (approves : Nat → Nat → Bool)
    (xs : List Suspension) : Nat :=
  effectiveDays r.windowStart r.windowEnd approves xs

def reviewReasonsChanged (r : ReviewCase) : Bool :=
  reasonsChanged r.before r.after

def reviewResultChanged (r : ReviewCase) : Bool :=
  dispositionResultChanged r.before r.after

def dispositionBefore : Disposition :=
  { reasons := 1, payment := 100 }

def dispositionReasonOnly : Disposition :=
  { reasons := 2, payment := 100 }

def dispositionPaymentOnly : Disposition :=
  { reasons := 1, payment := 120 }

def approvesAll (matter procedure : Nat) : Bool :=
  let _ := matter
  let _ := procedure
  true

def sampleSuspensions : List Suspension :=
  [{ matter := 1, procedure := 7, start := 2, stop := 4 }]

def caseReasonOnly : ReviewCase :=
  { windowStart := 0, windowEnd := 5, discoveredAt := 1,
    before := dispositionBefore, after := dispositionReasonOnly }

def casePaymentOnly : ReviewCase :=
  { windowStart := 0, windowEnd := 5, discoveredAt := 1,
    before := dispositionBefore, after := dispositionPaymentOnly }

def caseLateDiscovery : ReviewCase :=
  { windowStart := 0, windowEnd := 5, discoveredAt := 7,
    before := dispositionBefore, after := dispositionReasonOnly }

theorem reason_only_change_example :
    reasonsChanged dispositionBefore dispositionReasonOnly = true ∧
    paymentChanged dispositionBefore dispositionReasonOnly = false := by
  decide

theorem payment_change_example :
    paymentChanged dispositionBefore dispositionPaymentOnly = true ∧
    reasonsChanged dispositionBefore dispositionPaymentOnly = false := by
  decide

theorem no_single_change_judgment :
    ¬ (∀ before after : Disposition,
        reasonsChanged before after = paymentChanged before after) := by
  intro h
  have h1 := h dispositionBefore dispositionReasonOnly
  have hr := reason_only_change_example.1
  have hp := reason_only_change_example.2
  rw [hr, hp] at h1
  cases h1

theorem sample_effectiveDays_eq_three :
    effectiveDays 0 5 approvesAll sampleSuspensions = 3 := by
  decide

theorem separate_determinations_example :
    discoveryWithinWindow caseReasonOnly = true ∧
    discoveryWithinWindow caseLateDiscovery = false ∧
    reviewHandlingDays caseReasonOnly approvesAll sampleSuspensions = 3 ∧
    reviewHandlingDays caseLateDiscovery approvesAll sampleSuspensions = 3 ∧
    reviewReasonsChanged caseReasonOnly = true ∧
    reviewResultChanged caseReasonOnly = false ∧
    reviewResultChanged casePaymentOnly = true := by
  decide

end SuspensionClockUnion
