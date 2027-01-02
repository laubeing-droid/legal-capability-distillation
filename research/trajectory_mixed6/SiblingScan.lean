import Std

namespace SiblingScan

abbrev Key := Nat × Nat × List Nat × Nat
abbrev Row := Key × Nat
abbrev Table := List Row

structure ScanState where
  count : Nat
  prev : Option (Nat × Nat)
  hit : Bool
  result : Option (Nat × Nat)

def initialState : ScanState :=
  { count := 0, prev := none, hit := false, result := none }

def stepLabel (q : Nat) (s : ScanState) (x : Nat) : ScanState :=
  if x = q then
    if s.hit then
      { count := s.count + 1, prev := some (s.count, x), hit := true, result := none }
    else
      match s.prev with
      | none =>
          { count := s.count + 1, prev := some (s.count, x), hit := true, result := none }
      | some (i, p) =>
          { count := s.count + 1, prev := some (s.count, x), hit := true, result := some (i, p) }
  else
    { count := s.count + 1, prev := some (s.count, x), hit := s.hit, result := s.result }

def stepRow (k : Key) (q : Nat) (s : ScanState) (row : Row) : ScanState :=
  if row.1 = k then stepLabel q s row.2 else s

def scanFrom (k : Key) (q : Nat) (s : ScanState) : List Row → ScanState
  | [] => s
  | row :: rest => scanFrom k q (stepRow k q s row) rest

def labelsOf (k : Key) : List Row → List Nat
  | [] => []
  | row :: rest =>
      if row.1 = k then row.2 :: labelsOf k rest else labelsOf k rest

def query (target : Option Key) (q : Nat) (rows : Table) : Option (Nat × Nat) :=
  match target with
  | none => none
  | some k => (scanFrom k q initialState rows).result

def scanLabels (q : Nat) (s : ScanState) : List Nat → ScanState
  | [] => s
  | x :: xs => scanLabels q (stepLabel q s x) xs

def scanChunks (k : Key) (q : Nat) (s : ScanState) : List Table → ScanState
  | [] => s
  | chunk :: rest => scanChunks k q (scanFrom k q s chunk) rest

theorem stepLabel_count (q : Nat) (s : ScanState) (x : Nat) :
    (stepLabel q s x).count = s.count + 1 := by
  by_cases hx : x = q
  · subst x
    cases hh : s.hit with
    | true => simp [stepLabel, hh]
    | false =>
        cases hp : s.prev with
        | none => simp [stepLabel, hh, hp]
        | some ip =>
            rcases ip with ⟨i, p⟩
            simp [stepLabel, hh, hp]
  · simp [stepLabel, hx]

theorem stepLabel_prev (q : Nat) (s : ScanState) (x : Nat) :
    (stepLabel q s x).prev = some (s.count, x) := by
  by_cases hx : x = q
  · subst x
    cases hh : s.hit with
    | true => simp [stepLabel, hh]
    | false =>
        cases hp : s.prev with
        | none => simp [stepLabel, hh, hp]
        | some ip =>
            rcases ip with ⟨i, p⟩
            simp [stepLabel, hh, hp]
  · simp [stepLabel, hx]

theorem stepLabel_hit_same (q : Nat) (s : ScanState) :
    (stepLabel q s q).hit = true := by
  cases hh : s.hit with
  | true => simp [stepLabel, hh]
  | false =>
      cases hp : s.prev with
      | none => simp [stepLabel, hh, hp]
      | some ip =>
          rcases ip with ⟨i, p⟩
          simp [stepLabel, hh, hp]

theorem stepLabel_hit_other {q : Nat} {s : ScanState} {x : Nat} (hx : x ≠ q) :
    (stepLabel q s x).hit = s.hit := by
  simp [stepLabel, hx]

theorem stepLabel_result_other {q : Nat} {s : ScanState} {x : Nat} (hx : x ≠ q) :
    (stepLabel q s x).result = s.result := by
  simp [stepLabel, hx]

theorem stepLabel_result_repeat {q : Nat} {s : ScanState} (hh : s.hit = true) :
    (stepLabel q s q).result = none := by
  simp [stepLabel, hh]

theorem stepLabel_result_first_none {q : Nat} {s : ScanState}
    (hh : s.hit = false) (hp : s.prev = none) :
    (stepLabel q s q).result = none := by
  simp [stepLabel, hh, hp]

theorem stepLabel_result_first_some {q : Nat} {s : ScanState} {i p : Nat}
    (hh : s.hit = false) (hp : s.prev = some (i, p)) :
    (stepLabel q s q).result = some (i, p) := by
  simp [stepLabel, hh, hp]

def PrevOK (xs : List Nat) (p : Option (Nat × Nat)) : Prop :=
  match xs with
  | [] => p = none
  | _ =>
      ∃ a x, xs = a ++ [x] ∧ p = some (a.length, x)

def StateInv (q : Nat) (xs : List Nat) (s : ScanState) : Prop :=
  s.count = xs.length ∧
  PrevOK xs s.prev ∧
  (s.hit = true ↔ q ∈ xs) ∧
  ((q ∉ xs ∧ s.result = none) ∨
    (∃ b, xs = q :: b ∧ q ∉ b ∧ s.result = none) ∨
    (∃ a b p, xs = a ++ [p, q] ++ b ∧ q ∉ a ∧ q ∉ b ∧ p ≠ q ∧
        s.result = some (a.length, p)) ∨
    (∃ a b c, xs = a ++ [q] ++ b ++ [q] ++ c ∧ s.result = none))

theorem prevOK_append (xs : List Nat) (x : Nat) :
    PrevOK (xs ++ [x]) (some (xs.length, x)) := by
  cases xs with
  | nil => exact ⟨[], x, rfl, rfl⟩
  | cons y ys => exact ⟨y :: ys, x, rfl, rfl⟩

theorem stateInv_step {q : Nat} {xs : List Nat} {s : ScanState} {x : Nat}
    (hinv : StateInv q xs s) :
    StateInv q (xs ++ [x]) (stepLabel q s x) := by
  rcases hinv with ⟨hcount, hprev, hhit, hcases⟩
  have hcount' : (stepLabel q s x).count = (xs ++ [x]).length := by
    rw [stepLabel_count, hcount]
    simp
  have hprev' : PrevOK (xs ++ [x]) (stepLabel q s x).prev := by
    rw [stepLabel_prev, hcount]
    exact prevOK_append xs x
  have hhit' : (stepLabel q s x).hit = true ↔ q ∈ xs ++ [x] := by
    by_cases hx : x = q
    · subst x
      rw [stepLabel_hit_same]
      simp
    · have hstep : (stepLabel q s x).hit = s.hit := stepLabel_hit_other hx
      have hx' : q ≠ x := fun h => hx h.symm
      simp [hstep, hhit, hx']
  refine ⟨hcount', hprev', hhit', ?_⟩
  rcases hcases with hA | hB | hC | hD
  · rcases hA with ⟨hnot, hres⟩
    by_cases hx : x = q
    · subst x
      cases xs with
      | nil =>
          have hhitfalse : s.hit = false := by
            cases hb : s.hit with
            | false => rfl
            | true => exact False.elim (hnot (hhit.mp hb))
          have hpnone : s.prev = none := by
            simpa [PrevOK] using hprev
          have hres' : (stepLabel q s q).result = none :=
            stepLabel_result_first_none hhitfalse hpnone
          right; left
          refine ⟨[], ?_, ?_, hres'⟩
          · simp
          · simp
      | cons y ys =>
          have hhitfalse : s.hit = false := by
            cases hb : s.hit with
            | false => rfl
            | true => exact False.elim (hnot (hhit.mp hb))
          have hpdata : ∃ a z, y :: ys = a ++ [z] ∧
              s.prev = some (a.length, z) := by
            simpa [PrevOK] using hprev
          rcases hpdata with ⟨a, z, hxs, hp⟩
          have hmem : q ∉ a ++ [z] := by
            simpa [hxs] using hnot
          have hqa : q ∉ a := by
            intro hm
            exact hmem (by simp [hm])
          have hzq : z ≠ q := by
            intro hz
            exact hmem (by simp [hz])
          have hres' : (stepLabel q s q).result = some (a.length, z) :=
            stepLabel_result_first_some hhitfalse hp
          right; right; left
          refine ⟨a, [], z, ?_, hqa, ?_, hzq, hres'⟩
          · simp [hxs, List.append_assoc]
          · simp
    · left
      constructor
      · intro hmem
        rw [List.mem_append] at hmem
        rcases hmem with hmem | hmem
        · exact False.elim (hnot hmem)
        · have hqx : q = x := by simpa using hmem
          exact hx hqx.symm
      · rw [stepLabel_result_other hx]
        exact hres
  · rcases hB with ⟨b, rfl, hqb, hres⟩
    have hhittrue : s.hit = true := by
      apply hhit.mpr
      simp
    by_cases hx : x = q
    · subst x
      have hres' : (stepLabel q s q).result = none :=
        stepLabel_result_repeat hhittrue
      right; right; right
      refine ⟨[], b, [], ?_, hres'⟩
      · simp
    · have hres' : (stepLabel q s x).result = none := by
        rw [stepLabel_result_other hx]
        exact hres
      have hqb' : q ∉ b ++ [x] := by
        intro hmem
        rw [List.mem_append] at hmem
        rcases hmem with hmem | hmem
        · exact hqb hmem
        · have hqx : q = x := by simpa using hmem
          exact hx hqx.symm
      right; left
      refine ⟨b ++ [x], ?_, hqb', hres'⟩
      · simp
  · rcases hC with ⟨a, b, p', rfl, hqa, hqb, hpq', hres⟩
    have hqmem : q ∈ a ++ [p', q] ++ b := by simp
    have hhittrue : s.hit = true := hhit.mpr hqmem
    by_cases hx : x = q
    · subst x
      have hres' : (stepLabel q s q).result = none :=
        stepLabel_result_repeat hhittrue
      right; right; right
      refine ⟨a ++ [p'], b, [], ?_, hres'⟩
      · simp [List.append_assoc]
    · have hres' : (stepLabel q s x).result = some (a.length, p') := by
        rw [stepLabel_result_other hx]
        exact hres
      have hqb' : q ∉ b ++ [x] := by
        intro hmem
        rw [List.mem_append] at hmem
        rcases hmem with hmem | hmem
        · exact hqb hmem
        · have hqx : q = x := by simpa using hmem
          exact hx hqx.symm
      right; right; left
      refine ⟨a, b ++ [x], p', ?_, hqa, hqb', hpq', hres'⟩
      · simp [List.append_assoc]
  · rcases hD with ⟨a, b, c, rfl, hres⟩
    have hqmem : q ∈ a ++ [q] ++ b ++ [q] ++ c := by simp
    have hhittrue : s.hit = true := hhit.mpr hqmem
    have hres' : (stepLabel q s x).result = none := by
      by_cases hx : x = q
      · subst x
        exact stepLabel_result_repeat hhittrue
      · rw [stepLabel_result_other hx]
        exact hres
    right; right; right
    refine ⟨a, b, c ++ [x], ?_, hres'⟩
    · simp [List.append_assoc]

theorem stateInv_nil (q : Nat) : StateInv q [] initialState := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [initialState]
  · simp [PrevOK, initialState]
  · simp [initialState]
  · left
    simp [initialState]

theorem scanLabels_stateInv_aux (q : Nat) :
    ∀ (xs : List Nat) (s : ScanState) (p : List Nat),
      StateInv q p s → StateInv q (p ++ xs) (scanLabels q s xs) := by
  intro xs
  induction xs with
  | nil =>
      intro s p h
      simpa using h
  | cons x rest ih =>
      intro s p h
      change StateInv q (p ++ (x :: rest)) (scanLabels q (stepLabel q s x) rest)
      have hstep : StateInv q (p ++ [x]) (stepLabel q s x) :=
        stateInv_step (x := x) h
      have hrest := ih (stepLabel q s x) (p ++ [x]) hstep
      simpa [List.append_assoc] using hrest

theorem scanLabels_stateInv (q : Nat) (xs : List Nat) :
    StateInv q xs (scanLabels q initialState xs) := by
  have h := scanLabels_stateInv_aux q xs initialState [] (stateInv_nil q)
  simpa using h

def countNat (q : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x = q then 1 else 0) + countNat q xs

theorem countNat_append (q : Nat) (xs ys : List Nat) :
    countNat q (xs ++ ys) = countNat q xs + countNat q ys := by
  induction xs with
  | nil => simp [countNat]
  | cons x xs ih =>
      simp only [List.cons_append, countNat, ih, Nat.add_assoc]

theorem countNat_eq_zero_of_not_mem (q : Nat) :
    ∀ (xs : List Nat), q ∉ xs → countNat q xs = 0 := by
  intro xs
  induction xs with
  | nil =>
      intro h
      rfl
  | cons x xs ih =>
      intro h
      have hx : x ≠ q := by
        intro hx
        exact h (by simp [hx])
      have hxs : q ∉ xs := by
        intro hxs
        exact h (by simp [hxs])
      simp [countNat, hx, ih hxs]

theorem countNat_decomp (q p : Nat) (a b : List Nat)
    (hqa : q ∉ a) (hqb : q ∉ b) (hpq : p ≠ q) :
    countNat q (a ++ [p, q] ++ b) = 1 := by
  simp [countNat_append, countNat, hpq,
    countNat_eq_zero_of_not_mem q a hqa,
    countNat_eq_zero_of_not_mem q b hqb]

theorem countNat_two (q : Nat) (a b c : List Nat) :
    2 ≤ countNat q (a ++ [q] ++ b ++ [q] ++ c) := by
  simp [countNat_append, countNat]
  omega

theorem no_head_q_decomp_left (q p : Nat) (b d b' : List Nat)
    (h : d ++ [p, q] ++ b = q :: b')
    (hqd : q ∉ d) (hpq : p ≠ q) : False := by
  cases d with
  | nil =>
      simp at h
      exact hpq h.1
  | cons c cs =>
      simp at h
      exact hqd (by simp [h.1])

theorem no_head_q_decomp_right (q p' : Nat) (b d b' : List Nat)
    (h : q :: b = d ++ [p', q] ++ b')
    (hqd : q ∉ d) (hpq' : p' ≠ q) : False := by
  cases d with
  | nil =>
      simp at h
      exact hpq' h.1.symm
  | cons c cs =>
      simp at h
      exact hqd (by simp [h.1])

theorem decomp_unique_aux (q p p' : Nat) (b b' : List Nat) :
    ∀ (a a' : List Nat),
      a ++ [p, q] ++ b = a' ++ [p', q] ++ b' →
      q ∉ a → p ≠ q → q ∉ a' → p' ≠ q →
      a = a' ∧ p = p' ∧ b = b' := by
  intro a
  induction a with
  | nil =>
      intro a' h hqa hpq hqa' hpq'
      cases a' with
      | nil =>
          simp at h
          exact ⟨rfl, h.1, by simpa using h.2⟩
      | cons c cs =>
          simp at h
          have hqcs : q ∉ cs := by
            intro hm
            exact hqa' (by simp [hm])
          exact False.elim (no_head_q_decomp_right q p' b cs b' (by simpa using h.2) hqcs hpq')
  | cons x xs ih =>
      intro a' h hqa hpq hqa' hpq'
      cases a' with
      | nil =>
          simp at h
          have hqxs : q ∉ xs := by
            intro hm
            exact hqa (by simp [hm])
          exact False.elim (no_head_q_decomp_left q p b xs b' (by simpa using h.2) hqxs hpq)
      | cons y ys =>
          simp at h
          have hqxs : q ∉ xs := by
            intro hm
            exact hqa (by simp [hm])
          have hqys : q ∉ ys := by
            intro hm
            exact hqa' (by simp [hm])
          have hrec := ih ys (by simpa using h.2) hqxs hpq hqys hpq'
          exact ⟨by simp [h.1, hrec.1], hrec.2.1, hrec.2.2⟩

theorem stateInv_result_some_iff (q : Nat) (xs : List Nat) (s : ScanState)
    (hinv : StateInv q xs s) (i p : Nat) :
    s.result = some (i, p) ↔
      ∃ a b, xs = a ++ [p, q] ++ b ∧ i = a.length ∧
        q ∉ a ∧ q ∉ b ∧ p ≠ q := by
  rcases hinv with ⟨hcount, hprev, hhit, hcases⟩
  rcases hcases with hA | hB | hC | hD
  · rcases hA with ⟨hnot, hres⟩
    constructor
    · intro heq
      rw [hres] at heq
      cases heq
    · rintro ⟨a, b, hxs, hi, hqa, hqb, hpq⟩
      have hmem : q ∈ xs := by
        rw [hxs]
        simp
      exact False.elim (hnot hmem)
  · rcases hB with ⟨b, rfl, hqb, hres⟩
    constructor
    · intro heq
      rw [hres] at heq
      cases heq
    · rintro ⟨a, b0, hxs, hi, hqa, hqb0, hpq⟩
      cases a with
      | nil =>
          simp at hxs
          exact False.elim (hpq hxs.1.symm)
      | cons c cs =>
          simp at hxs
          exact False.elim (hqa (by simp [hxs.1]))
  · rcases hC with ⟨a, b, p', rfl, hqa, hqb, hpq', hres⟩
    constructor
    · intro heq
      rw [hres] at heq
      simp at heq
      rcases heq with ⟨hilen, hp⟩
      cases hp
      refine ⟨a, b, rfl, hilen.symm, hqa, hqb, hpq'⟩
    · rintro ⟨a0, b0, hxs, hi, hqa0, hqb0, hpq⟩
      have huniq := decomp_unique_aux q p' p b b0 a a0 hxs hqa hpq' hqa0 hpq
      rcases huniq with ⟨ha, hp, hb⟩
      have hlen : a.length = i := by
        rw [ha]
        exact hi.symm
      rw [hres, hlen, hp]
  · rcases hD with ⟨a, b, c, rfl, hres⟩
    constructor
    · intro heq
      rw [hres] at heq
      cases heq
    · rintro ⟨a0, b0, hxs, hi, hqa0, hqb0, hpq⟩
      have hc1 : countNat q (a ++ [q] ++ b ++ [q] ++ c) = 1 := by
        rw [hxs]
        exact countNat_decomp q p a0 b0 hqa0 hqb0 hpq
      have hc2 : 2 ≤ countNat q (a ++ [q] ++ b ++ [q] ++ c) :=
        countNat_two q a b c
      omega

theorem scanFrom_labelsOf (k : Key) (q : Nat) :
    ∀ (rows : Table) (s : ScanState),
      scanFrom k q s rows = scanLabels q s (labelsOf k rows) := by
  intro rows
  induction rows with
  | nil =>
      intro s
      rfl
  | cons row rest ih =>
      intro s
      by_cases h : row.1 = k
      · simpa [scanFrom, stepRow, labelsOf, scanLabels, h]
          using ih (stepLabel q s row.2)
      · simpa [scanFrom, stepRow, labelsOf, scanLabels, h] using ih s

theorem scanFrom_append (k : Key) (q : Nat) (xs ys : Table) :
    ∀ (s : ScanState),
      scanFrom k q s (xs ++ ys) =
        scanFrom k q (scanFrom k q s xs) ys := by
  induction xs with
  | nil =>
      intro s
      rfl
  | cons row rest ih =>
      intro s
      change scanFrom k q (stepRow k q s row) (rest ++ ys) =
        scanFrom k q (scanFrom k q (stepRow k q s row) rest) ys
      exact ih (stepRow k q s row)

theorem scanChunks_flatten (k : Key) (q : Nat) (chunks : List Table) :
    ∀ (s : ScanState),
      scanChunks k q s chunks = scanFrom k q s chunks.flatten := by
  induction chunks with
  | nil =>
      intro s
      rfl
  | cons chunk rest ih =>
      intro s
      change scanChunks k q (scanFrom k q s chunk) rest =
        scanFrom k q s (chunk ++ rest.flatten)
      rw [scanFrom_append k q chunk rest.flatten s]
      exact ih (scanFrom k q s chunk)

theorem query_some_iff (k : Key) (q : Nat) (rows : Table) (i p : Nat) :
    query (some k) q rows = some (i, p) ↔
      ∃ a b, labelsOf k rows = a ++ [p, q] ++ b ∧ i = a.length ∧
        q ∉ a ∧ q ∉ b ∧ p ≠ q := by
  change (scanFrom k q initialState rows).result = some (i, p) ↔ _
  rw [scanFrom_labelsOf k q rows initialState]
  exact stateInv_result_some_iff q (labelsOf k rows)
    (scanLabels q initialState (labelsOf k rows))
    (scanLabels_stateInv q (labelsOf k rows)) i p

theorem query_none_iff (k : Key) (q : Nat) (rows : Table) :
    query (some k) q rows = none ↔
      ¬ ∃ i p a b, labelsOf k rows = a ++ [p, q] ++ b ∧
        i = a.length ∧ q ∉ a ∧ q ∉ b ∧ p ≠ q := by
  constructor
  · intro hnone
    rintro ⟨i, p, a, b, hL, hi, hqa, hqb, hpq⟩
    have hsome : query (some k) q rows = some (i, p) :=
      (query_some_iff k q rows i p).2 ⟨a, b, hL, hi, hqa, hqb, hpq⟩
    rw [hnone] at hsome
    cases hsome
  · intro hno
    cases hq : query (some k) q rows with
    | none => rfl
    | some ip =>
        rcases ip with ⟨i, p⟩
        have hex := (query_some_iff k q rows i p).1 hq
        rcases hex with ⟨a, b, hL, hi, hqa, hqb, hpq⟩
        exact False.elim (hno ⟨i, p, a, b, hL, hi, hqa, hqb, hpq⟩)

theorem query_no_target (q : Nat) (rows : Table) :
    query none q rows = none := rfl

theorem query_absent_key (k : Key) (q : Nat) (rows : Table)
    (h : labelsOf k rows = []) :
    query (some k) q rows = none := by
  change (scanFrom k q initialState rows).result = none
  rw [scanFrom_labelsOf k q rows initialState, h]
  rfl

theorem query_chunks (k : Key) (q : Nat) (chunks : List Table) (rows : Table)
    (h : chunks.flatten = rows) :
    query (some k) q rows = (scanChunks k q initialState chunks).result := by
  change (scanFrom k q initialState rows).result =
    (scanChunks k q initialState chunks).result
  rw [scanChunks_flatten k q chunks initialState, h]

def keyK : Key := (1, 1, [2], 3)
def keyH : Key := (1, 2, [2], 3)
def keyMissing : Key := (9, 9, [9], 9)

def twoKeyTable : Table :=
  [(keyK, 4), (keyH, 8), (keyK, 4), (keyK, 9)]

theorem example_two_key_scan :
    query (some keyK) 9 twoKeyTable = some (1, 4) := by
  decide

theorem example_other_version_fails :
    query (some keyH) 9 twoKeyTable = none := by
  decide

theorem example_missing_key_fails :
    query (some keyMissing) 9 twoKeyTable = none := by
  decide

theorem example_no_target_fails :
    query none 9 twoKeyTable = none := rfl

def duplicateTable : Table :=
  [(keyK, 9), (keyK, 4), (keyK, 9)]

def prefixChunk : Table := [(keyK, 4)]
def suffixChunk : Table := [(keyK, 9)]

theorem example_duplicate_scan :
    query (some keyK) 9 duplicateTable = none := by
  decide

theorem example_prefix_chunk_fails :
    query (some keyK) 9 prefixChunk = none := by
  decide

theorem example_suffix_chunk_fails :
    query (some keyK) 9 suffixChunk = none := by
  decide

theorem example_joined_chunks_succeed :
    query (some keyK) 9 (prefixChunk ++ suffixChunk) = some (0, 4) := by
  decide

end SiblingScan
