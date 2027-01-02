import Std

namespace LinkedRedactionCheck

inductive Lang where
  | zh
  | en
  deriving DecidableEq, Repr

structure Date where
  y : Nat
  m : Nat
  d : Nat
  deriving DecidableEq, Repr

inductive AgeBand where
  | minor
  | adult
  | senior
  deriving DecidableEq, Repr

structure Entity where
  id : Nat
  zh : Nat
  en : Nat
  birth : Date
  deriving DecidableEq, Repr

structure Occ where
  doc : Nat
  pos : Nat
  ent : Nat
  lang : Lang
  surface : Nat
  deriving DecidableEq, Repr

structure Edge where
  id : Nat
  srcDoc : Nat
  dstDoc : Nat
  srcEnt : Nat
  dstEnt : Nat
  kind : Nat
  amount : Nat
  deriving DecidableEq, Repr

structure Cand where
  ent : Nat
  fake : Nat
  zhFake : Nat
  enFake : Nat
  deriving DecidableEq, Repr

structure Plan where
  shift : Nat
  choices : List Cand
  deriving DecidableEq, Repr

structure TestResult where
  age : Nat
  band : AgeBand
  workday : Bool
  deriving DecidableEq, Repr

structure TestCase where
  id : Nat
  ent : Nat
  base : Date
  event : Date
  expected : TestResult
  deriving DecidableEq, Repr

structure World where
  entities : List Entity
  occs : List Occ
  edges : List Edge
  mustDistinct : List (Nat × Nat)
  cands : List Cand
  allowedFakes : List Nat
  workdays : List Date
  tests : List TestCase
  gapPairs : List (Date × Date)
  deriving Repr

inductive Violation where
  | choiceNotInTable (ent : Nat)
  | unsafeFake (ent fake : Nat)
  | missingChoice (ent : Nat)
  | merged (a b : Nat)
  | badOccurrence (doc pos : Nat)
  | badEdge (id : Nat)
  | badGap (a b : Date)
  | badTest (id : Nat)
  deriving DecidableEq, Repr

theorem bool_and_true_iff (a b : Bool) :
    (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

theorem bool_and_left_true {a b : Bool} (h : (a && b) = true) : a = true :=
  ((bool_and_true_iff a b).mp h).1

theorem bool_and_right_true {a b : Bool} (h : (a && b) = true) : b = true :=
  ((bool_and_true_iff a b).mp h).2

theorem bool_not_true {a : Bool} (h : (!a) = true) : a = false := by
  cases a with
  | false => rfl
  | true => simp at h

def memBy {α : Type} [DecidableEq α] (x : α) : List α → Bool
  | [] => false
  | y :: ys => if x = y then true else memBy x ys

theorem memBy_true_iff {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    memBy x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [memBy]
  | cons y ys ih =>
      unfold memBy
      by_cases hxy : x = y
      · simp [hxy, List.mem_cons]
      · simp [hxy, ih, List.mem_cons]

theorem memBy_false_iff {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    memBy x xs = false ↔ x ∉ xs := by
  constructor
  · intro h hmem
    have ht : memBy x xs = true := (memBy_true_iff x xs).mpr hmem
    rw [ht] at h
    cases h
  · intro hnot
    cases hval : memBy x xs with
    | false => rfl
    | true =>
        exact False.elim (hnot ((memBy_true_iff x xs).mp hval))

def allB {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && allB p xs

theorem allB_true_iff {α : Type} (p : α → Bool) (xs : List α) :
    allB p xs = true ↔ ∀ x, x ∈ xs → p x = true := by
  induction xs with
  | nil =>
      simp [allB]
  | cons x xs ih =>
      constructor
      · intro h y hy
        unfold allB at h
        rw [bool_and_true_iff (p x) (allB p xs)] at h
        rcases h with ⟨hx, hrest⟩
        rw [List.mem_cons] at hy
        rcases hy with hyx | hyxs
        · rw [hyx]
          exact hx
        · exact (ih.mp hrest) y hyxs
      · intro h
        unfold allB
        rw [bool_and_true_iff (p x) (allB p xs)]
        constructor
        · exact h x (by rw [List.mem_cons]; exact Or.inl rfl)
        · exact ih.mpr (fun y hy => h y (by rw [List.mem_cons]; exact Or.inr hy))

def firstBad {α : Type} (test : α → Bool) (mk : α → Violation) : List α → Option Violation
  | [] => none
  | x :: xs =>
      match test x with
      | true => firstBad test mk xs
      | false => some (mk x)

theorem firstBad_none_iff_allB {α : Type} (test : α → Bool) (mk : α → Violation)
    (xs : List α) : firstBad test mk xs = none ↔ allB test xs = true := by
  induction xs with
  | nil => simp [firstBad, allB]
  | cons x xs ih =>
      unfold firstBad allB
      cases test x with
      | false => simp
      | true =>
          simp
          exact ih

theorem firstBad_some_witness {α : Type} (test : α → Bool) (mk : α → Violation)
    (xs : List α) {v : Violation} (h : firstBad test mk xs = some v) :
    ∃ x, x ∈ xs ∧ test x = false ∧ v = mk x := by
  induction xs with
  | nil =>
      unfold firstBad at h
      cases h
  | cons x xs ih =>
      unfold firstBad at h
      cases hx : test x with
      | false =>
          simp only [hx] at h
          cases h
          exact ⟨x, by rw [List.mem_cons]; exact Or.inl rfl, hx, rfl⟩
      | true =>
          simp only [hx] at h
          rcases ih h with ⟨y, hy, htest, hv⟩
          exact ⟨y, by rw [List.mem_cons]; exact Or.inr hy, htest, hv⟩

def firstSome : List (Option Violation) → Option Violation
  | [] => none
  | none :: rest => firstSome rest
  | some v :: _ => some v

theorem firstSome_eq_none_iff (opts : List (Option Violation)) :
    firstSome opts = none ↔ ∀ o, o ∈ opts → o = none := by
  induction opts with
  | nil =>
      simp [firstSome]
  | cons o rest ih =>
      cases o with
      | none =>
          change firstSome rest = none ↔ ∀ x, x ∈ none :: rest → x = none
          rw [ih]
          constructor
          · intro h x hx
            rw [List.mem_cons] at hx
            rcases hx with hnone | hrest
            · exact hnone
            · exact h x hrest
          · intro h x hx
            exact h x (by rw [List.mem_cons]; exact Or.inr hx)
      | some v =>
          change some v = none ↔ ∀ x, x ∈ some v :: rest → x = none
          constructor
          · intro h
            cases h
          · intro h
            exact h (some v) (by rw [List.mem_cons]; exact Or.inl rfl)

def isLeap (y : Nat) : Bool :=
  decide (y % 400 = 0) || (decide (y % 4 = 0) && decide (y % 100 ≠ 0))

def monthLen (y : Nat) (m : Nat) : Nat :=
  match m with
  | 1 => 31
  | 2 => if isLeap y then 29 else 28
  | 3 => 31
  | 4 => 30
  | 5 => 31
  | 6 => 30
  | 7 => 31
  | 8 => 31
  | 9 => 30
  | 10 => 31
  | 11 => 30
  | 12 => 31
  | _ => 0

def daysBeforeMonth (y : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => daysBeforeMonth y m + monthLen y m

def leapCountBefore (y : Nat) : Nat :=
  if y = 0 then 0 else (y - 1) / 4 - (y - 1) / 100 + (y - 1) / 400

def daysBeforeYear (y : Nat) : Nat :=
  if y = 0 then 0 else 365 * (y - 1) + leapCountBefore y

def ordinal (d : Date) : Nat :=
  daysBeforeYear d.y + daysBeforeMonth d.y d.m + d.d

def dayGap (a b : Date) : Nat :=
  if ordinal a <= ordinal b then ordinal b - ordinal a else ordinal a - ordinal b

def nextDate (d : Date) : Date :=
  if d.d < monthLen d.y d.m then
    { y := d.y, m := d.m, d := d.d + 1 }
  else if d.m < 12 then
    { y := d.y, m := d.m + 1, d := 1 }
  else
    { y := d.y + 1, m := 1, d := 1 }

def shiftDate : Nat → Date → Date
  | 0, d => d
  | k + 1, d => nextDate (shiftDate k d)

def beforeBirthday (base birth : Date) : Bool :=
  decide (base.m < birth.m ∨ (base.m = birth.m ∧ base.d < birth.d))

def ageOn (base birth : Date) : Nat :=
  if base.y <= birth.y then 0
  else if beforeBirthday base birth then base.y - birth.y - 1
  else base.y - birth.y

def ageBand (age : Nat) : AgeBand :=
  if age < 18 then .minor else if age < 60 then .adult else .senior

def evalTest (birth : Date) (workdays : List Date) (t : TestCase) : TestResult :=
  let age := ageOn t.base birth
  { age := age, band := ageBand age, workday := memBy t.event workdays }

def evalTestWith (shift : Nat) (birth : Date) (workdays : List Date) (t : TestCase) : TestResult :=
  evalTest (shiftDate shift birth) workdays
    { t with base := shiftDate shift t.base, event := shiftDate shift t.event }

def entitySurface (e : Entity) (lang : Lang) : Nat :=
  match lang with
  | .zh => e.zh
  | .en => e.en

def candSurface (c : Cand) (lang : Lang) : Nat :=
  match lang with
  | .zh => c.zhFake
  | .en => c.enFake

def originalCodes : List Entity → List Nat
  | [] => []
  | e :: es => e.id :: e.zh :: e.en :: originalCodes es

def findEntity (xs : List Entity) (id : Nat) : Option Entity :=
  match xs with
  | [] => none
  | e :: es => if e.id = id then some e else findEntity es id

def findCand (choices : List Cand) (ent : Nat) : Option Cand :=
  match choices with
  | [] => none
  | c :: cs => if c.ent = ent then some c else findCand cs ent

theorem findCand_some_mem {choices : List Cand} {ent : Nat} {c : Cand}
    (h : findCand choices ent = some c) : c ∈ choices := by
  induction choices with
  | nil =>
      simp [findCand] at h
  | cons d ds ih =>
      unfold findCand at h
      by_cases hd : d.ent = ent
      · simp [hd] at h
        cases h
        rw [List.mem_cons]
        exact Or.inl rfl
      · simp [hd] at h
        rw [List.mem_cons]
        exact Or.inr (ih h)

def hasChoice (choices : List Cand) (ent : Nat) : Bool :=
  match findCand choices ent with
  | some _ => true
  | none => false

theorem hasChoice_true {choices : List Cand} {ent : Nat}
    (h : hasChoice choices ent = true) : ∃ c, findCand choices ent = some c := by
  unfold hasChoice at h
  cases hc : findCand choices ent with
  | none =>
      simp [hc] at h
  | some c =>
      exact ⟨c, rfl⟩

def choicesTableTest (w : World) (c : Cand) : Bool :=
  memBy c w.cands

def choicesTableOk (w : World) (p : Plan) : Bool :=
  allB (choicesTableTest w) p.choices

def choicesTableViolation (w : World) (p : Plan) : Option Violation :=
  firstBad (choicesTableTest w) (fun c => Violation.choiceNotInTable c.ent) p.choices

theorem choicesTable_ok_iff_violation (w : World) (p : Plan) :
    choicesTableOk w p = true ↔ choicesTableViolation w p = none := by
  unfold choicesTableOk choicesTableViolation
  exact (firstBad_none_iff_allB (choicesTableTest w)
    (fun c => Violation.choiceNotInTable c.ent) p.choices).symm

def fakeSafeTest (w : World) (c : Cand) : Bool :=
  memBy c.fake w.allowedFakes && (!(memBy c.fake (originalCodes w.entities)))

def fakeSafeOk (w : World) (p : Plan) : Bool :=
  allB (fakeSafeTest w) p.choices

def fakeSafeViolation (w : World) (p : Plan) : Option Violation :=
  firstBad (fakeSafeTest w) (fun c => Violation.unsafeFake c.ent c.fake) p.choices

theorem fakeSafe_ok_iff_violation (w : World) (p : Plan) :
    fakeSafeOk w p = true ↔ fakeSafeViolation w p = none := by
  unfold fakeSafeOk fakeSafeViolation
  exact (firstBad_none_iff_allB (fakeSafeTest w)
    (fun c => Violation.unsafeFake c.ent c.fake) p.choices).symm

def entityCoverTest (w : World) (p : Plan) (e : Entity) : Bool :=
  let _ := w
  hasChoice p.choices e.id

def entityCoverOk (w : World) (p : Plan) : Bool :=
  allB (entityCoverTest w p) w.entities

def entityCoverViolation (w : World) (p : Plan) : Option Violation :=
  firstBad (entityCoverTest w p) (fun e => Violation.missingChoice e.id) w.entities

theorem entityCover_ok_iff_violation (w : World) (p : Plan) :
    entityCoverOk w p = true ↔ entityCoverViolation w p = none := by
  unfold entityCoverOk entityCoverViolation
  exact (firstBad_none_iff_allB (entityCoverTest w p)
    (fun e => Violation.missingChoice e.id) w.entities).symm

def pairDistinctOk (choices : List Cand) (pair : Nat × Nat) : Bool :=
  match findCand choices pair.1, findCand choices pair.2 with
  | some a, some b => decide (a.fake ≠ b.fake)
  | _, _ => false

def distinctPairTest (p : Plan) (pair : Nat × Nat) : Bool :=
  pairDistinctOk p.choices pair

def distinctOk (w : World) (p : Plan) : Bool :=
  allB (distinctPairTest p) w.mustDistinct

def distinctViolation (w : World) (p : Plan) : Option Violation :=
  firstBad (distinctPairTest p) (fun pair => Violation.merged pair.1 pair.2) w.mustDistinct

theorem distinct_ok_iff_violation (w : World) (p : Plan) :
    distinctOk w p = true ↔ distinctViolation w p = none := by
  unfold distinctOk distinctViolation
  exact (firstBad_none_iff_allB (distinctPairTest p)
    (fun pair => Violation.merged pair.1 pair.2) w.mustDistinct).symm

def occSafe (w : World) (p : Plan) (o : Occ) : Bool :=
  match findEntity w.entities o.ent with
  | none => false
  | some e =>
      match findCand p.choices o.ent with
      | none => false
      | some c =>
          decide (o.surface = entitySurface e o.lang) &&
          (!(memBy (candSurface c o.lang) (originalCodes w.entities)))

def occOk (w : World) (p : Plan) : Bool :=
  allB (occSafe w p) w.occs

def occViolation (w : World) (p : Plan) : Option Violation :=
  firstBad (occSafe w p) (fun o => Violation.badOccurrence o.doc o.pos) w.occs

theorem occ_ok_iff_violation (w : World) (p : Plan) :
    occOk w p = true ↔ occViolation w p = none := by
  unfold occOk occViolation
  exact (firstBad_none_iff_allB (occSafe w p)
    (fun o => Violation.badOccurrence o.doc o.pos) w.occs).symm

def edgeSafe (w : World) (p : Plan) (e : Edge) : Bool :=
  let _ := w
  hasChoice p.choices e.srcEnt && hasChoice p.choices e.dstEnt

def edgeOk (w : World) (p : Plan) : Bool :=
  allB (edgeSafe w p) w.edges

def edgeViolation (w : World) (p : Plan) : Option Violation :=
  firstBad (edgeSafe w p) (fun e => Violation.badEdge e.id) w.edges

theorem edge_ok_iff_violation (w : World) (p : Plan) :
    edgeOk w p = true ↔ edgeViolation w p = none := by
  unfold edgeOk edgeViolation
  exact (firstBad_none_iff_allB (edgeSafe w p)
    (fun e => Violation.badEdge e.id) w.edges).symm

def gapSafe (shift : Nat) (pair : Date × Date) : Bool :=
  decide (dayGap (shiftDate shift pair.1) (shiftDate shift pair.2) =
    dayGap pair.1 pair.2)

def gapOk (w : World) (p : Plan) : Bool :=
  allB (gapSafe p.shift) w.gapPairs

def gapViolation (w : World) (p : Plan) : Option Violation :=
  firstBad (gapSafe p.shift) (fun pair => Violation.badGap pair.1 pair.2) w.gapPairs

theorem gap_ok_iff_violation (w : World) (p : Plan) :
    gapOk w p = true ↔ gapViolation w p = none := by
  unfold gapOk gapViolation
  exact (firstBad_none_iff_allB (gapSafe p.shift)
    (fun pair => Violation.badGap pair.1 pair.2) w.gapPairs).symm

def testSafe (w : World) (p : Plan) (t : TestCase) : Bool :=
  match findEntity w.entities t.ent with
  | none => false
  | some e =>
      match findCand p.choices t.ent with
      | none => false
      | some _ =>
          decide (evalTestWith p.shift e.birth w.workdays t = t.expected) &&
          decide (evalTest e.birth w.workdays t = t.expected)

def testOk (w : World) (p : Plan) : Bool :=
  allB (testSafe w p) w.tests

def testViolation (w : World) (p : Plan) : Option Violation :=
  firstBad (testSafe w p) (fun t => Violation.badTest t.id) w.tests

theorem test_ok_iff_violation (w : World) (p : Plan) :
    testOk w p = true ↔ testViolation w p = none := by
  unfold testOk testViolation
  exact (firstBad_none_iff_allB (testSafe w p)
    (fun t => Violation.badTest t.id) w.tests).symm

def checkPlan (w : World) (p : Plan) : Bool :=
  choicesTableOk w p &&
  (fakeSafeOk w p &&
  (entityCoverOk w p &&
  (distinctOk w p &&
  (occOk w p &&
  (edgeOk w p &&
  (gapOk w p && testOk w p))))))

def violation? (w : World) (p : Plan) : Option Violation :=
  firstSome [
    choicesTableViolation w p,
    fakeSafeViolation w p,
    entityCoverViolation w p,
    distinctViolation w p,
    occViolation w p,
    edgeViolation w p,
    gapViolation w p,
    testViolation w p
  ]

theorem checkPlan_all (h : checkPlan w p = true) :
    choicesTableOk w p = true ∧ fakeSafeOk w p = true ∧ entityCoverOk w p = true ∧
    distinctOk w p = true ∧ occOk w p = true ∧ edgeOk w p = true ∧
    gapOk w p = true ∧ testOk w p = true := by
  unfold checkPlan at h
  have h1 := bool_and_left_true h
  have hr1 := bool_and_right_true h
  have h2 := bool_and_left_true hr1
  have hr2 := bool_and_right_true hr1
  have h3 := bool_and_left_true hr2
  have hr3 := bool_and_right_true hr2
  have h4 := bool_and_left_true hr3
  have hr4 := bool_and_right_true hr3
  have h5 := bool_and_left_true hr4
  have hr5 := bool_and_right_true hr4
  have h6 := bool_and_left_true hr5
  have hr6 := bool_and_right_true hr5
  have h7 := bool_and_left_true hr6
  have h8 := bool_and_right_true hr6
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem checkPlan_of_violation_none {w : World} {p : Plan}
    (h : violation? w p = none) : checkPlan w p = true := by
  unfold violation? at h
  rw [firstSome_eq_none_iff] at h
  have hv1 : choicesTableViolation w p = none :=
    h (choicesTableViolation w p) (by simp)
  have hv2 : fakeSafeViolation w p = none :=
    h (fakeSafeViolation w p) (by simp)
  have hv3 : entityCoverViolation w p = none :=
    h (entityCoverViolation w p) (by simp)
  have hv4 : distinctViolation w p = none :=
    h (distinctViolation w p) (by simp)
  have hv5 : occViolation w p = none :=
    h (occViolation w p) (by simp)
  have hv6 : edgeViolation w p = none :=
    h (edgeViolation w p) (by simp)
  have hv7 : gapViolation w p = none :=
    h (gapViolation w p) (by simp)
  have hv8 : testViolation w p = none :=
    h (testViolation w p) (by simp)
  have h1 := (choicesTable_ok_iff_violation w p).mpr hv1
  have h2 := (fakeSafe_ok_iff_violation w p).mpr hv2
  have h3 := (entityCover_ok_iff_violation w p).mpr hv3
  have h4 := (distinct_ok_iff_violation w p).mpr hv4
  have h5 := (occ_ok_iff_violation w p).mpr hv5
  have h6 := (edge_ok_iff_violation w p).mpr hv6
  have h7 := (gap_ok_iff_violation w p).mpr hv7
  have h8 := (test_ok_iff_violation w p).mpr hv8
  unfold checkPlan
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  rfl

theorem checkPlan_false_has_violation {w : World} {p : Plan}
    (h : checkPlan w p = false) : ∃ v, violation? w p = some v := by
  cases hv : violation? w p with
  | none =>
      have hcp : checkPlan w p = true := checkPlan_of_violation_none hv
      rw [hcp] at h
      cases h
  | some v =>
      exact ⟨v, rfl⟩

def mapEnt (p : Plan) (ent : Nat) : Nat :=
  match findCand p.choices ent with
  | some c => c.fake
  | none => ent

def mapEdge (p : Plan) (e : Edge) : Edge :=
  { e with srcEnt := mapEnt p e.srcEnt, dstEnt := mapEnt p e.dstEnt }

def redactedEdges (w : World) (p : Plan) : List Edge :=
  w.edges.map (mapEdge p)

def occFake (p : Plan) (o : Occ) : Option Nat :=
  match findCand p.choices o.ent with
  | some c => some c.fake
  | none => none

def zhOccOk (w : World) (p : Plan) : Bool :=
  allB (fun o =>
    match o.lang with
    | .zh => occSafe w p o
    | .en => true) w.occs

theorem qualified_choice_from_table (h : checkPlan w p = true) {c : Cand}
    (hc : c ∈ p.choices) : c ∈ w.cands := by
  rcases checkPlan_all h with ⟨hChoices, _, _, _, _, _, _, _⟩
  unfold choicesTableOk at hChoices
  have hcOk := (allB_true_iff (choicesTableTest w) p.choices).mp hChoices c hc
  unfold choicesTableTest at hcOk
  exact (memBy_true_iff c w.cands).mp hcOk

theorem qualified_fictitious_id (h : checkPlan w p = true) {c : Cand}
    (hc : c ∈ p.choices) :
    c.fake ∈ w.allowedFakes ∧ c.fake ∉ originalCodes w.entities := by
  rcases checkPlan_all h with ⟨_, hFake, _, _, _, _, _, _⟩
  unfold fakeSafeOk at hFake
  have hsafe := (allB_true_iff (fakeSafeTest w) p.choices).mp hFake c hc
  unfold fakeSafeTest at hsafe
  have hallowedBool := bool_and_left_true hsafe
  have hnotBool := bool_and_right_true hsafe
  have hmemFalse : memBy c.fake (originalCodes w.entities) = false := bool_not_true hnotBool
  exact ⟨(memBy_true_iff c.fake w.allowedFakes).mp hallowedBool,
    (memBy_false_iff c.fake (originalCodes w.entities)).mp hmemFalse⟩

theorem qualified_entity_has_choice (h : checkPlan w p = true) {e : Entity}
    (he : e ∈ w.entities) : ∃ c, findCand p.choices e.id = some c := by
  rcases checkPlan_all h with ⟨_, _, hCover, _, _, _, _, _⟩
  unfold entityCoverOk at hCover
  have hc := (allB_true_iff (entityCoverTest w p) w.entities).mp hCover e he
  unfold entityCoverTest at hc
  exact hasChoice_true hc

theorem qualified_no_merge (h : checkPlan w p = true) {a b : Nat}
    (hab : (a, b) ∈ w.mustDistinct) {ca cb : Cand}
    (hca : findCand p.choices a = some ca) (hcb : findCand p.choices b = some cb) :
    ca.fake ≠ cb.fake := by
  rcases checkPlan_all h with ⟨_, _, _, hDistinct, _, _, _, _⟩
  unfold distinctOk at hDistinct
  have hpair := (allB_true_iff (distinctPairTest p) w.mustDistinct).mp hDistinct (a, b) hab
  unfold distinctPairTest pairDistinctOk at hpair
  dsimp only at hpair
  simp only [hca, hcb] at hpair
  exact of_decide_eq_true hpair

theorem qualified_occ (h : checkPlan w p = true) {o : Occ} (ho : o ∈ w.occs) :
    ∃ e c, findEntity w.entities o.ent = some e ∧ findCand p.choices o.ent = some c ∧
      o.surface = entitySurface e o.lang ∧
      candSurface c o.lang ∉ originalCodes w.entities := by
  rcases checkPlan_all h with ⟨_, _, _, _, hOcc, _, _, _⟩
  unfold occOk at hOcc
  have hsafe := (allB_true_iff (occSafe w p) w.occs).mp hOcc o ho
  unfold occSafe at hsafe
  cases he : findEntity w.entities o.ent with
  | none =>
      rw [he] at hsafe
      cases hsafe
  | some e =>
      rw [he] at hsafe
      cases hc : findCand p.choices o.ent with
      | none =>
          rw [hc] at hsafe
          cases hsafe
      | some c =>
          rw [hc] at hsafe
          have hsurfDec := bool_and_left_true hsafe
          have hsurf : o.surface = entitySurface e o.lang := of_decide_eq_true hsurfDec
          have hnotBool := bool_and_right_true hsafe
          have hmemFalse : memBy (candSurface c o.lang) (originalCodes w.entities) = false :=
            bool_not_true hnotBool
          exact ⟨e, c, rfl, rfl, hsurf,
            (memBy_false_iff (candSurface c o.lang) (originalCodes w.entities)).mp hmemFalse⟩

theorem qualified_same_entity_consistent (h : checkPlan w p = true)
    {o1 o2 : Occ} (ho1 : o1 ∈ w.occs) (ho2 : o2 ∈ w.occs) (hent : o1.ent = o2.ent) :
    occFake p o1 = occFake p o2 ∧ ∃ f, occFake p o1 = some f := by
  rcases qualified_occ h ho1 with ⟨e1, c1, he1, hc1, hsurf1, hnot1⟩
  rcases qualified_occ h ho2 with ⟨e2, c2, he2, hc2, hsurf2, hnot2⟩
  have same : c1 = c2 := by
    rw [hent, hc2] at hc1
    exact (Option.some.inj hc1).symm
  exact ⟨by simp [occFake, hc1, hc2, same], ⟨c1.fake, by simp [occFake, hc1]⟩⟩

theorem qualified_occ_fictitious (h : checkPlan w p = true) {o : Occ}
    (ho : o ∈ w.occs) :
    ∃ c, findCand p.choices o.ent = some c ∧
      c.fake ∈ w.allowedFakes ∧ c.fake ∉ originalCodes w.entities := by
  rcases qualified_occ h ho with ⟨e, c, he, hc, hsurf, hnot⟩
  have hcmem : c ∈ p.choices := findCand_some_mem hc
  rcases qualified_fictitious_id h hcmem with ⟨hallow, hfresh⟩
  exact ⟨c, hc, hallow, hfresh⟩

theorem qualified_edge_endpoints (h : checkPlan w p = true) {e : Edge}
    (he : e ∈ w.edges) :
    (∃ c, findCand p.choices e.srcEnt = some c) ∧
    (∃ c, findCand p.choices e.dstEnt = some c) := by
  rcases checkPlan_all h with ⟨_, _, _, _, _, hEdge, _, _⟩
  unfold edgeOk at hEdge
  have hsafe := (allB_true_iff (edgeSafe w p) w.edges).mp hEdge e he
  unfold edgeSafe at hsafe
  exact ⟨hasChoice_true (bool_and_left_true hsafe),
    hasChoice_true (bool_and_right_true hsafe)⟩

theorem qualified_edges_preserved (h : checkPlan w p = true) {e : Edge}
    (he : e ∈ w.edges) :
    ∃ e' ∈ redactedEdges w p,
      e'.id = e.id ∧ e'.srcEnt = mapEnt p e.srcEnt ∧
      e'.dstEnt = mapEnt p e.dstEnt ∧ e'.kind = e.kind ∧ e'.amount = e.amount := by
  rcases qualified_edge_endpoints h he with ⟨⟨cs, hcs⟩, ⟨ct, hct⟩⟩
  have hs : mapEnt p e.srcEnt = cs.fake := by simp [mapEnt, hcs]
  have ht : mapEnt p e.dstEnt = ct.fake := by simp [mapEnt, hct]
  refine ⟨{ e with srcEnt := cs.fake, dstEnt := ct.fake }, ?_, rfl,
    hs.symm, ht.symm, rfl, rfl⟩
  rw [redactedEdges, List.mem_map]
  exact ⟨e, he, by simp [mapEdge, hs, ht]⟩

theorem qualified_gaps_preserved (h : checkPlan w p = true) {a b : Date}
    (hab : (a, b) ∈ w.gapPairs) :
    dayGap (shiftDate p.shift a) (shiftDate p.shift b) = dayGap a b := by
  rcases checkPlan_all h with ⟨_, _, _, _, _, _, hGap, _⟩
  unfold gapOk at hGap
  have hpair := (allB_true_iff (gapSafe p.shift) w.gapPairs).mp hGap (a, b) hab
  unfold gapSafe at hpair
  exact of_decide_eq_true hpair

theorem qualified_tests_faithful (h : checkPlan w p = true) {t : TestCase}
    (ht : t ∈ w.tests) :
    ∃ e c, findEntity w.entities t.ent = some e ∧ findCand p.choices t.ent = some c ∧
      evalTestWith p.shift e.birth w.workdays t = t.expected ∧
      evalTestWith p.shift e.birth w.workdays t = evalTest e.birth w.workdays t := by
  rcases checkPlan_all h with ⟨_, _, _, _, _, _, _, hTest⟩
  unfold testOk at hTest
  have hsafe := (allB_true_iff (testSafe w p) w.tests).mp hTest t ht
  unfold testSafe at hsafe
  cases he : findEntity w.entities t.ent with
  | none =>
      rw [he] at hsafe
      cases hsafe
  | some e =>
      rw [he] at hsafe
      cases hc : findCand p.choices t.ent with
      | none =>
          rw [hc] at hsafe
          cases hsafe
      | some c =>
          rw [hc] at hsafe
          have hshift : evalTestWith p.shift e.birth w.workdays t = t.expected :=
            of_decide_eq_true (bool_and_left_true hsafe)
          have horig : evalTest e.birth w.workdays t = t.expected :=
            of_decide_eq_true (bool_and_right_true hsafe)
          exact ⟨e, c, rfl, rfl, hshift, hshift.trans horig.symm⟩

theorem qualified_preserves_all_edges (h : checkPlan w p = true) :
    ∀ e, e ∈ w.edges → ∃ e' ∈ redactedEdges w p,
      e'.srcEnt = mapEnt p e.srcEnt ∧ e'.dstEnt = mapEnt p e.dstEnt ∧
      e'.amount = e.amount ∧ e'.kind = e.kind := by
  intro e he
  rcases qualified_edges_preserved h he with ⟨e', he', hid, hsrc, hdst, hkind, hamount⟩
  exact ⟨e', he', hsrc, hdst, hamount, hkind⟩

theorem qualified_preserves_all_tests (h : checkPlan w p = true) :
    ∀ t, t ∈ w.tests → ∃ e, findEntity w.entities t.ent = some e ∧
      evalTestWith p.shift e.birth w.workdays t = t.expected ∧
      evalTestWith p.shift e.birth w.workdays t = evalTest e.birth w.workdays t := by
  intro t ht
  rcases qualified_tests_faithful h ht with ⟨e, c, he, hc, hshift, heq⟩
  exact ⟨e, he, hshift, heq⟩

def filterPlans (w : World) : List Plan → List Plan
  | [] => []
  | p :: ps =>
      match checkPlan w p with
      | true => p :: filterPlans w ps
      | false => filterPlans w ps

theorem filterPlans_sound {w : World} {p : Plan} {ps : List Plan}
    (h : p ∈ filterPlans w ps) : p ∈ ps ∧ checkPlan w p = true := by
  induction ps with
  | nil =>
      simp [filterPlans] at h
  | cons q qs ih =>
      unfold filterPlans at h
      cases hq : checkPlan w q with
      | false =>
          simp only [hq] at h
          rcases ih h with ⟨hpqs, hpok⟩
          exact ⟨by rw [List.mem_cons]; exact Or.inr hpqs, hpok⟩
      | true =>
          simp only [hq] at h
          rw [List.mem_cons] at h
          rcases h with hpq | hmem
          · rw [hpq]
            exact ⟨by rw [List.mem_cons]; exact Or.inl rfl, hq⟩
          · rcases ih hmem with ⟨hpqs, hpok⟩
            exact ⟨by rw [List.mem_cons]; exact Or.inr hpqs, hpok⟩

def birthA : Date := { y := 1999, m := 3, d := 2 }
def baseA : Date := { y := 2017, m := 3, d := 1 }
def birthB : Date := { y := 2000, m := 3, d := 1 }
def baseB : Date := { y := 2018, m := 3, d := 1 }

theorem gap_preserved_but_birthday_and_workday_change :
    dayGap birthA baseA = dayGap birthB baseB ∧
    beforeBirthday baseA birthA = true ∧
    beforeBirthday baseB birthB = false ∧
    ageBand (ageOn baseA birthA) = AgeBand.minor ∧
    ageBand (ageOn baseB birthB) = AgeBand.adult ∧
    memBy baseA [baseB] = false ∧
    memBy baseB [baseB] = true := by
  decide

def exEntity : Entity := { id := 1, zh := 10, en := 11, birth := birthA }

def exCand : Cand := { ent := 1, fake := 100, zhFake := 200, enFake := 201 }

def exWorld : World := {
  entities := [exEntity],
  occs := [
    { doc := 1, pos := 1, ent := 1, lang := .zh, surface := 10 },
    { doc := 1, pos := 2, ent := 1, lang := .en, surface := 11 }
  ],
  edges := [
    { id := 7, srcDoc := 1, dstDoc := 1, srcEnt := 1, dstEnt := 1, kind := 3, amount := 500 }
  ],
  mustDistinct := [],
  cands := [exCand],
  allowedFakes := [100],
  workdays := [baseB],
  tests := [
    { id := 1, ent := 1, base := baseA, event := baseA,
      expected := { age := 17, band := AgeBand.minor, workday := false } }
  ],
  gapPairs := [(birthA, baseA)]
}

def exPlan : Plan := { shift := 365, choices := [exCand] }

set_option maxRecDepth 8192 in
theorem example_gap_passes_but_test_located :
    gapOk exWorld exPlan = true ∧
    checkPlan exWorld exPlan = false ∧
    violation? exWorld exPlan = some (Violation.badTest 1) := by
  decide

def leakCand : Cand := { ent := 1, fake := 100, zhFake := 200, enFake := 11 }

def leakWorld : World := {
  entities := [exEntity],
  occs := [
    { doc := 1, pos := 1, ent := 1, lang := .zh, surface := 10 },
    { doc := 1, pos := 2, ent := 1, lang := .en, surface := 11 }
  ],
  edges := [],
  mustDistinct := [],
  cands := [leakCand],
  allowedFakes := [100],
  workdays := [],
  tests := [],
  gapPairs := []
}

def leakPlan : Plan := { shift := 0, choices := [leakCand] }

theorem changing_only_zh_leaks_english :
    zhOccOk leakWorld leakPlan = true ∧
    occOk leakWorld leakPlan = false ∧
    checkPlan leakWorld leakPlan = false ∧
    violation? leakWorld leakPlan = some (Violation.badOccurrence 1 2) ∧
    leakCand.enFake = exEntity.en := by
  decide

end LinkedRedactionCheck
