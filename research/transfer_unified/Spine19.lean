import Closure18

namespace Spine19
open LegalAnonymizer.Spec.DistillationBound
export LegalAnonymizer.Spec.DistillationBound
  (iabs iabs_nonneg iabs_sub_comm iabs_triangle iabs_reverse_triangle iabs_le_iff iabs_mul iabs_mul_le)

abbrev _root_.Cell18.iabs : Int → Int := LegalAnonymizer.Spec.DistillationBound.iabs

/-! ## 1. Shared Exact Arithmetic Helpers & Cell18 Piecewise-Linear Bridge -/

theorem scale_mul_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h1 : 1 * b ≤ a * b := Nat.mul_le_mul_right b ha
  have hb1 : b = 1 * b := by omega
  rw [← hb1] at h1
  exact Nat.lt_of_lt_of_le hb h1

/-- Exact rational carrier `num / scale` with positive denominator `0 < scale`,
    using pure `Init` integer and natural arithmetic. -/
structure ScaledQ19 where
  num      : Int
  scale    : Nat
  scalePos : 0 < scale

instance : DecidableEq ScaledQ19 := fun a b =>
  match a, b with
  | ⟨n1, s1, _⟩, ⟨n2, s2, _⟩ =>
    if h : n1 = n2 ∧ s1 = s2 then
      isTrue (by rcases h with ⟨h1, h2⟩; subst h1; subst h2; rfl)
    else
      isFalse (by intro heq; cases heq; exact h ⟨rfl, rfl⟩)

def ScaledQ19.denInt (q : ScaledQ19) : Int :=
  (q.scale : Int)

theorem scaledQ19_denInt_pos (q : ScaledQ19) : 0 < q.denInt := by
  unfold ScaledQ19.denInt
  have h := q.scalePos
  omega

def ScaledQ19.ofInt (z : Int) : ScaledQ19 :=
  ⟨z, 1, by omega⟩

def ScaledQ19.eqVal (a b : ScaledQ19) : Prop :=
  a.num * (b.scale : Int) = b.num * (a.scale : Int)

def ScaledQ19.leVal (a b : ScaledQ19) : Prop :=
  a.num * (b.scale : Int) ≤ b.num * (a.scale : Int)

def ScaledQ19.ltVal (a b : ScaledQ19) : Prop :=
  a.num * (b.scale : Int) < b.num * (a.scale : Int)

def ScaledQ19.add (a b : ScaledQ19) : ScaledQ19 :=
  ⟨a.num * (b.scale : Int) + b.num * (a.scale : Int),
   a.scale * b.scale,
   scale_mul_pos a.scalePos b.scalePos⟩

def ScaledQ19.sub (a b : ScaledQ19) : ScaledQ19 :=
  ⟨a.num * (b.scale : Int) - b.num * (a.scale : Int),
   a.scale * b.scale,
   scale_mul_pos a.scalePos b.scalePos⟩

def ScaledQ19.mul (a b : ScaledQ19) : ScaledQ19 :=
  ⟨a.num * b.num,
   a.scale * b.scale,
   scale_mul_pos a.scalePos b.scalePos⟩

def ScaledQ19.abs (a : ScaledQ19) : ScaledQ19 :=
  ⟨iabs a.num, a.scale, a.scalePos⟩

def ScaledQ19.roundNearest (a : ScaledQ19) : Int :=
  Delta.nearest a.denInt a.num

@[simp]
theorem scaledQ19_ofInt_num (z : Int) : (ScaledQ19.ofInt z).num = z := rfl

@[simp]
theorem scaledQ19_ofInt_scale (z : Int) : (ScaledQ19.ofInt z).scale = 1 := rfl

theorem scaledQ19_eqVal_refl (a : ScaledQ19) : a.eqVal a := rfl

theorem scaledQ19_eqVal_symm {a b : ScaledQ19} (h : a.eqVal b) : b.eqVal a :=
  h.symm

theorem scaledQ19_leVal_refl (a : ScaledQ19) : a.leVal a :=
  Int.le_refl _

theorem scaledQ19_roundNearest_gap (a : ScaledQ19) :
    iabs (a.denInt * a.roundNearest - a.num) ≤ a.denInt / 2 :=
  Interval.halfUnit a.denInt a.num (scaledQ19_denInt_pos a)

theorem iabs_add_le (a b : Int) : iabs (a + b) ≤ iabs a + iabs b := by
  unfold iabs
  split <;> split <;> split <;> omega

@[simp]
theorem iabs_zero : iabs 0 = 0 := rfl

@[simp]
theorem nearest_one (z : Int) : Delta.nearest 1 z = z := by
  have h := Interval.exactScale 1 z (by omega)
  rw [Int.one_mul] at h
  exact h

/-- Total integer dot product on lists (unguarded reference helper; checked execution
    uses `dotIntChecked` below, which rejects any length mismatch with `none`). -/
def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotInt xs ys

@[simp]
theorem dotInt_nil_left (ys : List Int) : dotInt [] ys = 0 := rfl

@[simp]
theorem dotInt_nil_right (xs : List Int) : dotInt xs [] = 0 := by
  cases xs <;> rfl

@[simp]
theorem dotInt_cons (x : Int) (xs : List Int) (y : Int) (ys : List Int) :
    dotInt (x :: xs) (y :: ys) = x * y + dotInt xs ys := rfl

theorem dotInt_comm (xs : List Int) : ∀ (ys : List Int), dotInt xs ys = dotInt ys xs := by
  induction xs with
  | nil =>
    intro ys
    simp
  | cons x xs ih =>
    intro ys
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [dotInt_cons]
      rw [Int.mul_comm x y, ih ys]

/-- Strict non-truncating integer dot product: returns `none` whenever lengths differ. -/
def dotIntChecked : List Int → List Int → Option Int
  | [], [] => some 0
  | w :: ws, x :: xs =>
    match dotIntChecked ws xs with
    | some rest => some (w * x + rest)
    | none => none
  | _, _ => none

theorem dotIntChecked_eq_some (ws : List Int) :
    ∀ (xs : List Int), ws.length = xs.length → dotIntChecked ws xs = some (dotInt ws xs) := by
  induction ws with
  | nil =>
    intro xs hlen
    cases xs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons w wsTail ih =>
    intro xs hlen
    cases xs with
    | nil => simp at hlen
    | cons x xsTail =>
      simp only [List.length_cons] at hlen
      have hrec := ih xsTail (by omega)
      simp only [dotIntChecked, hrec, dotInt_cons]

theorem dotIntChecked_some_implies (ws : List Int) :
    ∀ (xs : List Int) (v : Int),
      dotIntChecked ws xs = some v → ws.length = xs.length ∧ v = dotInt ws xs := by
  induction ws with
  | nil =>
    intro xs v h
    cases xs with
    | nil =>
      simp only [dotIntChecked, Option.some.injEq] at h
      exact ⟨rfl, h.symm⟩
    | cons _ _ =>
      simp [dotIntChecked] at h
  | cons w wsTail ih =>
    intro xs v h
    cases xs with
    | nil =>
      simp [dotIntChecked] at h
    | cons x xsTail =>
      simp only [dotIntChecked] at h
      cases hrec : dotIntChecked wsTail xsTail with
      | none =>
        rw [hrec] at h
        contradiction
      | some rest =>
        rw [hrec] at h
        have hinj : w * x + rest = v := Option.some.inj h
        obtain ⟨hlen, hval⟩ := ih xsTail rest hrec
        simp only [List.length_cons, hlen, dotInt_cons, ← hinj, hval]
        exact ⟨trivial, trivial⟩

theorem dotIntChecked_mismatch_none (ws xs : List Int) (hne : ws.length ≠ xs.length) :
    dotIntChecked ws xs = none := by
  cases h : dotIntChecked ws xs with
  | none => rfl
  | some v =>
    obtain ⟨hlen, _⟩ := dotIntChecked_some_implies ws xs v h
    exact False.elim (hne hlen)

/-- Total natural-number list sum. -/
def listSumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSumNat xs

@[simp]
theorem listSumNat_nil : listSumNat [] = 0 := rfl

@[simp]
theorem listSumNat_cons (x : Nat) (xs : List Nat) :
    listSumNat (x :: xs) = x + listSumNat xs := rfl

@[simp]
theorem listSumNat_append (xs ys : List Nat) :
    listSumNat (xs ++ ys) = listSumNat xs + listSumNat ys := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, listSumNat_cons, ih]
    omega

theorem mem_le_listSumNat {x : Nat} {xs : List Nat} (h : x ∈ xs) :
    x ≤ listSumNat xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    simp only [listSumNat_cons]
    rcases List.mem_cons.mp h with rfl | hm
    · omega
    · have hle := ih hm
      omega

/-- Total integer list sum. -/
def listSumInt : List Int → Int
  | [] => 0
  | x :: xs => x + listSumInt xs

@[simp]
theorem listSumInt_nil : listSumInt [] = 0 := rfl

@[simp]
theorem listSumInt_cons (x : Int) (xs : List Int) :
    listSumInt (x :: xs) = x + listSumInt xs := rfl

@[simp]
theorem listSumInt_append (xs ys : List Int) :
    listSumInt (xs ++ ys) = listSumInt xs + listSumInt ys := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, listSumInt_cons, ih]
    omega

/-- L1 sum of absolute values on integer lists. -/
def l1AbsList : List Int → Int
  | [] => 0
  | x :: xs => iabs x + l1AbsList xs

@[simp]
theorem l1AbsList_nil : l1AbsList [] = 0 := rfl

@[simp]
theorem l1AbsList_cons (x : Int) (xs : List Int) :
    l1AbsList (x :: xs) = iabs x + l1AbsList xs := rfl

theorem l1AbsList_nonneg (xs : List Int) : 0 ≤ l1AbsList xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [l1AbsList_cons]
    have hx := iabs_nonneg x
    omega

theorem iabs_listSumInt_le (xs : List Int) : iabs (listSumInt xs) ≤ l1AbsList xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [listSumInt_cons, l1AbsList_cons]
    have h1 := iabs_add_le x (listSumInt xs)
    omega

/-- Maximum absolute value over an integer list (`0` on empty list). -/
def maxAbsList : List Int → Int
  | [] => 0
  | x :: xs =>
    let m := maxAbsList xs
    let a := iabs x
    if m ≤ a then a else m

@[simp]
theorem maxAbsList_nil : maxAbsList [] = 0 := rfl

@[simp]
theorem maxAbsList_cons (x : Int) (xs : List Int) :
    maxAbsList (x :: xs) = (if maxAbsList xs ≤ iabs x then iabs x else maxAbsList xs) := rfl

theorem maxAbsList_nonneg (xs : List Int) : 0 ≤ maxAbsList xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [maxAbsList_cons]
    have hx := iabs_nonneg x
    split <;> omega

theorem mem_iabs_le_maxAbsList {x : Int} {xs : List Int} (h : x ∈ xs) :
    iabs x ≤ maxAbsList xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    simp only [maxAbsList_cons]
    rcases List.mem_cons.mp h with rfl | hm
    · split <;> omega
    · have hle := ih hm
      split <;> omega

/-- Coordinatewise `L_infinity` closeness predicate for same-length integer vectors. -/
inductive VecClose19 (E : Int) : List Int → List Int → Prop where
  | nil : VecClose19 E [] []
  | cons {x y : Int} {xs ys : List Int} :
      iabs (x - y) ≤ E → VecClose19 E xs ys → VecClose19 E (x :: xs) (y :: ys)

theorem dotInt_perturbation_bound (ws : List Int) {xs ys : List Int} {E : Int}
    (hE : 0 ≤ E) (hclose : VecClose19 E xs ys) :
    iabs (dotInt ws xs - dotInt ws ys) ≤ l1AbsList ws * E := by
  induction hclose generalizing ws with
  | nil =>
    simp only [dotInt_nil_right, Int.sub_self, iabs_zero]
    exact Int.mul_nonneg (l1AbsList_nonneg ws) hE
  | @cons x y xsTail ysTail hxy _ ih =>
    cases ws with
    | nil =>
      simp
    | cons w wsTail =>
      simp only [dotInt_cons, l1AbsList_cons]
      have hsplit : (w * x + dotInt wsTail xsTail) - (w * y + dotInt wsTail ysTail) =
          w * (x - y) + (dotInt wsTail xsTail - dotInt wsTail ysTail) := by
        rw [Int.mul_sub]
        omega
      rw [hsplit]
      have h1 := iabs_add_le (w * (x - y)) (dotInt wsTail xsTail - dotInt wsTail ysTail)
      have h2 : iabs (w * (x - y)) ≤ iabs w * E := by
        rw [iabs_mul]
        exact Int.mul_le_mul_of_nonneg_left hxy (iabs_nonneg w)
      have h3 := ih wsTail
      rw [Int.add_mul]
      omega

/-- Strictly positive effective integer divisor for `scaleDiv : Nat`
    (`0` defaults safely to `1`; `n + 1` matches `Cell18.den n`). -/
def effScale19 (scaleDiv : Nat) : Int :=
  if scaleDiv = 0 then 1 else (scaleDiv : Int)

theorem effScale19_pos (scaleDiv : Nat) : 0 < effScale19 scaleDiv := by
  unfold effScale19
  split <;> omega

@[simp]
theorem effScale19_zero : effScale19 0 = 1 := rfl

@[simp]
theorem effScale19_one : effScale19 1 = 1 := rfl

@[simp]
theorem effScale19_succ (n : Nat) : effScale19 (n + 1) = Cell18.den n := by
  unfold effScale19 Cell18.den
  simp

/-- Piecewise-linear evaluator bridging `MultiOp19.pwlUnary` directly to `Cell18`. -/
def evalPWL19 (scaleDiv : Nat) (bias : Int) (knots : Cell18.Knots) (x : Int) : Int :=
  Delta.nearest (effScale19 scaleDiv) (bias + Cell18.pieces x knots)

theorem evalPWL19_eq_cell18_run (scalePred : Nat) (bias : Int) (knots : Cell18.Knots)
    (x y : Int) :
    evalPWL19 (scalePred + 1) bias knots x = Cell18.run x y (.line scalePred bias knots) := by
  unfold evalPWL19 Cell18.run
  rw [effScale19_succ]

theorem evalPWL19_lipschitz (scaleDiv : Nat) (bias : Int) (knots : Cell18.Knots)
    (x u r : Int) (hx : iabs (x - u) ≤ r) :
    iabs (evalPWL19 scaleDiv bias knots x - evalPWL19 scaleDiv bias knots u) ≤
      Interval.up (Cell18.variation knots * r) (effScale19 scaleDiv) := by
  have pos : 0 < effScale19 scaleDiv := effScale19_pos scaleDiv
  unfold evalPWL19
  refine Lattice.cast _ _ _ _ _ pos ?_ (Interval.enough _ _ pos)
  rw [show bias + Cell18.pieces x knots - (bias + Cell18.pieces u knots) =
    Cell18.pieces x knots - Cell18.pieces u knots by omega]
  exact Cell18.hinge x u r hx knots

/-! ## 2. Concrete Domain Ontology & Typed Workflow State Carriers -/

/-- Three-valued evidential judgment separating factual truth, evidential status,
    and procedural disposition. -/
inductive TriJudgment19 where
  | established
  | notEstablished
  | legallyUndetermined
  deriving DecidableEq

/-- Execution subsystem artifact role tag separating conditional evaluation,
    hypothetical candidate synthesis, and formal terminal delivery. -/
inductive EngineArtifactRole19 where
  | jcConditionalEval
  | skillHypotheticalCandidate
  | lhFormalDelivery
  deriving DecidableEq

/-- Three-layer conclusion category tag keeping normative rules, proved mathematical
    theorems, and empirical engineering measurements strictly separated. -/
inductive ConclusionLayer19 where
  | legalNormative
  | mathematicalProved
  | engineeringEmpirical
  deriving DecidableEq

/-- Unified open/closed enumeration carrier: preserves unknown extension codes explicitly
    without silently coercing them into closed substantive tags. -/
inductive OpenEnum (Closed : Type) where
  | known (val : Closed)
  | unknownExt (rawCode : Nat)
  deriving DecidableEq

/-- Rule applicability metadata with explicit effective temporal interval `[effFrom, effTo]`
    for non-retroactivity, authority rank, and required keys. -/
structure StatuteRule19 where
  ruleId   : Nat
  effFrom  : Int
  effTo    : Int
  authRank : Nat
  reqKeys  : List Nat
  deriving DecidableEq

def StatuteRule19.temporallyApplicable (r : StatuteRule19) (caseTime : Int) : Bool :=
  decide (r.effFrom ≤ caseTime ∧ caseTime ≤ r.effTo)

theorem statuteRule19_inapplicable_before {r : StatuteRule19} {caseTime : Int}
    (hbefore : caseTime < r.effFrom) :
    r.temporallyApplicable caseTime = false := by
  unfold StatuteRule19.temporallyApplicable
  cases h : decide (r.effFrom ≤ caseTime ∧ caseTime ≤ r.effTo) with
  | false => rfl
  | true =>
    have hok := of_decide_eq_true h
    exact absurd hbefore (by omega)

/-- Intertemporal and dual-clock context separating historical event span from
    knowledge cutoff time and preserving unknown intra-day ordering. -/
structure TemporalLawGamma19 where
  jurisdiction       : Nat
  stageCode          : OpenEnum Nat
  eventSpan          : Int × Int
  knowledgeCutoff    : Int
  intraDayOrderKnown : Bool
  adoptedRuleVersion : Nat
  deriving DecidableEq

def TemporalLawGamma19.spanWithinRule (g : TemporalLawGamma19) (r : StatuteRule19) : Bool :=
  decide (r.effFrom ≤ g.eventSpan.1 ∧ g.eventSpan.1 ≤ g.eventSpan.2 ∧ g.eventSpan.2 ≤ r.effTo)

/-- Provenance-bound evidence item carrier. -/
structure EvidenceItem19 where
  evId         : Nat
  sourceHash   : Nat
  parentId     : Option Nat
  validStamp   : Panel.Stamp
  eventTime    : Int
  authRank     : Nat
  claimKey     : Nat
  claimVal     : Int
  acknowledged : Bool
  deriving DecidableEq

/-- Conditional multi-debt line carrier: keeps distinct claims non-offsetting,
    separates acknowledged from unacknowledged receipts, and records base-deposit
    inclusion and excess-return basis flags. -/
structure ClaimDebt19 where
  debtId                : Nat
  principal             : Int
  penaltyCap            : Int
  acknowledgedReceipt   : Int
  unacknowledgedReceipt : Int
  distinctNoOffset      : Bool
  includesBaseDeposit   : Bool := false
  hasExcessReturnBasis  : Bool := false
  deriving DecidableEq

abbrev DebtLine19 := ClaimDebt19

def ClaimDebt19.confirmedBalance (c : ClaimDebt19) : Int :=
  Program.act true (c.principal - c.acknowledgedReceipt)

def ClaimDebt19.conditionalLowerBalance (c : ClaimDebt19) : Int :=
  Program.act true (c.principal - c.acknowledgedReceipt - c.unacknowledgedReceipt)

theorem claimDebt19_confirmedBalance_nonneg (c : ClaimDebt19) :
    0 ≤ c.confirmedBalance := by
  unfold ClaimDebt19.confirmedBalance Program.act Controlled.relu
  simp only [↓reduceIte]
  split <;> omega

/-- Normative determination status carrier, strictly separated from observational
    identification `Meaning.Record`. -/
inductive DetStatus19 where
  | determined (facts : List (Nat × Int)) (claims : List ClaimDebt19)
  | conflictUnresolved (claimKey : Nat) (evA evB : Nat)
  | missingRequired (missingKeys : List Nat)
  | openExtensionHold (rawCode : Nat)
  | temporalInapplicable (caseTime statuteFrom : Int)
  deriving DecidableEq

/-- Procedural phase node with descending rank for well-founded termination. -/
structure PhaseId19 where
  id         : Nat
  rank       : Nat
  isTerminal : Bool
  deriving DecidableEq

/-- Monotone latched execution mode (`primary` vs `fallback`). -/
inductive ExecMode19 where
  | primary
  | fallback
  deriving DecidableEq

/-- Unified concrete state extension `Y` instantiating `Clocked.State f Y`. -/
structure LegalStateExt19 where
  matterId        : Nat
  matterVersion   : Nat
  caseTime        : Int
  subjects        : List Nat
  relations       : List (Nat × Nat × Nat)
  evidenceLedger  : List EvidenceItem19
  identifiedView  : Meaning.Record
  determination   : DetStatus19
  phase           : PhaseId19
  authorityMask   : List Nat
  repairRemaining : Nat
  openObligations : List Nat
  mode            : ExecMode19
  stamp           : Panel.Stamp
  runId           : Nat := 0
  workChecklist   : List Nat := []
  artifactRole    : EngineArtifactRole19 := .jcConditionalEval
  deriving DecidableEq

/-- Unified concrete state connecting `Closure18` (`Clocked.State f Y`) and all downstream modules. -/
abbrev State19 (f : Origin.Image) := Clocked.State f LegalStateExt19

/-- Full world carrier separating observable input prefix from hidden target truth,
    private reference state, and external receipt stream. -/
structure World19 (f : Origin.Image) where
  xObs        : Clocked.Input f
  yGold       : Int
  teacherPriv : Int
  receipts    : Nat → Int

/-! ## 3. Cutset Representation & General Multi-Parent DAG Carriers -/

instance : DecidableEq Cell18.Box := fun a b =>
  match a, b with
  | ⟨lo1, hi1⟩, ⟨lo2, hi2⟩ =>
    if h : lo1 = lo2 ∧ hi1 = hi2 then
      isTrue (by rcases h with ⟨h1, h2⟩; subst h1; subst h2; rfl)
    else
      isFalse (by intro heq; cases heq; exact h ⟨rfl, rfl⟩)

/-- Quantized cutset representation carrier of dimension `dim` and per-coordinate
    bitwidth `bitWidth` (total bit capacity `dim * bitWidth`). -/
structure CutRepresentation19 where
  dim      : Nat
  bitWidth : Nat
  coords   : List Int
  deriving DecidableEq

/-- Signed `b`-bit lower bound (`0` when `b = 0`, `-2^(b-1)` when `b = m + 1`),
    so `[bitLo19 b, bitHi19 b)` contains exactly `2^b` integers for every `b : Nat`. -/
def bitLo19 : Nat → Int
  | 0 => 0
  | m + 1 => -(2 ^ m : Int)

/-- Signed `b`-bit exclusive upper bound (`1` when `b = 0`, `2^(b-1)` when `b = m + 1`). -/
def bitHi19 : Nat → Int
  | 0 => 1
  | m + 1 => (2 ^ m : Int)

def coordInBitRange19 (b : Nat) (x : Int) : Bool :=
  decide (bitLo19 b ≤ x ∧ x < bitHi19 b)

/-- Well-formedness & bitwidth range check for `CutRepresentation19`. -/
def inBitRange19 (c : CutRepresentation19) : Bool :=
  decide (c.coords.length = c.dim) && c.coords.all (coordInBitRange19 c.bitWidth)

private theorem int_pow_two_eq_nat (b : Nat) : (2 ^ b : Int) = ((2 ^ b : Nat) : Int) := by
  induction b with
  | zero => rfl
  | succ m ih =>
    rw [Int.pow_succ, Nat.pow_succ, ih]
    omega

theorem bitSpan19_eq (b : Nat) : bitHi19 b - bitLo19 b = ((2 ^ b : Nat) : Int) := by
  rw [← int_pow_two_eq_nat b]
  cases b with
  | zero => rfl
  | succ m =>
    simp only [bitLo19, bitHi19]
    rw [Int.pow_succ]
    omega

def encodeCoordNat19 (b : Nat) (x : Int) : Nat :=
  (x - bitLo19 b).toNat

theorem encodeCoordNat19_lt {b : Nat} {x : Int} (h : coordInBitRange19 b x = true) :
    encodeCoordNat19 b x < 2 ^ b := by
  simp only [coordInBitRange19, decide_eq_true_eq] at h
  have hspan := bitSpan19_eq b
  unfold encodeCoordNat19
  omega

theorem encodeCoordNat19_inj {b : Nat} {x y : Int}
    (hx : coordInBitRange19 b x = true) (hy : coordInBitRange19 b y = true)
    (heq : encodeCoordNat19 b x = encodeCoordNat19 b y) :
    x = y := by
  simp only [coordInBitRange19, decide_eq_true_eq] at hx hy
  unfold encodeCoordNat19 at heq
  omega

theorem inBitRange19_iff (c : CutRepresentation19) :
    inBitRange19 c = true ↔
      c.coords.length = c.dim ∧ ∀ x ∈ c.coords, bitLo19 c.bitWidth ≤ x ∧ x < bitHi19 c.bitWidth := by
  simp [inBitRange19, coordInBitRange19, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]

/-- Concrete multi-parent operator primitives with fixed arithmetic semantics:
    includes single-rounding post-dot `affineDot`, guarded quotient `layerNorm`
    (receiving centered numerator and square-root normalizer, with full end-to-end
    `k`-vector centering/variance/square-root decomposition given below),
    piecewise-linear `pwlUnary`, elementwise product, and multi-branch `residualAdd`. -/
inductive MultiOp19 where
  | inputSlot (idx : Nat)
  | constVal (w : Int)
  | affineDot (scaleDiv : Nat) (bias : Int) (weights : List Int)
  | elemMul (scaleDiv : Nat)
  | layerNorm (scaleDiv : Nat) (epsFloor : Nat) (gamma beta : Int)
  | pwlUnary (scaleDiv : Nat) (bias : Int) (knots : Cell18.Knots)
  | residualAdd
  deriving DecidableEq

/-- General multi-parent DAG node with arbitrary in-degree `parents : List Nat`,
    input boxes, local operator defect, per-parent first-order Jacobians, and second-order curvature. -/
structure MultiNode19 where
  parents   : List Nat
  op        : MultiOp19
  domainBox : List Cell18.Box
  localDef  : Nat
  jacobian  : List Int
  hessian2  : Nat
  deriving DecidableEq

abbrev MultiDAG19 := List MultiNode19

/-- Helper checking that every node at index `v ≥ base` only references parents `p < v`. -/
def isTopoFrom19 : Nat → MultiDAG19 → Bool
  | _, [] => true
  | v, node :: rest =>
    node.parents.all (fun p => decide (p < v)) && isTopoFrom19 (v + 1) rest

/-- Topological parent-order predicate on `MultiDAG19`:
    every node `v` only references parent indices `p ∈ node.parents` with `p < v`.
    (Full arity, input-slot, weight-length, and box-dimension validity is enforced
    by `WellFormedDAG19` and `evalMultiChecked19` / `evalMultiArrayChecked19` below.) -/
def IsTopologicalDAG19 (g : MultiDAG19) : Bool :=
  isTopoFrom19 0 g

private theorem isTopoFrom19_iff (base : Nat) (g : MultiDAG19) :
    isTopoFrom19 base g = true ↔
      ∀ (k : Nat) (node : MultiNode19), g[k]? = some node → ∀ p ∈ node.parents, p < base + k := by
  induction g generalizing base with
  | nil =>
    simp only [isTopoFrom19]
    constructor
    · intro _ k _ hk
      cases k <;> contradiction
    · intro _
      trivial
  | cons hd tl ih =>
    simp only [isTopoFrom19, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, ih (base + 1)]
    constructor
    · rintro ⟨hhd, htl⟩ k node hk p hp
      cases k with
      | zero =>
        have heq : hd = node := Option.some.inj hk
        subst heq
        have hlt := hhd p hp
        omega
      | succ kNext =>
        have hlt := htl kNext node hk p hp
        omega
    · intro hall
      refine ⟨?_, ?_⟩
      · intro p hp
        have hlt := hall 0 hd rfl p hp
        omega
      · intro kNext node hk p hp
        have hlt := hall (kNext + 1) node hk p hp
        omega

theorem isTopologicalDAG19_iff (g : MultiDAG19) :
    IsTopologicalDAG19 g = true ↔
      ∀ (v : Nat) (node : MultiNode19), g[v]? = some node → ∀ p ∈ node.parents, p < v := by
  unfold IsTopologicalDAG19
  rw [isTopoFrom19_iff 0 g]
  simp only [Nat.zero_add]

/-- Guarded positive denominator for the binary quotient step of `MultiOp19.layerNorm`:
    always `≥ effScale19 epsFloor ≥ 1`. -/
def layerNormRawMag19 (pVals : List Int) : Int :=
  match pVals with
  | _ :: d :: _ => iabs d
  | [u] => iabs u
  | [] => 0

def layerNormDenom19 (scaleDiv epsFloor : Nat) (pVals : List Int) : Int :=
  let floorPos := effScale19 epsFloor
  let rawDen := layerNormRawMag19 pVals
  (if rawDen < floorPos then floorPos else rawDen) * effScale19 scaleDiv

theorem layerNormDenom19_pos (scaleDiv epsFloor : Nat) (pVals : List Int) :
    0 < layerNormDenom19 scaleDiv epsFloor pVals := by
  unfold layerNormDenom19
  dsimp only
  have hf : 0 < effScale19 epsFloor := effScale19_pos epsFloor
  have hs : 0 < effScale19 scaleDiv := effScale19_pos scaleDiv
  have hc : 1 ≤ (if layerNormRawMag19 pVals < effScale19 epsFloor
      then effScale19 epsFloor else layerNormRawMag19 pVals) := by
    split <;> omega
  have hmul := Int.mul_le_mul_of_nonneg_right hc (show 0 ≤ effScale19 scaleDiv by omega)
  rw [Int.one_mul] at hmul
  omega

/-- Small-step total single-node reference evaluator for `MultiOp19`
    (inductive specification counterpart; concrete `O(|V| + |E|)` execution and
    strict zero-default validation are provided by `evalMultiArray19`,
    `evalMultiChecked19`, and `evalMultiArrayChecked19` below). -/
def evalMultiOp19 (inputs : List Int) (op : MultiOp19) (pVals : List Int) : Int :=
  match op with
  | .inputSlot idx => (inputs[idx]?).getD 0
  | .constVal w => w
  | .affineDot scaleDiv bias weights =>
    Delta.nearest (effScale19 scaleDiv) (bias + dotInt weights pVals)
  | .elemMul scaleDiv =>
    match pVals with
    | x :: y :: _ => Delta.nearest (effScale19 scaleDiv) (x * y)
    | [x] => Delta.nearest (effScale19 scaleDiv) x
    | [] => 0
  | .layerNorm scaleDiv epsFloor gamma beta =>
    let u0 := (pVals[0]?).getD 0
    beta + Delta.nearest (layerNormDenom19 scaleDiv epsFloor pVals) (gamma * u0)
  | .pwlUnary scaleDiv bias knots =>
    evalPWL19 scaleDiv bias knots ((pVals[0]?).getD 0)
  | .residualAdd =>
    listSumInt pVals

def evalMultiStep19 (inputs : List Int) (acc : List Int) (node : MultiNode19) : List Int :=
  let pVals := node.parents.map (fun p => (acc[p]?).getD 0)
  acc ++ [evalMultiOp19 inputs node.op pVals]

def evalMultiLoop19 (inputs : List Int) : MultiDAG19 → List Int → List Int
  | [], acc => acc
  | node :: rest, acc => evalMultiLoop19 inputs rest (evalMultiStep19 inputs acc node)

/-- Small-step `List` reference semantics for `MultiDAG19` (note: list tail-append
    and linear indexing cost `Theta(|V|^2)` list traversals, so actual `O(|V| + |E|)`
    online execution and cost accounting bind to `evalMultiArray19` / `evalMultiArrayChecked19`). -/
def evalMulti19 (g : MultiDAG19) (inputs : List Int) : List Int :=
  evalMultiLoop19 inputs g []

@[simp]
theorem evalMultiLoop19_nil (inputs acc : List Int) :
    evalMultiLoop19 inputs [] acc = acc := rfl

@[simp]
theorem evalMultiLoop19_cons (inputs acc : List Int) (node : MultiNode19) (rest : MultiDAG19) :
    evalMultiLoop19 inputs (node :: rest) acc =
      evalMultiLoop19 inputs rest (evalMultiStep19 inputs acc node) := rfl

theorem evalMultiLoop19_append (inputs : List Int) (g1 g2 : MultiDAG19) (acc : List Int) :
    evalMultiLoop19 inputs (g1 ++ g2) acc =
      evalMultiLoop19 inputs g2 (evalMultiLoop19 inputs g1 acc) := by
  induction g1 generalizing acc with
  | nil => rfl
  | cons node rest ih =>
    simp only [List.cons_append, evalMultiLoop19_cons]
    exact ih (evalMultiStep19 inputs acc node)

theorem evalMultiLoop19_length (inputs : List Int) (g : MultiDAG19) (acc : List Int) :
    (evalMultiLoop19 inputs g acc).length = acc.length + g.length := by
  induction g generalizing acc with
  | nil => simp
  | cons node rest ih =>
    simp only [evalMultiLoop19_cons, ih, evalMultiStep19, List.length_append,
      List.length_cons, List.length_nil]
    omega

@[simp]
theorem evalMulti19_nil (inputs : List Int) : evalMulti19 [] inputs = [] := rfl

@[simp]
theorem evalMulti19_length (g : MultiDAG19) (inputs : List Int) :
    (evalMulti19 g inputs).length = g.length := by
  unfold evalMulti19
  rw [evalMultiLoop19_length]
  simp

private theorem getElem?_append_left {α : Type} (xs ys : List α) :
    ∀ {i : Nat}, i < xs.length → (xs ++ ys)[i]? = xs[i]? := by
  induction xs with
  | nil =>
    intro i hi
    simp at hi
  | cons _ xs ih =>
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.length_cons] at hi
      exact ih (by omega)

private theorem getElem?_append_at {α : Type} (xs : List α) (y : α) (ys : List α) :
    (xs ++ y :: ys)[xs.length]? = some y := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
    simp only [List.length_cons, List.cons_append]
    exact ih

private theorem getElem?_some_lt {α : Type} (xs : List α) :
    ∀ {i : Nat} {v : α}, xs[i]? = some v → i < xs.length := by
  induction xs with
  | nil =>
    intro i _ h
    cases i <;> contradiction
  | cons _ xs ih =>
    intro i _ h
    cases i with
    | zero =>
      simp only [List.length_cons]
      omega
    | succ i =>
      simp only [List.length_cons]
      have hlt := ih h
      omega

private theorem getElem?_of_lt {α : Type} (xs : List α) :
    ∀ {i : Nat}, i < xs.length → ∃ v, xs[i]? = some v := by
  induction xs with
  | nil =>
    intro i hi
    simp at hi
  | cons x rest ih =>
    intro i hi
    cases i with
    | zero => exact ⟨x, rfl⟩
    | succ iNext =>
      simp only [List.length_cons] at hi
      exact ih (by omega)

theorem evalMultiLoop19_prefix (inputs : List Int) (g : MultiDAG19) (acc : List Int)
    {i : Nat} (hi : i < acc.length) :
    (evalMultiLoop19 inputs g acc)[i]? = acc[i]? := by
  induction g generalizing acc with
  | nil => rfl
  | cons node rest ih =>
    simp only [evalMultiLoop19_cons]
    have hstep : i < (evalMultiStep19 inputs acc node).length := by
      simp only [evalMultiStep19, List.length_append, List.length_cons, List.length_nil]
      omega
    rw [ih (evalMultiStep19 inputs acc node) hstep]
    unfold evalMultiStep19
    exact getElem?_append_left acc _ hi

/-- Total small-step `Choice18.Reader` adapter (for guarded zero-default execution,
    see `multiDAGCheckedReader19` below). -/
def multiDAGReader19 (g : MultiDAG19) (outNodes : List Nat) : Choice18.Reader :=
  fun z =>
    let vals := evalMulti19 g (Heads18.raw z)
    some (outNodes.map (fun idx => (vals[idx]?).getD 0))

/-! ### Lossless Embedding of `Graph18.Graph` into `MultiDAG19` -/

def embedCode18 : Cell18.Code → MultiOp19
  | .add => .residualAdd
  | .sub => .affineDot 1 0 [1, -1]
  | .copy => .affineDot 1 0 [1, 0]
  | .rect => .pwlUnary 1 0 [(0, 1)]
  | .constant c => .constVal c
  | .product n => .elemMul (n + 1)
  | .line n bias terms => .pwlUnary (n + 1) bias terms

theorem evalMultiOp19_embedCode18 (inputs : List Int) (op : Cell18.Code) (a b : Int) :
    evalMultiOp19 inputs (embedCode18 op) [a, b] = Cell18.run a b op := by
  cases op with
  | add =>
    simp only [embedCode18, evalMultiOp19, listSumInt_cons, listSumInt_nil, Cell18.run]
    omega
  | sub =>
    simp only [embedCode18, evalMultiOp19, effScale19_one, nearest_one,
      dotInt_cons, dotInt_nil_left, Cell18.run]
    omega
  | copy =>
    simp only [embedCode18, evalMultiOp19, effScale19_one, nearest_one,
      dotInt_cons, dotInt_nil_left, Cell18.run]
    omega
  | rect =>
    have hp : ([a, b][0]?).getD 0 = a := rfl
    simp only [embedCode18, evalMultiOp19, hp, evalPWL19, effScale19_one, nearest_one,
      Cell18.pieces, Int.sub_zero, Int.one_mul, Int.add_zero, Int.zero_add, Cell18.run]
  | constant c =>
    rfl
  | product n =>
    simp only [embedCode18, evalMultiOp19, effScale19_succ, Cell18.run]
  | line n bias terms =>
    have hp : ([a, b][0]?).getD 0 = a := rfl
    simp only [embedCode18, evalMultiOp19, hp]
    exact evalPWL19_eq_cell18_run n bias terms a b

/-- Translates a `Graph18` De Bruijn stack distance `d` (at step `k` with `m` initial input slots)
    to its exact forward topological index `< m + k` in `MultiDAG19`. -/
def stackOffsetToIdx19 (m k d : Nat) : Option Nat :=
  if d < k then
    some (m + (k - 1 - d))
  else if d < m + k then
    some (d - k)
  else
    none

theorem stackOffsetToIdx19_lt {m k d idx : Nat}
    (h : stackOffsetToIdx19 m k d = some idx) : idx < m + k := by
  unfold stackOffsetToIdx19 at h
  split at h
  · have heq : m + (k - 1 - d) = idx := Option.some.inj h
    omega
  · split at h
    · have heq : d - k = idx := Option.some.inj h
      omega
    · contradiction

def embedParents18 (m k lhs rhs : Nat) : List Nat :=
  match stackOffsetToIdx19 m k lhs, stackOffsetToIdx19 m k rhs with
  | some pL, some pR => [pL, pR]
  | some pL, none => [pL]
  | none, some pR => [pR]
  | none, none => []

theorem embedParents18_length_le_two (m k lhs rhs : Nat) :
    (embedParents18 m k lhs rhs).length ≤ 2 := by
  unfold embedParents18
  cases stackOffsetToIdx19 m k lhs <;> cases stackOffsetToIdx19 m k rhs <;> simp

theorem embedParents18_lt (m k lhs rhs : Nat) :
    ∀ p ∈ embedParents18 m k lhs rhs, p < m + k := by
  intro p hp
  unfold embedParents18 at hp
  cases hL : stackOffsetToIdx19 m k lhs <;> cases hR : stackOffsetToIdx19 m k rhs
  · simp [hL, hR] at hp
  · simp only [hL, hR] at hp
    rcases List.mem_cons.mp hp with rfl | hnil
    · exact stackOffsetToIdx19_lt hR
    · simp at hnil
  · simp only [hL, hR] at hp
    rcases List.mem_cons.mp hp with rfl | hnil
    · exact stackOffsetToIdx19_lt hL
    · simp at hnil
  · simp only [hL, hR] at hp
    rcases List.mem_cons.mp hp with rfl | htail
    · exact stackOffsetToIdx19_lt hL
    · rcases List.mem_cons.mp htail with rfl | hnil
      · exact stackOffsetToIdx19_lt hR
      · simp at hnil

def ruleJacobian18 (r : Cell18.Rule) : List Int :=
  match r.code with
  | .add => [1, 1]
  | .sub => [1, -1]
  | .copy | .rect => [1, 0]
  | .constant _ => []
  | .product _ => [r.right.mag, r.left.mag]
  | .line _ _ terms => [Cell18.variation terms, 0]

def embedNode18 (m k : Nat) (n : Graph18.Node Cell18.Rule) : MultiNode19 :=
  { parents   := embedParents18 m k n.lhs n.rhs
    op        := embedCode18 n.op.code
    domainBox := [n.op.left, n.op.right]
    localDef  := n.op.defect
    jacobian  := ruleJacobian18 n.op
    hessian2  := match n.op.code with | .product _ => 2 | _ => 0 }

def embedGraph18Nodes (m : Nat) : Nat → Graph18.Graph → MultiDAG19
  | _, [] => []
  | k, n :: rest => embedNode18 m k n :: embedGraph18Nodes m (k + 1) rest

def mkInputNodes19 : Nat → Nat → MultiDAG19
  | 0, _ => []
  | k + 1, idx =>
    { parents   := []
      op        := .inputSlot idx
      domainBox := []
      localDef  := 0
      jacobian  := []
      hessian2  := 0 } :: mkInputNodes19 k (idx + 1)

def inputNodes19 (numInputs : Nat) : MultiDAG19 :=
  mkInputNodes19 numInputs 0

/-- Lossless embedding of `Graph18.Graph` with `numInputs` explicit initial stack slots. -/
def embedGraph18WithInputs (numInputs : Nat) (g : Graph18.Graph) : MultiDAG19 :=
  inputNodes19 numInputs ++ embedGraph18Nodes numInputs 0 g

/-- Canonical lossless embedding `Graph18.Graph → MultiDAG19` (`numInputs = 0`). -/
def embedGraph18 (g : Graph18.Graph) : MultiDAG19 :=
  embedGraph18WithInputs 0 g

private theorem mkInputNodes19_length (k idx : Nat) :
    (mkInputNodes19 k idx).length = k := by
  induction k generalizing idx with
  | zero => rfl
  | succ k ih =>
    simp only [mkInputNodes19, List.length_cons, ih]

private theorem embedGraph18Nodes_length (m : Nat) (g : Graph18.Graph) :
    ∀ k, (embedGraph18Nodes m k g).length = g.length := by
  induction g with
  | nil =>
    intro _
    rfl
  | cons _ rest ih =>
    intro k
    simp only [embedGraph18Nodes, List.length_cons, ih (k + 1)]

@[simp]
theorem embedGraph18WithInputs_length (numInputs : Nat) (g : Graph18.Graph) :
    (embedGraph18WithInputs numInputs g).length = numInputs + g.length := by
  unfold embedGraph18WithInputs inputNodes19
  rw [List.length_append, mkInputNodes19_length, embedGraph18Nodes_length]

@[simp]
theorem embedGraph18_length (g : Graph18.Graph) :
    (embedGraph18 g).length = g.length := by
  unfold embedGraph18
  rw [embedGraph18WithInputs_length, Nat.zero_add]

private theorem isTopoFrom19_append (base : Nat) (g1 g2 : MultiDAG19) :
    isTopoFrom19 base (g1 ++ g2) =
      (isTopoFrom19 base g1 && isTopoFrom19 (base + g1.length) g2) := by
  induction g1 generalizing base with
  | nil =>
    simp [isTopoFrom19]
  | cons node rest ih =>
    simp only [List.cons_append, List.length_cons, isTopoFrom19, ih (base + 1)]
    rw [show base + (rest.length + 1) = base + 1 + rest.length by omega]
    cases node.parents.all (fun p => decide (p < base)) <;> simp

private theorem isTopoFrom19_mkInputNodes19 (k : Nat) :
    ∀ idx, isTopoFrom19 idx (mkInputNodes19 k idx) = true := by
  induction k with
  | zero =>
    intro _
    rfl
  | succ k ih =>
    intro idx
    simp [mkInputNodes19, isTopoFrom19, ih (idx + 1)]

private theorem isTopoFrom19_embedGraph18Nodes (m : Nat) (g : Graph18.Graph) :
    ∀ k, isTopoFrom19 (m + k) (embedGraph18Nodes m k g) = true := by
  induction g with
  | nil =>
    intro _
    rfl
  | cons n rest ih =>
    intro k
    simp only [embedGraph18Nodes, isTopoFrom19, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · apply List.all_eq_true.mpr
      intro p hp
      simp only [decide_eq_true_eq]
      exact embedParents18_lt m k n.lhs n.rhs p hp
    · rw [show m + k + 1 = m + (k + 1) by omega]
      exact ih (k + 1)

theorem embedGraph18WithInputs_isTopological (numInputs : Nat) (g : Graph18.Graph) :
    IsTopologicalDAG19 (embedGraph18WithInputs numInputs g) = true := by
  unfold IsTopologicalDAG19 embedGraph18WithInputs inputNodes19
  rw [isTopoFrom19_append, isTopoFrom19_mkInputNodes19, mkInputNodes19_length]
  simp only [Nat.zero_add, Bool.true_and]
  have h0 : numInputs = numInputs + 0 := by omega
  rw [h0]
  exact isTopoFrom19_embedGraph18Nodes numInputs g 0

theorem embedGraph18_isTopological (g : Graph18.Graph) :
    IsTopologicalDAG19 (embedGraph18 g) = true :=
  embedGraph18WithInputs_isTopological 0 g

private theorem mkInputNodes19_arity_le_two (k : Nat) :
    ∀ idx, ∀ node ∈ mkInputNodes19 k idx, node.parents.length ≤ 2 := by
  induction k with
  | zero =>
    intro _ _ h
    simp [mkInputNodes19] at h
  | succ k ih =>
    intro idx node h
    simp only [mkInputNodes19] at h
    rcases List.mem_cons.mp h with rfl | hm
    · simp
    · exact ih (idx + 1) node hm

private theorem embedGraph18Nodes_arity_le_two (m : Nat) (g : Graph18.Graph) :
    ∀ k, ∀ node ∈ embedGraph18Nodes m k g, node.parents.length ≤ 2 := by
  induction g with
  | nil =>
    intro _ _ h
    simp [embedGraph18Nodes] at h
  | cons n rest ih =>
    intro k node h
    simp only [embedGraph18Nodes] at h
    rcases List.mem_cons.mp h with rfl | hm
    · exact embedParents18_length_le_two m k n.lhs n.rhs
    · exact ih (k + 1) node hm

theorem embedGraph18WithInputs_arity_le_two (numInputs : Nat) (g : Graph18.Graph) :
    ∀ node ∈ embedGraph18WithInputs numInputs g, node.parents.length ≤ 2 := by
  intro node h
  unfold embedGraph18WithInputs inputNodes19 at h
  rcases List.mem_append.mp h with h1 | h2
  · exact mkInputNodes19_arity_le_two numInputs 0 node h1
  · exact embedGraph18Nodes_arity_le_two numInputs g 0 node h2

theorem embedGraph18_arity_le_two (g : Graph18.Graph) :
    ∀ node ∈ embedGraph18 g, node.parents.length ≤ 2 :=
  embedGraph18WithInputs_arity_le_two 0 g

/-- Exact slot-by-slot alignment between `Graph18.play` reverse stack `s` and
    `evalMulti19` forward topological tape `acc`. -/
def StackAligned19 (m k : Nat) (s acc : List Int) : Prop :=
  s.length = m + k ∧
  acc.length = m + k ∧
  ∀ d, d < m + k →
    ∃ idx, stackOffsetToIdx19 m k d = some idx ∧ acc[idx]? = s[d]?

private theorem evalMultiLoop19_mkInputNodes19 (inputs suffix : List Int) :
    ∀ (acc : List Int), inputs = acc ++ suffix →
      evalMultiLoop19 inputs (mkInputNodes19 suffix.length acc.length) acc = inputs := by
  induction suffix with
  | nil =>
    intro acc heq
    simp only [mkInputNodes19, evalMultiLoop19_nil]
    rw [heq, List.append_nil]
  | cons x xs ih =>
    intro acc heq
    simp only [mkInputNodes19, evalMultiLoop19_cons]
    have hhit : inputs[acc.length]? = some x := by
      rw [heq]
      exact getElem?_append_at acc x xs
    have hstep : evalMultiStep19 inputs acc
        { parents := [], op := .inputSlot acc.length, domainBox := [],
          localDef := 0, jacobian := [], hessian2 := 0 } = acc ++ [x] := by
      simp [evalMultiStep19, evalMultiOp19, hhit]
    rw [hstep]
    have hlen : (acc ++ [x]).length = acc.length + 1 := by
      simp
    rw [← hlen]
    apply ih (acc ++ [x])
    rw [heq, List.append_assoc]
    rfl

theorem evalMulti19_inputNodes19 (inputs : List Int) :
    evalMulti19 (inputNodes19 inputs.length) inputs = inputs :=
  evalMultiLoop19_mkInputNodes19 inputs inputs [] rfl

private theorem stackOffsetToIdx19_zero (m k : Nat) :
    stackOffsetToIdx19 m (k + 1) 0 = some (m + k) := by
  unfold stackOffsetToIdx19
  have h0 : 0 < k + 1 := by omega
  rw [if_pos h0]
  apply congrArg some
  omega

private theorem stackOffsetToIdx19_succ (m k d : Nat) :
    stackOffsetToIdx19 m (k + 1) (d + 1) = stackOffsetToIdx19 m k d := by
  unfold stackOffsetToIdx19
  by_cases h1 : d < k
  · have h1Next : d + 1 < k + 1 := by omega
    rw [if_pos h1Next, if_pos h1]
    apply congrArg some
    omega
  · have h1Next : ¬ (d + 1 < k + 1) := by omega
    rw [if_neg h1Next, if_neg h1]
    by_cases h2 : d < m + k
    · have h2Next : d + 1 < m + (k + 1) := by omega
      rw [if_pos h2Next, if_pos h2]
      apply congrArg some
      omega
    · have h2Next : ¬ (d + 1 < m + (k + 1)) := by omega
      rw [if_neg h2Next, if_neg h2]

private theorem evalMultiLoop19_embedGraph18Nodes (inputs : List Int) (m : Nat)
    (g : Graph18.Graph) :
    ∀ (k : Nat) (s out acc : List Int),
      StackAligned19 m k s acc →
      Graph18.play (Graph18.lower g) s = some out →
      StackAligned19 m (k + g.length) out
        (evalMultiLoop19 inputs (embedGraph18Nodes m k g) acc) := by
  induction g with
  | nil =>
    intro k s out acc halign hplay
    have hs : s = out := Option.some.inj hplay
    subst hs
    simpa [embedGraph18Nodes, evalMultiLoop19] using halign
  | cons n rest ih =>
    intro k s out acc halign hplay
    simp only [Graph18.play, Graph18.lower, List.map_cons, Graph18.mapOp, Graph18.eval] at hplay
    cases hL : s[n.lhs]? with
    | none => simp [hL] at hplay
    | some a =>
      cases hR : s[n.rhs]? with
      | none => simp [hL, hR] at hplay
      | some b =>
        simp only [hL, hR] at hplay
        have hltL : n.lhs < m + k := by
          have h := getElem?_some_lt s hL
          have hsl := halign.1
          omega
        have hltR : n.rhs < m + k := by
          have h := getElem?_some_lt s hR
          have hsl := halign.1
          omega
        obtain ⟨idxL, hIdxL, hAccL⟩ := halign.2.2 n.lhs hltL
        obtain ⟨idxR, hIdxR, hAccR⟩ := halign.2.2 n.rhs hltR
        rw [hL] at hAccL
        rw [hR] at hAccR
        have hpar : (embedNode18 m k n).parents = [idxL, idxR] := by
          simp [embedNode18, embedParents18, hIdxL, hIdxR]
        have hpvals : (embedNode18 m k n).parents.map (fun p => (acc[p]?).getD 0) = [a, b] := by
          rw [hpar]
          simp only [List.map_cons, hAccL, hAccR]
          rfl
        have hstep : evalMultiStep19 inputs acc (embedNode18 m k n) =
            acc ++ [Cell18.run a b n.op.code] := by
          unfold evalMultiStep19
          rw [hpvals]
          change acc ++ [evalMultiOp19 inputs (embedCode18 n.op.code) [a, b]] =
            acc ++ [Cell18.run a b n.op.code]
          rw [evalMultiOp19_embedCode18]
        have halignNext : StackAligned19 m (k + 1)
            (Cell18.run a b n.op.code :: s) (acc ++ [Cell18.run a b n.op.code]) := by
          refine ⟨?_, ?_, ?_⟩
          · simp only [List.length_cons, halign.1]
            omega
          · simp only [List.length_append, List.length_cons, List.length_nil, halign.2.1]
            omega
          · intro d hd
            cases d with
            | zero =>
              refine ⟨m + k, stackOffsetToIdx19_zero m k, ?_⟩
              have hpos : (acc ++ [Cell18.run a b n.op.code])[acc.length]? =
                  some (Cell18.run a b n.op.code) :=
                getElem?_append_at acc _ []
              rw [halign.2.1] at hpos
              exact hpos
            | succ dPrev =>
              obtain ⟨idx, hIdx, hVal⟩ := halign.2.2 dPrev (by omega)
              refine ⟨idx, ?_, ?_⟩
              · rw [stackOffsetToIdx19_succ]
                exact hIdx
              · have hIdxLt : idx < acc.length := by
                  have h := stackOffsetToIdx19_lt hIdx
                  have hal := halign.2.1
                  omega
                rw [getElem?_append_left acc _ hIdxLt]
                exact hVal
        have hrec := ih (k + 1)
          (Cell18.run a b n.op.code :: s) out (acc ++ [Cell18.run a b n.op.code])
          halignNext hplay
        simp only [embedGraph18Nodes, evalMultiLoop19_cons, hstep, List.length_cons]
        rw [show k + (rest.length + 1) = k + 1 + rest.length by omega]
        exact hrec

theorem evalMulti19_embedGraph18WithInputs (g : Graph18.Graph) (inputs out : List Int)
    (hplay : Graph18.play (Graph18.lower g) inputs = some out) :
    StackAligned19 inputs.length g.length out
      (evalMulti19 (embedGraph18WithInputs inputs.length g) inputs) := by
  unfold evalMulti19 embedGraph18WithInputs
  rw [evalMultiLoop19_append]
  have hinit : evalMultiLoop19 inputs (inputNodes19 inputs.length) [] = inputs :=
    evalMulti19_inputNodes19 inputs
  rw [hinit]
  have halign0 : StackAligned19 inputs.length 0 inputs inputs := by
    refine ⟨by omega, by omega, ?_⟩
    intro d hd
    refine ⟨d, ?_, rfl⟩
    unfold stackOffsetToIdx19
    have h1 : ¬ (d < 0) := by omega
    rw [if_neg h1, if_pos hd]
    apply congrArg some
    omega
  have hres := evalMultiLoop19_embedGraph18Nodes inputs inputs.length g 0 inputs out inputs
    halign0 hplay
  simpa only [Nat.zero_add] using hres

theorem evalMulti19_embedGraph18 (g : Graph18.Graph) (out : List Int)
    (hplay : Graph18.play (Graph18.lower g) [] = some out) :
    StackAligned19 0 g.length out (evalMulti19 (embedGraph18 g) []) :=
  evalMulti19_embedGraph18WithInputs g [] out hplay

/-! ## 4. Concrete `Array`-Backed `O(|V| + |E|)` Evaluator & Equivalence to `List` Semantics -/

private theorem array_getElem?_eq_toList {α : Type} (arr : Array α) (i : Nat) :
    arr[i]? = arr.toList[i]? := by
  simp

private theorem array_push_toList {α : Type} (arr : Array α) (v : α) :
    (arr.push v).toList = arr.toList ++ [v] := by
  simp

private theorem match_opt_zero_eq_getD (o : Option Int) :
    (match o with | some v => v | none => 0) = o.getD 0 := by
  cases o <;> rfl

def evalMultiOpArray19 (inputs : Array Int) (op : MultiOp19) (pVals : List Int) : Int :=
  match op with
  | .inputSlot idx =>
    match inputs[idx]? with
    | some v => v
    | none => 0
  | .constVal w => w
  | .affineDot scaleDiv bias weights =>
    Delta.nearest (effScale19 scaleDiv) (bias + dotInt weights pVals)
  | .elemMul scaleDiv =>
    match pVals with
    | x :: y :: _ => Delta.nearest (effScale19 scaleDiv) (x * y)
    | [x] => Delta.nearest (effScale19 scaleDiv) x
    | [] => 0
  | .layerNorm scaleDiv epsFloor gamma beta =>
    let u0 :=
      match pVals[0]? with
      | some v => v
      | none => 0
    beta + Delta.nearest (layerNormDenom19 scaleDiv epsFloor pVals) (gamma * u0)
  | .pwlUnary scaleDiv bias knots =>
    let x0 :=
      match pVals[0]? with
      | some v => v
      | none => 0
    evalPWL19 scaleDiv bias knots x0
  | .residualAdd =>
    listSumInt pVals

theorem evalMultiOpArray19_eq_toList (inputs : Array Int) (op : MultiOp19) (pVals : List Int) :
    evalMultiOpArray19 inputs op pVals = evalMultiOp19 inputs.toList op pVals := by
  cases op with
  | inputSlot idx =>
    simp only [evalMultiOpArray19, evalMultiOp19, match_opt_zero_eq_getD,
      array_getElem?_eq_toList]
  | constVal _ => rfl
  | affineDot _ _ _ => rfl
  | elemMul _ => rfl
  | layerNorm _ _ _ _ =>
    simp only [evalMultiOpArray19, evalMultiOp19, match_opt_zero_eq_getD]
  | pwlUnary _ _ _ =>
    simp only [evalMultiOpArray19, evalMultiOp19, match_opt_zero_eq_getD]
  | residualAdd => rfl

def gatherParentsArray19 (acc : Array Int) (parents : List Nat) : List Int :=
  parents.map (fun p =>
    match acc[p]? with
    | some v => v
    | none => 0)

def evalMultiStepArray19 (inputs : Array Int) (acc : Array Int) (node : MultiNode19) : Array Int :=
  let pVals := gatherParentsArray19 acc node.parents
  acc.push (evalMultiOpArray19 inputs node.op pVals)

def evalMultiLoopArray19 (inputs : Array Int) : MultiDAG19 → Array Int → Array Int
  | [], acc => acc
  | node :: rest, acc => evalMultiLoopArray19 inputs rest (evalMultiStepArray19 inputs acc node)

/-- Concrete `Array`-backed forward topological evaluator: uses `O(1)` random-access
    `acc[p]?` / `inputs[idx]?` reads and amortized `O(1)` `Array.push` writes, achieving
    `O(|V| + |E|)` array operations without `List` tail-append copying. -/
def evalMultiArray19 (g : MultiDAG19) (inputs : Array Int) : Array Int :=
  evalMultiLoopArray19 inputs g #[]

private theorem gatherParentsArray19_eq_toList (acc : Array Int) (parents : List Nat) :
    gatherParentsArray19 acc parents =
      parents.map (fun p => (acc.toList[p]?).getD 0) := by
  simp only [gatherParentsArray19, match_opt_zero_eq_getD, array_getElem?_eq_toList]

theorem evalMultiStepArray19_toList (inputs acc : Array Int) (node : MultiNode19) :
    (evalMultiStepArray19 inputs acc node).toList =
      evalMultiStep19 inputs.toList acc.toList node := by
  unfold evalMultiStepArray19 evalMultiStep19
  rw [array_push_toList, gatherParentsArray19_eq_toList, evalMultiOpArray19_eq_toList]

theorem evalMultiLoopArray19_toList (inputs : Array Int) (g : MultiDAG19) (acc : Array Int) :
    (evalMultiLoopArray19 inputs g acc).toList =
      evalMultiLoop19 inputs.toList g acc.toList := by
  induction g generalizing acc with
  | nil => rfl
  | cons node rest ih =>
    simp only [evalMultiLoopArray19, evalMultiLoop19_cons]
    rw [ih (evalMultiStepArray19 inputs acc node), evalMultiStepArray19_toList]

theorem evalMultiArray19_toList_eq (g : MultiDAG19) (inputs : Array Int) :
    (evalMultiArray19 g inputs).toList = evalMulti19 g inputs.toList := by
  unfold evalMultiArray19 evalMulti19
  rw [evalMultiLoopArray19_toList]

@[simp]
theorem evalMultiArray19_size (g : MultiDAG19) (inputs : Array Int) :
    (evalMultiArray19 g inputs).size = g.length := by
  change (evalMultiArray19 g inputs).toList.length = g.length
  rw [evalMultiArray19_toList_eq, evalMulti19_length]

/-- Exact cumulative `List.append` cons-cell copies performed across `n` steps of
    `evalMultiLoop19` (`0 + 1 + ... + (n - 1)`), even on a zero-edge graph (`|E| = 0`). -/
def listTailAppendCopies19 : Nat → Nat
  | 0 => 0
  | m + 1 => listTailAppendCopies19 m + m

theorem listTailAppendCopies19_double (n : Nat) :
    2 * listTailAppendCopies19 n = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [listTailAppendCopies19, Nat.mul_add]
    rw [ih]
    cases m with
    | zero => rfl
    | succ k =>
      have h1 : (k + 1) + 1 - 1 = k + 1 := by omega
      have h2 : k + 1 - 1 = k := by omega
      rw [h1, h2, Nat.add_mul (k + 1) 1 (k + 1), Nat.mul_add (k + 1) k 1]
      omega

theorem listTailAppendCopies19_eq_half (n : Nat) :
    listTailAppendCopies19 n = n * (n - 1) / 2 := by
  rw [← listTailAppendCopies19_double n]
  omega

/-- Proves that `List` tail-append execution (`evalMulti19`) cannot satisfy any linear
    `c * |V|` operation bound even on zero-edge graphs (`|E| = 0`), justifying why
    `O(|V| + |E|)` execution and cost billing bind to `evalMultiArray19` / `evalMultiArrayChecked19`. -/
theorem listTailAppend_refutes_linear_bound (c n : Nat) (hbig : 2 * c + 2 ≤ n) :
    n * c < listTailAppendCopies19 n := by
  have hd := listTailAppendCopies19_double n
  have hsub : 2 * c + 1 ≤ n - 1 := by omega
  have hmul := Nat.mul_le_mul_left n hsub
  have h2c : 2 * c + 1 = c + c + 1 := by omega
  rw [h2c, Nat.mul_add, Nat.mul_add] at hmul
  omega

/-! ## 5. Strict Structural Guard & Zero-Default Checked Evaluators (`List` & `Array`) -/

/-- Exact arity, input-slot range, and positive divisor/floor contract for `MultiOp19`:
    eliminates all silent truncation, missing-parent defaults, and ignored extra parents. -/
def WellFormedOpArity19 (numInputs numParents : Nat) : MultiOp19 → Bool
  | .inputSlot idx => decide (numParents = 0 ∧ idx < numInputs)
  | .constVal _ => decide (numParents = 0)
  | .affineDot scaleDiv _ weights => decide (0 < scaleDiv ∧ numParents = weights.length)
  | .elemMul scaleDiv => decide (0 < scaleDiv ∧ numParents = 2)
  | .layerNorm scaleDiv epsFloor _ _ => decide (0 < scaleDiv ∧ 0 < epsFloor ∧ numParents = 2)
  | .pwlUnary scaleDiv _ _ => decide (0 < scaleDiv ∧ numParents = 1)
  | .residualAdd => decide (0 < numParents)

/-- Full structural contract for node `v`: enforces forward topological parents `p < v`,
    exact `domainBox` and `jacobian` lengths matching `parents.length`, and exact operator arity. -/
def WellFormedNode19 (numInputs v : Nat) (node : MultiNode19) : Bool :=
  node.parents.all (fun p => decide (p < v)) &&
  decide (node.domainBox.length = node.parents.length) &&
  decide (node.jacobian.length = node.parents.length) &&
  WellFormedOpArity19 numInputs node.parents.length node.op

def wellFormedDAGFrom19 (numInputs : Nat) : Nat → MultiDAG19 → Bool
  | _, [] => true
  | v, node :: rest =>
    WellFormedNode19 numInputs v node && wellFormedDAGFrom19 numInputs (v + 1) rest

/-- Full DAG structural guard required before admitting a graph onto any valid execution path. -/
def WellFormedDAG19 (numInputs : Nat) (g : MultiDAG19) : Bool :=
  wellFormedDAGFrom19 numInputs 0 g

private theorem wellFormedDAGFrom19_implies_topo (numInputs : Nat) (g : MultiDAG19) :
    ∀ v, wellFormedDAGFrom19 numInputs v g = true → isTopoFrom19 v g = true := by
  induction g with
  | nil =>
    intro _ _
    rfl
  | cons node rest ih =>
    intro v hwf
    simp only [wellFormedDAGFrom19, WellFormedNode19, Bool.and_eq_true] at hwf
    simp only [isTopoFrom19, Bool.and_eq_true]
    exact ⟨hwf.1.1.1.1, ih (v + 1) hwf.2⟩

theorem wellFormedDAG19_implies_topological (numInputs : Nat) (g : MultiDAG19)
    (hwf : WellFormedDAG19 numInputs g = true) :
    IsTopologicalDAG19 g = true :=
  wellFormedDAGFrom19_implies_topo numInputs g 0 hwf

/-- Strict parent gather on `List`: returns `none` on any out-of-range parent index. -/
def gatherParentsChecked19 (acc : List Int) : List Nat → Option (List Int)
  | [] => some []
  | p :: ps =>
    match acc[p]?, gatherParentsChecked19 acc ps with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- Strict parent gather on `Array`: `O(1)` per parent read, returns `none` if out of range. -/
def gatherParentsArrayChecked19 (acc : Array Int) : List Nat → Option (List Int)
  | [] => some []
  | p :: ps =>
    match acc[p]?, gatherParentsArrayChecked19 acc ps with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- Strict domain-box membership check: requires exact length match and `b.lo ≤ x ≤ b.hi`. -/
def checkDomainBoxes19 : List Cell18.Box → List Int → Bool
  | [], [] => true
  | b :: bs, x :: xs => decide (b.lo ≤ x ∧ x ≤ b.hi) && checkDomainBoxes19 bs xs
  | _, _ => false

/-- Strict zero-default single-node operator evaluator on `List` inputs:
    returns `none` on any arity mismatch, out-of-range `inputSlot`, zero divisor/floor,
    or `dotInt` length mismatch. -/
def evalMultiOpChecked19 (inputs : List Int) (op : MultiOp19) (pVals : List Int) : Option Int :=
  match op with
  | .inputSlot idx =>
    match pVals with
    | [] => inputs[idx]?
    | _ :: _ => none
  | .constVal w =>
    match pVals with
    | [] => some w
    | _ :: _ => none
  | .affineDot scaleDiv bias weights =>
    if scaleDiv = 0 then none
    else
      match dotIntChecked weights pVals with
      | some prod => some (Delta.nearest (scaleDiv : Int) (bias + prod))
      | none => none
  | .elemMul scaleDiv =>
    if scaleDiv = 0 then none
    else
      match pVals with
      | [x, y] => some (Delta.nearest (scaleDiv : Int) (x * y))
      | _ => none
  | .layerNorm scaleDiv epsFloor gamma beta =>
    if scaleDiv = 0 || epsFloor = 0 then none
    else
      match pVals with
      | [u0, d] =>
        some (beta + Delta.nearest (layerNormDenom19 scaleDiv epsFloor [u0, d]) (gamma * u0))
      | _ => none
  | .pwlUnary scaleDiv bias knots =>
    if scaleDiv = 0 then none
    else
      match pVals with
      | [x] => some (evalPWL19 scaleDiv bias knots x)
      | _ => none
  | .residualAdd =>
    match pVals with
    | [] => none
    | _ :: _ => some (listSumInt pVals)

/-- Strict zero-default single-node operator evaluator on `Array` inputs (`O(1)` slot lookup). -/
def evalMultiOpArrayChecked19 (inputs : Array Int) (op : MultiOp19) (pVals : List Int) :
    Option Int :=
  match op with
  | .inputSlot idx =>
    match pVals with
    | [] => inputs[idx]?
    | _ :: _ => none
  | .constVal w =>
    match pVals with
    | [] => some w
    | _ :: _ => none
  | .affineDot scaleDiv bias weights =>
    if scaleDiv = 0 then none
    else
      match dotIntChecked weights pVals with
      | some prod => some (Delta.nearest (scaleDiv : Int) (bias + prod))
      | none => none
  | .elemMul scaleDiv =>
    if scaleDiv = 0 then none
    else
      match pVals with
      | [x, y] => some (Delta.nearest (scaleDiv : Int) (x * y))
      | _ => none
  | .layerNorm scaleDiv epsFloor gamma beta =>
    if scaleDiv = 0 || epsFloor = 0 then none
    else
      match pVals with
      | [u0, d] =>
        some (beta + Delta.nearest (layerNormDenom19 scaleDiv epsFloor [u0, d]) (gamma * u0))
      | _ => none
  | .pwlUnary scaleDiv bias knots =>
    if scaleDiv = 0 then none
    else
      match pVals with
      | [x] => some (evalPWL19 scaleDiv bias knots x)
      | _ => none
  | .residualAdd =>
    match pVals with
    | [] => none
    | _ :: _ => some (listSumInt pVals)

def evalMultiStepChecked19 (inputs : List Int) (acc : List Int) (node : MultiNode19) :
    Option (List Int) :=
  if node.jacobian.length = node.parents.length then
    match gatherParentsChecked19 acc node.parents with
    | none => none
    | some pVals =>
      if checkDomainBoxes19 node.domainBox pVals then
        match evalMultiOpChecked19 inputs node.op pVals with
        | some val => some (acc ++ [val])
        | none => none
      else none
  else none

def evalMultiLoopChecked19 (inputs : List Int) : MultiDAG19 → List Int → Option (List Int)
  | [], acc => some acc
  | node :: rest, acc =>
    match evalMultiStepChecked19 inputs acc node with
    | some accNext => evalMultiLoopChecked19 inputs rest accNext
    | none => none

/-- Strict zero-default `List` evaluator: rejects any malformed graph or domain-box violation. -/
def evalMultiChecked19 (g : MultiDAG19) (inputs : List Int) : Option (List Int) :=
  if WellFormedDAG19 inputs.length g then
    evalMultiLoopChecked19 inputs g []
  else
    none

def evalMultiStepArrayChecked19 (inputs : Array Int) (acc : Array Int) (node : MultiNode19) :
    Option (Array Int) :=
  if node.jacobian.length = node.parents.length then
    match gatherParentsArrayChecked19 acc node.parents with
    | none => none
    | some pVals =>
      if checkDomainBoxes19 node.domainBox pVals then
        match evalMultiOpArrayChecked19 inputs node.op pVals with
        | some val => some (acc.push val)
        | none => none
      else none
  else none

def evalMultiLoopArrayChecked19 (inputs : Array Int) :
    MultiDAG19 → Array Int → Option (Array Int)
  | [], acc => some acc
  | node :: rest, acc =>
    match evalMultiStepArrayChecked19 inputs acc node with
    | some accNext => evalMultiLoopArrayChecked19 inputs rest accNext
    | none => none

/-- Concrete `Array`-backed strict zero-default `O(|V| + |E|)` evaluator:
    rejects any malformed graph, arity/length mismatch, out-of-bounds read, or box violation. -/
def evalMultiArrayChecked19 (g : MultiDAG19) (inputs : Array Int) : Option (Array Int) :=
  if WellFormedDAG19 inputs.size g then
    evalMultiLoopArrayChecked19 inputs g #[]
  else
    none

/-- Strict zero-default `Choice18.Reader` backed by `evalMultiArrayChecked19`:
    returns `none` if graph execution fails or any requested output node index is out of bounds. -/
def gatherArrayIndicesChecked19 (arr : Array Int) : List Nat → Option (List Int)
  | [] => some []
  | idx :: rest =>
    match arr[idx]?, gatherArrayIndicesChecked19 arr rest with
    | some v, some vs => some (v :: vs)
    | _, _ => none

def multiDAGCheckedReader19 (g : MultiDAG19) (outNodes : List Nat) : Choice18.Reader :=
  fun z =>
    match evalMultiArrayChecked19 g (Heads18.raw z).toArray with
    | none => none
    | some arr => gatherArrayIndicesChecked19 arr outNodes

def allStepsInBoxLoop19 (inputs : List Int) : MultiDAG19 → List Int → Bool
  | [], _ => true
  | node :: rest, acc =>
    let pVals := node.parents.map (fun p => (acc[p]?).getD 0)
    checkDomainBoxes19 node.domainBox pVals &&
      allStepsInBoxLoop19 inputs rest (evalMultiStep19 inputs acc node)

/-- Computable domain-box residency predicate along forward evaluation. -/
def AllNodesInDomainBox19 (g : MultiDAG19) (inputs : List Int) : Bool :=
  allStepsInBoxLoop19 inputs g []

theorem malformedDAG_evalChecked_none (g : MultiDAG19) (inputs : List Int)
    (hbad : WellFormedDAG19 inputs.length g = false) :
    evalMultiChecked19 g inputs = none := by
  unfold evalMultiChecked19
  rw [hbad]
  rfl

private theorem gatherParentsChecked19_of_lt (acc : List Int) (ps : List Nat)
    (hall : ∀ p ∈ ps, p < acc.length) :
    gatherParentsChecked19 acc ps = some (ps.map (fun p => (acc[p]?).getD 0)) := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    have hpLt : p < acc.length := hall p List.mem_cons_self
    obtain ⟨v, hv⟩ := getElem?_of_lt acc hpLt
    have hrest := ih (fun q hq => hall q (List.mem_cons_of_mem _ hq))
    simp only [gatherParentsChecked19, hv, hrest, List.map_cons]
    rfl

private theorem gatherParentsChecked19_some_implies (acc : List Int) (ps : List Nat) :
    ∀ {pVals : List Int},
      gatherParentsChecked19 acc ps = some pVals →
      pVals = ps.map (fun p => (acc[p]?).getD 0) := by
  induction ps with
  | nil =>
    intro pVals h
    have heq : [] = pVals := Option.some.inj h
    exact heq.symm
  | cons p rest ih =>
    intro pVals h
    simp only [gatherParentsChecked19] at h
    cases hp : acc[p]? with
    | none =>
      rw [hp] at h
      contradiction
    | some v =>
      rw [hp] at h
      cases hrest : gatherParentsChecked19 acc rest with
      | none =>
        rw [hrest] at h
        contradiction
      | some vs =>
        rw [hrest] at h
        have heq : v :: vs = pVals := Option.some.inj h
        subst heq
        have hmap := ih hrest
        simp only [List.map_cons, hp, ← hmap]
        rfl

theorem evalMultiOpChecked19_of_wellFormed (inputs : List Int) (op : MultiOp19)
    (pVals : List Int) (hwf : WellFormedOpArity19 inputs.length pVals.length op = true) :
    evalMultiOpChecked19 inputs op pVals = some (evalMultiOp19 inputs op pVals) := by
  cases op with
  | inputSlot idx =>
    simp only [WellFormedOpArity19, decide_eq_true_eq] at hwf
    cases pVals with
    | cons _ _ => simp at hwf
    | nil =>
      obtain ⟨v, hv⟩ := getElem?_of_lt inputs hwf.2
      simp only [evalMultiOpChecked19, evalMultiOp19, hv]
      rfl
  | constVal w =>
    simp only [WellFormedOpArity19, decide_eq_true_eq] at hwf
    cases pVals with
    | nil => rfl
    | cons _ _ => simp at hwf
  | affineDot scaleDiv bias weights =>
    simp only [WellFormedOpArity19, decide_eq_true_eq] at hwf
    have hs : scaleDiv ≠ 0 := by omega
    have hd := dotIntChecked_eq_some weights pVals hwf.2.symm
    simp only [evalMultiOpChecked19, evalMultiOp19, effScale19, if_neg hs, hd]
  | elemMul scaleDiv =>
    simp only [WellFormedOpArity19, decide_eq_true_eq] at hwf
    have hs : scaleDiv ≠ 0 := by omega
    cases pVals with
    | nil => simp at hwf
    | cons x t1 =>
      cases t1 with
      | nil => simp at hwf
      | cons y t2 =>
        cases t2 with
        | cons _ _ => simp at hwf
        | nil =>
          simp only [evalMultiOpChecked19, evalMultiOp19, effScale19, if_neg hs]
  | layerNorm scaleDiv epsFloor gamma beta =>
    simp only [WellFormedOpArity19, decide_eq_true_eq] at hwf
    have hse : (scaleDiv = 0 || epsFloor = 0) = false := by
      cases scaleDiv with
      | zero => omega
      | succ _ =>
        cases epsFloor with
        | zero => omega
        | succ _ => rfl
    cases pVals with
    | nil => simp at hwf
    | cons u0 t1 =>
      cases t1 with
      | nil => simp at hwf
      | cons d t2 =>
        cases t2 with
        | cons _ _ => simp at hwf
        | nil =>
          simp only [evalMultiOpChecked19, evalMultiOp19, hse]
          rfl
  | pwlUnary scaleDiv bias knots =>
    simp only [WellFormedOpArity19, decide_eq_true_eq] at hwf
    have hs : scaleDiv ≠ 0 := by omega
    cases pVals with
    | nil => simp at hwf
    | cons x t1 =>
      cases t1 with
      | cons _ _ => simp at hwf
      | nil =>
        simp only [evalMultiOpChecked19, evalMultiOp19, if_neg hs]
        rfl
  | residualAdd =>
    simp only [WellFormedOpArity19, decide_eq_true_eq] at hwf
    cases pVals with
    | nil => simp at hwf
    | cons _ _ => rfl

theorem evalMultiOpChecked19_some_eq (inputs : List Int) (op : MultiOp19) (pVals : List Int)
    {val : Int} (h : evalMultiOpChecked19 inputs op pVals = some val) :
    val = evalMultiOp19 inputs op pVals := by
  cases op with
  | inputSlot idx =>
    cases pVals with
    | cons _ _ => simp [evalMultiOpChecked19] at h
    | nil =>
      simp only [evalMultiOpChecked19] at h
      simp only [evalMultiOp19, h]
      rfl
  | constVal w =>
    cases pVals with
    | cons _ _ => simp [evalMultiOpChecked19] at h
    | nil =>
      simp only [evalMultiOpChecked19, Option.some.injEq] at h
      exact h.symm
  | affineDot scaleDiv bias weights =>
    by_cases hs : scaleDiv = 0
    · simp [evalMultiOpChecked19, hs] at h
    · simp only [evalMultiOpChecked19, if_neg hs] at h
      cases hd : dotIntChecked weights pVals with
      | none =>
        rw [hd] at h
        contradiction
      | some prod =>
        rw [hd] at h
        have hinj : Delta.nearest (scaleDiv : Int) (bias + prod) = val := Option.some.inj h
        obtain ⟨_, hprod⟩ := dotIntChecked_some_implies weights pVals prod hd
        simp only [evalMultiOp19, effScale19, if_neg hs, ← hinj, hprod]
  | elemMul scaleDiv =>
    by_cases hs : scaleDiv = 0
    · simp [evalMultiOpChecked19, hs] at h
    · simp only [evalMultiOpChecked19, if_neg hs] at h
      cases pVals with
      | nil => simp at h
      | cons x t1 =>
        cases t1 with
        | nil => simp at h
        | cons y t2 =>
          cases t2 with
          | cons _ _ => simp at h
          | nil =>
            have hinj : Delta.nearest (scaleDiv : Int) (x * y) = val := Option.some.inj h
            simp only [evalMultiOp19, effScale19, if_neg hs, ← hinj]
  | layerNorm scaleDiv epsFloor gamma beta =>
    cases hse : (scaleDiv = 0 || epsFloor = 0) with
    | true =>
      simp [evalMultiOpChecked19, hse] at h
    | false =>
      simp only [evalMultiOpChecked19, hse] at h
      cases pVals with
      | nil => simp at h
      | cons u0 t1 =>
        cases t1 with
        | nil => simp at h
        | cons d t2 =>
          cases t2 with
          | cons _ _ => simp at h
          | nil =>
            have hinj := Option.some.inj h
            rw [← hinj]
            rfl
  | pwlUnary scaleDiv bias knots =>
    by_cases hs : scaleDiv = 0
    · simp [evalMultiOpChecked19, hs] at h
    · simp only [evalMultiOpChecked19, if_neg hs] at h
      cases pVals with
      | nil => simp at h
      | cons x t1 =>
        cases t1 with
        | cons _ _ => simp at h
        | nil =>
          have hinj := Option.some.inj h
          rw [← hinj]
          rfl
  | residualAdd =>
    cases pVals with
    | nil => simp [evalMultiOpChecked19] at h
    | cons _ _ =>
      have hinj := Option.some.inj h
      exact hinj.symm

private theorem evalMultiLoopChecked19_of_wf (inputs : List Int) (g : MultiDAG19) :
    ∀ (acc : List Int),
      wellFormedDAGFrom19 inputs.length acc.length g = true →
      allStepsInBoxLoop19 inputs g acc = true →
      evalMultiLoopChecked19 inputs g acc = some (evalMultiLoop19 inputs g acc) := by
  induction g with
  | nil =>
    intro _ _ _
    rfl
  | cons node rest ih =>
    intro acc hwf hbox
    simp only [wellFormedDAGFrom19, WellFormedNode19, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq] at hwf
    obtain ⟨⟨⟨⟨hpar, _⟩, hjac⟩, harity⟩, hwfRest⟩ := hwf
    simp only [allStepsInBoxLoop19, Bool.and_eq_true] at hbox
    obtain ⟨hboxCur, hboxRest⟩ := hbox
    have hgather := gatherParentsChecked19_of_lt acc node.parents hpar
    let pVals := node.parents.map (fun p => (acc[p]?).getD 0)
    have hplen : pVals.length = node.parents.length := by
      simp [pVals]
    have hop := evalMultiOpChecked19_of_wellFormed inputs node.op pVals (by rw [hplen]; exact harity)
    have hstep : evalMultiStepChecked19 inputs acc node =
        some (evalMultiStep19 inputs acc node) := by
      unfold evalMultiStepChecked19 evalMultiStep19
      rw [if_pos hjac, hgather]
      change (if checkDomainBoxes19 node.domainBox pVals = true then
          match evalMultiOpChecked19 inputs node.op pVals with
          | some val => some (acc ++ [val])
          | none => none
        else none) = some (acc ++ [evalMultiOp19 inputs node.op pVals])
      rw [if_pos hboxCur, hop]
    simp only [evalMultiLoopChecked19, hstep, evalMultiLoop19_cons]
    have haccLen : (evalMultiStep19 inputs acc node).length = acc.length + 1 := by
      simp [evalMultiStep19]
    apply ih (evalMultiStep19 inputs acc node)
    · rw [haccLen]
      exact hwfRest
    · exact hboxRest

theorem wellFormedDAG_evalChecked_eq_some (g : MultiDAG19) (inputs : List Int)
    (hwf : WellFormedDAG19 inputs.length g = true)
    (hbox : AllNodesInDomainBox19 g inputs = true) :
    evalMultiChecked19 g inputs = some (evalMulti19 g inputs) := by
  unfold evalMultiChecked19 evalMulti19
  rw [if_pos hwf]
  exact evalMultiLoopChecked19_of_wf inputs g [] hwf hbox

private theorem evalMultiLoopChecked19_sound (inputs : List Int) (g : MultiDAG19) :
    ∀ (acc vals : List Int),
      evalMultiLoopChecked19 inputs g acc = some vals →
      allStepsInBoxLoop19 inputs g acc = true ∧ vals = evalMultiLoop19 inputs g acc := by
  induction g with
  | nil =>
    intro acc vals h
    have heq : acc = vals := Option.some.inj h
    subst heq
    exact ⟨rfl, rfl⟩
  | cons node rest ih =>
    intro acc vals h
    simp only [evalMultiLoopChecked19] at h
    cases hstep : evalMultiStepChecked19 inputs acc node with
    | none =>
      rw [hstep] at h
      contradiction
    | some accNext =>
      rw [hstep] at h
      unfold evalMultiStepChecked19 at hstep
      by_cases hjac : node.jacobian.length = node.parents.length
      · rw [if_pos hjac] at hstep
        cases hg : gatherParentsChecked19 acc node.parents with
        | none =>
          rw [hg] at hstep
          contradiction
        | some pVals =>
          rw [hg] at hstep
          dsimp only at hstep
          have hpEq := gatherParentsChecked19_some_implies acc node.parents hg
          cases hbox : checkDomainBoxes19 node.domainBox pVals with
          | false =>
            simp [hbox] at hstep
          | true =>
            rw [hbox, if_pos rfl] at hstep
            cases hop : evalMultiOpChecked19 inputs node.op pVals with
            | none =>
              simp [hop] at hstep
            | some val =>
              rw [hop] at hstep
              dsimp only at hstep h
              have hnext : acc ++ [val] = accNext := Option.some.inj hstep
              have hvalEq := evalMultiOpChecked19_some_eq inputs node.op pVals hop
              have haccEq : accNext = evalMultiStep19 inputs acc node := by
                unfold evalMultiStep19
                rw [← hnext, hvalEq, ← hpEq]
              obtain ⟨hboxRest, hvalsEq⟩ := ih accNext vals h
              rw [haccEq] at hboxRest hvalsEq
              simp only [allStepsInBoxLoop19, ← hpEq, hbox, Bool.true_and,
                evalMultiLoop19_cons]
              exact ⟨hboxRest, hvalsEq⟩
      · rw [if_neg hjac] at hstep
        contradiction

theorem evalMultiChecked19_sound {g : MultiDAG19} {inputs vals : List Int}
    (h : evalMultiChecked19 g inputs = some vals) :
    WellFormedDAG19 inputs.length g = true ∧
    AllNodesInDomainBox19 g inputs = true ∧
    vals = evalMulti19 g inputs := by
  unfold evalMultiChecked19 at h
  cases hwf : WellFormedDAG19 inputs.length g with
  | false =>
    rw [hwf] at h
    contradiction
  | true =>
    rw [hwf, if_pos rfl] at h
    obtain ⟨hbox, hvals⟩ := evalMultiLoopChecked19_sound inputs g [] vals h
    exact ⟨rfl, hbox, hvals⟩

private theorem gatherParentsArrayChecked19_eq_toList (acc : Array Int) (ps : List Nat) :
    gatherParentsArrayChecked19 acc ps = gatherParentsChecked19 acc.toList ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    simp only [gatherParentsArrayChecked19, gatherParentsChecked19,
      array_getElem?_eq_toList, ih]

private theorem evalMultiOpArrayChecked19_eq_toList (inputs : Array Int) (op : MultiOp19)
    (pVals : List Int) :
    evalMultiOpArrayChecked19 inputs op pVals =
      evalMultiOpChecked19 inputs.toList op pVals := by
  cases op with
  | inputSlot idx =>
    cases pVals with
    | nil =>
      simp only [evalMultiOpArrayChecked19, evalMultiOpChecked19, array_getElem?_eq_toList]
    | cons _ _ => rfl
  | constVal _ => rfl
  | affineDot _ _ _ => rfl
  | elemMul _ => rfl
  | layerNorm _ _ _ _ => rfl
  | pwlUnary _ _ _ => rfl
  | residualAdd => rfl

private theorem evalMultiStepArrayChecked19_toList (inputs acc : Array Int) (node : MultiNode19) :
    Option.map (fun a => a.toList) (evalMultiStepArrayChecked19 inputs acc node) =
      evalMultiStepChecked19 inputs.toList acc.toList node := by
  unfold evalMultiStepArrayChecked19 evalMultiStepChecked19
  rw [gatherParentsArrayChecked19_eq_toList]
  by_cases hjac : node.jacobian.length = node.parents.length
  · rw [if_pos hjac, if_pos hjac]
    cases gatherParentsChecked19 acc.toList node.parents with
    | none => rfl
    | some pVals =>
      dsimp only
      rw [evalMultiOpArrayChecked19_eq_toList]
      cases checkDomainBoxes19 node.domainBox pVals with
      | false => rfl
      | true =>
        rw [if_pos rfl, if_pos rfl]
        cases evalMultiOpChecked19 inputs.toList node.op pVals with
        | none => rfl
        | some val =>
          dsimp only
          rw [Option.map_some, array_push_toList]
  · rw [if_neg hjac, if_neg hjac]
    rfl

private theorem evalMultiLoopArrayChecked19_toList (inputs : Array Int) (g : MultiDAG19)
    (acc : Array Int) :
    Option.map (fun a => a.toList) (evalMultiLoopArrayChecked19 inputs g acc) =
      evalMultiLoopChecked19 inputs.toList g acc.toList := by
  induction g generalizing acc with
  | nil => rfl
  | cons node rest ih =>
    simp only [evalMultiLoopArrayChecked19, evalMultiLoopChecked19]
    have hstep := evalMultiStepArrayChecked19_toList inputs acc node
    cases hs : evalMultiStepArrayChecked19 inputs acc node with
    | none =>
      rw [hs] at hstep
      change none = evalMultiStepChecked19 inputs.toList acc.toList node at hstep
      rw [← hstep]
      rfl
    | some accNext =>
      rw [hs] at hstep
      simp only [Option.map_some] at hstep
      rw [← hstep]
      exact ih accNext

theorem evalMultiArrayChecked19_toList_eq (g : MultiDAG19) (inputs : Array Int) :
    Option.map (fun a => a.toList) (evalMultiArrayChecked19 g inputs) =
      evalMultiChecked19 g inputs.toList := by
  unfold evalMultiArrayChecked19 evalMultiChecked19
  have hsize : inputs.size = inputs.toList.length := rfl
  rw [hsize]
  cases WellFormedDAG19 inputs.toList.length g with
  | false => rfl
  | true =>
    simp only [↓reduceIte]
    exact evalMultiLoopArrayChecked19_toList inputs g #[]

theorem evalMultiArrayChecked19_sound {g : MultiDAG19} {inputs outArr : Array Int}
    (h : evalMultiArrayChecked19 g inputs = some outArr) :
    WellFormedDAG19 inputs.size g = true ∧
    AllNodesInDomainBox19 g inputs.toList = true ∧
    outArr.toList = (evalMultiArray19 g inputs).toList := by
  have heq := evalMultiArrayChecked19_toList_eq g inputs
  rw [h] at heq
  simp only [Option.map_some] at heq
  obtain ⟨hwf, hbox, hvals⟩ := evalMultiChecked19_sound heq.symm
  have hsize : inputs.size = inputs.toList.length := rfl
  rw [← hsize] at hwf
  rw [← evalMultiArray19_toList_eq] at hvals
  exact ⟨hwf, hbox, hvals⟩

/-- Widened pre-rounding accumulator bit-width for an `affineDot` node with operand/weight bit-width `bw`
    and fan-in `≤ 2 ^ fanBits`. -/
def dotAccBits19 (bw fanBits : Nat) : Nat :=
  2 * bw + fanBits + 1

@[simp]
theorem dotAccBits19_eq (bw fanBits : Nat) :
    dotAccBits19 bw fanBits = 2 * bw + fanBits + 1 := rfl

private theorem pow2_add19 (a b : Nat) : 2 ^ (a + b) = 2 ^ a * 2 ^ b := by
  induction b with
  | zero =>
    have h0 : a + 0 = a := by omega
    rw [h0, Nat.pow_zero]
    omega
  | succ m ih =>
    have hadd : a + (m + 1) = (a + m) + 1 := by omega
    rw [hadd, Nat.pow_succ, Nat.pow_succ, ih, Nat.mul_assoc]

private theorem nat_mul_cast_int (a b : Nat) :
    ((a * b : Nat) : Int) = (a : Int) * (b : Int) := by
  induction a with
  | zero => simp
  | succ aPrev ih =>
    rw [Nat.add_mul]
    have h1b : 1 * b = b := by omega
    rw [h1b]
    have hcast1 : ((aPrev * b + b : Nat) : Int) = ((aPrev * b : Nat) : Int) + (b : Int) := by
      omega
    have hcast2 : ((aPrev + 1 : Nat) : Int) = (aPrev : Int) + 1 := by
      omega
    rw [hcast1, ih, hcast2, Int.add_mul, Int.one_mul]

theorem checkDomainBoxes19_parent_iabs_le19 (boxes : List Cell18.Box) (pVals : List Int) (M : Nat)
    (hcheck : checkDomainBoxes19 boxes pVals = true)
    (hbox : ∀ b ∈ boxes, b.mag ≤ (M : Int)) :
    ∀ pVal ∈ pVals, iabs pVal ≤ (M : Int) := by
  induction boxes generalizing pVals with
  | nil =>
    cases pVals with
    | nil =>
      intro _ hm
      cases hm
    | cons _ _ =>
      simp [checkDomainBoxes19] at hcheck
  | cons b bs ih =>
    cases pVals with
    | nil =>
      simp [checkDomainBoxes19] at hcheck
    | cons v vs =>
      simp only [checkDomainBoxes19, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      intro u hu
      rcases List.mem_cons.mp hu with rfl | htail
      · have hcov : b.covers u := hcheck.1
        have hmag : iabs u ≤ b.mag := Cell18.magnitude b u hcov
        have hb : b.mag ≤ (M : Int) := hbox b List.mem_cons_self
        exact Int.le_trans hmag hb
      · exact ih vs hcheck.2 (fun b1 hb1 => hbox b1 (List.mem_cons_of_mem _ hb1)) u htail

theorem elemMul_prod_iabs_le19 (x y : Int) (M : Nat)
    (hx : iabs x ≤ (M : Int)) (hy : iabs y ≤ (M : Int)) :
    iabs (x * y) ≤ ((M * M : Nat) : Int) := by
  have hm1 := Int.mul_le_mul_of_nonneg_right hx (iabs_nonneg y)
  have hm2 := Int.mul_le_mul_of_nonneg_left hy (show (0 : Int) ≤ (M : Int) by omega)
  rw [← nat_mul_cast_int M M] at hm2
  rw [iabs_mul]
  exact Int.le_trans hm1 hm2

theorem dotInt_iabs_le_mul19 (ws pVals : List Int) (M : Nat)
    (hw : ∀ w ∈ ws, iabs w ≤ (M : Int))
    (hp : ∀ v ∈ pVals, iabs v ≤ (M : Int)) :
    iabs (dotInt ws pVals) ≤ ((ws.length * M * M : Nat) : Int) := by
  induction ws generalizing pVals with
  | nil =>
    simp [dotInt, iabs]
  | cons w wrest ih =>
    cases pVals with
    | nil =>
      simp only [dotInt_nil_right, iabs_zero]
      omega
    | cons v vrest =>
      have hw0 : iabs w ≤ (M : Int) := hw w List.mem_cons_self
      have hv0 : iabs v ≤ (M : Int) := hp v List.mem_cons_self
      have hwv := elemMul_prod_iabs_le19 w v M hw0 hv0
      have htail := ih vrest
        (fun w1 hw1 => hw w1 (List.mem_cons_of_mem _ hw1))
        (fun v1 hv1 => hp v1 (List.mem_cons_of_mem _ hv1))
      have hwv2 := (iabs_le_iff (w * v) ((M * M : Nat) : Int)).mp hwv
      have htail2 := (iabs_le_iff (dotInt wrest vrest) ((wrest.length * M * M : Nat) : Int)).mp htail
      have hlen : (wrest.length + 1) * M * M = M * M + wrest.length * M * M := by
        rw [Nat.add_mul, Nat.add_mul]
        have h1 : 1 * M = M := by omega
        rw [h1]
        omega
      simp only [dotInt_cons, List.length_cons, hlen]
      apply (iabs_le_iff _ _).mpr
      omega

theorem affineDot_accum_iabs_le19 (bias : Int) (ws pVals : List Int) (bw : Nat)
    (hbias : iabs bias ≤ ((2 ^ bw : Nat) : Int))
    (hw : ∀ w ∈ ws, iabs w ≤ ((2 ^ bw : Nat) : Int))
    (hp : ∀ v ∈ pVals, iabs v ≤ ((2 ^ bw : Nat) : Int)) :
    iabs (bias + dotInt ws pVals) ≤ (((ws.length + 1) * (2 ^ bw) * (2 ^ bw) : Nat) : Int) := by
  have hpow : 1 ≤ 2 ^ bw := Nat.pow_pos (by decide)
  have hmulPow := Nat.mul_le_mul_right (2 ^ bw) hpow
  have hbiasSq : iabs bias ≤ (((2 ^ bw) * (2 ^ bw) : Nat) : Int) :=
    Int.le_trans hbias (by omega)
  have hdot := dotInt_iabs_le_mul19 ws pVals (2 ^ bw) hw hp
  have hb2 := (iabs_le_iff bias (((2 ^ bw) * (2 ^ bw) : Nat) : Int)).mp hbiasSq
  have hd2 := (iabs_le_iff (dotInt ws pVals) ((ws.length * (2 ^ bw) * (2 ^ bw) : Nat) : Int)).mp hdot
  have hlen : (ws.length + 1) * (2 ^ bw) * (2 ^ bw) =
      (2 ^ bw) * (2 ^ bw) + ws.length * (2 ^ bw) * (2 ^ bw) := by
    rw [Nat.add_mul, Nat.add_mul]
    have h1 : 1 * (2 ^ bw) = 2 ^ bw := by omega
    rw [h1]
    omega
  rw [hlen]
  apply (iabs_le_iff _ _).mpr
  omega

theorem affineDot_accum_fits_dotAccBits19 (bias : Int) (ws pVals : List Int) (bw fanBits : Nat)
    (hfan : ws.length ≤ 2 ^ fanBits)
    (hbias : iabs bias ≤ ((2 ^ bw : Nat) : Int))
    (hw : ∀ w ∈ ws, iabs w ≤ ((2 ^ bw : Nat) : Int))
    (hp : ∀ v ∈ pVals, iabs v ≤ ((2 ^ bw : Nat) : Int)) :
    iabs (bias + dotInt ws pVals) ≤ ((2 ^ dotAccBits19 bw fanBits : Nat) : Int) := by
  have hacc := affineDot_accum_iabs_le19 bias ws pVals bw hbias hw hp
  have hfpos : 1 ≤ 2 ^ fanBits := Nat.pow_pos (by decide)
  have hsucc := Nat.succ_le_succ hfan
  have hflen : ws.length + 1 ≤ 2 ^ (fanBits + 1) := by
    rw [Nat.pow_succ]
    omega
  have hmul := Nat.mul_le_mul_right ((2 ^ bw) * (2 ^ bw)) hflen
  rw [← Nat.mul_assoc, ← Nat.mul_assoc] at hmul
  have hexp : dotAccBits19 bw fanBits = ((fanBits + 1) + bw) + bw := by
    unfold dotAccBits19
    omega
  have hpowEq : 2 ^ dotAccBits19 bw fanBits = (2 ^ (fanBits + 1)) * (2 ^ bw) * (2 ^ bw) := by
    rw [hexp, pow2_add19 ((fanBits + 1) + bw) bw, pow2_add19 (fanBits + 1) bw]
  exact Int.le_trans hacc (by omega)

/-- Computable per-node box-magnitude and weight/bias bit-width guard (`≤ 2 ^ bw`). -/
def checkNodeBoxesAndParamsBounded19 (bw : Nat) (node : MultiNode19) : Bool :=
  let M : Int := ((2 ^ bw : Nat) : Int)
  node.domainBox.all (fun b => decide (b.mag ≤ M)) &&
  match node.op with
  | .constVal w => decide (iabs w ≤ M)
  | .affineDot _ bias ws =>
    decide (iabs bias ≤ M) && ws.all (fun w => decide (iabs w ≤ M))
  | _ => true

/-- Computable whole-DAG box-magnitude and weight/bias bit-width guard (`≤ 2 ^ bw`). -/
def checkDAGBoxesAndParamsBounded19 (bw : Nat) (g : MultiDAG19) : Bool :=
  g.all (checkNodeBoxesAndParamsBounded19 bw)

private theorem gatherParentsChecked19_some_lt (acc : List Int) (ps : List Nat) :
    ∀ {pVals : List Int},
      gatherParentsChecked19 acc ps = some pVals →
      ∀ p ∈ ps, p < acc.length := by
  induction ps with
  | nil =>
    intro _ _ _ hm
    cases hm
  | cons p rest ih =>
    intro pVals h q hq
    simp only [gatherParentsChecked19] at h
    cases hp : acc[p]? with
    | none =>
      rw [hp] at h
      contradiction
    | some v =>
      rw [hp] at h
      cases hrest : gatherParentsChecked19 acc rest with
      | none =>
        rw [hrest] at h
        contradiction
      | some vs =>
        rcases List.mem_cons.mp hq with rfl | htail
        · exact getElem?_some_lt acc hp
        · exact ih hrest q htail

private theorem map_parent_eq_of_prefix (vals acc : List Int) (ps : List Nat)
    (hpref : ∀ p ∈ ps, vals[p]? = acc[p]?) :
    ps.map (fun p => (vals[p]?).getD 0) = ps.map (fun p => (acc[p]?).getD 0) := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, hpref p List.mem_cons_self,
      ih (fun q hq => hpref q (List.mem_cons_of_mem _ hq))]

private theorem evalMultiOpChecked19_some_bounds (inputs pVals : List Int) (bw : Nat)
    (node : MultiNode19) (val : Int)
    (hop : evalMultiOpChecked19 inputs node.op pVals = some val)
    (hbound : checkNodeBoxesAndParamsBounded19 bw node = true)
    (hp : ∀ pVal ∈ pVals, iabs pVal ≤ ((2 ^ bw : Nat) : Int)) :
    (∀ scaleDiv bias ws, node.op = .affineDot scaleDiv bias ws →
      ws.length = pVals.length ∧
      iabs (bias + dotInt ws pVals) ≤
        (((ws.length + 1) * (2 ^ bw) * (2 ^ bw) : Nat) : Int)) ∧
    (∀ scaleDiv, node.op = .elemMul scaleDiv →
      ∃ x y : Int, pVals = [x, y] ∧
        iabs (x * y) ≤ (((2 ^ bw) * (2 ^ bw) : Nat) : Int)) := by
  refine ⟨?_, ?_⟩
  · intro scaleDiv bias ws heq
    unfold checkNodeBoxesAndParamsBounded19 at hbound
    rw [heq] at hop hbound
    dsimp only at hbound
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hbound
    simp only [evalMultiOpChecked19] at hop
    by_cases hs : scaleDiv = 0
    · rw [if_pos hs] at hop
      contradiction
    · rw [if_neg hs] at hop
      cases hd : dotIntChecked ws pVals with
      | none =>
        simp [hd] at hop
      | some prod =>
        obtain ⟨hlen, _⟩ := dotIntChecked_some_implies ws pVals prod hd
        exact ⟨hlen, affineDot_accum_iabs_le19 bias ws pVals bw hbound.2.1 hbound.2.2 hp⟩
  · intro scaleDiv heq
    rw [heq] at hop
    simp only [evalMultiOpChecked19] at hop
    by_cases hs : scaleDiv = 0
    · rw [if_pos hs] at hop
      contradiction
    · rw [if_neg hs] at hop
      cases pVals with
      | nil => contradiction
      | cons x tail1 =>
        cases tail1 with
        | nil => contradiction
        | cons y tail2 =>
          cases tail2 with
          | cons _ _ => contradiction
          | nil =>
            have hx := hp x List.mem_cons_self
            have hy := hp y (List.mem_cons_of_mem _ List.mem_cons_self)
            exact ⟨x, y, rfl, elemMul_prod_iabs_le19 x y (2 ^ bw) hx hy⟩

private theorem evalMultiLoopChecked19_node_bounded (inputs : List Int) (bw : Nat)
    (g : MultiDAG19) :
    ∀ (acc vals : List Int) (idx : Nat) (node : MultiNode19),
      evalMultiLoopChecked19 inputs g acc = some vals →
      checkDAGBoxesAndParamsBounded19 bw g = true →
      g[idx]? = some node →
      let pVals := node.parents.map (fun p => (vals[p]?).getD 0)
      checkDomainBoxes19 node.domainBox pVals = true ∧
      (∀ pVal ∈ pVals, iabs pVal ≤ ((2 ^ bw : Nat) : Int)) ∧
      (∀ scaleDiv bias ws, node.op = .affineDot scaleDiv bias ws →
        ws.length = pVals.length ∧
        iabs (bias + dotInt ws pVals) ≤
          (((ws.length + 1) * (2 ^ bw) * (2 ^ bw) : Nat) : Int)) ∧
      (∀ scaleDiv, node.op = .elemMul scaleDiv →
        ∃ x y : Int, pVals = [x, y] ∧
          iabs (x * y) ≤ (((2 ^ bw) * (2 ^ bw) : Nat) : Int)) := by
  induction g with
  | nil =>
    intro _ _ idx _ _ _ hnode
    cases idx <;> contradiction
  | cons hd rest ih =>
    intro acc vals idx node hloop hbound hnode
    have hall := List.all_eq_true.mp hbound
    have hhdBound : checkNodeBoxesAndParamsBounded19 bw hd = true :=
      hall hd List.mem_cons_self
    have hrestBound : checkDAGBoxesAndParamsBounded19 bw rest = true :=
      List.all_eq_true.mpr (fun nd hnd => hall nd (List.mem_cons_of_mem _ hnd))
    simp only [evalMultiLoopChecked19] at hloop
    cases hstep : evalMultiStepChecked19 inputs acc hd with
    | none =>
      rw [hstep] at hloop
      contradiction
    | some accNext =>
      rw [hstep] at hloop
      cases idx with
      | succ idxNext =>
        exact ih accNext vals idxNext node hloop hrestBound hnode
      | zero =>
        have hEqNode : hd = node := Option.some.inj hnode
        subst hEqNode
        unfold evalMultiStepChecked19 at hstep
        by_cases hjac : hd.jacobian.length = hd.parents.length
        · rw [if_pos hjac] at hstep
          cases hg : gatherParentsChecked19 acc hd.parents with
          | none =>
            rw [hg] at hstep
            contradiction
          | some pVals =>
            rw [hg] at hstep
            dsimp only at hstep
            cases hbox : checkDomainBoxes19 hd.domainBox pVals with
            | false =>
              simp [hbox] at hstep
            | true =>
              rw [hbox, if_pos rfl] at hstep
              cases hop : evalMultiOpChecked19 inputs hd.op pVals with
              | none =>
                simp [hop] at hstep
              | some val =>
                rw [hop] at hstep
                dsimp only at hstep hloop
                have hnext : acc ++ [val] = accNext := Option.some.inj hstep
                obtain ⟨_, hvalsEq⟩ := evalMultiLoopChecked19_sound inputs rest accNext vals hloop
                have hlt : ∀ p ∈ hd.parents, p < acc.length :=
                  gatherParentsChecked19_some_lt acc hd.parents hg
                have hpref : ∀ p ∈ hd.parents, vals[p]? = acc[p]? := by
                  intro p hpMem
                  have hpLt := hlt p hpMem
                  have hpLtNext : p < accNext.length := by
                    rw [← hnext, List.length_append, List.length_cons, List.length_nil]
                    omega
                  rw [hvalsEq, evalMultiLoop19_prefix inputs rest accNext hpLtNext,
                    ← hnext, getElem?_append_left acc [val] hpLt]
                have hpMapEq : hd.parents.map (fun p => (vals[p]?).getD 0) = pVals := by
                  rw [map_parent_eq_of_prefix vals acc hd.parents hpref,
                    ← gatherParentsChecked19_some_implies acc hd.parents hg]
                have hboxMag : ∀ b ∈ hd.domainBox, b.mag ≤ ((2 ^ bw : Nat) : Int) := by
                  unfold checkNodeBoxesAndParamsBounded19 at hhdBound
                  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hhdBound
                  exact hhdBound.1
                have hpBound := checkDomainBoxes19_parent_iabs_le19
                  hd.domainBox pVals (2 ^ bw) hbox hboxMag
                have hopBounds := evalMultiOpChecked19_some_bounds
                  inputs pVals bw hd val hop hhdBound hpBound
                dsimp only
                rw [hpMapEq]
                exact ⟨hbox, hpBound, hopBounds.1, hopBounds.2⟩
        · rw [if_neg hjac] at hstep
          contradiction

private theorem map_array_getD_eq_toList (arr : Array Int) (ps : List Nat) :
    ps.map (fun p => (arr[p]?).getD 0) = ps.map (fun p => (arr.toList[p]?).getD 0) := by
  simp only [array_getElem?_eq_toList]

/-- Checked-path intermediate magnitude certificate: whenever `evalMultiArrayChecked19 g inputs`
    succeeds with `some outArr` and all node domain boxes & weights/biases are bounded by `2 ^ bw`,
    every node `g[idx]? = some node` has all parent operands bounded by `2 ^ bw`, every
    `affineDot` pre-rounding accumulator bounded by `(ws.length + 1) * 2 ^ bw * 2 ^ bw`
    (fitting in `dotAccBits19 bw fanBits`), and every `elemMul` pre-rounding product bounded
    by `(2 ^ bw) * (2 ^ bw)`. -/
theorem evalMultiArrayChecked19_node_intermediates_bounded (g : MultiDAG19)
    (inputs outArr : Array Int) (bw idx : Nat) (node : MultiNode19)
    (hok : evalMultiArrayChecked19 g inputs = some outArr)
    (hbound : checkDAGBoxesAndParamsBounded19 bw g = true)
    (hnode : g[idx]? = some node) :
    let pVals := node.parents.map (fun p => (outArr[p]?).getD 0)
    checkDomainBoxes19 node.domainBox pVals = true ∧
    (∀ pVal ∈ pVals, iabs pVal ≤ ((2 ^ bw : Nat) : Int)) ∧
    (∀ scaleDiv bias ws, node.op = .affineDot scaleDiv bias ws →
      ws.length = pVals.length ∧
      iabs (bias + dotInt ws pVals) ≤
        (((ws.length + 1) * (2 ^ bw) * (2 ^ bw) : Nat) : Int)) ∧
    (∀ scaleDiv, node.op = .elemMul scaleDiv →
      ∃ x y : Int, pVals = [x, y] ∧
        iabs (x * y) ≤ (((2 ^ bw) * (2 ^ bw) : Nat) : Int)) := by
  have heq := evalMultiArrayChecked19_toList_eq g inputs
  rw [hok] at heq
  simp only [Option.map_some] at heq
  have hchk : evalMultiChecked19 g inputs.toList = some outArr.toList := heq.symm
  unfold evalMultiChecked19 at hchk
  cases hwf : WellFormedDAG19 inputs.toList.length g with
  | false =>
    rw [hwf] at hchk
    contradiction
  | true =>
    rw [hwf, if_pos rfl] at hchk
    have hres := evalMultiLoopChecked19_node_bounded
      inputs.toList bw g [] outArr.toList idx node hchk hbound hnode
    dsimp only at hres ⊢
    rw [map_array_getD_eq_toList outArr node.parents]
    exact hres

private theorem evalMultiLoopChecked19_parents_box_bounded (inputs : List Int) (bw : Nat)
    (g : MultiDAG19) :
    ∀ (acc vals : List Int) (idx : Nat) (node : MultiNode19),
      evalMultiLoopChecked19 inputs g acc = some vals →
      (∀ nd ∈ g, ∀ b ∈ nd.domainBox, b.mag ≤ ((2 ^ bw : Nat) : Int)) →
      g[idx]? = some node →
      ∀ pVal ∈ node.parents.map (fun p => (vals[p]?).getD 0),
        iabs pVal ≤ ((2 ^ bw : Nat) : Int) := by
  induction g with
  | nil =>
    intro _ _ idx _ _ _ hnode
    cases idx <;> contradiction
  | cons hd rest ih =>
    intro acc vals idx node hloop hboxes hnode
    simp only [evalMultiLoopChecked19] at hloop
    cases hstep : evalMultiStepChecked19 inputs acc hd with
    | none =>
      rw [hstep] at hloop
      contradiction
    | some accNext =>
      rw [hstep] at hloop
      cases idx with
      | succ idxNext =>
        exact ih accNext vals idxNext node hloop
          (fun nd hnd => hboxes nd (List.mem_cons_of_mem _ hnd)) hnode
      | zero =>
        have hEqNode : hd = node := Option.some.inj hnode
        subst hEqNode
        unfold evalMultiStepChecked19 at hstep
        by_cases hjac : hd.jacobian.length = hd.parents.length
        · rw [if_pos hjac] at hstep
          cases hg : gatherParentsChecked19 acc hd.parents with
          | none =>
            rw [hg] at hstep
            contradiction
          | some pVals =>
            rw [hg] at hstep
            dsimp only at hstep
            cases hbox : checkDomainBoxes19 hd.domainBox pVals with
            | false =>
              simp [hbox] at hstep
            | true =>
              rw [hbox, if_pos rfl] at hstep
              cases hop : evalMultiOpChecked19 inputs hd.op pVals with
              | none =>
                simp [hop] at hstep
              | some val =>
                rw [hop] at hstep
                dsimp only at hstep hloop
                have hnext : acc ++ [val] = accNext := Option.some.inj hstep
                obtain ⟨_, hvalsEq⟩ := evalMultiLoopChecked19_sound inputs rest accNext vals hloop
                have hlt : ∀ p ∈ hd.parents, p < acc.length :=
                  gatherParentsChecked19_some_lt acc hd.parents hg
                have hpref : ∀ p ∈ hd.parents, vals[p]? = acc[p]? := by
                  intro p hpMem
                  have hpLt := hlt p hpMem
                  have hpLtNext : p < accNext.length := by
                    rw [← hnext, List.length_append, List.length_cons, List.length_nil]
                    omega
                  rw [hvalsEq, evalMultiLoop19_prefix inputs rest accNext hpLtNext,
                    ← hnext, getElem?_append_left acc [val] hpLt]
                have hpMapEq : hd.parents.map (fun p => (vals[p]?).getD 0) = pVals := by
                  rw [map_parent_eq_of_prefix vals acc hd.parents hpref,
                    ← gatherParentsChecked19_some_implies acc hd.parents hg]
                rw [hpMapEq]
                exact checkDomainBoxes19_parent_iabs_le19 hd.domainBox pVals (2 ^ bw) hbox
                  (hboxes hd List.mem_cons_self)
        · rw [if_neg hjac] at hstep
          contradiction

/-- Pure domain-box parent-bound theorem on the checked `Array` success path:
    requires only domain-box magnitudes `≤ 2 ^ bw` (independent of operator weight bounds). -/
theorem evalMultiArrayChecked19_parents_bounded_by_boxes (g : MultiDAG19)
    (inputs outArr : Array Int) (bw idx : Nat) (node : MultiNode19)
    (hok : evalMultiArrayChecked19 g inputs = some outArr)
    (hboxes : ∀ nd ∈ g, ∀ b ∈ nd.domainBox, b.mag ≤ ((2 ^ bw : Nat) : Int))
    (hnode : g[idx]? = some node) :
    ∀ pVal ∈ node.parents.map (fun p => (outArr[p]?).getD 0),
      iabs pVal ≤ ((2 ^ bw : Nat) : Int) := by
  have heq := evalMultiArrayChecked19_toList_eq g inputs
  rw [hok] at heq
  simp only [Option.map_some] at heq
  have hchk : evalMultiChecked19 g inputs.toList = some outArr.toList := heq.symm
  unfold evalMultiChecked19 at hchk
  cases hwf : WellFormedDAG19 inputs.toList.length g with
  | false =>
    rw [hwf] at hchk
    contradiction
  | true =>
    rw [hwf, if_pos rfl] at hchk
    rw [map_array_getD_eq_toList outArr node.parents]
    exact evalMultiLoopChecked19_parents_box_bounded
      inputs.toList bw g [] outArr.toList idx node hchk hboxes hnode

/-! ## 6. Full End-to-End `k`-Vector `LayerNorm` Semantics, Integer Sqrt & Subgraph Decomposition -/

/-- Exact integer centering of coordinate `xi` in a `k`-dimensional vector with sum `sumX`:
    `c_i(x) = k * x_i - sum_j x_j = k * (x_i - mean(x))`. -/
def centerCoord19 (k : Nat) (sumX xi : Int) : Int :=
  (k : Int) * xi - sumX

/-- Exact integer centering across all `k` coordinates of vector `xs`. -/
def centerVec19 (xs : List Int) : List Int :=
  xs.map (centerCoord19 xs.length (listSumInt xs))

@[simp]
theorem centerVec19_length (xs : List Int) : (centerVec19 xs).length = xs.length := by
  simp [centerVec19]

private theorem listSumInt_map_add (xs : List Int) (delta : Int) :
    listSumInt (xs.map (fun x => x + delta)) = listSumInt xs + (xs.length : Int) * delta := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, listSumInt_cons, ih, List.length_cons]
    rw [show ((rest.length + 1 : Nat) : Int) = (rest.length : Int) + 1 by omega,
        Int.add_mul, Int.one_mul]
    omega

private theorem map_centerCoord_shift (k : Nat) (s delta : Int) (ys : List Int) :
    (ys.map (fun x => x + delta)).map (centerCoord19 k (s + (k : Int) * delta)) =
      ys.map (centerCoord19 k s) := by
  induction ys with
  | nil => rfl
  | cons y rest ih =>
    simp only [List.map_cons, ih]
    apply congrArg (fun h => h :: rest.map (centerCoord19 k s))
    unfold centerCoord19
    rw [Int.mul_add]
    omega

theorem centerVec19_shift_invariant (xs : List Int) (delta : Int) :
    centerVec19 (xs.map (fun x => x + delta)) = centerVec19 xs := by
  unfold centerVec19
  rw [List.length_map, listSumInt_map_add]
  exact map_centerCoord_shift xs.length (listSumInt xs) delta xs

private theorem listSumInt_map_centerCoord (k : Nat) (s : Int) (ys : List Int) :
    listSumInt (ys.map (centerCoord19 k s)) =
      (k : Int) * listSumInt ys - (ys.length : Int) * s := by
  induction ys with
  | nil => simp
  | cons y rest ih =>
    simp only [List.map_cons, listSumInt_cons, ih, List.length_cons]
    unfold centerCoord19
    rw [Int.mul_add,
        show ((rest.length + 1 : Nat) : Int) = (rest.length : Int) + 1 by omega,
        Int.add_mul, Int.one_mul]
    omega

theorem listSumInt_centerVec19_eq_zero (xs : List Int) :
    listSumInt (centerVec19 xs) = 0 := by
  unfold centerVec19
  rw [listSumInt_map_centerCoord]
  omega

/-- Explicit `affineDot` weight vector realizing exact `k`-dimensional centering at index `i`. -/
def centeringWeightsAux19 (kVal : Int) : Nat → Nat → List Int
  | 0, _ => []
  | m + 1, 0 => (kVal - 1) :: List.replicate m (-1)
  | m + 1, i + 1 => (-1) :: centeringWeightsAux19 kVal m i

def centeringWeights19 (k i : Nat) : List Int :=
  centeringWeightsAux19 (k : Int) k i

private theorem centeringWeightsAux19_length (kVal : Int) (m : Nat) :
    ∀ i, (centeringWeightsAux19 kVal m i).length = m := by
  induction m with
  | zero =>
    intro _
    rfl
  | succ mPrev ih =>
    intro i
    cases i with
    | zero => simp [centeringWeightsAux19]
    | succ iNext => simp [centeringWeightsAux19, ih iNext]

@[simp]
theorem centeringWeights19_length (k i : Nat) :
    (centeringWeights19 k i).length = k :=
  centeringWeightsAux19_length (k : Int) k i

private theorem dotInt_replicate_neg_one (ys : List Int) :
    dotInt (List.replicate ys.length (-1)) ys = -listSumInt ys := by
  induction ys with
  | nil => rfl
  | cons y rest ih =>
    simp only [List.replicate, dotInt_cons, ih, listSumInt_cons]
    omega

private theorem dotInt_centeringWeightsAux19 (kVal : Int) (ys : List Int) :
    ∀ {i : Nat} {yi : Int},
      ys[i]? = some yi →
      dotInt (centeringWeightsAux19 kVal ys.length i) ys = kVal * yi - listSumInt ys := by
  induction ys with
  | nil =>
    intro i _ h
    cases i <;> contradiction
  | cons y rest ih =>
    intro i yi h
    cases i with
    | zero =>
      have hy : y = yi := Option.some.inj h
      subst hy
      simp only [centeringWeightsAux19, dotInt_cons,
        dotInt_replicate_neg_one, listSumInt_cons]
      rw [Int.sub_mul, Int.one_mul]
      omega
    | succ iNext =>
      simp only [centeringWeightsAux19, dotInt_cons,
        ih h, listSumInt_cons]
      omega

theorem dotInt_centeringWeights19_eq (xs : List Int) {i : Nat} {xi : Int}
    (hi : xs[i]? = some xi) :
    dotInt (centeringWeights19 xs.length i) xs =
      centerCoord19 xs.length (listSumInt xs) xi :=
  dotInt_centeringWeightsAux19 (xs.length : Int) xs hi

/-- Sum of squared integer entries (for centered variance accumulation). -/
def sumSqInt19 : List Int → Int
  | [] => 0
  | c :: cs => c * c + sumSqInt19 cs

theorem sumSqInt19_nonneg (cs : List Int) : 0 ≤ sumSqInt19 cs := by
  induction cs with
  | nil => simp [sumSqInt19]
  | cons c rest ih =>
    simp only [sumSqInt19]
    have hsq : 0 ≤ c * c := by
      by_cases hc : 0 ≤ c
      · exact Int.mul_nonneg hc hc
      · rw [← Int.neg_mul_neg c c]
        exact Int.mul_nonneg (by omega) (by omega)
    omega

/-- Structural-induction floor integer square root specification on `Nat` (`s^2 ≤ n < (s + 1)^2`).
    Note: unary recursion `n + 1 → n` takes `Θ(n)` steps and is strictly the mathematical
    reference specification; fast bounded `O(accBits)` execution is provided by
    `bsearchSqrtLoop19` / `intSqrtFast19` below and proved equal via `intSqrtFast19_eq_intSqrt19`. -/
def intSqrt19 : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let s := intSqrt19 n
    if (s + 1) * (s + 1) ≤ n + 1 then s + 1 else s

theorem intSqrt19_spec (n : Nat) :
    intSqrt19 n * intSqrt19 n ≤ n ∧ n < (intSqrt19 n + 1) * (intSqrt19 n + 1) := by
  induction n with
  | zero =>
    simp [intSqrt19]
  | succ m ih =>
    simp only [intSqrt19]
    by_cases h : (intSqrt19 m + 1) * (intSqrt19 m + 1) ≤ m + 1
    · rw [if_pos h]
      refine ⟨h, ?_⟩
      have heq : (intSqrt19 m + 1) * (intSqrt19 m + 1) = m + 1 := by omega
      have hexp : (intSqrt19 m + 1 + 1) * (intSqrt19 m + 1 + 1) =
          (intSqrt19 m + 1) * (intSqrt19 m + 1) + 2 * (intSqrt19 m + 1) + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      omega
    · rw [if_neg h]
      omega

theorem intSqrt19_interval_bracket (n : Nat) :
    Interval.bracket (n : Int) (intSqrt19 n : Int) := by
  obtain ⟨hlo, hhi⟩ := intSqrt19_spec n
  unfold Interval.bracket
  have h1 := nat_mul_cast_int (intSqrt19 n) (intSqrt19 n)
  have h2 := nat_mul_cast_int (intSqrt19 n + 1) (intSqrt19 n + 1)
  have h3 : ((intSqrt19 n + 1 : Nat) : Int) = (intSqrt19 n : Int) + 1 := by omega
  rw [h3] at h2
  omega

/-- Uniqueness of the floor integer square root bracket `s^2 ≤ n < (s + 1)^2`. -/
theorem intSqrt_bracket_unique19 {n s1 s2 : Nat}
    (h1 : s1 * s1 ≤ n ∧ n < (s1 + 1) * (s1 + 1))
    (h2 : s2 * s2 ≤ n ∧ n < (s2 + 1) * (s2 + 1)) :
    s1 = s2 := by
  obtain ⟨h1lo, h1hi⟩ := h1
  obtain ⟨h2lo, h2hi⟩ := h2
  by_cases hlt1 : s1 < s2
  · have hle1 : s1 + 1 ≤ s2 := by omega
    have hm1 := Nat.mul_le_mul hle1 hle1
    omega
  · by_cases hlt2 : s2 < s1
    · have hle2 : s2 + 1 ≤ s1 := by omega
      have hm2 := Nat.mul_le_mul hle2 hle2
      omega
    · omega

/-- Bounded binary-search loop for floor integer square root:
    executes exactly `steps` halving steps (`O(steps)` arithmetic work). -/
def bsearchSqrtLoop19 : Nat → Nat → Nat → Nat → Nat
  | 0, lo, _, _ => lo
  | steps + 1, lo, hi, n =>
    let mid := (lo + hi) / 2
    if mid * mid ≤ n then
      bsearchSqrtLoop19 steps mid hi n
    else
      bsearchSqrtLoop19 steps lo mid n

/-- Exact iteration step count of `bsearchSqrtLoop19`. -/
def bsearchSqrtCalls19 : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | steps + 1, lo, hi, n =>
    let mid := (lo + hi) / 2
    if mid * mid ≤ n then
      1 + bsearchSqrtCalls19 steps mid hi n
    else
      1 + bsearchSqrtCalls19 steps lo mid n

@[simp]
theorem bsearchSqrtCalls19_eq (steps lo hi n : Nat) :
    bsearchSqrtCalls19 steps lo hi n = steps := by
  induction steps generalizing lo hi with
  | zero => rfl
  | succ t ih =>
    simp only [bsearchSqrtCalls19]
    split
    · rw [ih]
      omega
    · rw [ih]
      omega

theorem bsearchSqrtLoop19_spec (steps lo hi n : Nat)
    (hlo_le_hi : lo ≤ hi)
    (hspan : hi ≤ lo + 2 ^ steps)
    (hlo : lo * lo ≤ n)
    (hhi : n < hi * hi) :
    bsearchSqrtLoop19 steps lo hi n * bsearchSqrtLoop19 steps lo hi n ≤ n ∧
    n < (bsearchSqrtLoop19 steps lo hi n + 1) * (bsearchSqrtLoop19 steps lo hi n + 1) := by
  induction steps generalizing lo hi with
  | zero =>
    rw [Nat.pow_zero] at hspan
    by_cases heq : hi = lo
    · subst heq
      omega
    · have hhi_eq : hi = lo + 1 := by omega
      rw [hhi_eq] at hhi
      simp only [bsearchSqrtLoop19]
      exact ⟨hlo, hhi⟩
  | succ t ih =>
    rw [Nat.pow_succ] at hspan
    have hspan2 : hi ≤ lo + 2 ^ t + 2 ^ t := by omega
    simp only [bsearchSqrtLoop19]
    by_cases hmid : ((lo + hi) / 2) * ((lo + hi) / 2) ≤ n
    · rw [if_pos hmid]
      exact ih ((lo + hi) / 2) hi (by omega) (by omega) hmid hhi
    · rw [if_neg hmid]
      exact ih lo ((lo + hi) / 2) (by omega) (by omega) hlo (by omega)

/-- Fast bounded binary-search integer square root in `accBits` halving steps over `[0, 2 ^ accBits)`. -/
def intSqrtFast19 (accBits n : Nat) : Nat :=
  bsearchSqrtLoop19 accBits 0 (2 ^ accBits) n

theorem intSqrtFast19_spec (accBits n : Nat)
    (hBound : n < (2 ^ accBits) * (2 ^ accBits)) :
    intSqrtFast19 accBits n * intSqrtFast19 accBits n ≤ n ∧
    n < (intSqrtFast19 accBits n + 1) * (intSqrtFast19 accBits n + 1) := by
  unfold intSqrtFast19
  exact bsearchSqrtLoop19_spec accBits 0 (2 ^ accBits) n
    (Nat.zero_le _) (by omega) (by simp) hBound

theorem intSqrtFast19_eq_intSqrt19 (accBits n : Nat)
    (hBound : n < (2 ^ accBits) * (2 ^ accBits)) :
    intSqrtFast19 accBits n = intSqrt19 n :=
  intSqrt_bracket_unique19 (intSqrtFast19_spec accBits n hBound) (intSqrt19_spec n)

theorem intSqrtFast19_interval_bracket (accBits n : Nat)
    (hBound : n < (2 ^ accBits) * (2 ^ accBits)) :
    Interval.bracket (n : Int) (intSqrtFast19 accBits n : Int) := by
  have hEq : intSqrtFast19 accBits n = intSqrt19 n :=
    intSqrtFast19_eq_intSqrt19 accBits n hBound
  rw [hEq]
  exact intSqrt19_interval_bracket n

/-- Scaled non-negative variance numerator `k * sum_j c_j(x)^2 = k^4 * Var(x)`. -/
def fullLayerNormVarNat19 (xs : List Int) : Nat :=
  xs.length * (sumSqInt19 (centerVec19 xs)).toNat

/-- Explicit `k = 2` wide-dynamic-range benchmark `[0, M]`:
    centered vector is `[-M, M]` and `fullLayerNormVarNat19 [0, M] = 4 * M^2`, showing why
    variance intermediates grow quadratically to `2 * bw + ...` bits and why unary `Θ(n)` recursion
    would be exponential in `bw` whereas `intSqrtFast19` finishes in `accBits` halving steps. -/
theorem layerNormTwoCoordVar19_eq_four_mul_sq (M : Nat) :
    fullLayerNormVarNat19 [0, (M : Int)] = 4 * (M * M) := by
  have hc0 : centerCoord19 [0, (M : Int)].length (listSumInt [0, (M : Int)]) 0 = -(M : Int) := by
    dsimp only [centerCoord19, listSumInt, List.length]
    omega
  have hc1 : centerCoord19 [0, (M : Int)].length (listSumInt [0, (M : Int)]) (M : Int) = (M : Int) := by
    dsimp only [centerCoord19, listSumInt, List.length]
    omega
  have hcv : centerVec19 [0, (M : Int)] = [-(M : Int), (M : Int)] := by
    unfold centerVec19
    rw [List.map_cons, List.map_cons, List.map_nil, hc0, hc1]
  unfold fullLayerNormVarNat19
  rw [hcv]
  dsimp only [List.length, sumSqInt19]
  rw [Int.neg_mul_neg, ← nat_mul_cast_int M M]
  omega

/-- Full integer square-root radicand `k * sum_j c_j(x)^2 + f^2` (`f = max(1, epsFloor)`). -/
def fullLayerNormRadicand19 (epsFloor : Nat) (xs : List Int) : Nat :=
  let f := if epsFloor = 0 then 1 else epsFloor
  fullLayerNormVarNat19 xs + f * f

/-- Certified integer square-root denominator `floor(sqrt(k * sum_j c_j(x)^2 + epsFloor^2))`
    (reference specification form). -/
def fullLayerNormSigma19 (epsFloor : Nat) (xs : List Int) : Nat :=
  intSqrt19 (fullLayerNormRadicand19 epsFloor xs)

/-- Fast binary-search integer square-root denominator executing in `accBits` halving steps. -/
def fullLayerNormSigmaFast19 (accBits epsFloor : Nat) (xs : List Int) : Nat :=
  intSqrtFast19 accBits (fullLayerNormRadicand19 epsFloor xs)

theorem fullLayerNormSigmaFast19_eq (accBits epsFloor : Nat) (xs : List Int)
    (hBound : fullLayerNormRadicand19 epsFloor xs < (2 ^ accBits) * (2 ^ accBits)) :
    fullLayerNormSigmaFast19 accBits epsFloor xs = fullLayerNormSigma19 epsFloor xs :=
  intSqrtFast19_eq_intSqrt19 accBits (fullLayerNormRadicand19 epsFloor xs) hBound

theorem fullLayerNormSigma19_ge_floor {epsFloor : Nat} (hpos : 0 < epsFloor) (xs : List Int) :
    epsFloor ≤ fullLayerNormSigma19 epsFloor xs := by
  unfold fullLayerNormSigma19 fullLayerNormRadicand19
  have hne : epsFloor ≠ 0 := by omega
  simp only [if_neg hne]
  have hspec := intSqrt19_spec (fullLayerNormVarNat19 xs + epsFloor * epsFloor)
  by_cases hle : epsFloor ≤ intSqrt19 (fullLayerNormVarNat19 xs + epsFloor * epsFloor)
  · exact hle
  · have hlt : intSqrt19 (fullLayerNormVarNat19 xs + epsFloor * epsFloor) + 1 ≤ epsFloor := by
      omega
    have hmul1 := Nat.mul_le_mul_right
      (intSqrt19 (fullLayerNormVarNat19 xs + epsFloor * epsFloor) + 1) hlt
    have hmul2 := Nat.mul_le_mul_left epsFloor hlt
    omega

theorem fullLayerNormSigma19_bracket {epsFloor : Nat} (hpos : 0 < epsFloor) (xs : List Int) :
    fullLayerNormSigma19 epsFloor xs * fullLayerNormSigma19 epsFloor xs ≤
      fullLayerNormVarNat19 xs + epsFloor * epsFloor ∧
    fullLayerNormVarNat19 xs + epsFloor * epsFloor <
      (fullLayerNormSigma19 epsFloor xs + 1) * (fullLayerNormSigma19 epsFloor xs + 1) := by
  unfold fullLayerNormSigma19 fullLayerNormRadicand19
  have hne : epsFloor ≠ 0 := by omega
  simp only [if_neg hne]
  exact intSqrt19_spec (fullLayerNormVarNat19 xs + epsFloor * epsFloor)

/-- End-to-end `k`-dimensional LayerNorm coordinate reference specification on `xi` of vector `xs`. -/
def fullLayerNormCoord19 (scaleDiv epsFloor : Nat) (gamma beta : Int)
    (xs : List Int) (xi : Int) : Int :=
  let k := xs.length
  let ci := centerCoord19 k (listSumInt xs) xi
  let sigma := (fullLayerNormSigma19 epsFloor xs : Int)
  beta + Delta.nearest (sigma * effScale19 scaleDiv) (gamma * (k : Int) * ci)

/-- End-to-end `k`-dimensional LayerNorm vector reference specification (maps `fullLayerNormCoord19`;
    for actual `O(k + accBits)` execution sharing mean, variance, and binary-search square root
    exactly once across all `k` coordinates, use `fullLayerNormVecFast19` below). -/
def fullLayerNormVec19 (scaleDiv epsFloor : Nat) (gamma beta : Int) (xs : List Int) : List Int :=
  xs.map (fullLayerNormCoord19 scaleDiv epsFloor gamma beta xs)

/-- Concrete `O(k + accBits)` LayerNorm vector executor:
    computes `listSumInt xs`, centered vector `cs`, variance sum, `intSqrtFast19 accBits`, and
    denominator `denom` **once**, then normalizes all `k` centered coordinates in a single pass. -/
def fullLayerNormVecFast19 (accBits scaleDiv epsFloor : Nat) (gamma beta : Int)
    (xs : List Int) : List Int :=
  let k := xs.length
  let sumX := listSumInt xs
  let cs := xs.map (centerCoord19 k sumX)
  let varNat := k * (sumSqInt19 cs).toNat
  let f := if epsFloor = 0 then 1 else epsFloor
  let sigma := intSqrtFast19 accBits (varNat + f * f)
  let denom := (sigma : Int) * effScale19 scaleDiv
  let gk := gamma * (k : Int)
  cs.map (fun ci => beta + Delta.nearest denom (gk * ci))

private theorem list_map_map19 {α β γ : Type} (f : α → β) (g : β → γ) (xs : List α) :
    (xs.map f).map g = xs.map (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, ih]

theorem fullLayerNormVecFast19_eq_fullLayerNormVec19 (accBits scaleDiv epsFloor : Nat)
    (gamma beta : Int) (xs : List Int)
    (hBound : fullLayerNormRadicand19 epsFloor xs < (2 ^ accBits) * (2 ^ accBits)) :
    fullLayerNormVecFast19 accBits scaleDiv epsFloor gamma beta xs =
      fullLayerNormVec19 scaleDiv epsFloor gamma beta xs := by
  have hsig : intSqrtFast19 accBits (fullLayerNormRadicand19 epsFloor xs) =
      fullLayerNormSigma19 epsFloor xs :=
    intSqrtFast19_eq_intSqrt19 accBits (fullLayerNormRadicand19 epsFloor xs) hBound
  unfold fullLayerNormVecFast19 fullLayerNormVec19
  dsimp only
  change (xs.map (centerCoord19 xs.length (listSumInt xs))).map
      (fun ci => beta + Delta.nearest
        ((intSqrtFast19 accBits (fullLayerNormRadicand19 epsFloor xs) : Int) * effScale19 scaleDiv)
        ((gamma * (xs.length : Int)) * ci)) =
    xs.map (fullLayerNormCoord19 scaleDiv epsFloor gamma beta xs)
  rw [hsig, list_map_map19]
  rfl

theorem fullLayerNormVec19_shift_invariant (scaleDiv epsFloor : Nat) (gamma beta : Int)
    (xs : List Int) (delta : Int) :
    fullLayerNormVec19 scaleDiv epsFloor gamma beta (xs.map (fun x => x + delta)) =
      fullLayerNormVec19 scaleDiv epsFloor gamma beta xs := by
  have hvar : fullLayerNormVarNat19 (xs.map (fun x => x + delta)) = fullLayerNormVarNat19 xs := by
    unfold fullLayerNormVarNat19
    rw [List.length_map, centerVec19_shift_invariant]
  have hsig : fullLayerNormSigma19 epsFloor (xs.map (fun x => x + delta)) =
      fullLayerNormSigma19 epsFloor xs := by
    unfold fullLayerNormSigma19 fullLayerNormRadicand19
    rw [hvar]
  unfold fullLayerNormVec19
  have hsum := listSumInt_map_add xs delta
  have hlen : (xs.map (fun x => x + delta)).length = xs.length := by
    rw [List.length_map]
  have hloop : ∀ (ys : List Int),
      (ys.map (fun x => x + delta)).map
        (fullLayerNormCoord19 scaleDiv epsFloor gamma beta (xs.map (fun x => x + delta))) =
      ys.map (fullLayerNormCoord19 scaleDiv epsFloor gamma beta xs) := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y rest ih =>
      simp only [List.map_cons, ih]
      apply congrArg (fun h => h :: rest.map (fullLayerNormCoord19 scaleDiv epsFloor gamma beta xs))
      unfold fullLayerNormCoord19
      rw [hlen, hsum, hsig]
      dsimp only
      have hcenter : centerCoord19 xs.length (listSumInt xs + (xs.length : Int) * delta) (y + delta) =
          centerCoord19 xs.length (listSumInt xs) y := by
        unfold centerCoord19
        rw [Int.mul_add]
        omega
      rw [hcenter]
  exact hloop xs

theorem fullLayerNormVecFast19_shift_invariant (accBits scaleDiv epsFloor : Nat)
    (gamma beta : Int) (xs : List Int) (delta : Int)
    (hBound : fullLayerNormRadicand19 epsFloor xs < (2 ^ accBits) * (2 ^ accBits)) :
    fullLayerNormVecFast19 accBits scaleDiv epsFloor gamma beta (xs.map (fun x => x + delta)) =
      fullLayerNormVecFast19 accBits scaleDiv epsFloor gamma beta xs := by
  have hradEq : fullLayerNormRadicand19 epsFloor (xs.map (fun x => x + delta)) =
      fullLayerNormRadicand19 epsFloor xs := by
    unfold fullLayerNormRadicand19 fullLayerNormVarNat19
    rw [List.length_map, centerVec19_shift_invariant]
  have hBoundShift :
      fullLayerNormRadicand19 epsFloor (xs.map (fun x => x + delta)) <
        (2 ^ accBits) * (2 ^ accBits) := by
    rw [hradEq]
    exact hBound
  rw [fullLayerNormVecFast19_eq_fullLayerNormVec19 accBits scaleDiv epsFloor gamma beta
        (xs.map (fun x => x + delta)) hBoundShift,
      fullLayerNormVecFast19_eq_fullLayerNormVec19 accBits scaleDiv epsFloor gamma beta xs hBound]
  exact fullLayerNormVec19_shift_invariant scaleDiv epsFloor gamma beta xs delta

/-- Widened multi-precision accumulator bit-width `bw + 2 * kBits + 2` required so that
    centered coordinates (`≤ 2 * k * 2^bw`) and variance radicands (`k * sum c_j^2 + f^2`)
    for `k ≤ 2 ^ kBits` and input coordinates `|x_j| ≤ 2 ^ bw` fit strictly inside
    `[0, (2 ^ accBits)^2)` without fixed-width `bw` overflow. -/
def layerNormAccBits19 (bw kBits : Nat) : Nat :=
  bw + 2 * kBits + 2

@[simp]
theorem layerNormAccBits19_eq (bw kBits : Nat) :
    layerNormAccBits19 bw kBits = bw + 2 * kBits + 2 := rfl

theorem listSumInt_iabs_le19 (xs : List Int) (M : Nat)
    (hcoords : ∀ x ∈ xs, iabs x ≤ (M : Int)) :
    iabs (listSumInt xs) ≤ ((xs.length * M : Nat) : Int) := by
  induction xs with
  | nil =>
    simp [listSumInt, iabs]
  | cons x rest ih =>
    have hx := hcoords x List.mem_cons_self
    have hrest := ih (fun y hy => hcoords y (List.mem_cons_of_mem _ hy))
    have hx2 := (iabs_le_iff x (M : Int)).mp hx
    have hrest2 := (iabs_le_iff (listSumInt rest) ((rest.length * M : Nat) : Int)).mp hrest
    have hlen : (rest.length + 1) * M = M + rest.length * M := by
      rw [Nat.add_mul]
      have h1 : 1 * M = M := by omega
      omega
    simp only [listSumInt_cons, List.length_cons, hlen]
    apply (iabs_le_iff _ _).mpr
    omega

theorem centerCoord19_iabs_le19 (xs : List Int) (M : Nat) (xi : Int)
    (hcoords : ∀ x ∈ xs, iabs x ≤ (M : Int))
    (hxi : iabs xi ≤ (M : Int)) :
    iabs (centerCoord19 xs.length (listSumInt xs) xi) ≤ ((2 * xs.length * M : Nat) : Int) := by
  have hsum := listSumInt_iabs_le19 xs M hcoords
  have hsum2 := (iabs_le_iff (listSumInt xs) ((xs.length * M : Nat) : Int)).mp hsum
  have hxi2 := (iabs_le_iff xi (M : Int)).mp hxi
  have hhi := Int.mul_le_mul_of_nonneg_left hxi2.2 (show (0 : Int) ≤ (xs.length : Int) by omega)
  have hlo := Int.mul_le_mul_of_nonneg_left hxi2.1 (show (0 : Int) ≤ (xs.length : Int) by omega)
  rw [Int.mul_neg] at hlo
  rw [← nat_mul_cast_int xs.length M] at hhi hlo
  have h2 : 2 * xs.length * M = xs.length * M + xs.length * M := by
    rw [Nat.mul_assoc]
    omega
  unfold centerCoord19
  rw [h2]
  apply (iabs_le_iff _ _).mpr
  omega

private theorem map_mem_bound19 (f : Int → Int) (ys : List Int) (B : Int)
    (h : ∀ y ∈ ys, iabs (f y) ≤ B) :
    ∀ c ∈ ys.map f, iabs c ≤ B := by
  induction ys with
  | nil =>
    intro _ hm
    cases hm
  | cons y rest ih =>
    intro c hc
    simp only [List.map_cons] at hc
    rcases List.mem_cons.mp hc with rfl | htail
    · exact h y List.mem_cons_self
    · exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) c htail

theorem centerVec19_iabs_le19 (xs : List Int) (M : Nat)
    (hcoords : ∀ x ∈ xs, iabs x ≤ (M : Int)) :
    ∀ c ∈ centerVec19 xs, iabs c ≤ ((2 * xs.length * M : Nat) : Int) := by
  unfold centerVec19
  apply map_mem_bound19 (centerCoord19 xs.length (listSumInt xs)) xs
    ((2 * xs.length * M : Nat) : Int)
  intro y hy
  exact centerCoord19_iabs_le19 xs M y hcoords (hcoords y hy)

theorem sumSqInt19_toNat_le19 (cs : List Int) (B : Nat)
    (hcs : ∀ c ∈ cs, iabs c ≤ (B : Int)) :
    (sumSqInt19 cs).toNat ≤ cs.length * (B * B) := by
  have hInt : sumSqInt19 cs ≤ ((cs.length * (B * B) : Nat) : Int) := by
    induction cs with
    | nil =>
      simp [sumSqInt19]
    | cons c rest ih =>
      have hc0 := hcs c List.mem_cons_self
      have hsq : c * c ≤ ((B * B : Nat) : Int) := by
        have habsSq : iabs (c * c) = c * c := by
          unfold iabs
          by_cases hc : 0 ≤ c
          · have hnn := Int.mul_nonneg hc hc
            split <;> omega
          · rw [← Int.neg_mul_neg c c]
            have hnn := Int.mul_nonneg (show 0 ≤ -c by omega) (show 0 ≤ -c by omega)
            split <;> omega
        rw [← habsSq]
        exact elemMul_prod_iabs_le19 c c B hc0 hc0
      have htail := ih (fun d hd => hcs d (List.mem_cons_of_mem _ hd))
      have hlen : (rest.length + 1) * (B * B) = B * B + rest.length * (B * B) := by
        rw [Nat.add_mul]
        have h1 : 1 * (B * B) = B * B := by omega
        omega
      simp only [sumSqInt19, List.length_cons, hlen]
      omega
  have hnn := sumSqInt19_nonneg cs
  omega

theorem fullLayerNormVarNat19_le_four_pow19 (xs : List Int) (bw kBits : Nat)
    (hk : xs.length ≤ 2 ^ kBits)
    (hcoords : ∀ x ∈ xs, iabs x ≤ ((2 ^ bw : Nat) : Int)) :
    fullLayerNormVarNat19 xs ≤
      (2 ^ (bw + 2 * kBits + 1)) * (2 ^ (bw + 2 * kBits + 1)) := by
  let B := 2 * xs.length * (2 ^ bw)
  have hcs := centerVec19_iabs_le19 xs (2 ^ bw) hcoords
  have hsq := sumSqInt19_toNat_le19 (centerVec19 xs) B hcs
  rw [centerVec19_length] at hsq
  have hvar1 : fullLayerNormVarNat19 xs ≤ xs.length * (xs.length * (B * B)) :=
    Nat.mul_le_mul_left xs.length hsq
  have hBle : B ≤ 2 * (2 ^ kBits) * (2 ^ bw) :=
    Nat.mul_le_mul_right (2 ^ bw) (Nat.mul_le_mul_left 2 hk)
  have hBsq : B * B ≤ (2 * (2 ^ kBits) * (2 ^ bw)) * (2 * (2 ^ kBits) * (2 ^ bw)) :=
    Nat.mul_le_mul hBle hBle
  have hinner : xs.length * (B * B) ≤
      (2 ^ kBits) * ((2 * (2 ^ kBits) * (2 ^ bw)) * (2 * (2 ^ kBits) * (2 ^ bw))) :=
    Nat.mul_le_mul hk hBsq
  have hvar2 : xs.length * (xs.length * (B * B)) ≤
      (2 ^ kBits) * ((2 ^ kBits) * ((2 * (2 ^ kBits) * (2 ^ bw)) * (2 * (2 ^ kBits) * (2 ^ bw)))) :=
    Nat.mul_le_mul hk hinner
  have hH : 2 ^ (bw + 2 * kBits + 1) = (2 ^ kBits) * (2 * (2 ^ kBits) * (2 ^ bw)) := by
    have hexp : bw + 2 * kBits + 1 = ((bw + kBits) + kBits) + 1 := by omega
    rw [hexp, Nat.pow_succ, pow2_add19 (bw + kBits) kBits, pow2_add19 bw kBits]
    ac_rfl
  have hHsq : (2 ^ (bw + 2 * kBits + 1)) * (2 ^ (bw + 2 * kBits + 1)) =
      (2 ^ kBits) * ((2 ^ kBits) * ((2 * (2 ^ kBits) * (2 ^ bw)) * (2 * (2 ^ kBits) * (2 ^ bw)))) := by
    rw [hH]
    ac_rfl
  rw [hHsq]
  exact Nat.le_trans hvar1 hvar2

theorem fullLayerNormRadicand19_lt_accBits_sq19 (xs : List Int) (bw kBits epsFloor : Nat)
    (hk : xs.length ≤ 2 ^ kBits)
    (hcoords : ∀ x ∈ xs, iabs x ≤ ((2 ^ bw : Nat) : Int))
    (heps : epsFloor ≤ 2 ^ (bw + 2 * kBits + 1)) :
    fullLayerNormRadicand19 epsFloor xs <
      (2 ^ layerNormAccBits19 bw kBits) * (2 ^ layerNormAccBits19 bw kBits) := by
  let H := 2 ^ (bw + 2 * kBits + 1)
  have hvar : fullLayerNormVarNat19 xs ≤ H * H :=
    fullLayerNormVarNat19_le_four_pow19 xs bw kBits hk hcoords
  have hHpos : 1 ≤ H := Nat.pow_pos (by decide)
  have hHsqPos : 1 ≤ H * H := by
    have hm := Nat.mul_le_mul hHpos hHpos
    omega
  have hfLe : (if epsFloor = 0 then 1 else epsFloor) ≤ H := by
    split
    · exact hHpos
    · exact heps
  have hfSq : (if epsFloor = 0 then 1 else epsFloor) * (if epsFloor = 0 then 1 else epsFloor) ≤ H * H :=
    Nat.mul_le_mul hfLe hfLe
  have haccEq : 2 ^ layerNormAccBits19 bw kBits = H + H := by
    have hexp : layerNormAccBits19 bw kBits = (bw + 2 * kBits + 1) + 1 := by
      unfold layerNormAccBits19
      omega
    rw [hexp, Nat.pow_succ]
    change H * 2 = H + H
    omega
  have haccSq : (2 ^ layerNormAccBits19 bw kBits) * (2 ^ layerNormAccBits19 bw kBits) =
      H * H + H * H + H * H + H * H := by
    rw [haccEq, Nat.add_mul, Nat.mul_add]
    omega
  unfold fullLayerNormRadicand19
  dsimp only
  change fullLayerNormVarNat19 xs +
      (if epsFloor = 0 then 1 else epsFloor) * (if epsFloor = 0 then 1 else epsFloor) <
    (2 ^ layerNormAccBits19 bw kBits) * (2 ^ layerNormAccBits19 bw kBits)
  rw [haccSq]
  omega

theorem fullLayerNormVecFast19_certified_on_bitBox19 (scaleDiv epsFloor bw kBits : Nat)
    (gamma beta : Int) (xs : List Int)
    (hk : xs.length ≤ 2 ^ kBits)
    (hcoords : ∀ x ∈ xs, iabs x ≤ ((2 ^ bw : Nat) : Int))
    (heps : epsFloor ≤ 2 ^ (bw + kBits)) :
    fullLayerNormVecFast19 (layerNormAccBits19 bw kBits) scaleDiv epsFloor gamma beta xs =
      fullLayerNormVec19 scaleDiv epsFloor gamma beta xs := by
  have hpowLe : 2 ^ (bw + kBits) ≤ 2 ^ (bw + 2 * kBits + 1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hrad := fullLayerNormRadicand19_lt_accBits_sq19 xs bw kBits epsFloor hk hcoords
    (Nat.le_trans heps hpowLe)
  exact fullLayerNormVecFast19_eq_fullLayerNormVec19
    (layerNormAccBits19 bw kBits) scaleDiv epsFloor gamma beta xs hrad

/-- Two-hinge integer step of height `h` turning on cleanly at threshold `t`:
    evaluates to `0` for `x ≤ t - 1` and `h` for `x ≥ t`. -/
def stepHingePair19 (t h : Int) : Cell18.Knots :=
  [(t - 1, h), (t, -h)]

private theorem pieces_append19 (x : Int) (k1 k2 : Cell18.Knots) :
    Cell18.pieces x (k1 ++ k2) = Cell18.pieces x k1 + Cell18.pieces x k2 := by
  induction k1 with
  | nil =>
    change Cell18.pieces x k2 = 0 + Cell18.pieces x k2
    omega
  | cons p rest ih =>
    obtain ⟨k, w⟩ := p
    simp only [List.cons_append, Cell18.pieces, ih]
    omega

private theorem variation_append19 (k1 k2 : Cell18.Knots) :
    Cell18.variation (k1 ++ k2) = Cell18.variation k1 + Cell18.variation k2 := by
  induction k1 with
  | nil =>
    change Cell18.variation k2 = 0 + Cell18.variation k2
    omega
  | cons p rest ih =>
    obtain ⟨k, w⟩ := p
    simp only [List.cons_append, Cell18.variation, ih]
    omega

theorem pieces_stepHingePair19 (x t h : Int) :
    Cell18.pieces x (stepHingePair19 t h) = if t ≤ x then h else 0 := by
  simp only [stepHingePair19, Cell18.pieces, Program.act, if_true, Controlled.relu]
  by_cases hle : t ≤ x
  · rw [if_pos hle, if_neg (show ¬ (x - (t - 1) < 0) by omega),
        if_neg (show ¬ (x - t < 0) by omega)]
    have hdiff : x - (t - 1) = (x - t) + 1 := by omega
    rw [hdiff, Int.mul_add, Int.mul_one, Int.neg_mul]
    omega
  · rw [if_neg hle]
    by_cases h0 : x - (t - 1) < 0
    · rw [if_pos h0, if_pos (show x - t < 0 by omega), Int.mul_zero, Int.mul_zero]
      omega
    · have hz : x - (t - 1) = 0 := by omega
      rw [if_neg h0, hz, if_pos (show x - t < 0 by omega), Int.mul_zero, Int.mul_zero]
      omega

/-- Constructive PWL knot-table generator for integer square root with step stride `stride`
    over `count` thresholds `(j * stride)^2` starting at level `j`. -/
def buildSqrtStepKnotsFrom19 (stride : Nat) : Nat → Nat → Cell18.Knots
  | _, 0 => []
  | j, m + 1 =>
    let thresh : Int := (((j * stride) * (j * stride) : Nat) : Int)
    stepHingePair19 thresh (stride : Int) ++ buildSqrtStepKnotsFrom19 stride (j + 1) m

/-- Explicit constructive `Cell18.Knots` table approximating `intSqrt19` with certified local
    defect `≤ stride - 1` (`0` at `stride = 1`) using `2 * numSteps` hinge knots. -/
def buildSqrtStepKnots19 (stride numSteps : Nat) : Cell18.Knots :=
  buildSqrtStepKnotsFrom19 stride 1 numSteps

private theorem buildSqrtStepKnotsFrom19_length (stride : Nat) :
    ∀ (j m : Nat), (buildSqrtStepKnotsFrom19 stride j m).length = 2 * m := by
  intro j m
  induction m generalizing j with
  | zero => rfl
  | succ k ih =>
    simp only [buildSqrtStepKnotsFrom19, stepHingePair19, List.length_append,
      List.length_cons, List.length_nil, ih (j + 1)]
    omega

@[simp]
theorem buildSqrtStepKnots19_length (stride numSteps : Nat) :
    (buildSqrtStepKnots19 stride numSteps).length = 2 * numSteps :=
  buildSqrtStepKnotsFrom19_length stride 1 numSteps

private theorem buildSqrtStepKnotsFrom19_variation (stride : Nat) :
    ∀ (j m : Nat),
      Cell18.variation (buildSqrtStepKnotsFrom19 stride j m) =
        ((2 * m * stride : Nat) : Int) := by
  intro j m
  induction m generalizing j with
  | zero =>
    simp [buildSqrtStepKnotsFrom19, Cell18.variation]
  | succ k ih =>
    simp only [buildSqrtStepKnotsFrom19, variation_append19, ih (j + 1),
      stepHingePair19, Cell18.variation]
    have hpos : iabs (stride : Int) = (stride : Int) := by
      unfold iabs
      split <;> omega
    have hneg : iabs (-(stride : Int)) = (stride : Int) := by
      unfold iabs
      split <;> omega
    rw [hpos, hneg]
    have hmul : 2 * (k + 1) * stride = stride + stride + 2 * k * stride := by
      rw [Nat.mul_add, Nat.add_mul]
      omega
    rw [hmul]
    omega

@[simp]
theorem buildSqrtStepKnots19_variation (stride numSteps : Nat) :
    Cell18.variation (buildSqrtStepKnots19 stride numSteps) =
      ((2 * numSteps * stride : Nat) : Int) :=
  buildSqrtStepKnotsFrom19_variation stride 1 numSteps

private theorem sq_le_iff_le_intSqrt19 (t n : Nat) :
    (((t * t : Nat) : Int) ≤ (n : Int)) ↔ t ≤ intSqrt19 n := by
  obtain ⟨hlo, hhi⟩ := intSqrt19_spec n
  refine ⟨?_, ?_⟩
  · intro hsq
    by_cases hle : t ≤ intSqrt19 n
    · exact hle
    · have hgt : intSqrt19 n + 1 ≤ t := by omega
      have hmul := Nat.mul_le_mul hgt hgt
      omega
  · intro hle
    have hmul := Nat.mul_le_mul hle hle
    omega

private theorem pieces_stepKnots_zero_above19 (stride n : Nat) :
    ∀ (j m : Nat),
      intSqrt19 n < j * stride →
      Cell18.pieces (n : Int) (buildSqrtStepKnotsFrom19 stride j m) = 0 := by
  intro j m
  induction m generalizing j with
  | zero =>
    intro _
    rfl
  | succ k ih =>
    intro hgt
    simp only [buildSqrtStepKnotsFrom19, pieces_append19, pieces_stepHingePair19]
    have hnot : ¬ ((((j * stride) * (j * stride) : Nat) : Int) ≤ (n : Int)) := by
      intro hsq
      have hle := (sq_le_iff_le_intSqrt19 (j * stride) n).mp hsq
      omega
    have hnext : intSqrt19 n < (j + 1) * stride := by
      rw [Nat.add_mul]
      omega
    rw [if_neg hnot, ih (j + 1) hnext]
    omega

private theorem pieces_stepKnots_bracket19 (stride n : Nat) (hstride : 0 < stride) :
    ∀ (m jPred : Nat),
      jPred * stride ≤ intSqrt19 n →
      intSqrt19 n < (jPred + 1 + m) * stride →
      let val := Cell18.pieces (n : Int) (buildSqrtStepKnotsFrom19 stride (jPred + 1) m) +
        ((jPred * stride : Nat) : Int)
      val ≤ (intSqrt19 n : Int) ∧
      (intSqrt19 n : Int) ≤ val + ((stride - 1 : Nat) : Int) := by
  intro m
  induction m with
  | zero =>
    intro jPred hlo hhi
    have hstep : (jPred + 1 + 0) * stride = jPred * stride + stride := by
      have h0 : jPred + 1 + 0 = jPred + 1 := by omega
      have h1 : 1 * stride = stride := by omega
      rw [h0, Nat.add_mul, h1]
    rw [hstep] at hhi
    dsimp only
    simp only [buildSqrtStepKnotsFrom19, Cell18.pieces]
    omega
  | succ k ih =>
    intro jPred hlo hhi
    dsimp only
    simp only [buildSqrtStepKnotsFrom19, pieces_append19, pieces_stepHingePair19]
    by_cases hfire : (jPred + 1) * stride ≤ intSqrt19 n
    · have hsq : (((jPred + 1) * stride * ((jPred + 1) * stride) : Nat) : Int) ≤ (n : Int) :=
        (sq_le_iff_le_intSqrt19 ((jPred + 1) * stride) n).mpr hfire
      rw [if_pos hsq]
      have hhiNext : intSqrt19 n < ((jPred + 1) + 1 + k) * stride := by
        have hidx : (jPred + 1) + 1 + k = jPred + 1 + (k + 1) := by omega
        rw [hidx]
        exact hhi
      have hrec := ih (jPred + 1) hfire hhiNext
      dsimp only at hrec
      have haddMul : (jPred + 1) * stride = jPred * stride + stride := by
        rw [Nat.add_mul]
        have h1 : 1 * stride = stride := by omega
        omega
      rw [haddMul] at hrec
      omega
    · have hnot : ¬ ((((jPred + 1) * stride * ((jPred + 1) * stride) : Nat) : Int) ≤ (n : Int)) := by
        intro hsq
        exact hfire ((sq_le_iff_le_intSqrt19 ((jPred + 1) * stride) n).mp hsq)
      rw [if_neg hnot]
      have hgtNext : intSqrt19 n < (jPred + 1 + 1) * stride := by
        have hlt : intSqrt19 n < (jPred + 1) * stride := by omega
        have hgrow : (jPred + 1) * stride ≤ (jPred + 1 + 1) * stride :=
          Nat.mul_le_mul_right stride (by omega)
        exact Nat.lt_of_lt_of_le hlt hgrow
      rw [pieces_stepKnots_zero_above19 stride n (jPred + 1 + 1) k hgtNext]
      have hstep : (jPred + 1) * stride = jPred * stride + stride := by
        rw [Nat.add_mul]
        have h1 : 1 * stride = stride := by omega
        omega
      have hlt : intSqrt19 n < jPred * stride + stride := by
        rw [← hstep]
        omega
      omega

/-- Certified PWL local error theorem for `buildSqrtStepKnots19`:
    for any `0 < stride` and `n < ((numSteps + 1) * stride)^2`, evaluating `buildSqrtStepKnots19`
    approximates `intSqrt19 n` within `stride - 1` (and with zero error when `stride = 1`),
    while explicitly paying `2 * numSteps` knots in `dagArrayExecCost19`. -/
theorem evalPWL19_buildSqrtStepKnots19_error_bound (stride numSteps n : Nat)
    (hstride : 0 < stride)
    (hDom : n < ((numSteps + 1) * stride) * ((numSteps + 1) * stride)) :
    iabs (evalPWL19 1 0 (buildSqrtStepKnots19 stride numSteps) (n : Int) - (intSqrt19 n : Int)) ≤
      ((stride - 1 : Nat) : Int) := by
  have hsLt : intSqrt19 n < (numSteps + 1) * stride := by
    obtain ⟨hlo, _⟩ := intSqrt19_spec n
    by_cases hlt : intSqrt19 n < (numSteps + 1) * stride
    · exact hlt
    · have hge : (numSteps + 1) * stride ≤ intSqrt19 n := by omega
      have hmul := Nat.mul_le_mul hge hge
      omega
  have hhi : intSqrt19 n < (0 + 1 + numSteps) * stride := by
    have hidx : 0 + 1 + numSteps = numSteps + 1 := by omega
    rw [hidx]
    exact hsLt
  have hbr := pieces_stepKnots_bracket19 stride n hstride numSteps 0 (by simp) hhi
  dsimp only at hbr
  have hz : ((0 * stride : Nat) : Int) = 0 := by simp
  have h01 : 0 + 1 = 1 := rfl
  rw [hz, h01] at hbr
  simp only [evalPWL19, effScale19_one, nearest_one, Int.zero_add, buildSqrtStepKnots19]
  apply (iabs_le_iff _ _).mpr
  omega

theorem evalPWL19_buildSqrtStepKnots19_exact_unit_stride (numSteps n : Nat)
    (hDom : n < (numSteps + 1) * (numSteps + 1)) :
    evalPWL19 1 0 (buildSqrtStepKnots19 1 numSteps) (n : Int) = (intSqrt19 n : Int) := by
  have hDom1 : n < ((numSteps + 1) * 1) * ((numSteps + 1) * 1) := by
    have h1 : (numSteps + 1) * 1 = numSteps + 1 := by omega
    rw [h1]
    exact hDom
  have herr := evalPWL19_buildSqrtStepKnots19_error_bound 1 numSteps n (by decide) hDom1
  have hbounds := (iabs_le_iff _ _).mp herr
  omega

theorem fullLayerNormCoord19_eq_evalMultiOp19 (inputs : List Int)
    (scaleDiv epsFloor : Nat) (gamma beta : Int) (xs : List Int) (xi : Int)
    (heps : 0 < epsFloor) :
    fullLayerNormCoord19 scaleDiv epsFloor gamma beta xs xi =
      evalMultiOp19 inputs (.layerNorm scaleDiv epsFloor (gamma * (xs.length : Int)) beta)
        [centerCoord19 xs.length (listSumInt xs) xi, (fullLayerNormSigma19 epsFloor xs : Int)] := by
  unfold fullLayerNormCoord19 evalMultiOp19 layerNormDenom19 layerNormRawMag19
  have hge : epsFloor ≤ fullLayerNormSigma19 epsFloor xs :=
    fullLayerNormSigma19_ge_floor heps xs
  have hne : epsFloor ≠ 0 := by omega
  have heff : effScale19 epsFloor = (epsFloor : Int) := by
    unfold effScale19
    rw [if_neg hne]
  have habs : iabs (fullLayerNormSigma19 epsFloor xs : Int) =
      (fullLayerNormSigma19 epsFloor xs : Int) := by
    unfold iabs
    split <;> omega
  have hclamp : ¬ ((fullLayerNormSigma19 epsFloor xs : Int) < (epsFloor : Int)) := by
    omega
  dsimp only
  rw [habs, heff, if_neg hclamp]
  rfl

/-- Elementary structural index generator `[start, start + 1, ..., start + count - 1]`. -/
def rangeFrom19 : Nat → Nat → List Nat
  | _, 0 => []
  | start, count + 1 => start :: rangeFrom19 (start + 1) count

@[simp]
theorem rangeFrom19_length (start count : Nat) :
    (rangeFrom19 start count).length = count := by
  induction count generalizing start with
  | zero => rfl
  | succ m ih =>
    simp only [rangeFrom19, List.length_cons, ih (start + 1)]

/-- Explicit multi-node DAG compiler expanding a `k`-input LayerNorm block (at DAG offset `baseIdx`
    over upstream parent node indices `inParents` of length `k`) into primitive `MultiNode19` nodes:
    1. `k` centering `affineDot` nodes `baseIdx .. baseIdx + k - 1`,
    2. `k` squaring `elemMul` nodes `baseIdx + k .. baseIdx + 2*k - 1`,
    3. `1` variance-plus-floor `affineDot` node `baseIdx + 2*k`,
    4. `1` certified piecewise-linear square-root node `baseIdx + 2*k + 1` using `sqrtKnots`
       (constructively instantiable via `buildSqrtStepKnots19 stride numSteps` with proved local
       defect `stride - 1`), whose `2 * numSteps` LUT entries and arithmetic/bit ops at widened
       accumulator width `accBits = layerNormAccBits19 bw kBits` are billed directly in
       `dagArrayExecCost19 accBits` (never assuming a free square root; for shared-once `O(k + accBits)`
       binary-search execution without PWL LUT expansion, see `fullLayerNormVecFast19`),
    5. `k` normalized output `layerNorm` quotient nodes `baseIdx + 2*k + 2 .. baseIdx + 3*k + 1`.
    All `3*k + 2` nodes and `k^2 + 5*k + 1` edges enter `MultiDAG19` and `dagArrayExecCost19` directly. -/
def compileFullLayerNormNodes19 (baseIdx : Nat) (inParents : List Nat) (inBox : Cell18.Box)
    (centeredBox sqBox varBox sigmaBox : Cell18.Box)
    (scaleDiv epsFloor : Nat) (gamma beta : Int) (sqrtKnots : Cell18.Knots)
    (sqrtDef normDef : Nat) : MultiDAG19 :=
  let k := inParents.length
  let idxs := rangeFrom19 0 k
  let centerNodes : MultiDAG19 :=
    idxs.map (fun i =>
      let ws := centeringWeights19 k i
      { parents   := inParents
        op        := .affineDot 1 0 ws
        domainBox := List.replicate k inBox
        localDef  := 0
        jacobian  := ws
        hessian2  := 0 })
  let sqNodes : MultiDAG19 :=
    idxs.map (fun i =>
      let cIdx := baseIdx + i
      { parents   := [cIdx, cIdx]
        op        := .elemMul 1
        domainBox := [centeredBox, centeredBox]
        localDef  := 0
        jacobian  := [centeredBox.mag, centeredBox.mag]
        hessian2  := 2 })
  let sqIndices : List Nat := idxs.map (fun i => baseIdx + k + i)
  let varWeights : List Int := List.replicate k (k : Int)
  let varNode : MultiNode19 :=
    { parents   := sqIndices
      op        := .affineDot 1 ((epsFloor * epsFloor : Nat) : Int) varWeights
      domainBox := List.replicate k sqBox
      localDef  := 0
      jacobian  := varWeights
      hessian2  := 0 }
  let varIdx := baseIdx + 2 * k
  let sqrtNode : MultiNode19 :=
    { parents   := [varIdx]
      op        := .pwlUnary 1 0 sqrtKnots
      domainBox := [varBox]
      localDef  := sqrtDef
      jacobian  := [Cell18.variation sqrtKnots]
      hessian2  := 0 }
  let sigmaIdx := baseIdx + 2 * k + 1
  let outNodes : MultiDAG19 :=
    idxs.map (fun i =>
      let cIdx := baseIdx + i
      { parents   := [cIdx, sigmaIdx]
        op        := .layerNorm scaleDiv epsFloor (gamma * (k : Int)) beta
        domainBox := [centeredBox, sigmaBox]
        localDef  := normDef
        jacobian  := [iabs (gamma * (k : Int)), centeredBox.mag]
        hessian2  := 2 })
  centerNodes ++ sqNodes ++ [varNode, sqrtNode] ++ outNodes

@[simp]
theorem compileFullLayerNormNodes19_length (baseIdx : Nat) (inParents : List Nat)
    (inBox centeredBox sqBox varBox sigmaBox : Cell18.Box)
    (scaleDiv epsFloor : Nat) (gamma beta : Int) (sqrtKnots : Cell18.Knots)
    (sqrtDef normDef : Nat) :
    (compileFullLayerNormNodes19 baseIdx inParents inBox centeredBox sqBox varBox sigmaBox
      scaleDiv epsFloor gamma beta sqrtKnots sqrtDef normDef).length =
      3 * inParents.length + 2 := by
  simp only [compileFullLayerNormNodes19, List.length_append, List.length_cons,
    List.length_nil, List.length_map, rangeFrom19_length]
  omega

/-! ## 7. Shared Cost & Outcome Carriers + Concrete `evalMultiArrayChecked19` Cost Meter -/

/-- Unified 7-component resource vector: keeps arithmetic ops, bit ops,
    memory I/O bytes, LUT/asset bytes, online/offline certification ops, fallback/rescue ops,
    and human review boundary ops separated without conflating partial-order dimensions. -/
structure CostVec19 where
  arithOps  : Nat
  bitOps    : Nat
  memBytes  : Nat
  lutBytes  : Nat
  certOps   : Nat
  rescueOps : Nat
  humanOps  : Nat
  deriving DecidableEq

/-- Componentwise partial order on `CostVec19`. -/
def leCostVec19 (a b : CostVec19) : Prop :=
  a.arithOps ≤ b.arithOps ∧
  a.bitOps ≤ b.bitOps ∧
  a.memBytes ≤ b.memBytes ∧
  a.lutBytes ≤ b.lutBytes ∧
  a.certOps ≤ b.certOps ∧
  a.rescueOps ≤ b.rescueOps ∧
  a.humanOps ≤ b.humanOps

instance (a b : CostVec19) : Decidable (leCostVec19 a b) := by
  unfold leCostVec19
  infer_instance

def CostVec19.zero : CostVec19 :=
  ⟨0, 0, 0, 0, 0, 0, 0⟩

def CostVec19.add (a b : CostVec19) : CostVec19 :=
  ⟨a.arithOps + b.arithOps,
   a.bitOps + b.bitOps,
   a.memBytes + b.memBytes,
   a.lutBytes + b.lutBytes,
   a.certOps + b.certOps,
   a.rescueOps + b.rescueOps,
   a.humanOps + b.humanOps⟩

def CostVec19.scale (n : Nat) (a : CostVec19) : CostVec19 :=
  ⟨n * a.arithOps,
   n * a.bitOps,
   n * a.memBytes,
   n * a.lutBytes,
   n * a.certOps,
   n * a.rescueOps,
   n * a.humanOps⟩

theorem leCostVec19_refl (a : CostVec19) : leCostVec19 a a := by
  unfold leCostVec19
  exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
         Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem leCostVec19_trans {a b c : CostVec19}
    (hab : leCostVec19 a b) (hbc : leCostVec19 b c) : leCostVec19 a c := by
  unfold leCostVec19 at hab hbc ⊢
  omega

theorem leCostVec19_antisymm {a b : CostVec19}
    (hab : leCostVec19 a b) (hba : leCostVec19 b a) : a = b := by
  cases a with
  | mk a1 a2 a3 a4 a5 a6 a7 =>
    cases b with
    | mk b1 b2 b3 b4 b5 b6 b7 =>
      unfold leCostVec19 at hab hba
      dsimp only at hab hba
      have h1 : a1 = b1 := by omega
      have h2 : a2 = b2 := by omega
      have h3 : a3 = b3 := by omega
      have h4 : a4 = b4 := by omega
      have h5 : a5 = b5 := by omega
      have h6 : a6 = b6 := by omega
      have h7 : a7 = b7 := by omega
      subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7
      rfl

theorem leCostVec19_add {a1 a2 b1 b2 : CostVec19}
    (h1 : leCostVec19 a1 b1) (h2 : leCostVec19 a2 b2) :
    leCostVec19 (CostVec19.add a1 a2) (CostVec19.add b1 b2) := by
  unfold leCostVec19 at h1 h2
  unfold leCostVec19 CostVec19.add
  dsimp only
  omega

/-- Concrete per-node resource accounting bound directly to `evalMultiArrayChecked19`:
    charges parent `Array` index bounds checks, `O(1)` parent slot reads, `Array.push` slot write,
    `checkDomainBoxes19` interval bounds checks, operator arithmetic/bit work, and PWL LUT bytes. -/
def multiNodeArrayExecCost19 (bitWidth : Nat) (node : MultiNode19) : CostVec19 :=
  let bw := if bitWidth = 0 then 1 else bitWidth
  let wordBytes := bw / 8 + 1
  let fanIn := node.parents.length
  let baseMem := (fanIn + 1) * wordBytes
  let baseCert := 3 * fanIn + 3
  match node.op with
  | .inputSlot _ =>
    { arithOps  := 1
      bitOps    := bw
      memBytes  := baseMem + wordBytes
      lutBytes  := 0
      certOps   := baseCert + 1
      rescueOps := 0
      humanOps  := 0 }
  | .constVal _ =>
    { arithOps  := 1
      bitOps    := bw
      memBytes  := baseMem
      lutBytes  := 0
      certOps   := baseCert
      rescueOps := 0
      humanOps  := 0 }
  | .affineDot _ _ weights =>
    let ops := 2 * weights.length + 2
    { arithOps  := ops
      bitOps    := ops * bw * bw
      memBytes  := baseMem + weights.length * wordBytes
      lutBytes  := 0
      certOps   := baseCert + 1
      rescueOps := 0
      humanOps  := 0 }
  | .elemMul _ =>
    { arithOps  := 2
      bitOps    := 2 * bw * bw
      memBytes  := baseMem
      lutBytes  := 0
      certOps   := baseCert + 1
      rescueOps := 0
      humanOps  := 0 }
  | .layerNorm _ _ _ _ =>
    { arithOps  := 4
      bitOps    := 4 * bw * bw
      memBytes  := baseMem
      lutBytes  := 0
      certOps   := baseCert + 2
      rescueOps := 0
      humanOps  := 0 }
  | .pwlUnary _ _ knots =>
    let ops := 3 * knots.length + 2
    let lut := 2 * knots.length * wordBytes
    { arithOps  := ops
      bitOps    := ops * bw * bw
      memBytes  := baseMem + lut
      lutBytes  := lut
      certOps   := baseCert + 1
      rescueOps := 0
      humanOps  := 0 }
  | .residualAdd =>
    let ops := fanIn + 1
    { arithOps  := ops
      bitOps    := ops * bw
      memBytes  := baseMem
      lutBytes  := 0
      certOps   := baseCert
      rescueOps := 0
      humanOps  := 0 }

/-- Total concrete `evalMultiArrayChecked19` execution cost across all nodes of `g : MultiDAG19`,
    providing a single shared execution cost ledger for both DAG complexity and resource comparison. -/
def dagArrayExecCost19 (bitWidth : Nat) : MultiDAG19 → CostVec19
  | [] => CostVec19.zero
  | node :: rest =>
    CostVec19.add (multiNodeArrayExecCost19 bitWidth node) (dagArrayExecCost19 bitWidth rest)

@[simp]
theorem dagArrayExecCost19_nil (bitWidth : Nat) :
    dagArrayExecCost19 bitWidth [] = CostVec19.zero := rfl

@[simp]
theorem dagArrayExecCost19_cons (bitWidth : Nat) (node : MultiNode19) (rest : MultiDAG19) :
    dagArrayExecCost19 bitWidth (node :: rest) =
      CostVec19.add (multiNodeArrayExecCost19 bitWidth node) (dagArrayExecCost19 bitWidth rest) := rfl

theorem dagArrayExecCost19_append (bitWidth : Nat) (g1 g2 : MultiDAG19) :
    dagArrayExecCost19 bitWidth (g1 ++ g2) =
      CostVec19.add (dagArrayExecCost19 bitWidth g1) (dagArrayExecCost19 bitWidth g2) := by
  induction g1 with
  | nil =>
    change dagArrayExecCost19 bitWidth g2 =
      CostVec19.add CostVec19.zero (dagArrayExecCost19 bitWidth g2)
    cases dagArrayExecCost19 bitWidth g2
    simp only [CostVec19.zero, CostVec19.add, Nat.zero_add]
  | cons node rest ih =>
    simp only [List.cons_append, dagArrayExecCost19_cons, ih]
    cases multiNodeArrayExecCost19 bitWidth node
    cases dagArrayExecCost19 bitWidth rest
    cases dagArrayExecCost19 bitWidth g2
    simp only [CostVec19.add, Nat.add_assoc]

/-- Checked-execution cost ledger bound strictly to the verified success path of
    `evalMultiArrayChecked19` at widened intermediate bit-width `accBits`:
    returns `some (dagArrayExecCost19 accBits g)` if and only if `evalMultiArrayChecked19 g inputs`
    succeeds without arity, bounds, or domain-box failure, and `none` on any rejected execution. -/
def dagCheckedExecCost19 (accBits : Nat) (g : MultiDAG19) (inputs : Array Int) :
    Option CostVec19 :=
  match evalMultiArrayChecked19 g inputs with
  | some _ => some (dagArrayExecCost19 accBits g)
  | none => none

theorem dagCheckedExecCost19_some_implies {accBits : Nat} {g : MultiDAG19}
    {inputs : Array Int} {c : CostVec19}
    (h : dagCheckedExecCost19 accBits g inputs = some c) :
    c = dagArrayExecCost19 accBits g ∧
    WellFormedDAG19 inputs.size g = true ∧
    AllNodesInDomainBox19 g inputs.toList = true ∧
    ∃ outArr : Array Int, evalMultiArrayChecked19 g inputs = some outArr := by
  unfold dagCheckedExecCost19 at h
  cases hev : evalMultiArrayChecked19 g inputs with
  | none =>
    rw [hev] at h
    contradiction
  | some outArr =>
    rw [hev] at h
    have hc : dagArrayExecCost19 accBits g = c := Option.some.inj h
    obtain ⟨hwf, hbox, _⟩ := evalMultiArrayChecked19_sound hev
    exact ⟨hc.symm, hwf, hbox, outArr, rfl⟩

theorem dagCheckedExecCost19_none_of_rejected {accBits : Nat} {g : MultiDAG19}
    {inputs : Array Int} (hrej : evalMultiArrayChecked19 g inputs = none) :
    dagCheckedExecCost19 accBits g inputs = none := by
  unfold dagCheckedExecCost19
  rw [hrej]

/-- Direct standalone shared-once `k`-vector LayerNorm cost bound to `fullLayerNormVecFast19`:
    accounts for `k`-element sum, `k` centering ops, `k` squarings and variance accumulation,
    `accBits` binary-search halving steps (`intSqrtFast19 accBits`), and `k` quotient normalizations,
    all charged honestly at widened multi-precision accumulator width
    `accBits = layerNormAccBits19 bw kBits = bw + 2 * kBits + 2` (never narrow `bw`). -/
def fullLayerNormDirectCost19 (k bw kBits : Nat) : CostVec19 :=
  let accBits := layerNormAccBits19 bw kBits
  let wordBytes := accBits / 8 + 1
  let arith := 9 * k + 4 * accBits + 8
  { arithOps  := arith
    bitOps    := arith * accBits * accBits
    memBytes  := (4 * k + 4) * wordBytes
    lutBytes  := 0
    certOps   := 4 * k + accBits + 4
    rescueOps := 0
    humanOps  := 0 }

/-- Four mutually exclusive workflow outcome categories:
    separates independent primary success, fallback rescue success, lawful hold/human review,
    and fault or budget abort so holds/aborts never inflate completion and fallbacks never
    impersonate primary independent completions. -/
inductive OutcomeTag19 where
  | primarySuccess
  | fallbackSuccess
  | lawfulHoldOrReview
  | faultOrBudgetAbort
  deriving DecidableEq

abbrev OutcomeKind19 := OutcomeTag19

def OutcomeTag19.isBusinessSuccess : OutcomeTag19 → Bool
  | .primarySuccess => true
  | .fallbackSuccess => true
  | .lawfulHoldOrReview => false
  | .faultOrBudgetAbort => false

def OutcomeTag19.isIndependentPrimary : OutcomeTag19 → Bool
  | .primarySuccess => true
  | .fallbackSuccess => false
  | .lawfulHoldOrReview => false
  | .faultOrBudgetAbort => false

theorem outcomeTag19_hold_not_success :
    OutcomeTag19.isBusinessSuccess .lawfulHoldOrReview = false ∧
    OutcomeTag19.isBusinessSuccess .faultOrBudgetAbort = false ∧
    OutcomeTag19.isIndependentPrimary .fallbackSuccess = false := by
  decide

end Spine19
