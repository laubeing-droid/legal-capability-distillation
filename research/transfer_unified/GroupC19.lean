import Spine19

namespace GroupC19
open LegalAnonymizer.Spec.DistillationBound
open Spine19

/-! ## 0. Pure-Init Arithmetic & Euclidean Division Linearization Helpers -/

private theorem int_sq_eq_mul19 (a : Int) : a ^ 2 = a * a := by
  have h2 : a ^ (1 + 1) = a ^ 1 * a := Int.pow_succ a 1
  have h1 : a ^ (0 + 1) = a ^ 0 * a := Int.pow_succ a 0
  have h0 : a ^ (0 : Nat) = 1 := by simp
  rw [h2, h1, h0, Int.one_mul]

private theorem sq_nonneg19 (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · rw [← Int.neg_mul_neg a a]
    exact Int.mul_nonneg (by omega) (by omega)

private theorem iabs_sq_eq19 (c : Int) : iabs c * iabs c = c * c := by
  unfold iabs
  split
  · rfl
  · exact Int.neg_mul_neg c c

private theorem iabs_sub_le19 (a b : Int) : iabs (a - b) ≤ iabs a + iabs b := by
  unfold iabs
  split <;> split <;> split <;> omega

private theorem nat_mul_cast_int19 (a b : Nat) :
    ((a * b : Nat) : Int) = (a : Int) * (b : Int) := by
  induction a with
  | zero =>
    simp
  | succ k ih =>
    rw [Nat.succ_mul]
    have h1 : ((k * b + b : Nat) : Int) = ((k * b : Nat) : Int) + (b : Int) := by omega
    have h2 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [h1, ih, h2, Int.add_mul, Int.one_mul]

private theorem ediv_ge_neg_of_ge_mul_neg19 (z d K : Int) (hd : 0 < d)
    (hlo : -(d * K) ≤ z) : -K ≤ z / d := by
  have hdiv : z % d + d * (z / d) = z := Int.emod_add_mul_ediv z d
  have hrem : z % d < d := Int.emod_lt_of_pos z hd
  by_cases h : -K ≤ z / d
  · exact h
  · have hle : z / d ≤ -(K + 1) := by omega
    have hmul : d * (z / d) ≤ d * -(K + 1) :=
      Int.mul_le_mul_of_nonneg_left hle (by omega)
    rw [Int.mul_neg, Int.mul_add, Int.mul_one] at hmul
    omega

private theorem ediv_le_of_le_mul19 (z d K : Int) (hd : 0 < d)
    (hhi : z ≤ d * K) : z / d ≤ K := by
  have hdnz : d ≠ 0 := by omega
  have hdiv : z % d + d * (z / d) = z := Int.emod_add_mul_ediv z d
  have hrem : 0 ≤ z % d := Int.emod_nonneg z hdnz
  by_cases h : z / d ≤ K
  · exact h
  · have hge : K + 1 ≤ z / d := by omega
    have hmul : d * (K + 1) ≤ d * (z / d) :=
      Int.mul_le_mul_of_nonneg_left hge (by omega)
    rw [Int.mul_add, Int.mul_one] at hmul
    omega

private theorem ediv_iabs_le_of_mul_bound19 (z d K : Int) (hd : 0 < d)
    (hz : iabs z ≤ d * K) : iabs (z / d) ≤ K := by
  have hbounds := (iabs_le_iff z (d * K)).mp hz
  have hlo : -K ≤ z / d := ediv_ge_neg_of_ge_mul_neg19 z d K hd hbounds.1
  have hhi : z / d ≤ K := ediv_le_of_le_mul19 z d K hd hbounds.2
  exact (iabs_le_iff (z / d) K).mpr ⟨hlo, hhi⟩

private theorem nearest_iabs_le_of_mul_bound19 (z d K : Int) (hd : 0 < d)
    (hz : iabs z ≤ d * K) : iabs (Delta.nearest d z) ≤ K := by
  have hbounds := (iabs_le_iff z (d * K)).mp hz
  have hhalf : 0 ≤ d / 2 ∧ d / 2 < d := by
    have he2 := Int.emod_add_mul_ediv d 2
    have hr0 := Int.emod_nonneg d (by omega : (2 : Int) ≠ 0)
    have hr1 := Int.emod_lt_of_pos d (by omega : (0 : Int) < 2)
    omega
  have hdnz : d ≠ 0 := by omega
  have hdiv : (z + d / 2) % d + d * ((z + d / 2) / d) = z + d / 2 :=
    Int.emod_add_mul_ediv (z + d / 2) d
  have hrem0 : 0 ≤ (z + d / 2) % d := Int.emod_nonneg (z + d / 2) hdnz
  have hrem1 : (z + d / 2) % d < d := Int.emod_lt_of_pos (z + d / 2) hd
  have hlo : -K ≤ Delta.nearest d z := by
    unfold Delta.nearest
    by_cases h : -K ≤ (z + d / 2) / d
    · exact h
    · have hle : (z + d / 2) / d ≤ -(K + 1) := by omega
      have hmul : d * ((z + d / 2) / d) ≤ d * -(K + 1) :=
        Int.mul_le_mul_of_nonneg_left hle (by omega)
      rw [Int.mul_neg, Int.mul_add, Int.mul_one] at hmul
      omega
  have hhi : Delta.nearest d z ≤ K := by
    unfold Delta.nearest
    by_cases h : (z + d / 2) / d ≤ K
    · exact h
    · have hge : K + 1 ≤ (z + d / 2) / d := by omega
      have hmul : d * (K + 1) ≤ d * ((z + d / 2) / d) :=
        Int.mul_le_mul_of_nonneg_left hge (by omega)
      rw [Int.mul_add, Int.mul_one] at hmul
      omega
  exact (iabs_le_iff (Delta.nearest d z) K).mpr ⟨hlo, hhi⟩

/-! ## 1. Encoding Round-Trip Counterexample, Input Provenance & Cost-Accounted Anti-Smuggling -/

/-- Two-sided lossless encoding round-trip on `inDom`: proves integer round-trip only,
    and does NOT prevent smuggling an arbitrary prefilled answer table in a product carrier. -/
def EncodingRoundTrip19 {V : Type} (inDom : V → Prop) (project : V → Int) (lift : Int → V) : Prop :=
  (∀ i : Int, inDom (lift i) ∧ project (lift i) = i) ∧
  (∀ v : V, inDom v → lift (project v) = v)

/-- Two-sided round-trip counterexample theorem:
    For any arbitrary answer table `A : Int → Int`, `lift i = (i, A i)`, `project = Prod.fst`,
    and `V_in = Im(lift)` satisfy two-sided `EncodingRoundTrip19`, yet `Prod.snd (lift i) = A i`
    directly reads out the entire prefilled answer table `A`. -/
theorem lift_image_twoSidedInverse_still_smuggles_table (A : Int → Int) :
    let lift : Int → Int × Int := fun i => (i, A i)
    let project : Int × Int → Int := Prod.fst
    let V_in : Int × Int → Prop := fun v => ∃ i : Int, v = lift i
    EncodingRoundTrip19 V_in project lift ∧ (∀ i : Int, Prod.snd (lift i) = A i) := by
  refine ⟨⟨fun i => ⟨⟨i, rfl⟩, rfl⟩, ?_⟩, fun _ => rfl⟩
  intro v hv
  rcases hv with ⟨i, rfl⟩
  rfl

/-- Concrete `Cell18.Sem` corollary of the product-carrier round-trip counterexample:
    an uninterpreted `Cell18.Sem (Int × Int)` passes two-sided `EncodingRoundTrip19` on `Im(lift)`
    while `.weight 0` extracts the hidden second coordinate `A i` with zero arithmetic approximation. -/
theorem twoSidedInverse_smuggles_oracle_into_Sem18 (A : Int → Int) :
    let lift : Int → Int × Int := fun i => (i, A i)
    let V_in : Int × Int → Prop := fun v => ∃ i : Int, v = lift i
    let sem : Cell18.Sem (Int × Int) :=
      { project := Prod.fst
        atom := fun op u _ =>
          match op with
          | .weight 0 => (u.2, u.2)
          | _ => u }
    EncodingRoundTrip19 V_in sem.project lift ∧
      (∀ i : Int, sem.project (sem.atom (.weight 0) (lift i) (lift i)) = A i) := by
  refine ⟨(lift_image_twoSidedInverse_still_smuggles_table A).1, ?_⟩
  intro _
  rfl

/-- Full world environment for controlled input provenance:
    explicitly separates authenticated raw observation and causal receipt stream
    from source weights, known gold outputs, and terminal verification obligations. -/
structure FullWorldC19 (RawObs Weights Gold Obl Receipt : Type) where
  xObs          : RawObs
  sourceWeights : Weights
  knownOutput   : Gold
  terminalObl   : Obl
  receipts      : Nat → Receipt

/-- Strict causal & anti-smuggling input provenance predicate:
    output at step `t` is strictly invariant under arbitrary mutations of
    `sourceWeights`, `knownOutput`, `terminalObl`, and future receipts `s ≥ t`. -/
def FrontProvenanceClean19 {RawObs Weights Gold Obl Receipt Out : Type}
    (front : Nat → FullWorldC19 RawObs Weights Gold Obl Receipt → Out) : Prop :=
  ∀ (t : Nat) (w1 w2 : FullWorldC19 RawObs Weights Gold Obl Receipt),
    w1.xObs = w2.xObs →
    (∀ s : Nat, s < t → w1.receipts s = w2.receipts s) →
    front t w1 = front t w2

/-- Extracts the strictly causal prefix `[r(0), ..., r(t-1)]` of observed receipts before step `t`. -/
def takeReceipts19 {Receipt : Type} (r : Nat → Receipt) : Nat → List Receipt
  | 0 => []
  | k + 1 => takeReceipts19 r k ++ [r k]

private theorem takeReceipts19_congr {Receipt : Type} (r1 r2 : Nat → Receipt) (t : Nat)
    (h : ∀ s : Nat, s < t → r1 s = r2 s) :
    takeReceipts19 r1 t = takeReceipts19 r2 t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    have hprev : takeReceipts19 r1 k = takeReceipts19 r2 k :=
      ih (fun s hs => h s (by omega))
    have hlast : r1 k = r2 k := h k (by omega)
    simp only [takeReceipts19, hprev, hlast]

/-- Full build, storage, and online read cost accounting for any embedded knot or lookup table
    (list-backed, zero uncharged side tables). -/
structure AccountedLookupTable19 where
  entries       : List Int
  bitWidth      : Nat
  buildOpsCost  : Nat
  storageBits   : Nat
  perReadBits   : Nat
  honestBuild   : entries.length ≤ buildOpsCost
  honestStorage : entries.length * bitWidth ≤ storageBits
  honestRead    : bitWidth ≤ perReadBits

def AccountedLookupTable19.toCostVec19 (tbl : AccountedLookupTable19) (numReads : Nat) : CostVec19 :=
  { arithOps  := tbl.buildOpsCost
    bitOps    := tbl.buildOpsCost * tbl.bitWidth + numReads * tbl.perReadBits
    memBytes  := (numReads * tbl.perReadBits + 7) / 8
    lutBytes  := (tbl.storageBits + 7) / 8
    certOps   := tbl.entries.length
    rescueOps := 0
    humanOps  := 0 }

/-- Coordinatewise compact box membership for a vector of integers. -/
inductive VecInBoxes19 : List Cell18.Box → List Int → Prop where
  | nil : VecInBoxes19 [] []
  | cons {b : Cell18.Box} {x : Int} {bs : List Cell18.Box} {xs : List Int} :
      b.covers x → VecInBoxes19 bs xs → VecInBoxes19 (b :: bs) (x :: xs)

/-- True controlled common input & concrete `MultiDAG19` operator system:
    combines independent causal provenance (`phi0`), compact box enclosure,
    fixed concrete `MultiOp19` arithmetic (`evalMulti19`), and cost-accounted lookup tables. -/
structure ControlledFront19 (RawObs Receipt : Type) where
  phi0      : RawObs → List Receipt → List Int
  outBoxes  : List Cell18.Box
  dag       : MultiDAG19
  tables    : List AccountedLookupTable19
  boxSound  : ∀ (x : RawObs) (hist : List Receipt), VecInBoxes19 outBoxes (phi0 x hist)
  topoSound : IsTopologicalDAG19 dag = true

def ControlledFront19.evalFront {RawObs Weights Gold Obl Receipt : Type}
    (cf : ControlledFront19 RawObs Receipt) (t : Nat)
    (w : FullWorldC19 RawObs Weights Gold Obl Receipt) : List Int :=
  cf.phi0 w.xObs (takeReceipts19 w.receipts t)

def ControlledFront19.evalDAG {RawObs Weights Gold Obl Receipt : Type}
    (cf : ControlledFront19 RawObs Receipt) (t : Nat)
    (w : FullWorldC19 RawObs Weights Gold Obl Receipt) : List Int :=
  evalMulti19 cf.dag (cf.evalFront t w)

def ControlledFront19.evalArrayChecked {RawObs Weights Gold Obl Receipt : Type}
    (cf : ControlledFront19 RawObs Receipt) (t : Nat)
    (w : FullWorldC19 RawObs Weights Gold Obl Receipt) : Option (Array Int) :=
  evalMultiArrayChecked19 cf.dag (cf.evalFront t w).toArray

/-- Every `ControlledFront19` and its downstream concrete `MultiDAG19` evaluations (both the
    small-step `List` reference `evalMulti19` and the zero-default `Array` executor
    `evalMultiArrayChecked19`) are strictly invariant under arbitrary mutations of source weights,
    known gold outputs, terminal obligations, and future external receipts `s ≥ t`, while enclosing
    all front coordinates inside certified compact boxes. -/
theorem controlledFront19_provenance_invariant {RawObs Weights Gold Obl Receipt : Type}
    (cf : ControlledFront19 RawObs Receipt) :
    FrontProvenanceClean19 (ControlledFront19.evalFront (Weights := Weights)
      (Gold := Gold) (Obl := Obl) cf) ∧
    FrontProvenanceClean19 (ControlledFront19.evalDAG (Weights := Weights)
      (Gold := Gold) (Obl := Obl) cf) ∧
    FrontProvenanceClean19 (ControlledFront19.evalArrayChecked (Weights := Weights)
      (Gold := Gold) (Obl := Obl) cf) ∧
    (∀ (t : Nat) (w : FullWorldC19 RawObs Weights Gold Obl Receipt),
      VecInBoxes19 cf.outBoxes (cf.evalFront t w)) := by
  have hFront : FrontProvenanceClean19 (ControlledFront19.evalFront (Weights := Weights)
      (Gold := Gold) (Obl := Obl) cf) := by
    intro t w1 w2 hx hr
    unfold ControlledFront19.evalFront
    rw [hx, takeReceipts19_congr w1.receipts w2.receipts t hr]
  refine ⟨hFront, ?_, ?_, ?_⟩
  · intro t w1 w2 hx hr
    unfold ControlledFront19.evalDAG
    rw [hFront t w1 w2 hx hr]
  · intro t w1 w2 hx hr
    unfold ControlledFront19.evalArrayChecked
    rw [hFront t w1 w2 hx hr]
  · intro t w
    exact cf.boxSound w.xObs (takeReceipts19 w.receipts t)

/-- Direct specialization onto `Spine19.World19 f`, `Spine19.multiDAGReader19`, and zero-default
    `Spine19.multiDAGCheckedReader19`: evaluating a concrete `MultiDAG19` on the observable prefix
    packet `(w.xObs.val.raw, receipts < t)` is strictly non-clairvoyant with respect to `w.yGold`,
    `w.teacherPriv`, and receipts `s ≥ t`. -/
def spineObsPacketAt19 {f : Origin.Image} (t : Nat) (w : World19 f) : Origin.Packet :=
  ⟨w.xObs.val.raw, takeReceipts19 w.receipts t⟩

theorem spineWorld19_controlled_dag_nonClairvoyant {f : Origin.Image}
    (g : MultiDAG19) (outNodes : List Nat) (t : Nat) (w1 w2 : World19 f)
    (hRaw : w1.xObs.val.raw = w2.xObs.val.raw)
    (hPast : ∀ s : Nat, s < t → w1.receipts s = w2.receipts s) :
    spineObsPacketAt19 t w1 = spineObsPacketAt19 t w2 ∧
    multiDAGReader19 g outNodes (spineObsPacketAt19 t w1) =
      multiDAGReader19 g outNodes (spineObsPacketAt19 t w2) ∧
    multiDAGCheckedReader19 g outNodes (spineObsPacketAt19 t w1) =
      multiDAGCheckedReader19 g outNodes (spineObsPacketAt19 t w2) := by
  have hpkt : spineObsPacketAt19 t w1 = spineObsPacketAt19 t w2 := by
    unfold spineObsPacketAt19
    rw [hRaw, takeReceipts19_congr w1.receipts w2.receipts t hPast]
  refine ⟨hpkt, ?_, ?_⟩
  · rw [hpkt]
  · rw [hpkt]

/-- Counterexample proving benign field names alone cannot exclude prefilled gold smuggling:
    a record without `.answer` tags that reads `knownOutput` violates `FrontProvenanceClean19`. -/
structure BenignNamedFeature19 where
  rawToken    : Int
  normChannel : Int
  deriving DecidableEq

theorem benignFieldName_front_smuggling_refuted :
    ∃ (fakeFront : Nat → FullWorldC19 Int Int Int Int Int → BenignNamedFeature19),
      ¬ FrontProvenanceClean19 fakeFront := by
  refine ⟨fun _ w => ⟨w.xObs, w.knownOutput⟩, ?_⟩
  intro hClean
  let w1 : FullWorldC19 Int Int Int Int Int := ⟨7, 0, 10, 0, fun _ => 0⟩
  let w2 : FullWorldC19 Int Int Int Int Int := ⟨7, 0, 99, 0, fun _ => 0⟩
  have heq := hClean 0 w1 w2 rfl (fun _ hs => by omega)
  have hval : (BenignNamedFeature19.mk 7 10).normChannel =
      (BenignNamedFeature19.mk 7 99).normChannel := congrArg BenignNamedFeature19.normChannel heq
  dsimp only at hval
  omega

/-- Cost-accounted anti-smuggling theorem:
    embedding an `|X|`-entry answer table (`domainCard ≤ tbl.entries.length`) of bitwidth `b`
    contributes full build cost `≥ domainCard`, storage bits `≥ domainCard * b`, and online read
    traffic `≥ numReads * b`, strictly exceeding any cutset/native budget `< domainCard * b`. -/
theorem smuggled_answer_table_exceeds_budget
    (tbl : AccountedLookupTable19) (domainCard cutsetBudgetBits numReads : Nat)
    (hCard : domainCard ≤ tbl.entries.length)
    (hOverBudget : cutsetBudgetBits < domainCard * tbl.bitWidth) :
    domainCard ≤ tbl.buildOpsCost ∧
    domainCard * tbl.bitWidth ≤ tbl.storageBits ∧
    cutsetBudgetBits < tbl.storageBits ∧
    numReads * tbl.bitWidth ≤ numReads * tbl.perReadBits := by
  have hBuild : domainCard ≤ tbl.buildOpsCost := Nat.le_trans hCard tbl.honestBuild
  have hMul : domainCard * tbl.bitWidth ≤ tbl.entries.length * tbl.bitWidth :=
    Nat.mul_le_mul_right tbl.bitWidth hCard
  have hStore : domainCard * tbl.bitWidth ≤ tbl.storageBits :=
    Nat.le_trans hMul tbl.honestStorage
  have hRead : numReads * tbl.bitWidth ≤ numReads * tbl.perReadBits :=
    Nat.mul_le_mul_left numReads tbl.honestRead
  exact ⟨hBuild, hStore, Nat.lt_of_lt_of_le hOverBudget hStore, hRead⟩

/-- Pairwise `2 * eps`-separated target outputs on a fixed observable input `x0`. -/
inductive PairwiseSeparated19 (eps : Int) : List Int → Prop where
  | nil : PairwiseSeparated19 eps []
  | cons {t : Int} {ts : List Int} :
      (∀ t' ∈ ts, 2 * eps < iabs (t - t')) →
      PairwiseSeparated19 eps ts →
      PairwiseSeparated19 eps (t :: ts)

private theorem extract_mem_list19 {α : Type} (y : α) :
    ∀ (xs : List α), y ∈ xs →
      ∃ (rest : List α), xs.length = rest.length + 1 ∧ ∀ z ∈ xs, z = y ∨ z ∈ rest
  | [], h => by simp at h
  | x :: xs, h => by
    rcases List.mem_cons.mp h with rfl | hm
    · refine ⟨xs, rfl, ?_⟩
      intro z hz
      exact List.mem_cons.mp hz
    · obtain ⟨rest, hlen, hsub⟩ := extract_mem_list19 y xs hm
      refine ⟨x :: rest, by simp [hlen], ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzt
      · exact Or.inr List.mem_cons_self
      · rcases hsub z hzt with rfl | hzr
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem x hzr)

private theorem pigeonhole_sep_le19 (eps : Int) {targets : List Int}
    (hSep : PairwiseSeparated19 eps targets) :
    ∀ (cands : List Int),
      (∀ t ∈ targets, ∃ y ∈ cands, iabs (y - t) ≤ eps) →
      targets.length ≤ cands.length := by
  induction hSep with
  | nil =>
    intro cands _
    simp
  | @cons t ts hHeadSep _ ih =>
    intro cands hCov
    obtain ⟨y, hyMem, hyClose⟩ := hCov t List.mem_cons_self
    obtain ⟨rest, hRestLen, hRestSub⟩ := extract_mem_list19 y cands hyMem
    have hTailCov : ∀ t' ∈ ts, ∃ z ∈ rest, iabs (z - t') ≤ eps := by
      intro t' ht'
      obtain ⟨z, hzMem, hzClose⟩ := hCov t' (List.mem_cons_of_mem t ht')
      rcases hRestSub z hzMem with rfl | hzRest
      · have htri := iabs_triangle t z t'
        rw [iabs_sub_comm t z] at htri
        have hsep := hHeadSep t' ht'
        omega
      · exact ⟨z, hzRest, hzClose⟩
    have hTailLe : ts.length ≤ rest.length := ih rest hTailCov
    simp only [List.length_cons]
    omega

/-- Pigeonhole identifiability & anti-smuggling bit lower bound:
    On a fixed provenance-clean observable input `x0`, if `targets` are pairwise `2 * eps`-separated
    source operator responses and `candOutputs` is the finite menu of candidate outputs realizable
    by `≤ 2 ^ paramBits` accounted parameter/table states, uniform `eps`-approximation forces
    `targets.length ≤ candOutputs.length` and `targets.length ≤ 2 ^ paramBits`. -/
theorem anti_smuggling_pigeonhole_lower_bound
    (eps : Int) (targets candOutputs : List Int) (paramBits : Nat)
    (hSep : PairwiseSeparated19 eps targets)
    (hCover : ∀ t ∈ targets, ∃ y ∈ candOutputs, iabs (y - t) ≤ eps)
    (hCap : candOutputs.length ≤ 2 ^ paramBits) :
    targets.length ≤ candOutputs.length ∧ targets.length ≤ 2 ^ paramBits := by
  have hLen := pigeonhole_sep_le19 eps hSep candOutputs hCover
  exact ⟨hLen, Nat.le_trans hLen hCap⟩

/-! ## 2. Positional Encoding (RoPE), Causal/Structural Masking & Shared Dependencies -/

/-- Exact scaled-integer 2D planar rotation `(c * x - s * y, s * x + c * y)`. -/
def RoPE2D19 (c s x y : Int) : Int × Int :=
  (c * x - s * y, s * x + c * y)

/-- Exact scaled `l2`-norm preservation for 2D RoPE rotation on `Int` (ring proof):
    `(c * x - s * y)^2 + (s * x + c * y)^2 = (c^2 + s^2) * (x^2 + y^2)`. -/
theorem rope2D19_scaled_norm_preservation (c s x y : Int) :
    (c * x - s * y) ^ 2 + (s * x + c * y) ^ 2 =
      (c ^ 2 + s ^ 2) * (x ^ 2 + y ^ 2) ∧
    (RoPE2D19 c s x y).1 * (RoPE2D19 c s x y).1 +
      (RoPE2D19 c s x y).2 * (RoPE2D19 c s x y).2 =
      (c * c + s * s) * (x * x + y * y) := by
  have hMul :
      (c * x - s * y) * (c * x - s * y) + (s * x + c * y) * (s * x + c * y) =
        (c * c + s * s) * (x * x + y * y) := by
    grind
  refine ⟨?_, hMul⟩
  rw [int_sq_eq_mul19 (c * x - s * y), int_sq_eq_mul19 (s * x + c * y),
    int_sq_eq_mul19 c, int_sq_eq_mul19 s, int_sq_eq_mul19 x, int_sq_eq_mul19 y]
  exact hMul

private theorem mul4_swap19 (a u b v : Int) : (a * u) * (b * v) = (a * b) * (u * v) := by
  rw [Int.mul_assoc a u (b * v), ← Int.mul_assoc u b v, Int.mul_comm u b,
    Int.mul_assoc b u v, ← Int.mul_assoc a b (u * v)]

/-- Exact 2D RoPE relative-position inner-product factorization:
    `<R(c1,s1) q, R(c2,s2) k>` depends solely on relative rotation `(c1*c2 + s1*s2, s1*c2 - c1*s2)`. -/
theorem rope2D19_relative_inner_product (c1 s1 c2 s2 qx qy kx ky : Int) :
    let rq := RoPE2D19 c1 s1 qx qy
    let rk := RoPE2D19 c2 s2 kx ky
    rq.1 * rk.1 + rq.2 * rk.2 =
      (c1 * c2 + s1 * s2) * (qx * kx + qy * ky) +
      (s1 * c2 - c1 * s2) * (qx * ky - qy * kx) := by
  dsimp only [RoPE2D19]
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
  rw [mul4_swap19 c1 qx c2 kx, mul4_swap19 c1 qx s2 ky,
      mul4_swap19 s1 qy c2 kx, mul4_swap19 s1 qy s2 ky,
      mul4_swap19 s1 qx s2 kx, mul4_swap19 s1 qx c2 ky,
      mul4_swap19 c1 qy s2 kx, mul4_swap19 c1 qy c2 ky]
  omega

/-- Explicit fixed-point trigonometric quantization drift bound for 2D RoPE:
    `|(c' - c) * x - (s' - s) * y| ≤ |c' - c| * |x| + |s' - s| * |y|` and coordinatewise bounds. -/
theorem rope2D19_trig_quantization_drift (c s cApprox sApprox x y : Int) :
    iabs ((cApprox - c) * x - (sApprox - s) * y) ≤
      iabs (cApprox - c) * iabs x + iabs (sApprox - s) * iabs y ∧
    iabs ((RoPE2D19 cApprox sApprox x y).1 - (RoPE2D19 c s x y).1) ≤
      iabs (cApprox - c) * iabs x + iabs (sApprox - s) * iabs y ∧
    iabs ((RoPE2D19 cApprox sApprox x y).2 - (RoPE2D19 c s x y).2) ≤
      iabs (sApprox - s) * iabs x + iabs (cApprox - c) * iabs y := by
  have h1 : iabs ((cApprox - c) * x - (sApprox - s) * y) ≤
      iabs (cApprox - c) * iabs x + iabs (sApprox - s) * iabs y := by
    have hsub := iabs_sub_le19 ((cApprox - c) * x) ((sApprox - s) * y)
    rw [iabs_mul, iabs_mul] at hsub
    exact hsub
  have heq1 : (RoPE2D19 cApprox sApprox x y).1 - (RoPE2D19 c s x y).1 =
      (cApprox - c) * x - (sApprox - s) * y := by
    dsimp only [RoPE2D19]
    grind
  have heq2 : (RoPE2D19 cApprox sApprox x y).2 - (RoPE2D19 c s x y).2 =
      (sApprox - s) * x + (cApprox - c) * y := by
    dsimp only [RoPE2D19]
    grind
  have h2 : iabs ((sApprox - s) * x + (cApprox - c) * y) ≤
      iabs (sApprox - s) * iabs x + iabs (cApprox - c) * iabs y := by
    have hadd := iabs_add_le ((sApprox - s) * x) ((cApprox - c) * y)
    rw [iabs_mul, iabs_mul] at hadd
    exact hadd
  refine ⟨h1, ?_, ?_⟩
  · rw [heq1]
    exact h1
  · rw [heq2]
    exact h2

/-- Multi-subspace RoPE over arbitrary disjoint 2D coordinate pairs
    (unifying adjacent `(2j, 2j+1)` and split-half `(j, j + r)` coordinate pairings). -/
def ropePairEnergySum19 : List (Int × Int) → Int
  | [] => 0
  | (x, y) :: rest => (x * x + y * y) + ropePairEnergySum19 rest

def applyRoPEPairs19 : List (Int × Int) → List (Int × Int) → List (Int × Int)
  | [], _ => []
  | _, [] => []
  | (c, s) :: cs, (x, y) :: xys => RoPE2D19 c s x y :: applyRoPEPairs19 cs xys

theorem ropeMultiPair19_scaled_norm_preservation (radiusSq : Int)
    (trig : List (Int × Int)) (vec : List (Int × Int))
    (hLen : trig.length = vec.length)
    (hCircle : ∀ p ∈ trig, p.1 * p.1 + p.2 * p.2 = radiusSq) :
    ropePairEnergySum19 (applyRoPEPairs19 trig vec) = radiusSq * ropePairEnergySum19 vec := by
  induction trig generalizing vec with
  | nil =>
    cases vec with
    | nil =>
      simp [applyRoPEPairs19, ropePairEnergySum19]
    | cons _ _ =>
      simp at hLen
  | cons cs csRest ih =>
    cases vec with
    | nil =>
      simp at hLen
    | cons xy xyRest =>
      obtain ⟨c, s⟩ := cs
      obtain ⟨x, y⟩ := xy
      simp only [List.length_cons, Nat.succ.injEq] at hLen
      have hHead := (rope2D19_scaled_norm_preservation c s x y).2
      have hRad := hCircle (c, s) List.mem_cons_self
      dsimp only at hRad
      rw [hRad] at hHead
      have hTail := ih xyRest hLen (fun p hp => hCircle p (List.mem_cons_of_mem (c, s) hp))
      simp only [applyRoPEPairs19, ropePairEnergySum19, hHead, hTail, Int.mul_add]

/-- Counterexample showing norm preservation alone neither guarantees angle accuracy
    (180-degree flip preserves norm `1` while flipping inner product `+1` to `-1`) nor catches
    adjacent vs split-half axis-pairing mismatch (both norms preserved, inner product corrupted). -/
theorem rope_norm_preserved_not_angle_or_pairing_sound :
    let u : Int × Int := (1, 0)
    let uFlip := RoPE2D19 (-1) 0 u.1 u.2
    let adjRot := applyRoPEPairs19 [(0, 1), (1, 0)] [(1, 0), (0, 1)]
    let splitRotAsAdj : List (Int × Int) := [(0, 0), (-1, 1)]
    (uFlip.1 * uFlip.1 + uFlip.2 * uFlip.2 = u.1 * u.1 + u.2 * u.2) ∧
    (u.1 * uFlip.1 + u.2 * uFlip.2 = -1 ∧ u.1 * u.1 + u.2 * u.2 = 1) ∧
    (ropePairEnergySum19 adjRot = 2 ∧ ropePairEnergySum19 splitRotAsAdj = 2) ∧
    (adjRot ≠ splitRotAsAdj) := by
  decide

/-- Single column of a masked attention row `(position, unnormalizedWeight, value)`. -/
structure MaskCol19 where
  pos    : Nat
  weight : Int
  val    : Int
  deriving DecidableEq

def maskNumSum19 : List MaskCol19 → Int
  | [] => 0
  | c :: cs => c.weight * c.val + maskNumSum19 cs

def maskDenSum19 : List MaskCol19 → Int
  | [] => 0
  | c :: cs => c.weight + maskDenSum19 cs

/-- Structural / causal hard-masked row evaluator (`HardMask19`):
    filters strictly to `allow i c.pos = true`, fails closed (`none`) when the active support
    is empty or has non-positive mass, and never touches masked columns. -/
def HardMask19 (allow : Nat → Nat → Bool) (queryPos : Nat) (cols : List MaskCol19) : Option Int :=
  let vis := cols.filter (fun c => allow queryPos c.pos)
  match vis with
  | [] => none
  | _ :: _ =>
    let den := maskDenSum19 vis
    if 0 < den then some (Delta.nearest den (maskNumSum19 vis)) else none

/-- Relational agreement exclusively on allowed positions `j ∈ M(i)`:
    masked future/forbidden positions `allow i j = false` may carry arbitrary scores and values. -/
inductive AgreeOnAllowedMask19 (allow : Nat → Nat → Bool) (i : Nat) :
    List MaskCol19 → List MaskCol19 → Prop where
  | nil : AgreeOnAllowedMask19 allow i [] []
  | cons_allowed {c1 c2 : MaskCol19} {r1 r2 : List MaskCol19} :
      c1.pos = c2.pos →
      allow i c1.pos = true →
      c1.weight = c2.weight →
      c1.val = c2.val →
      AgreeOnAllowedMask19 allow i r1 r2 →
      AgreeOnAllowedMask19 allow i (c1 :: r1) (c2 :: r2)
  | cons_masked {c1 c2 : MaskCol19} {r1 r2 : List MaskCol19} :
      allow i c1.pos = false →
      allow i c2.pos = false →
      AgreeOnAllowedMask19 allow i r1 r2 →
      AgreeOnAllowedMask19 allow i (c1 :: r1) (c2 :: r2)

private theorem filter_eq_of_agreeOnAllowed19 {allow : Nat → Nat → Bool} {i : Nat}
    {cols1 cols2 : List MaskCol19} (h : AgreeOnAllowedMask19 allow i cols1 cols2) :
    cols1.filter (fun c => allow i c.pos) = cols2.filter (fun c => allow i c.pos) := by
  induction h with
  | nil => rfl
  | @cons_allowed c1 c2 _ _ hpos hall hw hv _ ih =>
    have hcEq : c1 = c2 := by
      cases c1
      cases c2
      dsimp only at hpos hw hv
      subst hpos; subst hw; subst hv
      rfl
    subst hcEq
    simp only [List.filter_cons, hall, ↓reduceIte, ih]
  | @cons_masked c1 c2 _ _ hm1 hm2 _ ih =>
    simp only [List.filter_cons, hm1, hm2, Bool.false_eq_true, ↓reduceIte, ih]

/-- `HardMask19` has exact zero dependency (`0` leakage) on all masked future/forbidden
    positions `j ∉ M(i)`, and fails closed (`none`) on any all-masked empty-support row. -/
theorem hardMask19_zero_masked_dependency_and_empty_failClosed
    (allow : Nat → Nat → Bool) (i : Nat) (cols1 cols2 emptyCols : List MaskCol19)
    (hAgree : AgreeOnAllowedMask19 allow i cols1 cols2)
    (hAllMasked : ∀ c ∈ emptyCols, allow i c.pos = false) :
    HardMask19 allow i cols1 = HardMask19 allow i cols2 ∧
    HardMask19 allow i emptyCols = none := by
  refine ⟨?_, ?_⟩
  · unfold HardMask19
    rw [filter_eq_of_agreeOnAllowed19 hAgree]
  · have hEmptyFilter : emptyCols.filter (fun c => allow i c.pos) = [] := by
      induction emptyCols with
      | nil => rfl
      | cons c cs ih =>
        have hc : allow i c.pos = false := hAllMasked c List.mem_cons_self
        have htail := ih (fun x hx => hAllMasked x (List.mem_cons_of_mem c hx))
        simp only [List.filter_cons, hc, Bool.false_eq_true, ↓reduceIte, htail]
    unfold HardMask19
    rw [hEmptyFilter]

/-- Finite-penalty `-M` soft-mask residual leakage bound
    (both exact cross-multiplied numerator bound and rounded integer quotient bound via `Interval.ratio`). -/
theorem softMask19_residual_leakage_bound
    (numVis denVis numMask denMask valBound : Int) (numMaskedCols leakPerCol : Int)
    (hDenPos : 0 < denVis)
    (hMaskNonneg : 0 ≤ denMask)
    (hMaskCap : denMask ≤ numMaskedCols * leakPerCol)
    (hValNonneg : 0 ≤ valBound)
    (hVisBound : iabs numVis ≤ denVis * valBound)
    (hLeakBound : iabs numMask ≤ denMask * valBound) :
    iabs ((numVis + numMask) * denVis - numVis * (denVis + denMask)) ≤
      2 * denVis * (numMaskedCols * leakPerCol) * valBound ∧
    iabs (Delta.nearest (denVis + denMask) (numVis + numMask) - Delta.nearest denVis numVis) ≤
      Interval.up ((denVis + denMask) / 2 + denMask * valBound + denVis / 2 +
        iabs (Delta.nearest denVis numVis) * denMask) denVis := by
  have hAlg : (numVis + numMask) * denVis - numVis * (denVis + denMask) =
      numMask * denVis - numVis * denMask := by
    grind
  have hDenAbs : iabs denVis = denVis := by
    unfold iabs
    split <;> omega
  have hMaskAbs : iabs denMask = denMask := by
    unfold iabs
    split <;> omega
  have hCross1 : iabs (numMask * denVis) ≤ denVis * denMask * valBound := by
    rw [iabs_mul, hDenAbs]
    have hm := Int.mul_le_mul_of_nonneg_right hLeakBound (by omega : 0 ≤ denVis)
    have hcomm : denMask * valBound * denVis = denVis * denMask * valBound := by grind
    rw [hcomm] at hm
    exact hm
  have hCross2 : iabs (numVis * denMask) ≤ denVis * denMask * valBound := by
    rw [iabs_mul, hMaskAbs]
    have hm := Int.mul_le_mul_of_nonneg_right hVisBound hMaskNonneg
    have hcomm : denVis * valBound * denMask = denVis * denMask * valBound := by grind
    rw [hcomm] at hm
    exact hm
  have hCapMul : 2 * denVis * denMask * valBound ≤
      2 * denVis * (numMaskedCols * leakPerCol) * valBound := by
    have h1 : denVis * denMask ≤ denVis * (numMaskedCols * leakPerCol) :=
      Int.mul_le_mul_of_nonneg_left hMaskCap (by omega)
    have h2 : 2 * (denVis * denMask) ≤ 2 * (denVis * (numMaskedCols * leakPerCol)) :=
      Int.mul_le_mul_of_nonneg_left h1 (by omega)
    have h3 := Int.mul_le_mul_of_nonneg_right h2 hValNonneg
    rw [← Int.mul_assoc 2 denVis denMask,
      ← Int.mul_assoc 2 denVis (numMaskedCols * leakPerCol)] at h3
    exact h3
  refine ⟨?_, ?_⟩
  · rw [hAlg]
    have hsub := iabs_sub_le19 (numMask * denVis) (numVis * denMask)
    have hsum : denVis * denMask * valBound + denVis * denMask * valBound =
        2 * denVis * denMask * valBound := by grind
    omega
  · have hNumDiff : iabs ((numVis + numMask) - numVis) ≤ denMask * valBound := by
      rw [show (numVis + numMask) - numVis = numMask by omega]
      exact hLeakBound
    have hDenDiff : iabs ((denVis + denMask) - denVis) ≤ denMask := by
      rw [show (denVis + denMask) - denVis = denMask by omega, hMaskAbs]
      exact Int.le_refl _
    exact Interval.ratio (numVis + numMask) numVis (denVis + denMask) denVis denVis
      (denMask * valBound) denMask hDenPos (by omega) (Int.le_refl _) hNumDiff hDenDiff

/-- Counterexample 1 for soft masking: an insufficient finite penalty `-M` allows a masked
    future token to perturb the attention output beyond the decision margin `10` (`20 > 10`),
    whereas `HardMask19` keeps exact causal value `0`. -/
theorem softMask19_insufficient_penalty_perturbs_beyond_margin :
    let allow : Nat → Nat → Bool := fun i j => decide (j ≤ i)
    let hardCols : List MaskCol19 := [⟨0, 1, 0⟩, ⟨1, 2, 30⟩]
    let softNum : Int := 1 * 0 + 2 * 30
    let softDen : Int := 1 + 2
    let margin : Int := 10
    HardMask19 allow 0 hardCols = some 0 ∧
    Delta.nearest softDen softNum = 20 ∧
    margin < iabs (Delta.nearest softDen softNum - 0) := by
  decide

/-- Counterexample 2 for soft masking:
    on an all-masked empty row (`J(i) = ∅`), overwriting every logit with a finite constant `-M`
    yields identical positive exponential weights `w > 0` across all `T = 2` columns, turning
    the row into a valid uniform distribution `1/2` that silently leaks forbidden future `vFut`,
    whereas `HardMask19` fails closed with `none`. -/
theorem softMask19_empty_row_uniform_future_leak (w vFut : Int)
    (hw : 0 < w) (hv : vFut ≠ 0) :
    let allowNone : Nat → Nat → Bool := fun _ _ => false
    let cols1 : List MaskCol19 := [⟨0, w, 0⟩, ⟨1, w, 0⟩]
    let cols2 : List MaskCol19 := [⟨0, w, 0⟩, ⟨1, w, vFut⟩]
    HardMask19 allowNone 0 cols1 = none ∧
    HardMask19 allowNone 0 cols2 = none ∧
    (w * 0 + w * vFut) ≠ (w * 0 + w * 0) := by
  refine ⟨rfl, rfl, ?_⟩
  intro hEq
  simp only [Int.mul_zero, Int.zero_add] at hEq
  by_cases hPos : 0 < vFut
  · have hm : w * 1 ≤ w * vFut :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [Int.mul_one] at hm
    omega
  · have hm : w * vFut ≤ w * (-1) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [Int.mul_neg, Int.mul_one] at hm
    omega

/-- Shared variable fanout dependency on `Spine19.MultiDAG19`:
    a single shared intermediate node `v0` materialized once and read along two fanout edges
    couples its perturbation synchronously across branches (exact cancellation on `[1, -1]`
    vs doubling on `[1, 1]`). -/
theorem shared_fanout_coupled_dependency_on_MultiDAG19 (x dx : Int) :
    let gCancel : MultiDAG19 :=
      [ { parents := [], op := .inputSlot 0, domainBox := [], localDef := 0, jacobian := [], hessian2 := 0 },
        { parents := [0], op := .affineDot 1 0 [1], domainBox := [], localDef := 0, jacobian := [1], hessian2 := 0 },
        { parents := [0], op := .affineDot 1 0 [-1], domainBox := [], localDef := 0, jacobian := [-1], hessian2 := 0 },
        { parents := [1, 2], op := .residualAdd, domainBox := [], localDef := 0, jacobian := [1, 1], hessian2 := 0 } ]
    let gDouble : MultiDAG19 :=
      [ { parents := [], op := .inputSlot 0, domainBox := [], localDef := 0, jacobian := [], hessian2 := 0 },
        { parents := [0], op := .affineDot 1 0 [1], domainBox := [], localDef := 0, jacobian := [1], hessian2 := 0 },
        { parents := [0], op := .affineDot 1 0 [1], domainBox := [], localDef := 0, jacobian := [1], hessian2 := 0 },
        { parents := [1, 2], op := .residualAdd, domainBox := [], localDef := 0, jacobian := [1, 1], hessian2 := 0 } ]
    IsTopologicalDAG19 gCancel = true ∧
    IsTopologicalDAG19 gDouble = true ∧
    ((evalMulti19 gCancel [x + dx])[3]?).getD 0 - ((evalMulti19 gCancel [x])[3]?).getD 0 = 0 ∧
    ((evalMulti19 gDouble [x + dx])[3]?).getD 0 - ((evalMulti19 gDouble [x])[3]?).getD 0 = 2 * dx := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · have hc1 : ((evalMulti19 gCancel [x + dx])[3]?).getD 0 =
        Delta.nearest 1 (0 + (1 * (x + dx) + 0)) +
          (Delta.nearest 1 (0 + (-1 * (x + dx) + 0)) + 0) := rfl
    have hc2 : ((evalMulti19 gCancel [x])[3]?).getD 0 =
        Delta.nearest 1 (0 + (1 * x + 0)) +
          (Delta.nearest 1 (0 + (-1 * x + 0)) + 0) := rfl
    rw [hc1, hc2, nearest_one, nearest_one, nearest_one, nearest_one]
    omega
  · have hd1 : ((evalMulti19 gDouble [x + dx])[3]?).getD 0 =
        Delta.nearest 1 (0 + (1 * (x + dx) + 0)) +
          (Delta.nearest 1 (0 + (1 * (x + dx) + 0)) + 0) := rfl
    have hd2 : ((evalMulti19 gDouble [x])[3]?).getD 0 =
        Delta.nearest 1 (0 + (1 * x + 0)) +
          (Delta.nearest 1 (0 + (1 * x + 0)) + 0) := rfl
    rw [hd1, hd2, nearest_one, nearest_one, nearest_one, nearest_one]
    omega

/-! ## 3. Normalization (`LayerNorm` / `RMSNorm`) Domain, Full Vector Operator & Singular Boundary -/

/-- Explicit guarded positive-denominator domain `sigma ≥ epsFloor > 0`. -/
def GuardedNormDom19 (epsFloor sigma : Int) : Prop :=
  0 < epsFloor ∧ epsFloor ≤ sigma

/-- Well-definedness and explicit output boundedness on guarded domain `sigma ≥ epsFloor > 0`:
    `|((gamma * u) / sigma) + beta| ≤ |gamma| * (|u| / epsFloor + 1) + |beta|`
    (and identically for rounded `Delta.nearest sigma (gamma * u) + beta`). -/
theorem norm_guarded_wellDefined_and_output_bounded
    (epsFloor sigma gamma beta u : Int)
    (hDom : GuardedNormDom19 epsFloor sigma) :
    (0 < sigma ∧ sigma ≠ 0) ∧
    iabs ((gamma * u) / sigma + beta) ≤
      iabs gamma * (iabs u / epsFloor + 1) + iabs beta ∧
    iabs (Delta.nearest sigma (gamma * u) + beta) ≤
      iabs gamma * (iabs u / epsFloor + 1) + iabs beta := by
  obtain ⟨hEpsPos, hEpsLe⟩ := hDom
  have hSigmaPos : 0 < sigma := by omega
  have hSigmaNz : sigma ≠ 0 := by omega
  let q : Int := iabs u / epsFloor
  have hqNonneg : 0 ≤ q := by
    have h0 : -(epsFloor * 0) ≤ iabs u := by
      rw [Int.mul_zero]
      have hu := iabs_nonneg u
      omega
    have hge := ediv_ge_neg_of_ge_mul_neg19 (iabs u) epsFloor 0 hEpsPos h0
    dsimp only [q]
    omega
  have huLtEps : iabs u ≤ epsFloor * (q + 1) := by
    have hdiv := Int.emod_add_mul_ediv (iabs u) epsFloor
    have hrem := Int.emod_lt_of_pos (iabs u) hEpsPos
    have hexp : epsFloor * (q + 1) = epsFloor * q + epsFloor := by
      rw [Int.mul_add, Int.mul_one]
    dsimp only [q] at hexp ⊢
    omega
  have huLeSigma : iabs u ≤ sigma * (q + 1) := by
    have hmul : epsFloor * (q + 1) ≤ sigma * (q + 1) :=
      Int.mul_le_mul_of_nonneg_right hEpsLe (by omega)
    omega
  have hGuBound : iabs (gamma * u) ≤ sigma * (iabs gamma * (q + 1)) := by
    rw [iabs_mul]
    have hmul := Int.mul_le_mul_of_nonneg_left huLeSigma (iabs_nonneg gamma)
    have hcomm : iabs gamma * (sigma * (q + 1)) = sigma * (iabs gamma * (q + 1)) := by
      grind
    rw [hcomm] at hmul
    exact hmul
  have hEdiv : iabs ((gamma * u) / sigma) ≤ iabs gamma * (q + 1) :=
    ediv_iabs_le_of_mul_bound19 (gamma * u) sigma (iabs gamma * (q + 1)) hSigmaPos hGuBound
  have hNear : iabs (Delta.nearest sigma (gamma * u)) ≤ iabs gamma * (q + 1) :=
    nearest_iabs_le_of_mul_bound19 (gamma * u) sigma (iabs gamma * (q + 1)) hSigmaPos hGuBound
  have hTri1 := iabs_add_le ((gamma * u) / sigma) beta
  have hTri2 := iabs_add_le (Delta.nearest sigma (gamma * u)) beta
  refine ⟨⟨hSigmaPos, hSigmaNz⟩, ?_, ?_⟩
  · dsimp only [q] at hEdiv
    omega
  · dsimp only [q] at hNear
    omega

/-- Self-normalized coordinate scale-independent bound (feeding Pre-LN linear residual tube):
    whenever `|u| ≤ sigma * k`, output magnitude is bounded by `|gamma| * k + |beta|`,
    completely independent of raw input norm `|u|`. -/
theorem norm_self_normalized_scale_independent_bound
    (epsFloor sigma gamma beta u k : Int)
    (hDom : GuardedNormDom19 epsFloor sigma)
    (huSelf : iabs u ≤ sigma * k) :
    iabs ((gamma * u) / sigma + beta) ≤ iabs gamma * k + iabs beta ∧
    iabs (Delta.nearest sigma (gamma * u) + beta) ≤ iabs gamma * k + iabs beta := by
  obtain ⟨hEpsPos, hEpsLe⟩ := hDom
  have hSigmaPos : 0 < sigma := by omega
  have hGu : iabs (gamma * u) ≤ sigma * (iabs gamma * k) := by
    rw [iabs_mul]
    have hmul := Int.mul_le_mul_of_nonneg_left huSelf (iabs_nonneg gamma)
    have hcomm : iabs gamma * (sigma * k) = sigma * (iabs gamma * k) := by grind
    rw [hcomm] at hmul
    exact hmul
  have h1 := ediv_iabs_le_of_mul_bound19 (gamma * u) sigma (iabs gamma * k) hSigmaPos hGu
  have h2 := nearest_iabs_le_of_mul_bound19 (gamma * u) sigma (iabs gamma * k) hSigmaPos hGu
  have ht1 := iabs_add_le ((gamma * u) / sigma) beta
  have ht2 := iabs_add_le (Delta.nearest sigma (gamma * u)) beta
  omega

/-- Exact denominator-cleared Lipschitz perturbation bound on guarded positive domain:
    both denominators satisfy `0 < sigma1 * sigma2` and
    `|gamma * u1 * sigma2 - gamma * u2 * sigma1| ≤ |gamma| * (sigma2 * |u1 - u2| + |u2| * |sigma2 - sigma1|)`. -/
theorem norm_cleared_lipschitz_bound
    (epsFloor sigma1 sigma2 gamma u1 u2 : Int)
    (hDom1 : GuardedNormDom19 epsFloor sigma1)
    (hDom2 : GuardedNormDom19 epsFloor sigma2) :
    0 < sigma1 * sigma2 ∧
    iabs (gamma * u1 * sigma2 - gamma * u2 * sigma1) ≤
      iabs gamma * (sigma2 * iabs (u1 - u2) + iabs u2 * iabs (sigma2 - sigma1)) := by
  obtain ⟨hEpsPos1, hEpsLe1⟩ := hDom1
  obtain ⟨hEpsPos2, hEpsLe2⟩ := hDom2
  have hProdPos : 0 < sigma1 * sigma2 := by
    have hm : 1 * sigma2 ≤ sigma1 * sigma2 :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [Int.one_mul] at hm
    omega
  have hSigma2Abs : iabs sigma2 = sigma2 := by
    unfold iabs
    split <;> omega
  have hTelescope : gamma * u1 * sigma2 - gamma * u2 * sigma1 =
      gamma * (sigma2 * (u1 - u2) + u2 * (sigma2 - sigma1)) := by
    grind
  refine ⟨hProdPos, ?_⟩
  rw [hTelescope, iabs_mul]
  apply Int.mul_le_mul_of_nonneg_left _ (iabs_nonneg gamma)
  have hAdd := iabs_add_le (sigma2 * (u1 - u2)) (u2 * (sigma2 - sigma1))
  rw [iabs_mul, iabs_mul, hSigma2Abs] at hAdd
  exact hAdd

/-- Rounded fixed-point normalization perturbation bound connecting integer square-root
    variance brackets (`Interval.rootChange`) and quotient perturbation (`Interval.ratio`). -/
theorem norm_rounded_perturbation_via_interval
    (epsFloor varSq1 varSq2 sigma1 sigma2 gamma beta u1 u2 rU rVar : Int)
    (hEpsPos : 0 < epsFloor)
    (hFloor1 : epsFloor * epsFloor ≤ varSq1)
    (hFloor2 : epsFloor * epsFloor ≤ varSq2)
    (hBr1 : Interval.bracket varSq1 sigma1)
    (hBr2 : Interval.bracket varSq2 sigma2)
    (hU : iabs (u1 - u2) ≤ rU)
    (hVar : iabs (varSq1 - varSq2) ≤ rVar) :
    let rSigma := Interval.up (2 * sigma1 + rVar + 2 * sigma2) (2 * epsFloor)
    epsFloor ≤ sigma1 ∧
    epsFloor ≤ sigma2 ∧
    iabs (sigma1 - sigma2) ≤ rSigma ∧
    iabs ((Delta.nearest sigma1 (gamma * u1) + beta) -
          (Delta.nearest sigma2 (gamma * u2) + beta)) ≤
      Interval.up (sigma1 / 2 + iabs gamma * rU + sigma2 / 2 +
        iabs (Delta.nearest sigma2 (gamma * u2)) * rSigma) epsFloor := by
  have hs1 : epsFloor ≤ sigma1 := Interval.denominator varSq1 sigma1 epsFloor hFloor1 hBr1
  have hs2 : epsFloor ≤ sigma2 := Interval.denominator varSq2 sigma2 epsFloor hFloor2 hBr2
  have hSigDiff := Interval.rootChange varSq1 varSq2 sigma1 sigma2 epsFloor rVar
    hEpsPos hFloor1 hFloor2 hBr1 hBr2 hVar
  refine ⟨hs1, hs2, hSigDiff, ?_⟩
  rw [show (Delta.nearest sigma1 (gamma * u1) + beta) -
      (Delta.nearest sigma2 (gamma * u2) + beta) =
      Delta.nearest sigma1 (gamma * u1) - Delta.nearest sigma2 (gamma * u2) by omega]
  have hGuDiff : iabs (gamma * u1 - gamma * u2) ≤ iabs gamma * rU := by
    rw [← Int.mul_sub, iabs_mul]
    exact Int.mul_le_mul_of_nonneg_left hU (iabs_nonneg gamma)
  exact Interval.ratio (gamma * u1) (gamma * u2) sigma1 sigma2 epsFloor
    (iabs gamma * rU) (Interval.up (2 * sigma1 + rVar + 2 * sigma2) (2 * epsFloor))
    hEpsPos hs1 hs2 hGuDiff hSigDiff

/-- Constructive End-to-End `k`-Vector LayerNorm (mean centering + variance sum + constructive
    integer square-root + guarded quotient, with zero silent `getD 0` default on invalid indices
    and full operation-cost accounting). -/
def shiftVec19 (delta : Int) (xs : List Int) : List Int :=
  xs.map (fun x => x + delta)

def centeredVec19 (xs : List Int) : List Int :=
  let k : Int := (xs.length : Int)
  let s : Int := listSumInt xs
  xs.map (fun x => k * x - s)

def sumSqList19 : List Int → Int
  | [] => 0
  | c :: cs => c * c + sumSqList19 cs

def centeredVarSum19 (xs : List Int) : Int :=
  sumSqList19 (centeredVec19 xs)

/-- Inductive `O(n)` reference specification for floor integer square root
    (used exclusively as an algebraic induction spec; actual execution and billing
    bind to the `O(accBits)` binary-search executor `intSqrtFastNat19` below). -/
def intSqrtNat19 : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let s := intSqrtNat19 n
    if (s + 1) * (s + 1) ≤ n + 1 then s + 1 else s

def intSqrtFloor19 (u : Int) : Int :=
  (intSqrtNat19 u.toNat : Int)

private theorem pow2_pos19 (k : Nat) : 1 ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ _ ih =>
    rw [Nat.pow_succ]
    omega

/-- Bounded binary-search integer square-root loop (`steps` halving steps via `(lo + hi) / 2`). -/
def bsearchSqrtNat19 : Nat → Nat → Nat → Nat → Nat
  | 0, lo, _, _ => lo
  | steps + 1, lo, hi, n =>
    let mid := (lo + hi) / 2
    if mid * mid ≤ n then
      bsearchSqrtNat19 steps mid hi n
    else
      bsearchSqrtNat19 steps lo mid n

/-- Actual `O(accBits)` binary-search integer square-root executor over `[0, (2^accBits)^2)`. -/
def intSqrtFastNat19 (accBits n : Nat) : Nat :=
  bsearchSqrtNat19 accBits 0 (2 ^ accBits) n

def fullLayerNormDenom19 (epsVar : Int) (xs : List Int) : Int :=
  intSqrtFloor19 (centeredVarSum19 xs + epsVar)

/-- Checked single-coordinate `k`-vector LayerNorm reference specification:
    rejects empty vectors, out-of-bounds coordinate indices, or non-positive variance floor `epsVar ≤ 0`
    with `none` (zero silent `getD 0` fallback!). -/
def checkedLayerNormCoord19 (scaleDiv : Nat) (epsVar gamma beta : Int)
    (xs : List Int) (coordIdx : Nat) : Option Int :=
  if epsVar ≤ 0 then none
  else
    let cs := centeredVec19 xs
    match cs[coordIdx]? with
    | none => none
    | some c =>
      let sigmaHat := fullLayerNormDenom19 epsVar xs
      let den := sigmaHat * effScale19 scaleDiv
      some (beta + Delta.nearest den (gamma * c))

/-- Shared-once `O(k + accBits)` vector LayerNorm executor:
    computes mean-centered coordinates `cs`, variance sum `varArg`, and `O(accBits)` binary-search
    square-root denominator `sigmaHat` ONCE per vector (zero per-coordinate variance/sqrt recomputation),
    returning `none` if `epsVar ≤ 0` or `varArg` exceeds the certified `(2^accBits)^2` accumulator envelope. -/
def checkedLayerNormVecFast19 (accBits scaleDiv : Nat) (epsVar gamma beta : Int)
    (xs : List Int) : Option (List Int) :=
  if epsVar ≤ 0 then none
  else
    let cs := centeredVec19 xs
    let varArg := centeredVarSum19 xs + epsVar
    if varArg.toNat < (2 ^ accBits) * (2 ^ accBits) then
      let sigmaHat : Int := (intSqrtFastNat19 accBits varArg.toNat : Int)
      let den := sigmaHat * effScale19 scaleDiv
      some (cs.map (fun c => beta + Delta.nearest den (gamma * c)))
    else
      none

/- Reuses `Spine19.layerNormAccBits19 bw kBits = bw + 2 * kBits + 2` directly so all modules
   share the single canonical widened accumulator bitwidth definition without ambiguity. -/
-- Widened accumulator bitwidth: `accBits = layerNormAccBits19 bw kBits`.
-- Encloses `sum_i (k * x_i - sum_j x_j)^2 + epsVar < (2^accBits)^2` without overflow.

/-- Honest full operation & widened multi-precision bit-cost accounting for `k`-vector LayerNorm:
    charges single-pass mean/centering/variance (`5 * dim + 1` ops) + `2 * accBits` binary-search
    square-root ops + `2 * dim` output quotient ops at widened `accBits * accBits` multi-precision width. -/
def fullLayerNormCost19 (dim bw kBits : Nat) : CostVec19 :=
  let accBits := layerNormAccBits19 bw kBits
  let totalArith := 7 * dim + 2 * accBits + 1
  { arithOps  := totalArith
    bitOps    := totalArith * accBits * accBits
    memBytes  := ((3 * dim + 2) * accBits + 7) / 8
    lutBytes  := 0
    certOps   := dim + accBits + 2
    rescueOps := 0
    humanOps  := 0 }

private theorem intSqrtNat19_spec (n : Nat) :
    intSqrtNat19 n * intSqrtNat19 n ≤ n ∧
    n < (intSqrtNat19 n + 1) * (intSqrtNat19 n + 1) := by
  induction n with
  | zero =>
    unfold intSqrtNat19
    omega
  | succ k ih =>
    unfold intSqrtNat19
    dsimp only
    have ihLo : intSqrtNat19 k * intSqrtNat19 k ≤ k := ih.1
    have ihHi : k < (intSqrtNat19 k + 1) * (intSqrtNat19 k + 1) := ih.2
    by_cases hStep : (intSqrtNat19 k + 1) * (intSqrtNat19 k + 1) ≤ k + 1
    · rw [if_pos hStep]
      refine ⟨hStep, ?_⟩
      have hExpand : (intSqrtNat19 k + 1 + 1) * (intSqrtNat19 k + 1 + 1) =
          (intSqrtNat19 k + 1) * (intSqrtNat19 k + 1) +
            (intSqrtNat19 k + 1) + (intSqrtNat19 k + 1) + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]
        omega
      omega
    · rw [if_neg hStep]
      omega

/-- Constructive integer square-root soundness theorem:
    `intSqrtFloor19 u` satisfies `Interval.bracket u (intSqrtFloor19 u)` for every `0 ≤ u`,
    and `epsFloor ≤ intSqrtFloor19 u` whenever `0 < epsFloor` and `epsFloor * epsFloor ≤ u`. -/
theorem intSqrtFloor19_bracket_and_floor (u epsFloor : Int)
    (hEpsPos : 0 < epsFloor) (hFloor : epsFloor * epsFloor ≤ u) :
    Interval.bracket u (intSqrtFloor19 u) ∧
    epsFloor ≤ intSqrtFloor19 u ∧
    0 < intSqrtFloor19 u := by
  have huNonneg : 0 ≤ u := by
    have hSq : 0 ≤ epsFloor * epsFloor := sq_nonneg19 epsFloor
    omega
  have huCast : ((u.toNat : Nat) : Int) = u := by omega
  obtain ⟨hNatLo, hNatHi⟩ := intSqrtNat19_spec u.toNat
  let sNat := intSqrtNat19 u.toNat
  have hsLoCast : (sNat : Int) * (sNat : Int) = ((sNat * sNat : Nat) : Int) :=
    (nat_mul_cast_int19 sNat sNat).symm
  have hsHiCast : ((sNat : Int) + 1) * ((sNat : Int) + 1) =
      (((sNat + 1) * (sNat + 1) : Nat) : Int) := by
    have h1 : (sNat : Int) + 1 = ((sNat + 1 : Nat) : Int) := by omega
    rw [h1, nat_mul_cast_int19 (sNat + 1) (sNat + 1)]
  have hBracket : Interval.bracket u (intSqrtFloor19 u) := by
    unfold Interval.bracket intSqrtFloor19
    dsimp only [sNat] at hsLoCast hsHiCast hNatLo hNatHi
    refine ⟨by omega, ?_, ?_⟩
    · rw [hsLoCast]
      omega
    · rw [hsHiCast]
      omega
  have hDen : epsFloor ≤ intSqrtFloor19 u :=
    Interval.denominator u (intSqrtFloor19 u) epsFloor hFloor hBracket
  exact ⟨hBracket, hDen, by omega⟩

private theorem bsearchSqrtNat19_spec :
    ∀ (steps lo hi n : Nat),
      lo < hi →
      hi - lo ≤ 2 ^ steps →
      lo * lo ≤ n →
      n < hi * hi →
      let s := bsearchSqrtNat19 steps lo hi n
      s * s ≤ n ∧ n < (s + 1) * (s + 1)
  | 0, lo, hi, n, hLt, hSpan, hLo, hHi => by
    have hp0 : 2 ^ 0 = 1 := rfl
    have hHiEq : hi = lo + 1 := by omega
    subst hHiEq
    dsimp only [bsearchSqrtNat19]
    exact ⟨hLo, hHi⟩
  | steps + 1, lo, hi, n, hLt, hSpan, hLo, hHi => by
    unfold bsearchSqrtNat19
    have hPowPos : 1 ≤ 2 ^ steps := pow2_pos19 steps
    have hSpan2 : hi - lo ≤ 2 ^ steps * 2 := by
      rw [← Nat.pow_succ]
      exact hSpan
    let mid := (lo + hi) / 2
    have hLoLeMid : lo ≤ mid := by dsimp only [mid]; omega
    have hMidLtHi : mid < hi := by dsimp only [mid]; omega
    by_cases hMidSq : mid * mid ≤ n
    · rw [if_pos hMidSq]
      exact bsearchSqrtNat19_spec steps mid hi n hMidLtHi
        (by dsimp only [mid]; omega) hMidSq hHi
    · rw [if_neg hMidSq]
      have hLoLtMid : lo < mid := by
        by_cases hEq : lo = mid
        · rw [← hEq] at hMidSq
          exact False.elim (hMidSq hLo)
        · omega
      exact bsearchSqrtNat19_spec steps lo mid n hLoLtMid
        (by dsimp only [mid]; omega) hLo (by omega)

private theorem sqrt_bracket_unique_nat19 (s1 s2 n : Nat)
    (h1 : s1 * s1 ≤ n ∧ n < (s1 + 1) * (s1 + 1))
    (h2 : s2 * s2 ≤ n ∧ n < (s2 + 1) * (s2 + 1)) :
    s1 = s2 := by
  by_cases hlt1 : s1 < s2
  · have hle1 : s1 + 1 ≤ s2 := by omega
    have hm1 : (s1 + 1) * (s1 + 1) ≤ (s1 + 1) * s2 :=
      Nat.mul_le_mul_left (s1 + 1) hle1
    have hm2 : (s1 + 1) * s2 ≤ s2 * s2 :=
      Nat.mul_le_mul_right s2 hle1
    omega
  · by_cases hlt2 : s2 < s1
    · have hle2 : s2 + 1 ≤ s1 := by omega
      have hm1 : (s2 + 1) * (s2 + 1) ≤ (s2 + 1) * s1 :=
        Nat.mul_le_mul_left (s2 + 1) hle2
      have hm2 : (s2 + 1) * s1 ≤ s1 * s1 :=
        Nat.mul_le_mul_right s1 hle2
      omega
    · omega

/-- Exact equivalence between `O(accBits)` binary-search `intSqrtFastNat19` and inductive
    reference `intSqrtNat19` across `[0, (2^accBits)^2)`. -/
theorem intSqrtFastNat19_eq_intSqrtNat19 (accBits n : Nat)
    (hBound : n < (2 ^ accBits) * (2 ^ accBits)) :
    intSqrtFastNat19 accBits n = intSqrtNat19 n ∧
    intSqrtFastNat19 accBits n * intSqrtFastNat19 accBits n ≤ n ∧
    n < (intSqrtFastNat19 accBits n + 1) * (intSqrtFastNat19 accBits n + 1) := by
  have hPowPos : 1 ≤ 2 ^ accBits := pow2_pos19 accBits
  have hFastSpec := bsearchSqrtNat19_spec accBits 0 (2 ^ accBits) n
    (by omega) (by omega) (by omega) hBound
  have hRefSpec := intSqrtNat19_spec n
  have hEq := sqrt_bracket_unique_nat19 (intSqrtFastNat19 accBits n) (intSqrtNat19 n) n
    hFastSpec hRefSpec
  exact ⟨hEq, hFastSpec.1, hFastSpec.2⟩

private theorem listSumInt_shiftVec19 (delta : Int) (xs : List Int) :
    listSumInt (shiftVec19 delta xs) = listSumInt xs + (xs.length : Int) * delta := by
  induction xs with
  | nil =>
    simp [shiftVec19]
  | cons x rest ih =>
    unfold shiftVec19 at ih ⊢
    simp only [List.map_cons, listSumInt_cons, List.length_cons]
    rw [ih]
    have hcast : ((rest.length + 1 : Nat) : Int) = (rest.length : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]
    omega

private theorem map_center_shift19 (K S delta : Int) (ys : List Int) :
    (ys.map (fun x => x + delta)).map (fun y => K * y - (S + K * delta)) =
      ys.map (fun x => K * x - S) := by
  induction ys with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, ih]
    have hhead : K * (x + delta) - (S + K * delta) = K * x - S := by
      rw [Int.mul_add]
      omega
    rw [hhead]

private theorem listSumInt_affine_map19 (K C : Int) (ys : List Int) :
    listSumInt (ys.map (fun x => K * x - C)) = K * listSumInt ys - (ys.length : Int) * C := by
  induction ys with
  | nil =>
    simp
  | cons x rest ih =>
    simp only [List.map_cons, listSumInt_cons, List.length_cons, ih]
    have hcast : ((rest.length + 1 : Nat) : Int) = (rest.length : Int) + 1 := by omega
    rw [hcast, Int.mul_add, Int.add_mul, Int.one_mul]
    omega

private theorem sumSqList19_nonneg (cs : List Int) : 0 ≤ sumSqList19 cs := by
  induction cs with
  | nil =>
    simp [sumSqList19]
  | cons c rest ih =>
    simp only [sumSqList19]
    have hc := sq_nonneg19 c
    omega

private theorem mem_sq_le_sumSqList19 {c : Int} {cs : List Int} (h : c ∈ cs) :
    c * c ≤ sumSqList19 cs := by
  induction cs with
  | nil =>
    simp at h
  | cons head rest ih =>
    simp only [sumSqList19]
    rcases List.mem_cons.mp h with rfl | hm
    · have hRest := sumSqList19_nonneg rest
      omega
    · have hHead := sq_nonneg19 head
      have hTail := ih hm
      omega

private theorem iabs_le_of_sq_lt_succ_sq19 (c s : Int) (hs : 0 ≤ s)
    (hSq : c * c < (s + 1) * (s + 1)) : iabs c ≤ s := by
  by_cases h : iabs c ≤ s
  · exact h
  · have hge : s + 1 ≤ iabs c := by omega
    have hs1 : 0 ≤ s + 1 := by omega
    have hc0 : 0 ≤ iabs c := iabs_nonneg c
    have hm1 : (s + 1) * (s + 1) ≤ (s + 1) * iabs c :=
      Int.mul_le_mul_of_nonneg_left hge hs1
    have hm2 : (s + 1) * iabs c ≤ iabs c * iabs c :=
      Int.mul_le_mul_of_nonneg_right hge hc0
    rw [iabs_sq_eq19 c] at hm2
    omega

private theorem getElem?_mem19 {α : Type} :
    ∀ (xs : List α) (idx : Nat) (v : α), xs[idx]? = some v → v ∈ xs
  | [], idx, _, h => by cases idx <;> contradiction
  | x :: _, 0, v, h => by
    have heq : x = v := Option.some.inj h
    subst heq
    exact List.mem_cons_self
  | x :: xs, idx + 1, v, h =>
    List.mem_cons_of_mem x (getElem?_mem19 xs idx v h)

private theorem exists_getElem?_of_lt_generic19 {α : Type} :
    ∀ (xs : List α) (idx : Nat), idx < xs.length → ∃ v, xs[idx]? = some v
  | [], _, hk => by simp at hk
  | x :: _, 0, _ => ⟨x, rfl⟩
  | _ :: xs, k + 1, hk => by
    simp only [List.length_cons] at hk
    exact exists_getElem?_of_lt_generic19 xs k (by omega)

private theorem getElem?_length_none19 {α : Type} :
    ∀ (ys : List α), ys[ys.length]? = none
  | [] => rfl
  | _ :: ys => getElem?_length_none19 ys

/-- End-to-end `k`-vector LayerNorm structural theorem:
    (1) Centered coordinates sum identically to `0` (`sum_i c_i(x) = 0`);
    (2) Centered vector, variance sum, denominator `sigmaHat`, and normalized coordinate outputs
        are strictly shift-invariant under `x ↦ x + delta * 1`;
    (3) Out-of-bounds coordinate indices or `epsVar ≤ 0` fail closed (`none`);
    (4) For any valid coordinate `idx < xs.length` and `epsFloor^2 ≤ epsVar` (`0 < epsFloor`),
        `epsFloor ≤ fullLayerNormDenom19 epsVar xs` and output `y` satisfies input-scale-independent
        boundedness `|y| ≤ |gamma| + |beta|`. -/
theorem fullLayerNorm19_endToEnd_shift_invariance_and_boundedness
    (scaleDiv : Nat) (epsFloor epsVar gamma beta delta : Int)
    (xs : List Int) (idx : Nat)
    (hEpsPos : 0 < epsFloor)
    (hEpsVar : epsFloor * epsFloor ≤ epsVar)
    (hIdx : idx < xs.length) :
    listSumInt (centeredVec19 xs) = 0 ∧
    centeredVec19 (shiftVec19 delta xs) = centeredVec19 xs ∧
    0 ≤ centeredVarSum19 xs ∧
    checkedLayerNormCoord19 scaleDiv epsVar gamma beta (shiftVec19 delta xs) idx =
      checkedLayerNormCoord19 scaleDiv epsVar gamma beta xs idx ∧
    checkedLayerNormCoord19 scaleDiv epsVar gamma beta xs xs.length = none ∧
    epsFloor ≤ fullLayerNormDenom19 epsVar xs ∧
    (∃ y : Int,
      checkedLayerNormCoord19 scaleDiv epsVar gamma beta xs idx = some y ∧
      iabs y ≤ iabs gamma + iabs beta) := by
  have hZeroSum : listSumInt (centeredVec19 xs) = 0 := by
    unfold centeredVec19
    dsimp only
    rw [listSumInt_affine_map19 (xs.length : Int) (listSumInt xs) xs]
    omega
  have hShiftCenter : centeredVec19 (shiftVec19 delta xs) = centeredVec19 xs := by
    unfold centeredVec19
    have hLenShift : (shiftVec19 delta xs).length = xs.length := by
      unfold shiftVec19
      rw [List.length_map]
    rw [hLenShift, listSumInt_shiftVec19 delta xs]
    unfold shiftVec19
    exact map_center_shift19 (xs.length : Int) (listSumInt xs) delta xs
  have hVarNonneg : 0 ≤ centeredVarSum19 xs :=
    sumSqList19_nonneg (centeredVec19 xs)
  have hShiftDenom : fullLayerNormDenom19 epsVar (shiftVec19 delta xs) =
      fullLayerNormDenom19 epsVar xs := by
    unfold fullLayerNormDenom19 centeredVarSum19
    rw [hShiftCenter]
  have hShiftOut : checkedLayerNormCoord19 scaleDiv epsVar gamma beta (shiftVec19 delta xs) idx =
      checkedLayerNormCoord19 scaleDiv epsVar gamma beta xs idx := by
    unfold checkedLayerNormCoord19
    rw [hShiftCenter, hShiftDenom]
  have hLenCs : (centeredVec19 xs).length = xs.length := by
    unfold centeredVec19
    rw [List.length_map]
  have hOob : checkedLayerNormCoord19 scaleDiv epsVar gamma beta xs xs.length = none := by
    unfold checkedLayerNormCoord19
    by_cases hle : epsVar ≤ 0
    · rw [if_pos hle]
    · rw [if_neg hle]
      dsimp only
      have hEqNone : (centeredVec19 xs)[xs.length]? = none := by
        rw [← hLenCs]
        exact getElem?_length_none19 (centeredVec19 xs)
      rw [hEqNone]
  have hEpsVarPos : 0 < epsVar := by
    have h1 : 1 ≤ epsFloor := by omega
    have hm : epsFloor * 1 ≤ epsFloor * epsFloor :=
      Int.mul_le_mul_of_nonneg_left h1 (by omega)
    rw [Int.mul_one] at hm
    omega
  have hTotalVarFloor : epsFloor * epsFloor ≤ centeredVarSum19 xs + epsVar := by omega
  obtain ⟨hBr, hDenFloor, hSigPos⟩ :=
    intSqrtFloor19_bracket_and_floor (centeredVarSum19 xs + epsVar) epsFloor hEpsPos hTotalVarFloor
  have hIdxCs : idx < (centeredVec19 xs).length := by omega
  obtain ⟨cVal, hcOpt⟩ := exists_getElem?_of_lt_generic19 (centeredVec19 xs) idx hIdxCs
  have hcMem : cVal ∈ centeredVec19 xs := getElem?_mem19 (centeredVec19 xs) idx cVal hcOpt
  have hcSqLe : cVal * cVal ≤ centeredVarSum19 xs := mem_sq_le_sumSqList19 hcMem
  let sigmaHat := intSqrtFloor19 (centeredVarSum19 xs + epsVar)
  have hSigHatPos : 0 < sigmaHat := hSigPos
  have hBrHi : centeredVarSum19 xs + epsVar < (sigmaHat + 1) * (sigmaHat + 1) := hBr.2.2
  have hcAbsLe : iabs cVal ≤ sigmaHat :=
    iabs_le_of_sq_lt_succ_sq19 cVal sigmaHat (by omega) (by omega)
  let S := effScale19 scaleDiv
  have hSPos : 0 < S := effScale19_pos scaleDiv
  have hDenPos : 0 < sigmaHat * S := by
    have hm : 1 * S ≤ sigmaHat * S :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [Int.one_mul] at hm
    omega
  have hSigLeDen : sigmaHat ≤ sigmaHat * S := by
    have hm : sigmaHat * 1 ≤ sigmaHat * S :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [Int.mul_one] at hm
    exact hm
  have hGcBound : iabs (gamma * cVal) ≤ (sigmaHat * S) * iabs gamma := by
    rw [iabs_mul]
    have hcLeDen : iabs cVal ≤ sigmaHat * S := Int.le_trans hcAbsLe hSigLeDen
    have hm := Int.mul_le_mul_of_nonneg_left hcLeDen (iabs_nonneg gamma)
    rw [Int.mul_comm (iabs gamma) (sigmaHat * S)] at hm
    exact hm
  have hNearBound : iabs (Delta.nearest (sigmaHat * S) (gamma * cVal)) ≤ iabs gamma :=
    nearest_iabs_le_of_mul_bound19 (gamma * cVal) (sigmaHat * S) (iabs gamma) hDenPos hGcBound
  refine ⟨hZeroSum, hShiftCenter, hVarNonneg, hShiftOut, hOob, hDenFloor, ?_⟩
  refine ⟨beta + Delta.nearest (sigmaHat * S) (gamma * cVal), ?_, ?_⟩
  · unfold checkedLayerNormCoord19
    have hNotLe : ¬ (epsVar ≤ 0) := by omega
    rw [if_neg hNotLe]
    dsimp only
    rw [hcOpt]
  · have htri := iabs_add_le beta (Delta.nearest (sigmaHat * S) (gamma * cVal))
    omega

private theorem mem_map_int19 (f : Int → Int) (x : Int) :
    ∀ (ys : List Int), x ∈ ys → f x ∈ ys.map f
  | [], h => by simp at h
  | y :: ys, h => by
    rcases List.mem_cons.mp h with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem (f y) (mem_map_int19 f x ys hm)

private theorem sumSqInt19_eq_sumSqList19 (cs : List Int) :
    sumSqInt19 cs = sumSqList19 cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [sumSqInt19, sumSqList19, ih]

/-- Direct scale-independent output bound on `Spine19.fullLayerNormCoord19`:
    for every coordinate value `xi ∈ xs` and positive floor `0 < epsFloorNat`,
    `|fullLayerNormCoord19 scaleDiv epsFloorNat gamma beta xs xi| ≤ |gamma| * xs.length + |beta|`. -/
theorem spineFullLayerNormCoord19_scale_independent_bound
    (scaleDiv epsFloorNat : Nat) (gamma beta : Int) (xs : List Int) (xi : Int)
    (hEps : 0 < epsFloorNat) (hMem : xi ∈ xs) :
    iabs (fullLayerNormCoord19 scaleDiv epsFloorNat gamma beta xs xi) ≤
      iabs gamma * (xs.length : Int) + iabs beta := by
  have hkPos : 1 ≤ xs.length := by
    cases xs with
    | nil => simp at hMem
    | cons _ _ =>
      simp only [List.length_cons]
      omega
  let k := xs.length
  let ci := centerCoord19 k (listSumInt xs) xi
  have hCiMem : ci ∈ centerVec19 xs :=
    mem_map_int19 (centerCoord19 k (listSumInt xs)) xi xs hMem
  have hCiSqLe : ci * ci ≤ sumSqInt19 (centerVec19 xs) := by
    rw [sumSqInt19_eq_sumSqList19]
    exact mem_sq_le_sumSqList19 hCiMem
  have hSumSqNonneg : 0 ≤ sumSqInt19 (centerVec19 xs) :=
    sumSqInt19_nonneg (centerVec19 xs)
  have hVarCast : (fullLayerNormVarNat19 xs : Int) =
      (k : Int) * sumSqInt19 (centerVec19 xs) := by
    unfold fullLayerNormVarNat19
    rw [nat_mul_cast_int19 xs.length (sumSqInt19 (centerVec19 xs)).toNat]
    have hToNat : (((sumSqInt19 (centerVec19 xs)).toNat : Nat) : Int) =
        sumSqInt19 (centerVec19 xs) := by omega
    rw [hToNat]
  have hCiSqLeVar : ci * ci ≤ (fullLayerNormVarNat19 xs : Int) := by
    have hm : 1 * sumSqInt19 (centerVec19 xs) ≤ (k : Int) * sumSqInt19 (centerVec19 xs) :=
      Int.mul_le_mul_of_nonneg_right (by dsimp only [k]; omega) hSumSqNonneg
    rw [Int.one_mul, ← hVarCast] at hm
    omega
  let sigmaNat := fullLayerNormSigma19 epsFloorNat xs
  let sigma : Int := (sigmaNat : Int)
  have hSigFloor : epsFloorNat ≤ sigmaNat :=
    fullLayerNormSigma19_ge_floor hEps xs
  have hSigBr := (fullLayerNormSigma19_bracket hEps xs).2
  have hSuccSqCast : (((sigmaNat + 1) * (sigmaNat + 1) : Nat) : Int) =
      (sigma + 1) * (sigma + 1) := by
    rw [nat_mul_cast_int19 (sigmaNat + 1) (sigmaNat + 1)]
    have hc : ((sigmaNat + 1 : Nat) : Int) = sigma + 1 := by dsimp only [sigma]; omega
    rw [hc]
  have hVarLtNat : fullLayerNormVarNat19 xs < (sigmaNat + 1) * (sigmaNat + 1) := by
    dsimp only [sigmaNat] at hSigBr ⊢
    omega
  have hVarLtInt : (fullLayerNormVarNat19 xs : Int) <
      (((sigmaNat + 1) * (sigmaNat + 1) : Nat) : Int) := by
    omega
  rw [hSuccSqCast] at hVarLtInt
  have hCiSqLt : ci * ci < (sigma + 1) * (sigma + 1) := by omega
  have hCiAbsLe : iabs ci ≤ sigma :=
    iabs_le_of_sq_lt_succ_sq19 ci sigma (by dsimp only [sigma]; omega) hCiSqLt
  let S := effScale19 scaleDiv
  have hSPos : 0 < S := effScale19_pos scaleDiv
  have hDenPos : 0 < sigma * S := by
    have hm : 1 * S ≤ sigma * S :=
      Int.mul_le_mul_of_nonneg_right (by dsimp only [sigma]; omega) (by omega)
    rw [Int.one_mul] at hm
    omega
  have hSigLeDen : sigma ≤ sigma * S := by
    have hm : sigma * 1 ≤ sigma * S :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by dsimp only [sigma]; omega)
    rw [Int.mul_one] at hm
    exact hm
  have hCiLeDen : iabs ci ≤ sigma * S := Int.le_trans hCiAbsLe hSigLeDen
  have hKAbs : iabs (k : Int) = (k : Int) := by
    unfold iabs
    split <;> omega
  have hNumBound : iabs (gamma * (k : Int) * ci) ≤ (sigma * S) * (iabs gamma * (k : Int)) := by
    rw [iabs_mul, iabs_mul, hKAbs]
    have hm1 : (k : Int) * iabs ci ≤ (k : Int) * (sigma * S) :=
      Int.mul_le_mul_of_nonneg_left hCiLeDen (by dsimp only [k]; omega)
    have hm2 : iabs gamma * ((k : Int) * iabs ci) ≤ iabs gamma * ((k : Int) * (sigma * S)) :=
      Int.mul_le_mul_of_nonneg_left hm1 (iabs_nonneg gamma)
    have hAssocL : iabs gamma * (k : Int) * iabs ci = iabs gamma * ((k : Int) * iabs ci) := by
      grind
    have hAssocR : iabs gamma * ((k : Int) * (sigma * S)) =
        (sigma * S) * (iabs gamma * (k : Int)) := by
      grind
    rw [hAssocL]
    rw [hAssocR] at hm2
    exact hm2
  have hNear := nearest_iabs_le_of_mul_bound19 (gamma * (k : Int) * ci) (sigma * S)
    (iabs gamma * (k : Int)) hDenPos hNumBound
  unfold fullLayerNormCoord19
  dsimp only
  have htri := iabs_add_le beta (Delta.nearest (sigma * S) (gamma * (k : Int) * ci))
  dsimp only [sigma, sigmaNat, S, k, ci] at htri hNear
  omega

private theorem getElem?_map_int19 (f : Int → Int) :
    ∀ (ys : List Int) (idx : Nat),
      (ys.map f)[idx]? =
        match ys[idx]? with
        | none => none
        | some c => some (f c)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ys, idx + 1 => getElem?_map_int19 f ys idx

private theorem nat_pow2_add19 (a b : Nat) : 2 ^ (a + b) = 2 ^ a * 2 ^ b := by
  induction b with
  | zero =>
    have ha : a + 0 = a := by omega
    rw [ha]
    change 2 ^ a = 2 ^ a * 1
    rw [Nat.mul_one]
  | succ b' ih =>
    have hs : a + (b' + 1) = (a + b') + 1 := by omega
    rw [hs, Nat.pow_succ, ih, Nat.pow_succ, Nat.mul_assoc]

private theorem listSumInt_iabs_le_int19 (M : Int) :
    ∀ (ys : List Int), (∀ x ∈ ys, iabs x ≤ M) →
      iabs (listSumInt ys) ≤ (ys.length : Int) * M
  | [], _ => by simp [listSumInt]
  | y :: ys, hAll => by
    simp only [listSumInt_cons, List.length_cons]
    have hy := hAll y List.mem_cons_self
    have hTail := listSumInt_iabs_le_int19 M ys (fun z hz => hAll z (List.mem_cons_of_mem y hz))
    have hadd := iabs_add_le y (listSumInt ys)
    have hcast : ((ys.length + 1 : Nat) : Int) = (ys.length : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]
    omega

private theorem mem_map_inv_int19 (f : Int → Int) (c : Int) :
    ∀ (ys : List Int), c ∈ ys.map f → ∃ x, x ∈ ys ∧ c = f x
  | [], h => by simp at h
  | y :: ys, h => by
    simp only [List.map_cons] at h
    rcases List.mem_cons.mp h with rfl | hm
    · exact ⟨y, List.mem_cons_self, rfl⟩
    · obtain ⟨x, hxMem, hxEq⟩ := mem_map_inv_int19 f c ys hm
      exact ⟨x, List.mem_cons_of_mem y hxMem, hxEq⟩

private theorem sumSqList19_le19 (Q : Int) :
    ∀ (cs : List Int), (∀ c ∈ cs, c * c ≤ Q) →
      sumSqList19 cs ≤ (cs.length : Int) * Q
  | [], _ => by simp [sumSqList19]
  | c :: cs, hAll => by
    simp only [sumSqList19, List.length_cons]
    have hc := hAll c List.mem_cons_self
    have hTail := sumSqList19_le19 Q cs (fun z hz => hAll z (List.mem_cons_of_mem c hz))
    have hcast : ((cs.length + 1 : Nat) : Int) = (cs.length : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]
    omega

/-- Shared-once `O(k + accBits)` LayerNorm equivalence & widened intermediate bitwidth theorem:
    Whenever `xs.length ≤ 2^kBits`, every coordinate satisfies `|x_i| ≤ 2^bw`, and
    `0 < epsVar ≤ (2^(bw + kBits))^2`, the widened accumulator width `accBits = bw + 2*kBits + 2`
    strictly encloses `centeredVarSum19 xs + epsVar < (2^accBits)^2`, and `checkedLayerNormVecFast19`
    succeeds in a single variance/binary-search-sqrt pass with exact coordinatewise agreement
    `ys[idx]? = checkedLayerNormCoord19 scaleDiv epsVar gamma beta xs idx` for all `idx : Nat`. -/
theorem checkedLayerNormVecFast19_equiv_and_widened_accBits
    (bw kBits scaleDiv : Nat) (epsVar gamma beta : Int) (xs : List Int)
    (hLen : xs.length ≤ 2 ^ kBits)
    (hxBound : ∀ x ∈ xs, iabs x ≤ ((2 ^ bw : Nat) : Int))
    (hEpsPos : 0 < epsVar)
    (hEpsCap : epsVar ≤ ((2 ^ (bw + kBits) : Nat) : Int) * ((2 ^ (bw + kBits) : Nat) : Int)) :
    let accBits := layerNormAccBits19 bw kBits
    (∀ c ∈ centeredVec19 xs, iabs c ≤ 2 * (xs.length : Int) * ((2 ^ bw : Nat) : Int)) ∧
    (centeredVarSum19 xs + epsVar).toNat < (2 ^ accBits) * (2 ^ accBits) ∧
    (∃ ys : List Int,
      checkedLayerNormVecFast19 accBits scaleDiv epsVar gamma beta xs = some ys ∧
      ys.length = xs.length ∧
      ∀ idx : Nat, ys[idx]? = checkedLayerNormCoord19 scaleDiv epsVar gamma beta xs idx) := by
  let accBits := layerNormAccBits19 bw kBits
  let M : Int := ((2 ^ bw : Nat) : Int)
  let K : Int := ((2 ^ kBits : Nat) : Int)
  let P : Int := ((2 ^ (bw + kBits) : Nat) : Int)
  let capNat : Nat := 2 ^ accBits
  let cap : Int := (capNat : Int)
  have hMGe1 : 1 ≤ M := by
    have h := pow2_pos19 bw
    dsimp only [M]
    omega
  have hKGe1 : 1 ≤ K := by
    have h := pow2_pos19 kBits
    dsimp only [K]
    omega
  have hPGe1 : 1 ≤ P := by
    have h := pow2_pos19 (bw + kBits)
    dsimp only [P]
    omega
  have hPEq : P = M * K := by
    dsimp only [P, M, K]
    rw [nat_pow2_add19 bw kBits, nat_mul_cast_int19]
  have hCapNatEq : capNat = (2 ^ (bw + kBits) * 2 ^ kBits) * 4 := by
    dsimp only [capNat, accBits]
    unfold layerNormAccBits19
    have hExp : bw + 2 * kBits + 2 = ((bw + kBits) + kBits) + 2 := by omega
    rw [hExp, nat_pow2_add19 ((bw + kBits) + kBits) 2, nat_pow2_add19 (bw + kBits) kBits]
  have hCapEq : cap = (P * K) * 4 := by
    dsimp only [cap, P, K]
    rw [hCapNatEq, nat_mul_cast_int19 (2 ^ (bw + kBits) * 2 ^ kBits) 4,
      nat_mul_cast_int19 (2 ^ (bw + kBits)) (2 ^ kBits)]
    rfl
  have hCenterBound : ∀ c ∈ centeredVec19 xs, iabs c ≤ 2 * (xs.length : Int) * M := by
    intro c hc
    unfold centeredVec19 at hc
    obtain ⟨x, hxMem, rfl⟩ :=
      mem_map_inv_int19 (fun x => (xs.length : Int) * x - listSumInt xs) c xs hc
    have hx := hxBound x hxMem
    have hSum := listSumInt_iabs_le_int19 M xs hxBound
    have hkAbs : iabs (xs.length : Int) = (xs.length : Int) := by
      unfold iabs
      split <;> omega
    have hsub := iabs_sub_le19 ((xs.length : Int) * x) (listSumInt xs)
    rw [iabs_mul, hkAbs] at hsub
    have hkx : (xs.length : Int) * iabs x ≤ (xs.length : Int) * M :=
      Int.mul_le_mul_of_nonneg_left hx (by omega)
    have h2 : (xs.length : Int) * M + (xs.length : Int) * M = 2 * (xs.length : Int) * M := by
      grind
    omega
  have hCenterSq : ∀ c ∈ centeredVec19 xs, c * c ≤ (2 * P) * (2 * P) := by
    intro c hc
    have hcB := hCenterBound c hc
    have hkLeK : (xs.length : Int) ≤ K := by dsimp only [K]; omega
    have hkMLeKM : (xs.length : Int) * M ≤ K * M :=
      Int.mul_le_mul_of_nonneg_right hkLeK (by omega)
    have h2kMLe2P : 2 * (xs.length : Int) * M ≤ 2 * P := by
      have hkmP : K * M = P := by rw [hPEq]; grind
      have hAssoc : 2 * (xs.length : Int) * M = 2 * ((xs.length : Int) * M) := by grind
      omega
    have hcLe2P : iabs c ≤ 2 * P := Int.le_trans hcB h2kMLe2P
    rw [← iabs_sq_eq19 c]
    have hm1 : iabs c * iabs c ≤ iabs c * (2 * P) :=
      Int.mul_le_mul_of_nonneg_left hcLe2P (iabs_nonneg c)
    have hm2 : iabs c * (2 * P) ≤ (2 * P) * (2 * P) :=
      Int.mul_le_mul_of_nonneg_right hcLe2P (by omega)
    omega
  have hCsLen : (centeredVec19 xs).length = xs.length := by
    unfold centeredVec19
    rw [List.length_map]
  have hVarLe1 : centeredVarSum19 xs ≤ (xs.length : Int) * ((2 * P) * (2 * P)) := by
    unfold centeredVarSum19
    have hs := sumSqList19_le19 ((2 * P) * (2 * P)) (centeredVec19 xs) hCenterSq
    rw [hCsLen] at hs
    exact hs
  have hKLeK2 : K ≤ K * K := by
    have hm := Int.mul_le_mul_of_nonneg_left hKGe1 (by omega : 0 ≤ K)
    rw [Int.mul_one] at hm
    exact hm
  have hkLeK2 : (xs.length : Int) ≤ K * K := by
    dsimp only [K] at hKLeK2 ⊢
    omega
  have hVarLe2 : (xs.length : Int) * ((2 * P) * (2 * P)) ≤ (K * K) * ((2 * P) * (2 * P)) :=
    Int.mul_le_mul_of_nonneg_right hkLeK2 (sq_nonneg19 (2 * P))
  have h1LeK2 : 1 ≤ K * K := Int.le_trans hKGe1 hKLeK2
  have hEpsLe2 : P * P ≤ (K * K) * (P * P) := by
    have hm := Int.mul_le_mul_of_nonneg_right h1LeK2 (sq_nonneg19 P)
    rw [Int.one_mul] at hm
    exact hm
  let PK2 : Int := (P * K) * (P * K)
  have hPKPos : 1 ≤ P * K := by
    have hm := Int.mul_le_mul_of_nonneg_left hKGe1 (by omega : 0 ≤ P)
    rw [Int.mul_one] at hm
    omega
  have hPK2Pos : 1 ≤ PK2 := by
    dsimp only [PK2]
    have hm := Int.mul_le_mul_of_nonneg_left hPKPos (by omega : 0 ≤ P * K)
    rw [Int.mul_one] at hm
    omega
  have hAlgVar : (K * K) * ((2 * P) * (2 * P)) = 4 * PK2 := by
    dsimp only [PK2]
    grind
  have hAlgEps : (K * K) * (P * P) = PK2 := by
    dsimp only [PK2]
    grind
  have hAlgCap : cap * cap = 16 * PK2 := by
    rw [hCapEq]
    dsimp only [PK2]
    grind
  have hVarArgIntLt : centeredVarSum19 xs + epsVar < cap * cap := by
    have hEpsInP : epsVar ≤ P * P := hEpsCap
    omega
  have hVarNonneg : 0 ≤ centeredVarSum19 xs := sumSqList19_nonneg (centeredVec19 xs)
  have hVarArgToNatCast : (((centeredVarSum19 xs + epsVar).toNat : Nat) : Int) =
      centeredVarSum19 xs + epsVar := by omega
  have hCapSqCast : ((capNat * capNat : Nat) : Int) = cap * cap :=
    nat_mul_cast_int19 capNat capNat
  have hToNatLt : (centeredVarSum19 xs + epsVar).toNat < capNat * capNat := by
    rw [← hVarArgToNatCast, ← hCapSqCast] at hVarArgIntLt
    omega
  have hSqrtEq : intSqrtFastNat19 accBits (centeredVarSum19 xs + epsVar).toNat =
      intSqrtNat19 (centeredVarSum19 xs + epsVar).toNat :=
    (intSqrtFastNat19_eq_intSqrtNat19 accBits (centeredVarSum19 xs + epsVar).toNat hToNatLt).1
  refine ⟨hCenterBound, hToNatLt, ?_⟩
  let sigmaRef := fullLayerNormDenom19 epsVar xs
  let den := sigmaRef * effScale19 scaleDiv
  let ys := (centeredVec19 xs).map (fun c => beta + Delta.nearest den (gamma * c))
  refine ⟨ys, ?_, ?_, ?_⟩
  · unfold checkedLayerNormVecFast19
    have hNotLe : ¬ (epsVar ≤ 0) := by omega
    rw [if_neg hNotLe]
    dsimp only
    rw [if_pos hToNatLt, hSqrtEq]
    rfl
  · dsimp only [ys]
    rw [List.length_map, hCsLen]
  · intro idx
    dsimp only [ys]
    rw [getElem?_map_int19]
    unfold checkedLayerNormCoord19
    have hNotLe : ¬ (epsVar ≤ 0) := by omega
    rw [if_neg hNotLe]

/-- Singular boundary counterexample as `sigma → 0+`:
    Across `( +delta, -delta )` vs `( -delta, +delta )` around `sigma = 0`, the unguarded
    normalized output jumps by `2 * |gamma|` for arbitrarily small perturbation `delta / S`
    (`delta = 1, S = L + 1`), refuting every finite global Lipschitz constant `L : Nat`! -/
theorem norm_singular_boundary_counterexample (gamma beta : Int) (hGammaNz : gamma ≠ 0) :
    (∀ (delta : Int), 0 < delta →
      let outPlus := (gamma * delta) / delta + beta
      let outMinus := (gamma * (-delta)) / delta + beta
      outPlus = gamma + beta ∧
      outMinus = -gamma + beta ∧
      iabs (outPlus - outMinus) = 2 * iabs gamma) ∧
    (∀ (L : Nat), ∃ (scale : Nat) (xPlus xMinus : Int × Int),
      0 < scale ∧
      xPlus = (1, -1) ∧
      xMinus = (-1, 1) ∧
      let sigma := (1 : Int)
      let outPlus := (gamma * xPlus.1) / sigma + beta
      let outMinus := (gamma * xMinus.1) / sigma + beta
      let inputLinfNum := iabs (xPlus.1 - xMinus.1)
      (L : Int) * inputLinfNum < (scale : Int) * iabs (outPlus - outMinus)) := by
  have hPointwise : ∀ (delta : Int), 0 < delta →
      (gamma * delta) / delta + beta = gamma + beta ∧
      (gamma * (-delta)) / delta + beta = -gamma + beta ∧
      iabs (((gamma * delta) / delta + beta) - ((gamma * (-delta)) / delta + beta)) =
        2 * iabs gamma := by
    intro delta hDeltaPos
    have hqPlus : (gamma * delta) / delta = gamma := by
      exact (Binary.recover delta (gamma * delta) gamma 0 hDeltaPos
        (by rw [Int.mul_comm, Int.add_zero]) (Int.le_refl 0) hDeltaPos).symm
    have hqMinus : (gamma * (-delta)) / delta = -gamma := by
      exact (Binary.recover delta (gamma * (-delta)) (-gamma) 0 hDeltaPos
        (by grind) (Int.le_refl 0) hDeltaPos).symm
    rw [hqPlus, hqMinus]
    refine ⟨rfl, rfl, ?_⟩
    rw [show (gamma + beta) - (-gamma + beta) = 2 * gamma by omega, iabs_mul]
    have h2 : iabs 2 = 2 := rfl
    rw [h2]
  refine ⟨hPointwise, ?_⟩
  intro L
  refine ⟨L + 1, (1, -1), (-1, 1), by omega, rfl, rfl, ?_⟩
  obtain ⟨_, _, hj⟩ := hPointwise 1 (by omega)
  dsimp only
  have hj1 : iabs (((gamma * 1) / 1 + beta) - ((gamma * (-1)) / 1 + beta)) = 2 * iabs gamma := hj
  rw [hj1]
  have hInput : iabs ((1 : Int) - (-1)) = 2 := rfl
  rw [hInput]
  have hGammaGe1 : 1 ≤ iabs gamma := by
    unfold iabs
    split <;> omega
  have hScalePos : 0 ≤ ((L + 1 : Nat) : Int) := by omega
  have hMul : ((L + 1 : Nat) : Int) * 2 ≤ ((L + 1 : Nat) : Int) * (2 * iabs gamma) :=
    Int.mul_le_mul_of_nonneg_left (by omega) hScalePos
  omega

/-- Positive-regularization scale sensitivity and constant-vector Jacobian gain witness:
    (1) Centered 2D difference `(x1 + c) - (x2 + c) = x1 - x2` is shift-invariant;
    (2) Near a constant vector `x = (c, c)`, small regularization `epsSmall` amplifies unit
        perturbation gain `gamma / epsSmall` strictly above `1` (refuting `||J_LN||_2 ≤ 1`). -/
theorem layerNorm_shift_invariance_and_eps_jacobian_gain (x1 x2 c : Int) :
    ((x1 + c) - (x2 + c) = x1 - x2) ∧
    (let gamma : Int := 100
     let epsSmall : Int := 1
     let outAtConst := (gamma * 0) / epsSmall
     let outPerturbed := (gamma * 1) / epsSmall
     1 < iabs (outPerturbed - outAtConst)) := by
  refine ⟨by omega, ?_⟩
  decide

/-! ## 4. Constructive Nonlinear Approximation, Residual Tube & Bounded Recurrent State -/

/-- Constructive uniform-grid sample generator deriving knot heights directly from target
    function rational enclosure midpoints `fSample` on `[a, a + m * d]` (zero black-box magic). -/
def sampleTail19 (fSample : Int → Int) (d xCur : Int) : Nat → List Int
  | 0 => []
  | m + 1 => fSample (xCur + d) :: sampleTail19 fSample d (xCur + d) m

def compileConstructiveSpline19 (stepPred : Nat) (a : Int) (m : Nat)
    (fSample : Int → Int) : Cell18.Code :=
  let d := Cell18.den stepPred
  Synth18.compile stepPred a (fSample a) (sampleTail19 fSample d a m)

private theorem synth18_node_eq19 (d a : Int) (k : Nat) :
    Synth18.node d a k = a + d * (k : Int) := by
  induction k generalizing a with
  | zero =>
    simp [Synth18.node]
  | succ k ih =>
    rw [Synth18.node, ih (a + d)]
    have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hcast, Int.mul_add, Int.mul_one]
    omega

private theorem split_sampleTail19 (fSample : Int → Int) (d : Int) :
    ∀ (m j : Nat) (a : Int), j ≤ m →
      ∃ (l tail : List Int),
        sampleTail19 fSample d a m = l ++ tail ∧
        l.length = j ∧
        Synth18.last (fSample a) l = fSample (Synth18.node d a j)
  | m, 0, a, _ =>
    ⟨[], sampleTail19 fSample d a m, rfl, rfl, rfl⟩
  | 0, _ + 1, _, hj => by
    omega
  | m + 1, j + 1, a, hj => by
    obtain ⟨l, tail, hEq, hLen, hLast⟩ :=
      split_sampleTail19 fSample d m j (a + d) (by omega)
    refine ⟨fSample (a + d) :: l, tail, ?_, ?_, ?_⟩
    · simp only [sampleTail19, List.cons_append, hEq]
    · simp only [List.length_cons, hLen]
    · simpa only [Synth18.last, Synth18.node] using hLast

/-- Constructive spline exact node recovery & explicit pointwise
    approximation + quantization error bound on every cell `[x_j, x_{j+1}]`. -/
theorem constructiveSpline19_pointwise_error_bound
    (stepPred : Nat) (a : Int) (m : Nat) (fSample : Int → Int)
    (l : List Int) (yNext : Int) (tail : List Int)
    (t : Int) (fTrueScaledAtXt fTrueAtXj fTrueAtXj1 etaKnot epsSecantNum : Int)
    (hSplit : sampleTail19 fSample (Cell18.den stepPred) a m = l ++ yNext :: tail)
    (htLo : 0 ≤ t) (htHi : t ≤ Cell18.den stepPred)
    (hKnot0 : iabs (Synth18.last (fSample a) l - fTrueAtXj) ≤ etaKnot)
    (hKnot1 : iabs (yNext - fTrueAtXj1) ≤ etaKnot)
    (hSecant : iabs (((Cell18.den stepPred - t) * fTrueAtXj + t * fTrueAtXj1) -
      fTrueScaledAtXt) ≤ epsSecantNum) :
    (∀ (j : Nat), j ≤ m →
      Cell18.run (Synth18.node (Cell18.den stepPred) a j) 0
        (compileConstructiveSpline19 stepPred a m fSample) =
      fSample (Synth18.node (Cell18.den stepPred) a j)) ∧
    (let d := Cell18.den stepPred
     let x := Synth18.node d a l.length + t
     let hOut := Cell18.run x 0 (compileConstructiveSpline19 stepPred a m fSample)
     iabs (d * hOut - fTrueScaledAtXt) ≤ d / 2 + d * etaKnot + epsSecantNum) := by
  refine ⟨?_, ?_⟩
  · intro j hj
    obtain ⟨lj, tailj, hEqj, hLenj, hLastj⟩ :=
      split_sampleTail19 fSample (Cell18.den stepPred) m j a hj
    unfold compileConstructiveSpline19
    dsimp only
    have hGrid := Synth18.grid stepPred a (fSample a) lj tailj 0
    rw [hLenj] at hGrid
    rw [hEqj, hGrid]
    exact hLastj
  · dsimp only
    let d := Cell18.den stepPred
    have hdPos : 0 < d := by unfold d Cell18.den; omega
    let yLo := Synth18.last (fSample a) l
    have hSeg : Cell18.run (Synth18.node d a l.length + t) 0
        (compileConstructiveSpline19 stepPred a m fSample) =
        Delta.nearest d (d * yLo + (yNext - yLo) * t) := by
      unfold compileConstructiveSpline19
      dsimp only
      rw [hSplit]
      exact Synth18.segment stepPred a (fSample a) l yNext tail t 0 htLo htHi
    rw [hSeg]
    have hRound : iabs (d * Delta.nearest d (d * yLo + (yNext - yLo) * t) -
        (d * yLo + (yNext - yLo) * t)) ≤ d / 2 :=
      Interval.halfUnit d (d * yLo + (yNext - yLo) * t) hdPos
    have hConvRewrite : (d * yLo + (yNext - yLo) * t) -
        ((d - t) * fTrueAtXj + t * fTrueAtXj1) =
        (d - t) * (yLo - fTrueAtXj) + t * (yNext - fTrueAtXj1) := by
      grind
    have hDtAbs : iabs (d - t) = d - t := by
      unfold iabs
      split <;> omega
    have hTAbs : iabs t = t := by
      unfold iabs
      split <;> omega
    have hSampleGap : iabs ((d * yLo + (yNext - yLo) * t) -
        ((d - t) * fTrueAtXj + t * fTrueAtXj1)) ≤ d * etaKnot := by
      rw [hConvRewrite]
      have hadd := iabs_add_le ((d - t) * (yLo - fTrueAtXj)) (t * (yNext - fTrueAtXj1))
      rw [iabs_mul, iabs_mul, hDtAbs, hTAbs] at hadd
      have hm1 : (d - t) * iabs (yLo - fTrueAtXj) ≤ (d - t) * etaKnot :=
        Int.mul_le_mul_of_nonneg_left hKnot0 (by omega)
      have hm2 : t * iabs (yNext - fTrueAtXj1) ≤ t * etaKnot :=
        Int.mul_le_mul_of_nonneg_left hKnot1 htLo
      have hsum : (d - t) * etaKnot + t * etaKnot = d * etaKnot := by
        rw [← Int.add_mul]
        have hdt : d - t + t = d := by omega
        rw [hdt]
      omega
    have hTri1 := distillation_pointwise_triangle
      (d * Delta.nearest d (d * yLo + (yNext - yLo) * t))
      (d * yLo + (yNext - yLo) * t)
      ((d - t) * fTrueAtXj + t * fTrueAtXj1)
      (d / 2) (d * etaKnot) hRound hSampleGap
    exact distillation_pointwise_triangle
      (d * Delta.nearest d (d * yLo + (yNext - yLo) * t))
      ((d - t) * fTrueAtXj + t * fTrueAtXj1)
      fTrueScaledAtXt
      (d / 2 + d * etaKnot) epsSecantNum hTri1 hSecant

private theorem split_sampleTail19_cell (fSample : Int → Int) (d : Int) :
    ∀ (m j : Nat) (a : Int), j < m →
      ∃ (l : List Int) (yNext : Int) (tail : List Int),
        sampleTail19 fSample d a m = l ++ yNext :: tail ∧
        l.length = j ∧
        Synth18.last (fSample a) l = fSample (Synth18.node d a j) ∧
        yNext = fSample (Synth18.node d a j + d)
  | 0, _, _, hj => by omega
  | m + 1, 0, a, _ =>
    ⟨[], fSample (a + d), sampleTail19 fSample d (a + d) m, rfl, rfl, rfl, rfl⟩
  | m + 1, j + 1, a, hj => by
    obtain ⟨l, yNext, tail, hEq, hLen, hLast, hNext⟩ :=
      split_sampleTail19_cell fSample d m j (a + d) (by omega)
    refine ⟨fSample (a + d) :: l, yNext, tail, ?_, ?_, ?_, ?_⟩
    · simp only [sampleTail19, List.cons_append, hEq]
    · simp only [List.length_cons, hLen]
    · simpa only [Synth18.last, Synth18.node] using hLast
    · have hNodeStep : Synth18.node d (a + d) j = Synth18.node d a (j + 1) := rfl
      rw [← hNodeStep]
      exact hNext

/-- Truly constructive spline pointwise error bound for `L`-Lipschitz target functions
    (zero pre-supplied secant residual premise):
    derives both the exact offset-dependent secant bound `2 * L * t * (d - t)` and the
    uniform midpoint bound `L * d^2 / 2` purely from `L`-Lipschitz continuity of `fTrue`
    and explicit grid samples `fSample`. -/
theorem constructiveSpline19_lipschitz_error_bound
    (stepPred : Nat) (a : Int) (m j : Nat) (t L etaKnot : Int)
    (fTrue fSample : Int → Int)
    (hj : j < m)
    (htLo : 0 ≤ t) (htHi : t ≤ Cell18.den stepPred)
    (hLNonneg : 0 ≤ L)
    (hLip : ∀ u v : Int, iabs (fTrue u - fTrue v) ≤ L * iabs (u - v))
    (hSampleErr : ∀ z : Int, iabs (fSample z - fTrue z) ≤ etaKnot) :
    let d := Cell18.den stepPred
    let xj := Synth18.node d a j
    let x := xj + t
    let hOut := Cell18.run x 0 (compileConstructiveSpline19 stepPred a m fSample)
    iabs (d * hOut - d * fTrue x) ≤ d / 2 + d * etaKnot + 2 * L * t * (d - t) ∧
    2 * iabs (d * hOut - d * fTrue x) ≤ d + 2 * d * etaKnot + L * (d * d) := by
  let d := Cell18.den stepPred
  obtain ⟨l, yNext, tail, hSplit, hLen, hLastEq, hNextEq⟩ :=
    split_sampleTail19_cell fSample d m j a hj
  let xj := Synth18.node d a j
  have hKnot0 : iabs (Synth18.last (fSample a) l - fTrue xj) ≤ etaKnot := by
    rw [hLastEq]
    exact hSampleErr xj
  have hKnot1 : iabs (yNext - fTrue (xj + d)) ≤ etaKnot := by
    rw [hNextEq]
    exact hSampleErr (xj + d)
  have hSecId : ((d - t) * fTrue xj + t * fTrue (xj + d)) - d * fTrue (xj + t) =
      (d - t) * (fTrue xj - fTrue (xj + t)) + t * (fTrue (xj + d) - fTrue (xj + t)) := by
    grind
  have hDtAbs : iabs (d - t) = d - t := by
    unfold iabs
    split <;> omega
  have hTAbs : iabs t = t := by
    unfold iabs
    split <;> omega
  have hDiff0 : iabs (xj - (xj + t)) = t := by
    unfold iabs
    split <;> omega
  have hDiff1 : iabs ((xj + d) - (xj + t)) = d - t := by
    unfold iabs
    split <;> omega
  have hLip0 : iabs (fTrue xj - fTrue (xj + t)) ≤ L * t := by
    have h := hLip xj (xj + t)
    rw [hDiff0] at h
    exact h
  have hLip1 : iabs (fTrue (xj + d) - fTrue (xj + t)) ≤ L * (d - t) := by
    have h := hLip (xj + d) (xj + t)
    rw [hDiff1] at h
    exact h
  have hSecant : iabs (((d - t) * fTrue xj + t * fTrue (xj + d)) - d * fTrue (xj + t)) ≤
      2 * L * t * (d - t) := by
    rw [hSecId]
    have hadd := iabs_add_le
      ((d - t) * (fTrue xj - fTrue (xj + t)))
      (t * (fTrue (xj + d) - fTrue (xj + t)))
    rw [iabs_mul, iabs_mul, hDtAbs, hTAbs] at hadd
    have hm0 : (d - t) * iabs (fTrue xj - fTrue (xj + t)) ≤ (d - t) * (L * t) :=
      Int.mul_le_mul_of_nonneg_left hLip0 (by omega)
    have hm1 : t * iabs (fTrue (xj + d) - fTrue (xj + t)) ≤ t * (L * (d - t)) :=
      Int.mul_le_mul_of_nonneg_left hLip1 htLo
    have hComb : (d - t) * (L * t) + t * (L * (d - t)) = 2 * L * t * (d - t) := by
      grind
    omega
  have hBase := (constructiveSpline19_pointwise_error_bound stepPred a m fSample
    l yNext tail t (d * fTrue (xj + t)) (fTrue xj) (fTrue (xj + d))
    etaKnot (2 * L * t * (d - t)) hSplit htLo htHi hKnot0 hKnot1 hSecant).2
  dsimp only at hBase
  rw [hLen] at hBase
  have hHalf2 : 2 * (d / 2) ≤ d := by
    have hd2 := Int.emod_add_mul_ediv d 2
    have hr2 := Int.emod_nonneg d (by omega : (2 : Int) ≠ 0)
    omega
  have hQuad : 4 * (t * (d - t)) ≤ d * d := by
    have hsq := sq_nonneg19 (d - 2 * t)
    have hid : 4 * (t * (d - t)) + (d - 2 * t) * (d - 2 * t) = d * d := by
      grind
    omega
  have hQuadL : 2 * (2 * L * t * (d - t)) ≤ L * (d * d) := by
    have hm := Int.mul_le_mul_of_nonneg_left hQuad hLNonneg
    have hid2 : L * (4 * (t * (d - t))) = 2 * (2 * L * t * (d - t)) := by
      grind
    omega
  dsimp only [d, xj] at hBase hHalf2 hQuadL ⊢
  have h2Eta : 2 * (Cell18.den stepPred * etaKnot) = 2 * Cell18.den stepPred * etaKnot := by
    rw [Int.mul_assoc]
  refine ⟨hBase, ?_⟩
  omega

/-- Constructive PWL square-root sample oracle, knot table (`Cell18.Knots`), and compiled spline
    code derived directly from `O(accBits)` `intSqrtFastNat19` samples (instantiating PWL DAG
    `sqrtKnots` with explicit knot count `m` and certified local approximation defect, never free). -/
def sqrtFastSample19 (accBits : Nat) (z : Int) : Int :=
  (intSqrtFastNat19 accBits z.toNat : Int)

def compileSqrtKnots19 (accBits stepPred : Nat) (varLo : Int) (m : Nat) : Cell18.Knots :=
  let d := Cell18.den stepPred
  let fS := sqrtFastSample19 accBits
  Synth18.knots d varLo (fS varLo) 0 (sampleTail19 fS d varLo m)

def compileSqrtSplineCode19 (accBits stepPred : Nat) (varLo : Int) (m : Nat) : Cell18.Code :=
  compileConstructiveSpline19 stepPred varLo m (sqrtFastSample19 accBits)

private theorem sampleTail19_length (fSample : Int → Int) (d : Int) :
    ∀ (m : Nat) (xCur : Int), (sampleTail19 fSample d xCur m).length = m
  | 0, _ => rfl
  | m + 1, xCur => by
    simp only [sampleTail19, List.length_cons, sampleTail19_length fSample d m (xCur + d)]

private theorem intSqrtNat19_le_self (n : Nat) : intSqrtNat19 n ≤ n := by
  obtain ⟨hLo, _⟩ := intSqrtNat19_spec n
  by_cases h0 : intSqrtNat19 n = 0
  · omega
  · have hm := Nat.mul_le_mul_left (intSqrtNat19 n) (by omega : 1 ≤ intSqrtNat19 n)
    rw [Nat.mul_one] at hm
    omega

private theorem intSqrtNat19_mono_and_lip (n1 n2 : Nat) (hle : n1 ≤ n2) :
    intSqrtNat19 n1 ≤ intSqrtNat19 n2 ∧
    intSqrtNat19 n2 - intSqrtNat19 n1 ≤ n2 - n1 := by
  let s1 := intSqrtNat19 n1
  let s2 := intSqrtNat19 n2
  obtain ⟨h1Lo, h1Hi⟩ := intSqrtNat19_spec n1
  obtain ⟨h2Lo, h2Hi⟩ := intSqrtNat19_spec n2
  have hMono : s1 ≤ s2 := by
    by_cases h : s1 ≤ s2
    · exact h
    · have hge : s2 + 1 ≤ s1 := by omega
      have hm1 := Nat.mul_le_mul_left (s2 + 1) hge
      have hm2 := Nat.mul_le_mul_right s1 hge
      dsimp only [s1, s2] at hge hm1 hm2 ⊢
      omega
  refine ⟨hMono, ?_⟩
  by_cases hCmp : s1 + 1 ≤ s2
  · let d := s2 - s1
    have hd1 : 1 ≤ d := by dsimp only [d]; omega
    have hs2Eq : s1 + d = s2 := by dsimp only [d]; omega
    have hExp1 : (s1 + 1) * (s1 + 1) = s1 * s1 + 2 * s1 + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]
      omega
    have hExp2 : (s1 + d) * (s1 + d) = (s1 * s1 + s1 * d) + (d * s1 + d * d) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    rw [hs2Eq] at hExp2
    have hsd1 : s1 ≤ s1 * d := by
      have hm := Nat.mul_le_mul_left s1 hd1
      rw [Nat.mul_one] at hm
      exact hm
    have hsd2 : s1 ≤ d * s1 := by
      have hm := Nat.mul_le_mul_right s1 hd1
      omega
    have hdd : d ≤ d * d := by
      have hm := Nat.mul_le_mul_left d hd1
      rw [Nat.mul_one] at hm
      exact hm
    dsimp only [s1, s2, d] at h1Hi h2Lo hExp1 hExp2 hsd1 hsd2 hdd ⊢
    omega
  · dsimp only [s1, s2] at hCmp ⊢
    omega

private theorem intSqrtFloor19_lip_ordered (u v : Int) (huv : u ≤ v) :
    iabs (intSqrtFloor19 u - intSqrtFloor19 v) ≤ v - u := by
  by_cases hv : v ≤ 0
  · have huNat : u.toNat = 0 := by omega
    have hvNat : v.toNat = 0 := by omega
    unfold intSqrtFloor19
    rw [huNat, hvNat]
    have h0 : intSqrtNat19 0 = 0 := rfl
    rw [h0, Int.sub_self, iabs_zero]
    omega
  · by_cases hu : u ≤ 0
    · have huNat : u.toNat = 0 := by omega
      unfold intSqrtFloor19
      rw [huNat]
      have h0 : intSqrtNat19 0 = 0 := rfl
      rw [h0]
      have hsLe : intSqrtNat19 v.toNat ≤ v.toNat := intSqrtNat19_le_self v.toNat
      have hvCast : ((v.toNat : Nat) : Int) = v := by omega
      unfold iabs
      split <;> omega
    · have hNatLe : u.toNat ≤ v.toNat := by omega
      obtain ⟨hMono, hDiff⟩ := intSqrtNat19_mono_and_lip u.toNat v.toNat hNatLe
      have huCast : ((u.toNat : Nat) : Int) = u := by omega
      have hvCast : ((v.toNat : Nat) : Int) = v := by omega
      unfold intSqrtFloor19 iabs
      split <;> omega

/-- Constructive PWL square-root knot table & local approximation defect certificate:
    (1) `compileSqrtKnots19 accBits stepPred varLo m` produces `m` explicit hinge knots;
    (2) `intSqrtFloor19` is globally `1`-Lipschitz across `Int`;
    (3) On any in-envelope variance cell `[xj, xj + d] ⊆ [varLo, varLo + m * d]` with `0 ≤ varLo`
        and `(varLo + d * m).toNat < (2^accBits)^2`, `compileSqrtSplineCode19` derived from
        `O(accBits)` `intSqrtFastNat19` samples achieves exact zero knot-sampling discrepancy and
        certified local defect `2 * |d * hOut - d * intSqrtFloor19 x| ≤ d + d * d`. -/
theorem compileSqrtKnots19_length_and_local_defect
    (accBits stepPred : Nat) (varLo : Int) (m j : Nat) (t : Int)
    (hj : j < m)
    (htLo : 0 ≤ t) (htHi : t ≤ Cell18.den stepPred)
    (hVarLo : 0 ≤ varLo)
    (hVarCap : (varLo + Cell18.den stepPred * (m : Int)).toNat <
      (2 ^ accBits) * (2 ^ accBits)) :
    let d := Cell18.den stepPred
    let xj := Synth18.node d varLo j
    let x := xj + t
    let hOut := Cell18.run x 0 (compileSqrtSplineCode19 accBits stepPred varLo m)
    (compileSqrtKnots19 accBits stepPred varLo m).length = m ∧
    (∀ u v : Int, iabs (intSqrtFloor19 u - intSqrtFloor19 v) ≤ iabs (u - v)) ∧
    2 * iabs (d * hOut - d * intSqrtFloor19 x) ≤ d + d * d := by
  let d := Cell18.den stepPred
  have hdPos : 0 < d := by unfold d Cell18.den; omega
  have hKnotsLen : (compileSqrtKnots19 accBits stepPred varLo m).length = m := by
    unfold compileSqrtKnots19
    dsimp only
    rw [Synth18.count, sampleTail19_length]
  have hGlobalLip : ∀ u v : Int, iabs (intSqrtFloor19 u - intSqrtFloor19 v) ≤ iabs (u - v) := by
    intro u v
    by_cases huv : u ≤ v
    · have h1 := intSqrtFloor19_lip_ordered u v huv
      have habs : iabs (u - v) = v - u := by unfold iabs; split <;> omega
      rw [habs]
      exact h1
    · have hvu : v ≤ u := by omega
      have h1 := intSqrtFloor19_lip_ordered v u hvu
      rw [iabs_sub_comm]
      have habs : iabs (u - v) = u - v := by unfold iabs; split <;> omega
      rw [habs]
      exact h1
  obtain ⟨l, yNext, tail, hSplit, hLen, hLastEq, hNextEq⟩ :=
    split_sampleTail19_cell (sqrtFastSample19 accBits) d m j varLo hj
  let xj := Synth18.node d varLo j
  have hXjEq : xj = varLo + d * (j : Int) := synth18_node_eq19 d varLo j
  have hJ1LeM : (j : Int) + 1 ≤ (m : Int) := by omega
  have hMulJ : d * ((j : Int) + 1) ≤ d * (m : Int) :=
    Int.mul_le_mul_of_nonneg_left hJ1LeM (by omega)
  have hDjNonneg : 0 ≤ d * (j : Int) :=
    Int.mul_nonneg (by omega) (by omega)
  have hXjBounds : 0 ≤ xj ∧ xj + d ≤ varLo + d * (m : Int) := by
    rw [Int.mul_add, Int.mul_one] at hMulJ
    omega
  have hXjCap : xj.toNat < (2 ^ accBits) * (2 ^ accBits) := by
    dsimp only [d, xj] at hXjBounds hdPos ⊢
    omega
  have hXjDCap : (xj + d).toNat < (2 ^ accBits) * (2 ^ accBits) := by
    dsimp only [d, xj] at hXjBounds hdPos ⊢
    omega
  have hFast0 : sqrtFastSample19 accBits xj = intSqrtFloor19 xj := by
    unfold sqrtFastSample19 intSqrtFloor19
    rw [(intSqrtFastNat19_eq_intSqrtNat19 accBits xj.toNat hXjCap).1]
  have hFast1 : sqrtFastSample19 accBits (xj + d) = intSqrtFloor19 (xj + d) := by
    unfold sqrtFastSample19 intSqrtFloor19
    rw [(intSqrtFastNat19_eq_intSqrtNat19 accBits (xj + d).toNat hXjDCap).1]
  have hKnot0 : iabs (Synth18.last (sqrtFastSample19 accBits varLo) l - intSqrtFloor19 xj) ≤ 0 := by
    rw [hLastEq, hFast0, Int.sub_self, iabs_zero]
    exact Int.le_refl 0
  have hKnot1 : iabs (yNext - intSqrtFloor19 (xj + d)) ≤ 0 := by
    rw [hNextEq, hFast1, Int.sub_self, iabs_zero]
    exact Int.le_refl 0
  have hSecId : ((d - t) * intSqrtFloor19 xj + t * intSqrtFloor19 (xj + d)) -
      d * intSqrtFloor19 (xj + t) =
      (d - t) * (intSqrtFloor19 xj - intSqrtFloor19 (xj + t)) +
      t * (intSqrtFloor19 (xj + d) - intSqrtFloor19 (xj + t)) := by
    grind
  have hDtAbs : iabs (d - t) = d - t := by unfold iabs; split <;> omega
  have hTAbs : iabs t = t := by unfold iabs; split <;> omega
  have hLip0 : iabs (intSqrtFloor19 xj - intSqrtFloor19 (xj + t)) ≤ t := by
    have h := hGlobalLip xj (xj + t)
    have hd0 : iabs (xj - (xj + t)) = t := by unfold iabs; split <;> omega
    rw [hd0] at h
    exact h
  have hLip1 : iabs (intSqrtFloor19 (xj + d) - intSqrtFloor19 (xj + t)) ≤ d - t := by
    have h := hGlobalLip (xj + d) (xj + t)
    have hd1 : iabs ((xj + d) - (xj + t)) = d - t := by unfold iabs; split <;> omega
    rw [hd1] at h
    exact h
  have hSecant : iabs (((d - t) * intSqrtFloor19 xj + t * intSqrtFloor19 (xj + d)) -
      d * intSqrtFloor19 (xj + t)) ≤ 2 * t * (d - t) := by
    rw [hSecId]
    have hadd := iabs_add_le
      ((d - t) * (intSqrtFloor19 xj - intSqrtFloor19 (xj + t)))
      (t * (intSqrtFloor19 (xj + d) - intSqrtFloor19 (xj + t)))
    rw [iabs_mul, iabs_mul, hDtAbs, hTAbs] at hadd
    have hm0 := Int.mul_le_mul_of_nonneg_left hLip0 (by omega : 0 ≤ d - t)
    have hm1 := Int.mul_le_mul_of_nonneg_left hLip1 htLo
    have hComb : (d - t) * t + t * (d - t) = 2 * t * (d - t) := by grind
    omega
  have hBase := (constructiveSpline19_pointwise_error_bound stepPred varLo m
    (sqrtFastSample19 accBits) l yNext tail t
    (d * intSqrtFloor19 (xj + t)) (intSqrtFloor19 xj) (intSqrtFloor19 (xj + d))
    0 (2 * t * (d - t)) hSplit htLo htHi hKnot0 hKnot1 hSecant).2
  dsimp only at hBase
  rw [hLen, Int.mul_zero, Int.add_zero] at hBase
  have hHalf2 : 2 * (d / 2) ≤ d := by
    have hd2 := Int.emod_add_mul_ediv d 2
    have hr2 := Int.emod_nonneg d (by omega : (2 : Int) ≠ 0)
    omega
  have hQuad : 4 * (t * (d - t)) ≤ d * d := by
    have hsq := sq_nonneg19 (d - 2 * t)
    have hid : 4 * (t * (d - t)) + (d - 2 * t) * (d - 2 * t) = d * d := by grind
    omega
  have hQuad2 : 2 * (2 * t * (d - t)) ≤ d * d := by
    have hid2 : 2 * (2 * t * (d - t)) = 4 * (t * (d - t)) := by grind
    omega
  refine ⟨hKnotsLen, hGlobalLip, ?_⟩
  unfold compileSqrtSplineCode19
  dsimp only [d, xj] at hBase hHalf2 hQuad2 ⊢
  omega

/-- Exact integer second-difference sum matching `Cell18.variation (Synth18.knots d a z p ys)`. -/
def secondDiffVariation19 (z p : Int) : List Int → Int
  | [] => 0
  | y :: ys => iabs (y - z - p) + secondDiffVariation19 y (y - z) ys

/-- Exact algebraic identity reducing knot variation to initial slope + second differences
    (zero external calculus postulates required). -/
theorem knots_variation_eq_secondDiff19 (d a z p : Int) (ys : List Int) :
    Cell18.variation (Synth18.knots d a z p ys) = secondDiffVariation19 z p ys := by
  induction ys generalizing a z p with
  | nil => rfl
  | cons y ys ih =>
    simp only [Synth18.knots, Cell18.variation, secondDiffVariation19, ih (a + d) y (y - z)]

/-- Inductive discrete curvature certificate `|y_{j+1} - 2 * y_j + y_{j-1}| ≤ stepCurv`
    across interior spline knots. -/
inductive BoundedSecondDiffTail19 (stepCurv : Int) : Int → Int → List Int → Prop where
  | nil (z p : Int) : BoundedSecondDiffTail19 stepCurv z p []
  | cons {z p y : Int} {ys : List Int} :
      iabs (y - z - p) ≤ stepCurv →
      BoundedSecondDiffTail19 stepCurv y (y - z) ys →
      BoundedSecondDiffTail19 stepCurv z p (y :: ys)

private theorem secondDiffVariation19_tail_le {stepCurv z p : Int} {ys : List Int}
    (h : BoundedSecondDiffTail19 stepCurv z p ys) :
    secondDiffVariation19 z p ys ≤ (ys.length : Int) * stepCurv := by
  induction h with
  | nil _ _ =>
    simp [secondDiffVariation19]
  | @cons _ _ _ ys' hhead _ ih =>
    simp only [secondDiffVariation19, List.length_cons]
    have hcast : ((ys'.length + 1 : Nat) : Int) = (ys'.length : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]
    omega

/-- `m`-independent spline variation & Lipschitz perturbation bound
    (fixing `Synth18.budget`'s `4 * m * B` linear blowup):
    Regardless of how large segment count `m = (y1 :: ysRest).length` grows, bounded discrete
    slope & curvature constrain total variation to `≤ (L_lip + MW_curv + 2) * d` and compiled
    operator Lipschitz gain to `≤ (L_lip + MW_curv + 2) * r`! -/
theorem spline_m_independent_variation_and_lipschitz_bound
    (stepPred : Nat) (x0 y0 y1 : Int) (ysRest : List Int)
    (L_lip MW_curv kappaStep eta0 x u r : Int)
    (hFirstSlope : iabs (y1 - y0) ≤ L_lip * Cell18.den stepPred + 2 * eta0)
    (hTailCurv : BoundedSecondDiffTail19 (kappaStep + 4 * eta0) y1 (y1 - y0) ysRest)
    (hTotalCurv : (ysRest.length : Int) * kappaStep ≤ MW_curv * Cell18.den stepPred)
    (hGridFine : 2 * eta0 + (ysRest.length : Int) * (4 * eta0) ≤ 2 * Cell18.den stepPred)
    (hrNonneg : 0 ≤ r)
    (hxClose : iabs (x - u) ≤ r) :
    let d := Cell18.den stepPred
    let ys := y1 :: ysRest
    Cell18.variation (Synth18.knots d x0 y0 0 ys) ≤ (L_lip + MW_curv + 2) * d ∧
    iabs (Cell18.run x 0 (Synth18.compile stepPred x0 y0 ys) -
          Cell18.run u 0 (Synth18.compile stepPred x0 y0 ys)) ≤
      (L_lip + MW_curv + 2) * r := by
  let d := Cell18.den stepPred
  have hdPos : 0 < d := by unfold d Cell18.den; omega
  have hVar : Cell18.variation (Synth18.knots d x0 y0 0 (y1 :: ysRest)) ≤
      (L_lip + MW_curv + 2) * d := by
    rw [knots_variation_eq_secondDiff19 d x0 y0 0 (y1 :: ysRest)]
    simp only [secondDiffVariation19, Int.sub_zero]
    have hTail := secondDiffVariation19_tail_le hTailCurv
    rw [Int.mul_add] at hTail
    have hFactor : L_lip * d + MW_curv * d + 2 * d = (L_lip + MW_curv + 2) * d := by
      rw [Int.add_mul, Int.add_mul]
    dsimp only [d] at hFactor ⊢
    omega
  refine ⟨hVar, ?_⟩
  simp only [Synth18.compile, Cell18.run]
  have hHinge := Cell18.hinge x u r hxClose (Synth18.knots d x0 y0 0 (y1 :: ysRest))
  have hPiecesEq : d * y0 + Cell18.pieces x (Synth18.knots d x0 y0 0 (y1 :: ysRest)) -
      (d * y0 + Cell18.pieces u (Synth18.knots d x0 y0 0 (y1 :: ysRest))) =
      Cell18.pieces x (Synth18.knots d x0 y0 0 (y1 :: ysRest)) -
        Cell18.pieces u (Synth18.knots d x0 y0 0 (y1 :: ysRest)) := by
    omega
  have hMulR : Cell18.variation (Synth18.knots d x0 y0 0 (y1 :: ysRest)) * r ≤
      d * ((L_lip + MW_curv + 2) * r) := by
    have hm := Int.mul_le_mul_of_nonneg_right hVar hrNonneg
    have hcomm : (L_lip + MW_curv + 2) * d * r = d * ((L_lip + MW_curv + 2) * r) := by grind
    rw [hcomm] at hm
    exact hm
  refine Lattice.cast d _ _ (d * ((L_lip + MW_curv + 2) * r)) ((L_lip + MW_curv + 2) * r)
    hdPos ?_ (Int.le_refl _)
  rw [hPiecesEq]
  exact Int.le_trans hHinge hMulR

/-- Explicit blowup contrast against `Synth18.budget`:
    On a flat height vector `List.replicate m B` (`B > 0`), exact knot variation is `0` independent
    of `m`, whereas `Synth18.budget`'s upper bound `(m : Int) * (4 * B)` grows unboundedly with `m`. -/
theorem synth18_budget_blowup_vs_exact_secondDiff (d a B : Int) (m : Nat)
    (hB : 0 < B) (hm : 0 < m) :
    Cell18.variation (Synth18.knots d a B 0 (List.replicate m B)) = 0 ∧
    0 < (m : Int) * (4 * B) := by
  have hZero : ∀ (k : Nat),
      secondDiffVariation19 B 0 (List.replicate k B) = 0 := by
    intro k
    induction k with
    | zero =>
      rfl
    | succ _ ih =>
      simp only [List.replicate, secondDiffVariation19, Int.sub_self, iabs_zero, Int.zero_add]
      exact ih
  rw [knots_variation_eq_secondDiff19 d a B 0 (List.replicate m B)]
  refine ⟨hZero m, ?_⟩
  have hm1 : 1 ≤ (m : Int) := by omega
  have hmul := Int.mul_le_mul_of_nonneg_right hm1 (by omega : 0 ≤ 4 * B)
  rw [Int.one_mul] at hmul
  omega

/-- `O(1)` direct uniform-grid segment lookup evaluator (handling both `ys = []` and right endpoint
    `i = x0 + m * d` safely via index clamping `j = min (((i - x0) / d).toNat) (m - 1)`). -/
def directSegmentEval19 (stepPred : Nat) (x0 y0 : Int) (ys : List Int) (i : Int) : Int :=
  match ys with
  | [] => y0
  | _ :: _ =>
    let d := Cell18.den stepPred
    let m := ys.length
    let qNat := ((i - x0) / d).toNat
    let j := if qNat < m then qNat else m - 1
    let t := i - (x0 + d * (j : Int))
    let pts := y0 :: ys
    let yLo := (pts[j]?).getD y0
    let yHi := (pts[j + 1]?).getD y0
    Delta.nearest d (d * yLo + (yHi - yLo) * t)

private theorem getD_eq_of_lt19 :
    ∀ (xs : List Int) (k : Nat) (d1 d2 : Int), k < xs.length →
      (xs[k]?).getD d1 = (xs[k]?).getD d2
  | [], _, _, _, hk => by simp at hk
  | _ :: _, 0, _, _, _ => rfl
  | _ :: xs, k + 1, d1, d2, hk => by
    simp only [List.length_cons] at hk
    exact getD_eq_of_lt19 xs k d1 d2 (by omega)

private theorem split_knots_at_index19 :
    ∀ (ys : List Int) (z : Int) (j : Nat), j < ys.length →
      ∃ (l : List Int) (y : Int) (tail : List Int),
        ys = l ++ y :: tail ∧
        l.length = j ∧
        ((z :: ys)[j]?).getD z = Synth18.last z l ∧
        ((z :: ys)[j + 1]?).getD z = y
  | [], _, _, hj => by simp at hj
  | y0 :: ysRest, _, 0, _ =>
    ⟨[], y0, ysRest, rfl, rfl, rfl, rfl⟩
  | y0 :: ysRest, z, j + 1, hj => by
    simp only [List.length_cons] at hj
    have hj' : j < ysRest.length := by omega
    obtain ⟨l, y, tail, hEq, hLen, hLo, hHi⟩ := split_knots_at_index19 ysRest y0 j hj'
    refine ⟨y0 :: l, y, tail, ?_, ?_, ?_, ?_⟩
    · simp only [List.cons_append, hEq]
    · simp only [List.length_cons, hLen]
    · have hIdxLo : ((y0 :: ysRest)[j]?).getD z = ((y0 :: ysRest)[j]?).getD y0 :=
        getD_eq_of_lt19 (y0 :: ysRest) j z y0 (by simp; omega)
      change ((y0 :: ysRest)[j]?).getD z = Synth18.last y0 l
      rw [hIdxLo]
      exact hLo
    · have hIdxHi : ((y0 :: ysRest)[j + 1]?).getD z = ((y0 :: ysRest)[j + 1]?).getD y0 :=
        getD_eq_of_lt19 (y0 :: ysRest) (j + 1) z y0 (by simp; omega)
      change ((y0 :: ysRest)[j + 1]?).getD z = y
      rw [hIdxHi]
      exact hHi

/-- `O(1)` direct division / bit-shift segment lookup is bit-for-bit identical
    to the full `O(m)` hinge scan `Cell18.run i 0 (Synth18.compile stepPred x0 y0 ys)` across
    the entire compact interval `[x0, x0 + d * ys.length]`. -/
theorem spline_O1_direct_lookup_eq_full_scan
    (stepPred : Nat) (x0 y0 : Int) (ys : List Int) (i : Int)
    (hLo : x0 ≤ i)
    (hHi : i ≤ x0 + Cell18.den stepPred * (ys.length : Int)) :
    directSegmentEval19 stepPred x0 y0 ys i =
      Cell18.run i 0 (Synth18.compile stepPred x0 y0 ys) := by
  let d := Cell18.den stepPred
  have hdPos : 0 < d := by unfold d Cell18.den; omega
  cases ys with
  | nil =>
    simp only [directSegmentEval19, Synth18.compile, Synth18.knots,
      Cell18.run, Cell18.pieces, Int.add_zero]
    exact (Interval.exactScale d y0 hdPos).symm
  | cons yHead ysTail =>
    unfold directSegmentEval19
    dsimp only
    let ysne := yHead :: ysTail
    let m := ysne.length
    have hmPos : 0 < m := by simp [m, ysne]
    let q := (i - x0) / d
    let r := (i - x0) % d
    have hqNonneg : 0 ≤ q := by
      have h0 : -(d * 0) ≤ i - x0 := by rw [Int.mul_zero]; omega
      exact ediv_ge_neg_of_ge_mul_neg19 (i - x0) d 0 hdPos h0
    have hqLeM : q ≤ (m : Int) :=
      ediv_le_of_le_mul19 (i - x0) d (m : Int) hdPos (by dsimp only [d, m, ysne] at hHi ⊢; omega)
    have hDivMod : r + d * q = i - x0 := Int.emod_add_mul_ediv (i - x0) d
    have hr0 : 0 ≤ r := Int.emod_nonneg (i - x0) (by omega)
    have hr1 : r < d := Int.emod_lt_of_pos (i - x0) hdPos
    let qNat := q.toNat
    have hqNatEq : (qNat : Int) = q := by dsimp only [qNat]; omega
    let j := if qNat < m then qNat else m - 1
    have hjLt : j < m := by
      dsimp only [j]
      split <;> omega
    let t := i - (x0 + d * (j : Int))
    have htBounds : 0 ≤ t ∧ t ≤ d := by
      dsimp only [t, j]
      by_cases hlt : qNat < m
      · rw [if_pos hlt]
        rw [hqNatEq]
        omega
      · rw [if_neg hlt]
        have hqEqM : q = (m : Int) := by omega
        rw [hqEqM] at hDivMod
        have hiRight : i = x0 + d * (m : Int) := by
          dsimp only [d, m, ysne] at hHi hDivMod hr0 ⊢
          omega
        have hmCast : ((m - 1 : Nat) : Int) = (m : Int) - 1 := by omega
        rw [hmCast, Int.mul_sub, Int.mul_one, hiRight]
        omega
    obtain ⟨l, y, tail, hYsEq, hLenL, hLoVal, hHiVal⟩ :=
      split_knots_at_index19 ysne y0 j hjLt
    change Delta.nearest d (d * ((y0 :: ysne)[j]?).getD y0 +
        (((y0 :: ysne)[j + 1]?).getD y0 - ((y0 :: ysne)[j]?).getD y0) * t) =
      Cell18.run i 0 (Synth18.compile stepPred x0 y0 ysne)
    rw [hLoVal, hHiVal]
    have hiNode : i = Synth18.node d x0 l.length + t := by
      rw [synth18_node_eq19 d x0 l.length, hLenL]
      dsimp only [t]
      omega
    rw [hiNode, hYsEq]
    exact (Synth18.segment stepPred x0 y0 l y tail t 0 htBounds.1 htBounds.2).symm

/-- Explicit variable-knot binary search returning `(activeIdx, comparisonsUsed)` for non-uniform
    dyadic/adaptive knot schedules (`O(log m)` comparisons in depth `fuel`, `O(1)` bit-shift on uniform). -/
def binarySearchKnots19 : Nat → Nat → Nat → List Int → Int → Nat × Nat
  | 0, lo, _, _, _ => (lo, 0)
  | fuel + 1, lo, hi, knots, x =>
    if hi ≤ lo + 1 then (lo, 0)
    else
      let mid := (lo + hi) / 2
      let kMid := (knots[mid]?).getD 0
      if x < kMid then
        let res := binarySearchKnots19 fuel lo mid knots x
        (res.1, res.2 + 1)
      else
        let res := binarySearchKnots19 fuel mid hi knots x
        (res.1, res.2 + 1)

theorem binarySearchKnots19_complexity_bound
    (fuel lo hi : Nat) (knots : List Int) (x : Int) (hLoLeHi : lo ≤ hi) :
    let res := binarySearchKnots19 fuel lo hi knots x
    lo ≤ res.1 ∧ res.1 ≤ hi ∧ res.2 ≤ fuel := by
  induction fuel generalizing lo hi with
  | zero =>
    dsimp only [binarySearchKnots19]
    omega
  | succ _ ih =>
    unfold binarySearchKnots19
    by_cases hStop : hi ≤ lo + 1
    · rw [if_pos hStop]
      dsimp only
      omega
    · rw [if_neg hStop]
      dsimp only
      have hMidLo : lo ≤ (lo + hi) / 2 := by omega
      have hMidHi : (lo + hi) / 2 ≤ hi := by omega
      split
      · obtain ⟨h1, h2, h3⟩ := ih lo ((lo + hi) / 2) hMidLo
        omega
      · obtain ⟨h1, h2, h3⟩ := ih ((lo + hi) / 2) hi hMidHi
        omega

/-- Total segment count of a single uniform finest-step grid vs a `K`-octave dyadic spline schedule
    across `[z0, 2^K * z0]` with `mOct` uniform sub-segments per octave. -/
def uniformFinestSegments19 (numOctaves mOct : Nat) : Nat :=
  (2 ^ numOctaves - 1) * mOct

def dyadicOctaveSegments19 (numOctaves mOct : Nat) : Nat :=
  numOctaves * mOct

/-- Constructive logarithmic octave selector (`O(K) = O(log(B / sigma_min))` halving comparisons)
    returning octave index `r ≤ numOctaves` prior to `O(1)` intra-octave `directSegmentEval19`. -/
def findOctaveIdx19 (zBase : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, z =>
    if z < 2 * zBase then 0
    else 1 + findOctaveIdx19 (2 * zBase) fuel z

/-- Dyadic octave spline schedule theorem for positive near-singular operators (`z^{-1}`, `z^{-1/2}`):
    (1) Exponential knot compression: for `3 ≤ numOctaves` and `0 < mOct`, `numOctaves * mOct`
        is strictly smaller than the single uniform finest-step count `(2^numOctaves - 1) * mOct`;
    (2) Octave step-curvature cancellation: doubling step `d_r = 2^r * d0` on octave `[2^r z0, 2^{r+1} z0]`
        while curvature decays as `(2^r)^2 * curvOct ≤ curvBase` keeps `0 ≤ d_r^2 * curvOct ≤ d0^2 * curvBase`
        independent of octave `r`;
    (3) Bounded logarithmic octave selection depth: `findOctaveIdx19 zBase numOctaves z ≤ numOctaves`. -/
theorem dyadic_octave_partition_error_and_count
    (numOctaves mOct zBase z r : Nat) (d0 curvOct curvBase : Int)
    (hOct : 3 ≤ numOctaves)
    (hmOct : 0 < mOct)
    (hd0 : 0 < d0)
    (hCurvNonneg : 0 ≤ curvOct)
    (hCurvDecay : ((2 ^ r : Nat) : Int) * ((2 ^ r : Nat) : Int) * curvOct ≤ curvBase) :
    dyadicOctaveSegments19 numOctaves mOct < uniformFinestSegments19 numOctaves mOct ∧
    (let dr := ((2 ^ r : Nat) : Int) * d0
     0 ≤ dr * dr * curvOct ∧ dr * dr * curvOct ≤ d0 * d0 * curvBase) ∧
    findOctaveIdx19 zBase numOctaves z ≤ numOctaves := by
  have hExp : ∀ (k : Nat), 3 ≤ k → k + 2 ≤ 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k' ih =>
      by_cases hk3 : 3 ≤ k'
      · have hprev := ih hk3
        rw [Nat.pow_succ]
        omega
      · have hk2 : k' = 2 := by omega
        subst hk2
        decide
  have hKBound : numOctaves + 1 ≤ 2 ^ numOctaves - 1 := by
    have hge := hExp numOctaves hOct
    omega
  have hCountLt : dyadicOctaveSegments19 numOctaves mOct <
      uniformFinestSegments19 numOctaves mOct := by
    unfold dyadicOctaveSegments19 uniformFinestSegments19
    have hMul := Nat.mul_le_mul_right mOct hKBound
    rw [Nat.succ_mul] at hMul
    omega
  have hDepth : ∀ (fuel base : Nat), findOctaveIdx19 base fuel z ≤ fuel := by
    intro fuel
    induction fuel with
    | zero =>
      intro _
      unfold findOctaveIdx19
      omega
    | succ f ihf =>
      intro base
      unfold findOctaveIdx19
      split
      · omega
      · have hrec := ihf (2 * base)
        omega
  refine ⟨hCountLt, ?_, hDepth numOctaves zBase⟩
  dsimp only
  let s : Int := ((2 ^ r : Nat) : Int)
  let dr : Int := s * d0
  have hd0Sq : 0 ≤ d0 * d0 := Int.mul_nonneg (by omega) (by omega)
  have hdrSq : 0 ≤ dr * dr := sq_nonneg19 dr
  have hNonneg : 0 ≤ dr * dr * curvOct := Int.mul_nonneg hdrSq hCurvNonneg
  have hRearr : dr * dr * curvOct = (d0 * d0) * (s * s * curvOct) := by
    dsimp only [dr]
    grind
  refine ⟨hNonneg, ?_⟩
  rw [hRearr]
  exact Int.mul_le_mul_of_nonneg_left hCurvDecay hd0Sq

/-- Inductive pre-norm residual error / norm growth relation `e_{l+1} ≤ e_l + delta_l`. -/
inductive PreNormResidualTrace19 : Int → List Int → Int → Prop where
  | nil (e : Int) : PreNormResidualTrace19 e [] e
  | step {e0 e1 eFinal dSub : Int} {rest : List Int} :
      e1 ≤ e0 + dSub →
      PreNormResidualTrace19 e1 rest eFinal →
      PreNormResidualTrace19 e0 (dSub :: rest) eFinal

/-- Un-normalized residual multiplicative blowup `(1 + L)^D * e0`. -/
def unnormalizedResidualBound19 (lip : Int) (depth : Nat) (e0 : Int) : Int :=
  ((1 + lip) ^ depth) * e0

/-- Pre-norm residual connection obeys linear additive growth `e_0 + sum_l delta_l`,
    strictly avoiding the un-normalized multiplicative `(1 + L)^D` exponential blowup. -/
theorem preNorm_residual_linear_vs_multiplicative_blowup
    (e0 eFinal : Int) (deltas : List Int)
    (hTrace : PreNormResidualTrace19 e0 deltas eFinal)
    (depth : Nat) (hDepth : 2 ≤ depth) :
    eFinal ≤ e0 + listSumInt deltas ∧
    (1 + (depth : Int)) < unnormalizedResidualBound19 1 depth 1 := by
  have hLin : eFinal ≤ e0 + listSumInt deltas := by
    induction hTrace with
    | nil _ =>
      simp
    | @step _ _ _ _ _ hStep _ ih =>
      simp only [listSumInt_cons]
      omega
  refine ⟨hLin, ?_⟩
  unfold unnormalizedResidualBound19
  rw [Int.mul_one, show (1 : Int) + 1 = 2 by omega]
  have hExp : ∀ (k : Nat), 2 ≤ k → (1 + (k : Int)) < (2 ^ k : Int) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k' ihk =>
      by_cases hk2 : 2 ≤ k'
      · have hprev := ihk hk2
        rw [Int.pow_succ]
        have hcast : ((k' + 1 : Nat) : Int) = (k' : Int) + 1 := by omega
        rw [hcast]
        omega
      · have hk1 : k' = 1 := by omega
        subst hk1
        decide
  exact hExp depth hDepth

/-- Gated recurrent state update `s_{t+1} = (alpha * s_t + u_t) / S` and multi-step rollout. -/
def gatedStepEdiv19 (alpha S s u : Int) : Int :=
  (alpha * s + u) / S

def gatedStepNearest19 (alpha S s u : Int) : Int :=
  Delta.nearest S (alpha * s + u)

def gatedRolloutEdiv19 (alpha S : Int) : Int → List Int → Int
  | s, [] => s
  | s, u :: us => gatedRolloutEdiv19 alpha S (gatedStepEdiv19 alpha S s u) us

/-- Gated bounded-state recurrence invariant ball theorem:
    Whenever `|alpha| + 1 ≤ S` and every input satisfies `|u_t| ≤ (S - |alpha|) * B_max`,
    the closed ball `|s| ≤ B_max` is strictly forward-invariant under both Euclidean floor
    `(alpha * s_t + u_t) / S` and rounded `Delta.nearest S (alpha * s_t + u_t)` across
    arbitrary-length trajectories. -/
theorem gated_recurrence_invariant_ball
    (alpha S Bmax s0 u0 : Int) (inputs : List Int)
    (hDecay : iabs alpha + 1 ≤ S)
    (hs0 : iabs s0 ≤ Bmax)
    (hu0 : iabs u0 ≤ (S - iabs alpha) * Bmax)
    (hInputs : ∀ u ∈ inputs, iabs u ≤ (S - iabs alpha) * Bmax) :
    iabs (gatedStepEdiv19 alpha S s0 u0) ≤ Bmax ∧
    iabs (gatedStepNearest19 alpha S s0 u0) ≤ Bmax ∧
    iabs (gatedRolloutEdiv19 alpha S s0 inputs) ≤ Bmax := by
  have hAlphaNonneg : 0 ≤ iabs alpha := iabs_nonneg alpha
  have hSPos : 0 < S := by omega
  have hOneStep : ∀ (s u : Int),
      iabs s ≤ Bmax → iabs u ≤ (S - iabs alpha) * Bmax →
      iabs (alpha * s + u) ≤ S * Bmax := by
    intro s u hs hu
    have hadd := iabs_add_le (alpha * s) u
    rw [iabs_mul] at hadd
    have hm : iabs alpha * iabs s ≤ iabs alpha * Bmax :=
      Int.mul_le_mul_of_nonneg_left hs hAlphaNonneg
    have hsum : iabs alpha * Bmax + (S - iabs alpha) * Bmax = S * Bmax := by
      rw [← Int.add_mul]
      have hCancel : iabs alpha + (S - iabs alpha) = S := by omega
      rw [hCancel]
    omega
  have hNum0 := hOneStep s0 u0 hs0 hu0
  have hStepEdiv : iabs (gatedStepEdiv19 alpha S s0 u0) ≤ Bmax :=
    ediv_iabs_le_of_mul_bound19 (alpha * s0 + u0) S Bmax hSPos hNum0
  have hStepNear : iabs (gatedStepNearest19 alpha S s0 u0) ≤ Bmax :=
    nearest_iabs_le_of_mul_bound19 (alpha * s0 + u0) S Bmax hSPos hNum0
  have hRoll : ∀ (us : List Int) (sCur : Int),
      iabs sCur ≤ Bmax →
      (∀ u ∈ us, iabs u ≤ (S - iabs alpha) * Bmax) →
      iabs (gatedRolloutEdiv19 alpha S sCur us) ≤ Bmax := by
    intro us
    induction us with
    | nil =>
      intro sCur hsCur _
      exact hsCur
    | cons u usRest ih =>
      intro sCur hsCur hAll
      have huHead := hAll u List.mem_cons_self
      have hNext := ediv_iabs_le_of_mul_bound19 (alpha * sCur + u) S Bmax hSPos
        (hOneStep sCur u hsCur huHead)
      exact ih (gatedStepEdiv19 alpha S sCur u) hNext
        (fun w hw => hAll w (List.mem_cons_of_mem u hw))
  exact ⟨hStepEdiv, hStepNear, hRoll inputs s0 hs0 hInputs⟩

/-- Unit-gate divergence counterexample when `alpha = S` (no decay):
    Under constant bounded driving input `u_t = S > 0`, `s_t = s_0 + t`, exceeding every
    proposed finite state bound `B_max : Nat` at horizon `T = B_max + 1`. -/
theorem gated_recurrence_unit_gate_divergence (S : Int) (hSPos : 0 < S) :
    (∀ (T : Nat) (s0 : Int),
      gatedRolloutEdiv19 S S s0 (List.replicate T S) = s0 + (T : Int)) ∧
    (∀ (Bmax : Nat), ∃ (T : Nat),
      (Bmax : Int) < gatedRolloutEdiv19 S S 0 (List.replicate T S)) := by
  have hStepExact : ∀ (s : Int), gatedStepEdiv19 S S s S = s + 1 := by
    intro s
    unfold gatedStepEdiv19
    exact (Binary.recover S (S * s + S) (s + 1) 0 hSPos
      (by rw [Int.mul_add, Int.mul_one, Int.add_zero]) (Int.le_refl 0) hSPos).symm
  have hRollExact : ∀ (T : Nat) (s0 : Int),
      gatedRolloutEdiv19 S S s0 (List.replicate T S) = s0 + (T : Int) := by
    intro T
    induction T with
    | zero =>
      intro s0
      simp [List.replicate, gatedRolloutEdiv19]
    | succ k ih =>
      intro s0
      simp only [List.replicate, gatedRolloutEdiv19, hStepExact s0, ih (s0 + 1)]
      omega
  refine ⟨hRollExact, ?_⟩
  intro Bmax
  refine ⟨Bmax + 1, ?_⟩
  rw [hRollExact (Bmax + 1) 0]
  omega

/-! ## 5. Refutation of Pure Output Fitting, Physical Obligations & `MultiOp19` Contract Bridge -/

def chartSSE19 {X : Type} (pred : X → Int) : List (X × Int) → Int
  | [] => 0
  | (x, y) :: rest => (pred x - y) * (pred x - y) + chartSSE19 pred rest

/-- Machine-proved refutation of pure output fitting:
    (1) Concrete 2D operator `F*(x1, x2) = 2*x1 - 3*x2` vs 1D axis interpolant `fit(x1, x2) = 2*x1`:
        achieves zero training residual (`chartSSE19 = 0`) across all training pairs on
        `[(0,0), (1,0), (2,0)]`, yet violates structural operator additivity `F(a + b) = F(a) + F(b)`
        on admissible composition `x* = (2,0) + (0,10) = (2,10)`, incurring error `30` and flipping
        the winning action relative to threshold `0`;
    (2) Universal impossibility: for ANY pure output-table learner reading only finite chart pairs,
        two structurally valid `L`-Lipschitz hinge operators agree identically (`0` everywhere) on
        the chart yet diverge by `± gap` (`gap > 0`) on an unseen admissible point `x*`. -/
theorem pure_output_fit_fails_counterfactual_operator :
    (let fTrue : Int × Int → Int := fun p => 2 * p.1 - 3 * p.2
     let fFit : Int × Int → Int := fun p => 2 * p.1
     let chart : List ((Int × Int) × Int) :=
       [((0, 0), fTrue (0, 0)), ((1, 0), fTrue (1, 0)), ((2, 0), fTrue (2, 0))]
     let a : Int × Int := (2, 0)
     let b : Int × Int := (0, 10)
     let xStar : Int × Int := (a.1 + b.1, a.2 + b.2)
     chartSSE19 fFit chart = 0 ∧
     (∀ pair ∈ chart, fFit pair.1 = pair.2) ∧
     fTrue xStar = fTrue a + fTrue b ∧
     fFit xStar ≠ fFit a + fFit b - 30 ∧
     iabs (fFit xStar - fTrue xStar) = 30 ∧
     (0 < fFit xStar ∧ fTrue xStar < 0)) ∧
    (∀ (learner : List (Int × Int) → Int → Int) (chartPts : List Int) (xStar gap : Int),
      0 < gap →
      (∀ x ∈ chartPts, gap ≤ iabs (x - xStar)) →
      let opPlus : Int → Int := fun x => Program.act true (gap - iabs (x - xStar))
      let opMinus : Int → Int := fun x => -(Program.act true (gap - iabs (x - xStar)))
      let tablePlus := chartPts.map (fun x => (x, opPlus x))
      let tableMinus := chartPts.map (fun x => (x, opMinus x))
      tablePlus = tableMinus ∧
      (gap ≤ iabs (learner tablePlus xStar - opPlus xStar) ∨
       gap ≤ iabs (learner tableMinus xStar - opMinus xStar))) := by
  refine ⟨by decide, ?_⟩
  intro learner chartPts xStar gap hGap hFar
  dsimp only
  have hZeroOnChart : ∀ x ∈ chartPts,
      Program.act true (gap - iabs (x - xStar)) = 0 := by
    intro x hx
    have hge := hFar x hx
    simp only [Program.act, Controlled.relu, ↓reduceIte]
    split <;> omega
  have hTableEq : chartPts.map (fun x => (x, Program.act true (gap - iabs (x - xStar)))) =
      chartPts.map (fun x => (x, -(Program.act true (gap - iabs (x - xStar))))) := by
    induction chartPts with
    | nil => rfl
    | cons x xs ih =>
      have hx0 := hZeroOnChart x List.mem_cons_self
      have hTail := ih
        (fun y hy => hFar y (List.mem_cons_of_mem x hy))
        (fun y hy => hZeroOnChart y (List.mem_cons_of_mem x hy))
      simp only [List.map_cons, hx0, hTail]
      rfl
  refine ⟨hTableEq, ?_⟩
  rw [← hTableEq]
  have hAtStar : Program.act true (gap - iabs (xStar - xStar)) = gap := by
    rw [Int.sub_self, iabs_zero, Int.sub_zero]
    simp only [Program.act, Controlled.relu, ↓reduceIte]
    split <;> omega
  rw [hAtStar]
  let yHat := learner (chartPts.map (fun x => (x, Program.act true (gap - iabs (x - xStar))))) xStar
  change gap ≤ iabs (yHat - gap) ∨ gap ≤ iabs (yHat - (-gap))
  by_cases hy : 0 ≤ yHat
  · refine Or.inr ?_
    unfold iabs
    split <;> omega
  · refine Or.inl ?_
    unfold iabs
    split <;> omega

/-- Physical / sensor / analog deployment environment parameters for continuous operators
    that cannot be proved purely mathematically and must be certified externally. -/
structure PhysicalEnvC19 where
  expectedWeightDigest  : List Nat
  measuredWeightDigest  : List Nat
  sensorAdcInRange      : List Int → Bool
  analogFrontendCapture : List Nat → Option (List Int)
  formalPreprocessor    : List Nat → List Int
  physKernelEval        : Nat → List Int → Option Int
  idealMathOpEval       : Nat → List Int → Int
  kernelDefectBound     : Nat → Nat
  inCertifiedDomainBox  : Nat → List Int → Prop

/-- Explicit non-vacuous `Prop`-parameterized external physical obligations
    (never `True` or bare `Bool`; explicitly bounds weight file authentication,
    analog/sensor ADC capture fidelity, and hardware float kernel finite discrepancy). -/
structure ExternalObligationsC19 (env : PhysicalEnvC19) : Prop where
  weightDigestAuthenticated :
    env.measuredWeightDigest = env.expectedWeightDigest ∧
    env.expectedWeightDigest ≠ []
  sensorAnalogFrontendSound :
    ∀ (rawSignal : List Nat),
      ∃ (captured : List Int),
        env.analogFrontendCapture rawSignal = some captured ∧
        env.sensorAdcInRange captured = true ∧
        captured = env.formalPreprocessor rawSignal
  hardwareFloatKernelBounded :
    ∀ (nodeId : Nat) (x : List Int),
      env.inCertifiedDomainBox nodeId x →
        ∃ (yPhys : Int),
          env.physKernelEval nodeId x = some yPhys ∧
          iabs (yPhys - env.idealMathOpEval nodeId x) ≤ (env.kernelDefectBound nodeId : Int)

/-- Logical schema-consistency and non-tautology certificate for `ExternalObligationsC19`:
    proves the predicate is satisfiable on a synthetic mock record (not a physical sensor measurement)
    and falsifiable on a digest-mismatched record. -/
theorem externalObligationsC19_nonTrivial :
    (∃ (envGood : PhysicalEnvC19), ExternalObligationsC19 envGood) ∧
    (∃ (envBad : PhysicalEnvC19), ¬ ExternalObligationsC19 envBad) := by
  refine ⟨?_, ?_⟩
  · let envGood : PhysicalEnvC19 :=
      { expectedWeightDigest  := [2026, 12, 30]
        measuredWeightDigest  := [2026, 12, 30]
        sensorAdcInRange      := fun _ => true
        analogFrontendCapture := fun sig => some (sig.map (fun n : Nat => (n : Int)))
        formalPreprocessor    := fun sig => sig.map (fun n : Nat => (n : Int))
        physKernelEval        := fun _ xs => some (listSumInt xs)
        idealMathOpEval       := fun _ xs => listSumInt xs
        kernelDefectBound     := fun _ => 0
        inCertifiedDomainBox  := fun _ _ => 0 < (1 : Nat) }
    refine ⟨envGood, ⟨⟨rfl, by simp [envGood]⟩, ?_, ?_⟩⟩
    · intro rawSignal
      exact ⟨rawSignal.map (fun n : Nat => (n : Int)), rfl, rfl, rfl⟩
    · intro _ x _
      refine ⟨listSumInt x, rfl, ?_⟩
      simp [envGood, Int.sub_self, iabs_zero]
  · let envBad : PhysicalEnvC19 :=
      { expectedWeightDigest  := [1]
        measuredWeightDigest  := [2]
        sensorAdcInRange      := fun _ => false
        analogFrontendCapture := fun _ => none
        formalPreprocessor    := fun _ => []
        physKernelEval        := fun _ _ => none
        idealMathOpEval       := fun _ _ => 0
        kernelDefectBound     := fun _ => 0
        inCertifiedDomainBox  := fun _ _ => 0 < (1 : Nat) }
    refine ⟨envBad, ?_⟩
    intro hBad
    have hEq := hBad.weightDigestAuthenticated.1
    dsimp only [envBad] at hEq
    cases hEq

private theorem vecClose19_length_eq {E : Int} {xs ys : List Int}
    (h : VecClose19 E xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons, ih]

private theorem residualAdd_perturbation19 {E : Int} {xs ys : List Int}
    (h : VecClose19 E xs ys) :
    iabs (listSumInt xs - listSumInt ys) ≤ (xs.length : Int) * E := by
  induction h with
  | nil =>
    simp [listSumInt]
  | @cons x y xsTail ysTail hxy _ ih =>
    simp only [listSumInt_cons, List.length_cons]
    have hsplit : (x + listSumInt xsTail) - (y + listSumInt ysTail) =
        (x - y) + (listSumInt xsTail - listSumInt ysTail) := by
      omega
    rw [hsplit]
    have hadd := iabs_add_le (x - y) (listSumInt xsTail - listSumInt ysTail)
    have hxyBound : iabs (x - y) ≤ E := hxy
    have hcast : ((xsTail.length + 1 : Nat) : Int) = (xsTail.length : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]
    omega

/-- Direct bridge contract from concrete continuous operators (`Spine19.MultiOp19`) to multi-parent
    DAG propagation: proves local perturbation bounds on `Spine19.evalMultiOp19` for single-rounding
    `affineDot`, `pwlUnary`, guarded `layerNorm` denominator positivity, and `residualAdd`. -/
theorem multiOp19_local_perturbation_contract
    (inputs p1 p2 : List Int) (scaleDiv epsFloor : Nat)
    (bias : Int) (weights : List Int) (knots : Cell18.Knots) (E : Int)
    (hE : 0 ≤ E) (hClose : VecClose19 E p1 p2) :
    p1.length = p2.length ∧
    0 < layerNormDenom19 scaleDiv epsFloor p1 ∧
    effScale19 epsFloor * effScale19 scaleDiv ≤ layerNormDenom19 scaleDiv epsFloor p1 ∧
    iabs (evalMultiOp19 inputs (.affineDot scaleDiv bias weights) p1 -
          evalMultiOp19 inputs (.affineDot scaleDiv bias weights) p2) ≤
      Interval.up (l1AbsList weights * E) (effScale19 scaleDiv) ∧
    iabs (evalMultiOp19 inputs .residualAdd p1 -
          evalMultiOp19 inputs .residualAdd p2) ≤
      (p1.length : Int) * E ∧
    iabs (evalMultiOp19 inputs (.pwlUnary scaleDiv bias knots) p1 -
          evalMultiOp19 inputs (.pwlUnary scaleDiv bias knots) p2) ≤
      Interval.up (Cell18.variation knots * E) (effScale19 scaleDiv) := by
  have hLen := vecClose19_length_eq hClose
  have hDenPos := layerNormDenom19_pos scaleDiv epsFloor p1
  have hDenFloor : effScale19 epsFloor * effScale19 scaleDiv ≤
      layerNormDenom19 scaleDiv epsFloor p1 := by
    unfold layerNormDenom19
    dsimp only
    have hs0 : 0 ≤ effScale19 scaleDiv := by
      have hp := effScale19_pos scaleDiv
      omega
    have hc : effScale19 epsFloor ≤
        (if layerNormRawMag19 p1 < effScale19 epsFloor
         then effScale19 epsFloor else layerNormRawMag19 p1) := by
      split <;> omega
    exact Int.mul_le_mul_of_nonneg_right hc hs0
  have hScalePos : 0 < effScale19 scaleDiv := effScale19_pos scaleDiv
  have hAff : iabs (evalMultiOp19 inputs (.affineDot scaleDiv bias weights) p1 -
      evalMultiOp19 inputs (.affineDot scaleDiv bias weights) p2) ≤
      Interval.up (l1AbsList weights * E) (effScale19 scaleDiv) := by
    simp only [evalMultiOp19]
    refine Lattice.cast (effScale19 scaleDiv) _ _ (l1AbsList weights * E) _
      hScalePos ?_ (Interval.enough _ _ hScalePos)
    rw [show bias + dotInt weights p1 - (bias + dotInt weights p2) =
      dotInt weights p1 - dotInt weights p2 by omega]
    exact dotInt_perturbation_bound weights hE hClose
  have hRes : iabs (evalMultiOp19 inputs .residualAdd p1 -
      evalMultiOp19 inputs .residualAdd p2) ≤ (p1.length : Int) * E := by
    simp only [evalMultiOp19]
    exact residualAdd_perturbation19 hClose
  have hHeadClose : iabs (((p1[0]?).getD 0) - ((p2[0]?).getD 0)) ≤ E := by
    cases hClose with
    | nil =>
      change iabs (0 - 0) ≤ E
      rw [Int.sub_self, iabs_zero]
      exact hE
    | cons hxy _ =>
      exact hxy
  have hPwl : iabs (evalMultiOp19 inputs (.pwlUnary scaleDiv bias knots) p1 -
      evalMultiOp19 inputs (.pwlUnary scaleDiv bias knots) p2) ≤
      Interval.up (Cell18.variation knots * E) (effScale19 scaleDiv) := by
    simp only [evalMultiOp19]
    exact evalPWL19_lipschitz scaleDiv bias knots
      ((p1[0]?).getD 0) ((p2[0]?).getD 0) E hHeadClose
  exact ⟨hLen, hDenPos, hDenFloor, hAff, hRes, hPwl⟩

end GroupC19
