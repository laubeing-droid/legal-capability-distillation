import Spine19

namespace GroupE19
open Spine19

/-! ## 1. Unified 7-Component Cost Model, Partial-Order Gates, Cache Phase Transition & Roofline Bracket -/

/-- One-time offline construction, extraction, static certification, and resident asset costs
    amortized across an authorized frozen-stamp batch of size `batchN >= 1`. -/
structure OfflineCost19 where
  buildBitOps    : Nat
  buildMemBytes  : Nat
  buildPeakBytes : Nat
  offCertOps     : Nat
  assetBytes     : Nat
  deriving DecidableEq

def OfflineCost19.zero : OfflineCost19 :=
  ⟨0, 0, 0, 0, 0⟩

/-- Componentwise partial order on `OfflineCost19`. -/
def leOfflineCost19 (a b : OfflineCost19) : Prop :=
  a.buildBitOps ≤ b.buildBitOps ∧
  a.buildMemBytes ≤ b.buildMemBytes ∧
  a.buildPeakBytes ≤ b.buildPeakBytes ∧
  a.offCertOps ≤ b.offCertOps ∧
  a.assetBytes ≤ b.assetBytes

theorem leOfflineCost19_refl (a : OfflineCost19) : leOfflineCost19 a a := by
  unfold leOfflineCost19
  exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem leOfflineCost19_trans {a b c : OfflineCost19}
    (hab : leOfflineCost19 a b) (hbc : leOfflineCost19 b c) : leOfflineCost19 a c := by
  unfold leOfflineCost19 at *
  omega

/-- Non-scalarized hard memory residency gate:
    checks build peak RAM, resident assets + LUT + online live RAM peak, and online fast-memory peak.
    Arithmetic savings can never linearly offset a memory capacity violation. -/
def MemGate19 (off : OfflineCost19) (v : CostVec19)
    (runRamPeakBytes runFastPeakBytes ramCapBytes fastCapBytes : Nat) : Prop :=
  off.buildPeakBytes ≤ ramCapBytes ∧
  off.assetBytes + v.lutBytes + runRamPeakBytes ≤ ramCapBytes ∧
  runFastPeakBytes ≤ fastCapBytes

/-- Non-scalarized human review boundary gate:
    `humanOps` is an independent partial-order dimension and must never increase. -/
def HumanNonIncrease19 (cand nat : CostVec19) : Prop :=
  cand.humanOps ≤ nat.humanOps

theorem memGate19_mono
    {offAct offUB : OfflineCost19} {vAct vUB : CostVec19}
    {ramPeakAct ramPeakUB fastPeakAct fastPeakUB ramCap fastCap : Nat}
    (hOff : leOfflineCost19 offAct offUB)
    (hVec : leCostVec19 vAct vUB)
    (hRamPeak : ramPeakAct ≤ ramPeakUB)
    (hFastPeak : fastPeakAct ≤ fastPeakUB)
    (hGate : MemGate19 offUB vUB ramPeakUB fastPeakUB ramCap fastCap) :
    MemGate19 offAct vAct ramPeakAct fastPeakAct ramCap fastCap := by
  unfold MemGate19 leOfflineCost19 leCostVec19 at *
  omega

theorem humanNonIncrease19_mono
    {candAct candUB natLB natAct : CostVec19}
    (hCand : leCostVec19 candAct candUB)
    (hNat : leCostVec19 natLB natAct)
    (hHum : HumanNonIncrease19 candUB natLB) :
    HumanNonIncrease19 candAct natAct := by
  unfold HumanNonIncrease19 leCostVec19 at *
  omega

/-- Partial-order non-offsetting theorem: even strictly smaller candidate bit complexity
    cannot pass acceptance if the human review boundary degrades (`nat.humanOps < cand.humanOps`). -/
theorem partialOrderNoArithmeticOffset19 (cand nat : CostVec19)
    (hBitSave : cand.bitOps < nat.bitOps)
    (hHumanWorse : nat.humanOps < cand.humanOps) :
    cand.bitOps < nat.bitOps ∧ ¬ HumanNonIncrease19 cand nat := by
  refine ⟨hBitSave, ?_⟩
  unfold HumanNonIncrease19
  omega

/-- Elementary maximum helper on `Nat`. -/
def roofMax19 (a b : Nat) : Nat :=
  if a ≤ b then b else a

theorem roofMax19_left (a b : Nat) : a ≤ roofMax19 a b := by
  unfold roofMax19
  split <;> omega

theorem roofMax19_right (a b : Nat) : b ≤ roofMax19 a b := by
  unfold roofMax19
  split <;> omega

theorem roofMax19_mono {a1 a2 b1 b2 : Nat} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    roofMax19 a1 b1 ≤ roofMax19 a2 b2 := by
  unfold roofMax19
  split <;> split <;> omega

/-- Working-set fast-cache phase transition (Denning thrashing rule):
    when `lutBytes <= fastCapBytes`, table reads run at `fastUnit` ticks/byte;
    once `lutBytes > fastCapBytes`, cache spill degrades table reads to `dramUnit` ticks/byte. -/
def effLutMemUnit19 (fastCapBytes lutBytes fastUnit dramUnit : Nat) : Nat :=
  if lutBytes ≤ fastCapBytes then fastUnit else dramUnit

theorem denningThrashingDegradesBandwidth19
    (fastCapBytes lutBytes fastUnit dramUnit : Nat)
    (hSpill : fastCapBytes < lutBytes)
    (hSlow : fastUnit < dramUnit) :
    fastUnit < effLutMemUnit19 fastCapBytes lutBytes fastUnit dramUnit ∧
    effLutMemUnit19 fastCapBytes lutBytes fastUnit dramUnit = dramUnit := by
  unfold effLutMemUnit19
  have hNot : ¬ (lutBytes ≤ fastCapBytes) := by omega
  rw [if_neg hNot]
  exact ⟨hSlow, rfl⟩

private theorem effLutMemUnit19_le_ub
    {fastCap lutAct lutUB fastAct dramAct fastMax dramMax : Nat}
    (hLut : lutAct ≤ lutUB)
    (hFast : fastAct ≤ fastMax)
    (hDram : dramAct ≤ dramMax)
    (hOrderMax : fastMax ≤ dramMax) :
    effLutMemUnit19 fastCap lutAct fastAct dramAct ≤
      effLutMemUnit19 fastCap lutUB fastMax dramMax := by
  unfold effLutMemUnit19
  split <;> split <;> omega

private theorem effLutMemUnit19_ge_lb
    {fastCap lutLB lutAct fastMin dramMin fastAct dramAct : Nat}
    (hLut : lutLB ≤ lutAct)
    (hFast : fastMin ≤ fastAct)
    (hDram : dramMin ≤ dramAct)
    (hOrderAct : fastAct ≤ dramAct) :
    effLutMemUnit19 fastCap lutLB fastMin dramMin ≤
      effLutMemUnit19 fastCap lutAct fastAct dramAct := by
  unfold effLutMemUnit19
  split <;> split <;> omega

/-- Realized hardware timing point `theta` in common denominator-cleared integer time ticks
    (e.g. picoseconds or clock cycles per primitive operation or transferred byte). -/
structure HardwareTheta19 where
  natBitUnit      : Nat
  natMemUnit      : Nat
  candBitUnit     : Nat
  candDramMemUnit : Nat
  candFastMemUnit : Nat
  certUnit        : Nat
  rescueUnit      : Nat
  dispatchTicks   : Nat
  deriving DecidableEq

/-- Calibrated hardware uncertainty band `Theta_hw` bounding inverse throughputs and tariffs.
    Smaller `*Min` ticks/unit correspond to peak throughput/bandwidth (`pi^max`, `B^max`);
    larger `*Max` ticks/unit correspond to guaranteed floor throughput/bandwidth (`pi^min`, `B^min`). -/
structure HardwareBand19 where
  natBitMin       : Nat
  natBitMax       : Nat
  natMemMin       : Nat
  natMemMax       : Nat
  candBitMin      : Nat
  candBitMax      : Nat
  candDramMemMin  : Nat
  candDramMemMax  : Nat
  candFastMemMin  : Nat
  candFastMemMax  : Nat
  certMin         : Nat
  certMax         : Nat
  rescueMin       : Nat
  rescueMax       : Nat
  dispatchMin     : Nat
  dispatchMax     : Nat
  fastCapBytes    : Nat
  deriving DecidableEq

/-- Membership of a concrete hardware timing vector `theta` inside `HardwareBand19`. -/
structure InHardwareBand19 (b : HardwareBand19) (θ : HardwareTheta19) : Prop where
  natBitMinLe      : b.natBitMin ≤ θ.natBitUnit
  natBitMaxLe      : θ.natBitUnit ≤ b.natBitMax
  natMemMinLe      : b.natMemMin ≤ θ.natMemUnit
  natMemMaxLe      : θ.natMemUnit ≤ b.natMemMax
  candBitMinLe     : b.candBitMin ≤ θ.candBitUnit
  candBitMaxLe     : θ.candBitUnit ≤ b.candBitMax
  candDramMinLe    : b.candDramMemMin ≤ θ.candDramMemUnit
  candDramMaxLe    : θ.candDramMemUnit ≤ b.candDramMemMax
  candFastMinLe    : b.candFastMemMin ≤ θ.candFastMemUnit
  candFastMaxLe    : θ.candFastMemUnit ≤ b.candFastMemMax
  fastActLeDramAct : θ.candFastMemUnit ≤ θ.candDramMemUnit
  fastMaxLeDramMax : b.candFastMemMax ≤ b.candDramMemMax
  certMinLe        : b.certMin ≤ θ.certUnit
  certMaxLe        : θ.certUnit ≤ b.certMax
  rescueMinLe      : b.rescueMin ≤ θ.rescueUnit
  rescueMaxLe      : θ.rescueUnit ≤ b.rescueMax
  dispatchMinLe    : b.dispatchMin ≤ θ.dispatchTicks
  dispatchMaxLe    : θ.dispatchTicks ≤ b.dispatchMax

/-- Native single-execution Roofline lower bound: concurrent compute and memory transfers
    take at least the maximum of the two bottleneck times, never an inflated scalar sum. -/
def natSingleRoofline19 (bitUnit memUnit : Nat) (v : CostVec19) : Nat :=
  roofMax19 (bitUnit * v.bitOps) (memUnit * v.memBytes)

/-- Native total batch lower bound across `batchN` executions (including external tool/rescue calls). -/
def natBatchFloor19 (θ : HardwareTheta19) (batchN : Nat) (v : CostVec19) : Nat :=
  batchN * natSingleRoofline19 θ.natBitUnit θ.natMemUnit v +
  (batchN * v.rescueOps) * θ.rescueUnit

/-- Candidate one-time offline construction and static certification cost in ticks. -/
def candOfflineTicks19 (candBitUnit candDramUnit certUnit : Nat) (off : OfflineCost19) : Nat :=
  candBitUnit * off.buildBitOps +
  candDramUnit * off.buildMemBytes +
  certUnit * off.offCertOps

/-- Candidate single-execution serial upper bound (non-rescue components, cache-thrashing aware). -/
def candNonRescueSingle19
    (candBitUnit candDramUnit candFastUnit certUnit dispatchTicks fastCap : Nat)
    (v : CostVec19) : Nat :=
  let lutUnit := effLutMemUnit19 fastCap v.lutBytes candFastUnit candDramUnit
  candBitUnit * v.bitOps +
  candDramUnit * v.memBytes +
  lutUnit * v.lutBytes +
  certUnit * v.certOps +
  dispatchTicks

/-- Candidate total batch upper bound across `batchN` executions (offline build + per-item serial + rescue). -/
def candBatchCeiling19 (θ : HardwareTheta19) (fastCap batchN : Nat)
    (off : OfflineCost19) (v : CostVec19) : Nat :=
  candOfflineTicks19 θ.candBitUnit θ.candDramMemUnit θ.certUnit off +
  batchN * candNonRescueSingle19 θ.candBitUnit θ.candDramMemUnit θ.candFastMemUnit
    θ.certUnit θ.dispatchTicks fastCap v +
  (batchN * v.rescueOps) * θ.rescueUnit

/-- Worst-case corner rate for the shared external rescue/tool tariff (extending `Compare18.corner`). -/
def cornerRescueRate19 (b : HardwareBand19) (cand vNat : CostVec19) : Nat :=
  if cand.rescueOps ≤ vNat.rescueOps then b.rescueMin else b.rescueMax

def candCornerBatchUB19 (b : HardwareBand19) (batchN : Nat)
    (offUB : OfflineCost19) (candUB natLB : CostVec19) : Nat :=
  let rCorner := cornerRescueRate19 b candUB natLB
  candOfflineTicks19 b.candBitMax b.candDramMemMax b.certMax offUB +
  batchN * candNonRescueSingle19 b.candBitMax b.candDramMemMax b.candFastMemMax
    b.certMax b.dispatchMax b.fastCapBytes candUB +
  (batchN * candUB.rescueOps) * rCorner

def natCornerBatchLB19 (b : HardwareBand19) (batchN : Nat)
    (candUB natLB : CostVec19) : Nat :=
  let rCorner := cornerRescueRate19 b candUB natLB
  batchN * natSingleRoofline19 b.natBitMin b.natMemMin natLB +
  (batchN * natLB.rescueOps) * rCorner

private theorem mul_le_mul_nat19 {a1 a2 b1 b2 : Nat} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    a1 * b1 ≤ a2 * b2 :=
  Nat.le_trans (Nat.mul_le_mul_right b1 ha) (Nat.mul_le_mul_left a2 hb)

private theorem rearrangeNat19 (a c r s : Nat) (h : c ≤ a) (le : r ≤ s) :
    a * r + c * s ≤ a * s + c * r := by
  have w := Nat.mul_le_mul_left (a - c) le
  rw [Nat.sub_mul, Nat.sub_mul] at w
  have i := Nat.mul_le_mul_right r h
  have j := Nat.mul_le_mul_right s h
  omega

private theorem cornerRescueRearrange19 (b : HardwareBand19) (batchN : Nat)
    (candUB natLB : CostVec19) (r : Nat)
    (hrLo : b.rescueMin ≤ r) (hrHi : r ≤ b.rescueMax) :
    (batchN * natLB.rescueOps) * cornerRescueRate19 b candUB natLB +
      (batchN * candUB.rescueOps) * r ≤
    (batchN * natLB.rescueOps) * r +
      (batchN * candUB.rescueOps) * cornerRescueRate19 b candUB natLB := by
  unfold cornerRescueRate19
  by_cases hle : candUB.rescueOps ≤ natLB.rescueOps
  · rw [if_pos hle]
    have hBatchLe := Nat.mul_le_mul_left batchN hle
    exact rearrangeNat19 (batchN * natLB.rescueOps) (batchN * candUB.rescueOps)
      b.rescueMin r hBatchLe hrLo
  · rw [if_neg hle]
    have hgt : natLB.rescueOps ≤ candUB.rescueOps := by omega
    have hBatchGe := Nat.mul_le_mul_left batchN hgt
    have hSym := rearrangeNat19 (batchN * candUB.rescueOps) (batchN * natLB.rescueOps)
      r b.rescueMax hBatchGe hrHi
    omega

/-- Roofline bracket soundness theorem:
    when `natLB` lower-bounds actual native resource consumption (even across heterogeneous valid
    trajectories) and `(candOffUB, candUB)` upper-bounds actual candidate resource consumption,
    corner dominance `candCornerBatchUB19 < natCornerBatchLB19` together with `MemGate19` and
    `HumanNonIncrease19` guarantees strict actual resource saving across all `theta` in `HardwareBand19`. -/
theorem rooflineBracketSound19
    (b : HardwareBand19) (θ : HardwareTheta19)
    (batchN ramPeakAct ramPeakUB fastPeakAct fastPeakUB ramCap : Nat)
    (candOffAct candOffUB : OfflineCost19)
    (candAct candUB natLB natAct : CostVec19)
    (candActualTicks natActualTicks : Nat)
    (hBand : InHardwareBand19 b θ)
    (hOff : leOfflineCost19 candOffAct candOffUB)
    (hCand : leCostVec19 candAct candUB)
    (hNat : leCostVec19 natLB natAct)
    (hRamPeak : ramPeakAct ≤ ramPeakUB)
    (hFastPeak : fastPeakAct ≤ fastPeakUB)
    (hMem : MemGate19 candOffUB candUB ramPeakUB fastPeakUB ramCap b.fastCapBytes)
    (hHum : HumanNonIncrease19 candUB natLB)
    (hCandPhys : candActualTicks ≤ candBatchCeiling19 θ b.fastCapBytes batchN candOffAct candAct)
    (hNatPhys : natBatchFloor19 θ batchN natAct ≤ natActualTicks)
    (hCorner : candCornerBatchUB19 b batchN candOffUB candUB natLB <
      natCornerBatchLB19 b batchN candUB natLB) :
    MemGate19 candOffAct candAct ramPeakAct fastPeakAct ramCap b.fastCapBytes ∧
    HumanNonIncrease19 candAct natAct ∧
    candActualTicks < natActualTicks := by
  have hMemAct := memGate19_mono hOff hCand hRamPeak hFastPeak hMem
  have hHumAct := humanNonIncrease19_mono hCand hNat hHum
  refine ⟨hMemAct, hHumAct, ?_⟩
  have hOffTicks :
      candOfflineTicks19 θ.candBitUnit θ.candDramMemUnit θ.certUnit candOffAct ≤
      candOfflineTicks19 b.candBitMax b.candDramMemMax b.certMax candOffUB := by
    unfold candOfflineTicks19
    have p1 := mul_le_mul_nat19 hBand.candBitMaxLe hOff.1
    have p2 := mul_le_mul_nat19 hBand.candDramMaxLe hOff.2.1
    have p3 := mul_le_mul_nat19 hBand.certMaxLe hOff.2.2.2.1
    omega
  have hLutUnit := effLutMemUnit19_le_ub (fastCap := b.fastCapBytes) hCand.2.2.2.1
    hBand.candFastMaxLe hBand.candDramMaxLe hBand.fastMaxLeDramMax
  have hSingleCand :
      candNonRescueSingle19 θ.candBitUnit θ.candDramMemUnit θ.candFastMemUnit
        θ.certUnit θ.dispatchTicks b.fastCapBytes candAct ≤
      candNonRescueSingle19 b.candBitMax b.candDramMemMax b.candFastMemMax
        b.certMax b.dispatchMax b.fastCapBytes candUB := by
    unfold candNonRescueSingle19
    dsimp only
    have q1 := mul_le_mul_nat19 hBand.candBitMaxLe hCand.2.1
    have q2 := mul_le_mul_nat19 hBand.candDramMaxLe hCand.2.2.1
    have q3 := mul_le_mul_nat19 hLutUnit hCand.2.2.2.1
    have q4 := mul_le_mul_nat19 hBand.certMaxLe hCand.2.2.2.2.1
    have q5 := hBand.dispatchMaxLe
    omega
  have hBatchCand := Nat.mul_le_mul_left batchN hSingleCand
  have hSingleNat :
      natSingleRoofline19 b.natBitMin b.natMemMin natLB ≤
      natSingleRoofline19 θ.natBitUnit θ.natMemUnit natAct := by
    unfold natSingleRoofline19
    exact roofMax19_mono
      (mul_le_mul_nat19 hBand.natBitMinLe hNat.2.1)
      (mul_le_mul_nat19 hBand.natMemMinLe hNat.2.2.1)
  have hBatchNat := Nat.mul_le_mul_left batchN hSingleNat
  have hResCand : (batchN * candAct.rescueOps) * θ.rescueUnit ≤
      (batchN * candUB.rescueOps) * θ.rescueUnit :=
    Nat.mul_le_mul_right θ.rescueUnit (Nat.mul_le_mul_left batchN hCand.2.2.2.2.2.1)
  have hResNat : (batchN * natLB.rescueOps) * θ.rescueUnit ≤
      (batchN * natAct.rescueOps) * θ.rescueUnit :=
    Nat.mul_le_mul_right θ.rescueUnit (Nat.mul_le_mul_left batchN hNat.2.2.2.2.2.1)
  have hRearr := cornerRescueRearrange19 b batchN candUB natLB θ.rescueUnit
    hBand.rescueMinLe hBand.rescueMaxLe
  unfold candBatchCeiling19 at hCandPhys
  unfold natBatchFloor19 at hNatPhys
  unfold candCornerBatchUB19 natCornerBatchLB19 at hCorner
  dsimp only at hCorner
  omega

/-- Heterogeneous valid trajectory theorem: when native baseline can complete the task via any
    valid trajectory `tr` (`natLB` lower-bounds all valid native trajectories) and candidate completes
    the task via a distinct valid trajectory `trCand != trNat`, the lower-bound and human-gate enclosure holds. -/
theorem heterogeneousTrajectoryBracketSound19 {Traj : Type}
    (validNat validCand : Traj → Bool)
    (trNat trCand : Traj)
    (natCostOf : Traj → CostVec19)
    (natLB candAct candUB : CostVec19)
    (hValidNat : validNat trNat = true)
    (hValidCand : validCand trCand = true)
    (hDistinct : trCand ≠ trNat)
    (hInfNat : ∀ tr, validNat tr = true → leCostVec19 natLB (natCostOf tr))
    (hCandUB : leCostVec19 candAct candUB)
    (hHum : HumanNonIncrease19 candUB natLB) :
    validCand trCand = true ∧
    trCand ≠ trNat ∧
    leCostVec19 natLB (natCostOf trNat) ∧
    HumanNonIncrease19 candAct (natCostOf trNat) := by
  have hNat := hInfNat trNat hValidNat
  exact ⟨hValidCand, hDistinct, hNat, humanNonIncrease19_mono hCandUB hNat hHum⟩

/-- Direct reuse bridge to `Compare18.bracket` when comparing shared-primitive `Compare18.Usage`
    exposures alongside non-scalarized `HumanNonIncrease19`. -/
theorem compare18SamePrimitiveBridge19
    (natFloor candCeil natBase candActual : Compare18.Usage)
    (prices : Compare18.Band)
    (candVec natVec : CostVec19)
    (lo : ∀ k, natFloor k ≤ natBase k)
    (hi : ∀ k, candActual k ≤ candCeil k)
    (win : Compare18.test prices natFloor candCeil = some true)
    (hHum : HumanNonIncrease19 candVec natVec)
    (r : Compare18.Rate) (hr : Compare18.InBand prices r) :
    Compare18.cost r candActual < Compare18.cost r natBase ∧
    HumanNonIncrease19 candVec natVec :=
  ⟨Compare18.bracket natFloor candCeil natBase candActual prices lo hi win r hr, hHum⟩

/-- Dual candidate Roofline lower bound and native serial upper bound for proving certified degradation
    (`natCostUB < candCostLB`). -/
def candSingleFloor19 (candBitMin candDramMin candFastMin fastCap : Nat) (v : CostVec19) : Nat :=
  let lutUnit := effLutMemUnit19 fastCap v.lutBytes candFastMin candDramMin
  roofMax19 (candBitMin * v.bitOps) (candDramMin * v.memBytes + lutUnit * v.lutBytes)

def candBatchFloor19 (θ : HardwareTheta19) (fastCap batchN : Nat) (v : CostVec19) : Nat :=
  let lutUnit := effLutMemUnit19 fastCap v.lutBytes θ.candFastMemUnit θ.candDramMemUnit
  batchN * roofMax19 (θ.candBitUnit * v.bitOps) (θ.candDramMemUnit * v.memBytes + lutUnit * v.lutBytes)

def natBatchSerialCeiling19 (θ : HardwareTheta19) (batchN extraOverPerRun : Nat) (v : CostVec19) : Nat :=
  batchN * (θ.natBitUnit * v.bitOps + θ.natMemUnit * v.memBytes + extraOverPerRun)

/-- Dual rejection certificate soundness:
    if native serial UPPER bound at `natBitMax, natMemMax` is strictly less than candidate Roofline
    LOWER bound at `candBitMin, candDramMin, candFastMin`, then candidate is strictly costlier
    (`natActualTicks < candActualTicks`) for every `theta` in `HardwareBand19`. -/
theorem rooflineDualRejectSound19
    (b : HardwareBand19) (θ : HardwareTheta19)
    (batchN extraOverPerRun : Nat)
    (natAct natUB candLB candAct : CostVec19)
    (natActualTicks candActualTicks : Nat)
    (hBand : InHardwareBand19 b θ)
    (hNatUB : leCostVec19 natAct natUB)
    (hCandLB : leCostVec19 candLB candAct)
    (hNatPhys : natActualTicks ≤ natBatchSerialCeiling19 θ batchN extraOverPerRun natAct)
    (hCandPhys : candBatchFloor19 θ b.fastCapBytes batchN candAct ≤ candActualTicks)
    (hReject : batchN * (b.natBitMax * natUB.bitOps + b.natMemMax * natUB.memBytes + extraOverPerRun) <
      batchN * candSingleFloor19 b.candBitMin b.candDramMemMin b.candFastMemMin b.fastCapBytes candLB) :
    natActualTicks < candActualTicks := by
  have hNatSingle :
      θ.natBitUnit * natAct.bitOps + θ.natMemUnit * natAct.memBytes + extraOverPerRun ≤
      b.natBitMax * natUB.bitOps + b.natMemMax * natUB.memBytes + extraOverPerRun := by
    have n1 := mul_le_mul_nat19 hBand.natBitMaxLe hNatUB.2.1
    have n2 := mul_le_mul_nat19 hBand.natMemMaxLe hNatUB.2.2.1
    omega
  have hNatBatch := Nat.mul_le_mul_left batchN hNatSingle
  have hLutGe := effLutMemUnit19_ge_lb (fastCap := b.fastCapBytes) hCandLB.2.2.2.1
    hBand.candFastMinLe hBand.candDramMinLe hBand.fastActLeDramAct
  have hCandSingle :
      candSingleFloor19 b.candBitMin b.candDramMemMin b.candFastMemMin b.fastCapBytes candLB ≤
      roofMax19 (θ.candBitUnit * candAct.bitOps)
        (θ.candDramMemUnit * candAct.memBytes +
          effLutMemUnit19 b.fastCapBytes candAct.lutBytes θ.candFastMemUnit θ.candDramMemUnit *
            candAct.lutBytes) := by
    unfold candSingleFloor19
    dsimp only
    have c1 := mul_le_mul_nat19 hBand.candBitMinLe hCandLB.2.1
    have c2 := mul_le_mul_nat19 hBand.candDramMinLe hCandLB.2.2.1
    have c3 := mul_le_mul_nat19 hLutGe hCandLB.2.2.2.1
    exact roofMax19_mono c1 (by omega)
  have hCandBatch := Nat.mul_le_mul_left batchN hCandSingle
  unfold natBatchSerialCeiling19 at hNatPhys
  unfold candBatchFloor19 at hCandPhys
  dsimp only at hCandPhys
  omega

/-- Comparing two upper bounds produces false saving claims:
    candidate upper bound `10 < 16` loose full-axis baseline upper bound (`2^4`, as in `Saving.strict`),
    while true online native baseline cost is `5 < 9 = candActual`. -/
theorem two_upper_bounds_false_saving :
    ∃ (natLB natActual natLooseUB candActual candUB : Nat),
      natLB = 5 ∧ natActual = 5 ∧ natLooseUB = 16 ∧ candActual = 9 ∧ candUB = 10 ∧
      natLB ≤ natActual ∧ natActual ≤ natLooseUB ∧
      candActual ≤ candUB ∧
      candUB < natLooseUB ∧
      natActual < candActual := by
  refine ⟨5, 5, 16, 9, 10, rfl, rfl, rfl, rfl, rfl, ?_⟩
  omega

/-- Dual bound-direction counterexample:
    `natLB < candUB` (`5 < 10`) is compatible with `candActual < natActual` (`7 < 12`), proving
    one cannot deduce physical candidate slowness from `candUB > natLB` alone (requires `candLB > natUB`). -/
theorem candUB_gt_natLB_not_proof_of_slowness :
    ∃ (natLB natActual candActual candUB : Nat),
      natLB ≤ natActual ∧ candActual ≤ candUB ∧
      natLB < candUB ∧ candActual < natActual := by
  refine ⟨5, 12, 7, 10, ?_⟩
  omega

/-! ## 2. Frozen Vision Instance `98529d2` Counterexample (`mac_reduction_not_resource_saving`) -/

/-- Exact frozen integer record of `vision-instance-20261230` (commit `98529d2`),
    separating structural graph/byte parameters from archived single-run empirical wall-clock timings. -/
structure Vision98529Record19 where
  seqLen                : Nat
  detQueries            : Nat
  hiddenDim             : Nat
  numLayers             : Nat
  natMAC                : Nat
  candMAC               : Nat
  omittedMAC            : Nat
  natAssetBytes         : Nat
  candAssetBytes        : Nat
  candFoldedWeights     : Nat
  candKnotValues        : Nat
  natPeakKiB            : Nat
  candPeakKiB           : Nat
  maxLogitDiffNano      : Nat
  logitTolNano          : Nat
  maxBoxDiffMicroPx     : Nat
  boxTolMicroPx         : Nat
  missedInkPixels       : Nat
  totalInkPixels        : Nat
  archivedNatForwardUs  : Nat
  archivedCandForwardUs : Nat
  deriving DecidableEq

def vision98529Instance : Vision98529Record19 :=
  { seqLen                := 1701
    detQueries            := 100
    hiddenDim             := 192
    numLayers             := 12
    natMAC                := 22613197824
    candMAC               := 20977257600
    omittedMAC            := 1635940224
    natAssetBytes         := 26090660
    candAssetBytes        := 54723092
    candFoldedWeights     := 5981769
    candKnotValues        := 852051
    natPeakKiB            := 155928
    candPeakKiB           := 273184
    maxLogitDiffNano      := 32559
    logitTolNano          := 1000000
    maxBoxDiffMicroPx     := 47112
    boxTolMicroPx         := 250000
    missedInkPixels       := 3
    totalInkPixels        := 1865
    archivedNatForwardUs  := 1222776
    archivedCandForwardUs := 33689310 }

/-- Exact closed-form derivation of the `1,635,940,224` omitted MACs (`7.23445% < 1/12`) from slicing
    `1701 - 100 = 1601` non-detection tokens in Block 11 of 12-layer YOLOS-tiny (`D = 192`), plus
    exact accounting of the `852,051` unary PWL knot heights (`6,816,408` bytes > 2 MiB L2 cache). -/
theorem yolosTinyOmittedMACExact19 :
    let v := vision98529Instance
    v.natMAC - v.candMAC = v.omittedMAC ∧
    (v.seqLen - v.detQueries) * (10 * v.hiddenDim * v.hiddenDim + 2 * v.seqLen * v.hiddenDim) =
      v.omittedMAC ∧
    12 * v.candMAC > 11 * v.natMAC ∧
    131073 + 131073 + 262145 + 245820 + 81940 = v.candKnotValues ∧
    (v.candFoldedWeights + v.candKnotValues) * 8 = 54670560 ∧
    54670560 < v.candAssetBytes ∧
    2097152 < v.candKnotValues * 8 := by
  unfold vision98529Instance
  dsimp only
  omega

/-- Minimal self-contained `10 -> 9` MAC structural counterexample (zero hardware rate assumptions):
    cutting MACs from `10` (32-bit, `4 B` words, no LUT) to `9` (64-bit Q42, `8 B` words + 16-knot LUT)
    strictly increases bit-work cost, byte-transfer cost, and total cost (`3 * natTotalCostUB < candTotalCostLB`)
    for all positive bit/byte tariffs and batches `batchN >= 1`. -/
theorem minimalMacReductionCostIncrease19 (rBit rByte batchN : Nat)
    (hBit : 0 < rBit) (hByte : 0 < rByte) (hBatch : 0 < batchN) :
    let natMAC := 10
    let candMAC := 9
    let natBitWorkUB := natMAC * (32 * 32)
    let candBitWorkLB := candMAC * (64 * 64)
    let natBytesUB := natMAC * 4
    let candBytesLB := candMAC * 8 + 16 * 8
    let natTotalCostUB := batchN * (rBit * natBitWorkUB + rByte * natBytesUB)
    let candTotalCostLB := batchN * (rBit * candBitWorkLB + rByte * candBytesLB)
    candMAC < natMAC ∧
    rBit * natBitWorkUB < rBit * candBitWorkLB ∧
    rByte * natBytesUB < rByte * candBytesLB ∧
    3 * natTotalCostUB < candTotalCostLB := by
  dsimp only
  have hBitStrict : rBit * (10 * (32 * 32)) < rBit * (9 * (64 * 64)) := by omega
  have hByteStrict : rByte * (10 * 4) < rByte * (9 * 8 + 16 * 8) := by omega
  refine ⟨by omega, hBitStrict, hByteStrict, ?_⟩
  have hStep : 3 * (rBit * (10 * (32 * 32)) + rByte * (10 * 4)) + 1 ≤
      rBit * (9 * (64 * 64)) + rByte * (9 * 8 + 16 * 8) := by
    omega
  have hMul := Nat.mul_le_mul_left batchN hStep
  rw [Nat.mul_add] at hMul
  have hAssoc : batchN * (3 * (rBit * (10 * (32 * 32)) + rByte * (10 * 4))) =
      3 * (batchN * (rBit * (10 * (32 * 32)) + rByte * (10 * 4))) := by
    rw [← Nat.mul_assoc, Nat.mul_comm batchN 3, Nat.mul_assoc]
  rw [hAssoc] at hMul
  omega

/-- Calibrated realizable unit-time model for `vision-instance-20261230` (in `ps/MAC`, dual to `MMAC/s`):
    - Candidate throughput band `[500, 800] MMAC/s` (`[1250, 2000] ps/MAC`), strictly containing
      actual measured `~622.67 MMAC/s` (`0.6227 GMAC/s`, refuting invalid `1000 MMAC/s = 1 GMAC/s`);
    - Native throughput band `[10000, 25000] MMAC/s` (`[40, 100] ps/MAC`), strictly containing
      actual measured `~18493.33 MMAC/s` (`18.493 GMAC/s`). -/
def vision98529CandCostLBPs (candPsPerMAC batchN : Nat) : Nat :=
  batchN * (candPsPerMAC * vision98529Instance.candMAC)

def vision98529NatCostUBPs (natPsPerMAC natNonMacOverPs batchN : Nat) : Nat :=
  batchN * (natPsPerMAC * vision98529Instance.natMAC + natNonMacOverPs)

/-- Calibrated `98529d2` counterexample proving `natCostUB < candCostLB` (`candCostLB > natCostUB`):
    1. `candMAC < natMAC` (`20977257600 < 22613197824`) and numerical logit/box tolerances hold;
    2. Asset bytes (`54723092 > 2 * 26090660`) and peak RSS (`273184 > 155928 KiB`) strictly worsen,
       and both lanes miss `3 / 1865` ink pixels requiring human review;
    3. `1 GMAC/s` (`1000 MMAC/s`) is formally refuted as a candidate throughput lower bound, while
       `candPsPerMAC in [1250, 2000]` (`[0.50, 0.80] GMAC/s`) and `natPsPerMAC in [40, 100]`
       (`[10.0, 25.0] GMAC/s`) bracket the actual archived rates;
    4. For every realization in this band and every batch `batchN >= 1`, candidate cost LOWER bound
       strictly exceeds native cost UPPER bound (`8 * natCostUB < candCostLB`). -/
theorem mac_reduction_not_resource_saving
    (candPsPerMAC natPsPerMAC natNonMacOverPs batchN : Nat)
    (hCandLo : 1250 ≤ candPsPerMAC)
    (hCandHi : candPsPerMAC ≤ 2000)
    (hNatLo : 40 ≤ natPsPerMAC)
    (hNatHi : natPsPerMAC ≤ 100)
    (hNatOver : natNonMacOverPs ≤ 1000000000000)
    (hBatch : 0 < batchN) :
    let v := vision98529Instance
    v.candMAC < v.natMAC ∧
    v.maxLogitDiffNano ≤ v.logitTolNano ∧
    v.maxBoxDiffMicroPx ≤ v.boxTolMicroPx ∧
    2 * v.natAssetBytes < v.candAssetBytes ∧
    v.natPeakKiB < v.candPeakKiB ∧
    0 < v.missedInkPixels ∧
    ¬ (1000 * v.archivedCandForwardUs ≤ v.candMAC) ∧
    (500 * v.archivedCandForwardUs ≤ v.candMAC ∧ v.candMAC ≤ 800 * v.archivedCandForwardUs) ∧
    (10000 * v.archivedNatForwardUs ≤ v.natMAC ∧ v.natMAC ≤ 25000 * v.archivedNatForwardUs) ∧
    vision98529CandCostLBPs candPsPerMAC 1 ≤ 2000 * v.candMAC ∧
    40 * v.natMAC ≤ vision98529NatCostUBPs natPsPerMAC natNonMacOverPs 1 ∧
    vision98529NatCostUBPs natPsPerMAC natNonMacOverPs batchN <
      vision98529CandCostLBPs candPsPerMAC batchN ∧
    8 * vision98529NatCostUBPs natPsPerMAC natNonMacOverPs batchN <
      vision98529CandCostLBPs candPsPerMAC batchN := by
  unfold vision98529NatCostUBPs vision98529CandCostLBPs vision98529Instance
  dsimp only
  have hcHi : 1 * (candPsPerMAC * 20977257600) ≤ 2000 * 20977257600 := by
    have hm := Nat.mul_le_mul_right 20977257600 hCandHi
    omega
  have hnLo : 40 * 22613197824 ≤ 1 * (natPsPerMAC * 22613197824 + natNonMacOverPs) := by
    have hm := Nat.mul_le_mul_right 22613197824 hNatLo
    omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, hcHi, hnLo, ?_, ?_⟩
  · have hSingle : natPsPerMAC * 22613197824 + natNonMacOverPs + 1 ≤
        candPsPerMAC * 20977257600 := by
      omega
    have hMul := Nat.mul_le_mul_left batchN hSingle
    rw [Nat.mul_add] at hMul
    omega
  · have hSingle8 : 8 * (natPsPerMAC * 22613197824 + natNonMacOverPs) + 1 ≤
        candPsPerMAC * 20977257600 := by
      omega
    have hMul8 := Nat.mul_le_mul_left batchN hSingle8
    rw [Nat.mul_add] at hMul8
    have hAssoc : batchN * (8 * (natPsPerMAC * 22613197824 + natNonMacOverPs)) =
        8 * (batchN * (natPsPerMAC * 22613197824 + natNonMacOverPs)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm batchN 8, Nat.mul_assoc]
    rw [hAssoc] at hMul8
    omega

/-! ## 3. Per-Input Deterministic Certificate Non-Issuance vs Actual Physical Fallback Slowness -/

/-- Per-trajectory candidate total cost UPPER bound (`candTotalUB19`), used for testing whether a
    per-input deterministic saving certificate `candTotalUB19 u < natLB u` can be issued. -/
def candTotalUB19 {U : Type} (isFallback : U → Bool)
    (candFastUB sunkUB rescueUB : U → Nat) (u : U) : Nat :=
  match isFallback u with
  | true => sunkUB u + rescueUB u
  | false => candFastUB u

/-- Per-trajectory candidate total cost LOWER bound (`candTotalLB19`), used in the dual direction
    `natUB u < candTotalLB19 u` to prove actual physical slowness on fallback inputs. -/
def candTotalLB19 {U : Type} (isFallback : U → Bool)
    (candFastLB sunkLB rescueLB : U → Nat) (u : U) : Nat :=
  match isFallback u with
  | true => sunkLB u + rescueLB u
  | false => candFastLB u

/-- Certificate non-issuance on a fallback point:
    `natLB u < candTotalUB19 ... u` proves that the deterministic saving certificate inequality
    `candTotalUB19 ... u < natLB u` CANNOT hold at `u` (note: being `UB > LB`, this blocks
    certificate issuance without by itself claiming actual physical slowness; see
    `fallbackActualStrictlyCostlierLB19` below for actual physical slowness). -/
theorem fallbackBlocksDeterministicCert19 {U : Type}
    (isFallback : U → Bool) (natLB candFastUB sunkUB rescueUB : U → Nat) (u : U)
    (hFb : isFallback u = true)
    (hSunk : 0 < sunkUB u)
    (hRescue : natLB u ≤ rescueUB u) :
    natLB u < candTotalUB19 isFallback candFastUB sunkUB rescueUB u := by
  unfold candTotalUB19
  rw [hFb]
  dsimp only
  omega

/-- Necessary and sufficient characterization (`<->`) for per-input deterministic saving
    certificate issuance (`forall u in D0, candTotalUB19 u < natLB u`):
    when every fallback incurs `0 < sunkUB u` and `natLB u <= rescueUB u`, the deterministic saving
    certificate holds on `D0` if and only if zero inputs in `D0` trigger fallback and every input
    satisfies fast-path saving `candFastUB u < natLB u`. -/
theorem deterministicCertIffZeroFallback19 {U : Type}
    (D0 : List U)
    (isFallback : U → Bool)
    (natLB candFastUB sunkUB rescueUB : U → Nat)
    (hSunkPos : ∀ u ∈ D0, isFallback u = true → 0 < sunkUB u)
    (hRescueHonest : ∀ u ∈ D0, isFallback u = true → natLB u ≤ rescueUB u) :
    (∀ u ∈ D0, candTotalUB19 isFallback candFastUB sunkUB rescueUB u < natLB u) ↔
    ((∀ u ∈ D0, isFallback u = false) ∧ (∀ u ∈ D0, candFastUB u < natLB u)) := by
  constructor
  · intro hAll
    refine ⟨?_, ?_⟩
    · intro u hu
      have hLt := hAll u hu
      cases hFb : isFallback u with
      | false => rfl
      | true =>
        have hOver := fallbackBlocksDeterministicCert19 isFallback natLB candFastUB sunkUB rescueUB
          u hFb (hSunkPos u hu hFb) (hRescueHonest u hu hFb)
        omega
    · intro u hu
      have hLt := hAll u hu
      cases hFb : isFallback u with
      | false =>
        unfold candTotalUB19 at hLt
        rw [hFb] at hLt
        exact hLt
      | true =>
        have hOver := fallbackBlocksDeterministicCert19 isFallback natLB candFastUB sunkUB rescueUB
          u hFb (hSunkPos u hu hFb) (hRescueHonest u hu hFb)
        omega
  · rintro ⟨hZeroFb, hFast⟩ u hu
    unfold candTotalUB19
    rw [hZeroFb u hu]
    exact hFast u hu

/-- Compatibility alias for `deterministicCertIffZeroFallback19` (characterizing deterministic
    saving certificate issuance `candTotalUB19 u < natLB u`). -/
theorem deterministicIffZeroFallback19 {U : Type}
    (D0 : List U)
    (isFallback : U → Bool)
    (natLB candFastUB sunkUB rescueUB : U → Nat)
    (hSunkPos : ∀ u ∈ D0, isFallback u = true → 0 < sunkUB u)
    (hRescueHonest : ∀ u ∈ D0, isFallback u = true → natLB u ≤ rescueUB u) :
    (∀ u ∈ D0, candTotalUB19 isFallback candFastUB sunkUB rescueUB u < natLB u) ↔
    ((∀ u ∈ D0, isFallback u = false) ∧ (∀ u ∈ D0, candFastUB u < natLB u)) :=
  deterministicCertIffZeroFallback19 D0 isFallback natLB candFastUB sunkUB rescueUB
    hSunkPos hRescueHonest

theorem nonemptyFallbackBlocksDeterministicCert19 {U : Type}
    (D0 : List U)
    (isFallback : U → Bool)
    (natLB candFastUB sunkUB rescueUB : U → Nat)
    (hSunkPos : ∀ u ∈ D0, isFallback u = true → 0 < sunkUB u)
    (hRescueHonest : ∀ u ∈ D0, isFallback u = true → natLB u ≤ rescueUB u)
    (hExistsFb : ∃ u ∈ D0, isFallback u = true) :
    ¬ (∀ u ∈ D0, candTotalUB19 isFallback candFastUB sunkUB rescueUB u < natLB u) := by
  intro hAll
  have hIff := (deterministicCertIffZeroFallback19 D0 isFallback natLB candFastUB sunkUB rescueUB
    hSunkPos hRescueHonest).mp hAll
  rcases hExistsFb with ⟨u0, hu0, hFb0⟩
  have hFalse := hIff.1 u0 hu0
  rw [hFb0] at hFalse
  contradiction

/-- Actual physical slowness on a fallback trajectory under dual bounds (`candTotalLB19 > natUB`):
    when candidate incurs positive actual sunk lower bound `0 < sunkLB u` and full rescue lower bound
    `natUB u <= rescueLB u`, candidate LOWER bound strictly exceeds native UPPER bound, proving
    strict physical degradation `natActual u < candActual u`. -/
theorem fallbackActualStrictlyCostlierLB19 {U : Type}
    (isFallback : U → Bool)
    (natActual natUB candFastLB sunkLB rescueLB candActual : U → Nat) (u : U)
    (hFb : isFallback u = true)
    (hSunkLB : 0 < sunkLB u)
    (hRescueLB : natUB u ≤ rescueLB u)
    (hNatEncl : natActual u ≤ natUB u)
    (hCandEncl : candTotalLB19 isFallback candFastLB sunkLB rescueLB u ≤ candActual u) :
    natUB u < candTotalLB19 isFallback candFastLB sunkLB rescueLB u ∧
    natActual u < candActual u := by
  unfold candTotalLB19 at hCandEncl ⊢
  rw [hFb] at hCandEncl ⊢
  dsimp only at hCandEncl ⊢
  omega

/-- Actual physical slowness on a fallback trajectory under exact native replay:
    when fallback on `u` executes the same native baseline (`natActual u`) after expending positive
    candidate attempt/detection work `0 < sunkActual u` (plus `handoffActual u`), `natActual u < candActual u`. -/
theorem fallbackActualStrictlyCostlierExactReplay19 {U : Type}
    (natActual sunkActual handoffActual candActual : U → Nat) (u : U)
    (hSunkPos : 0 < sunkActual u)
    (hExactReplay : candActual u = sunkActual u + natActual u + handoffActual u) :
    natActual u < candActual u := by
  rw [hExactReplay]
  omega

/-- `1%`-fallback counterexample refuting the misuse of expected fallback rate as a per-trajectory bound:
    `99` fast cases cost `2 < 10`, `1` fallback case costs `2 + 10 = 12 > 10` (`1%` fallback probability,
    expected candidate cost `210 < 1000`), yet per-input deterministic certificate issuance fails AND
    actual cost on the fallback trajectory strictly exceeds native cost (`10 < 12`). -/
theorem onePercentFallbackRefutesTrajectoryBound19 :
    let D0 : List Bool := [false, true]
    let w : Bool → Nat := fun b => match b with | false => 99 | true => 1
    let isFb : Bool → Bool := fun b => b
    let natCost : Bool → Nat := fun _ => 10
    let fastCost : Bool → Nat := fun _ => 2
    let sunkCost : Bool → Nat := fun _ => 2
    let rescueCost : Bool → Nat := fun _ => 10
    w false + w true = 100 ∧
    w true = 1 ∧
    w false * candTotalUB19 isFb fastCost sunkCost rescueCost false +
      w true * candTotalUB19 isFb fastCost sunkCost rescueCost true = 210 ∧
    210 < (w false + w true) * 10 ∧
    natCost true < candTotalLB19 isFb fastCost sunkCost rescueCost true ∧
    ¬ (∀ u ∈ D0, candTotalUB19 isFb fastCost sunkCost rescueCost u < natCost u) := by
  dsimp only
  refine ⟨by omega, rfl, rfl, by omega, ?_, ?_⟩
  · unfold candTotalLB19
    dsimp only
    omega
  · apply nonemptyFallbackBlocksDeterministicCert19 [false, true] (fun b => b)
      (fun _ => 10) (fun _ => 2) (fun _ => 2) (fun _ => 10)
    · intro _ _ _
      omega
    · intro _ _ _
      omega
    · exact ⟨true, List.mem_cons_of_mem false List.mem_cons_self, rfl⟩

/-! ## 4. Finite-Distribution Covariance Identity, `{1, 100}` Counterexample & Regime Hierarchy -/

def totalMassNat19 {U : Type} (w : U → Nat) : List U → Nat
  | [] => 0
  | u :: us => w u + totalMassNat19 w us

def totalWeight19 {U : Type} (w : U → Nat) : List U → Int
  | [] => 0
  | u :: us => (w u : Int) + totalWeight19 w us

def eventWeight19 {U : Type} (w : U → Nat) (inF : U → Bool) : List U → Int
  | [] => 0
  | u :: us =>
    (match inF u with | true => (w u : Int) | false => 0) + eventWeight19 w inF us

def complWeight19 {U : Type} (w : U → Nat) (inF : U → Bool) : List U → Int
  | [] => 0
  | u :: us =>
    (match inF u with | true => 0 | false => (w u : Int)) + complWeight19 w inF us

def weightedSum19 {U : Type} (w : U → Nat) (C : U → Int) : List U → Int
  | [] => 0
  | u :: us => (w u : Int) * C u + weightedSum19 w C us

def eventWeightedSum19 {U : Type} (w : U → Nat) (inF : U → Bool) (C : U → Int) : List U → Int
  | [] => 0
  | u :: us =>
    (match inF u with | true => (w u : Int) * C u | false => 0) +
    eventWeightedSum19 w inF C us

def complWeightedSum19 {U : Type} (w : U → Nat) (inF : U → Bool) (C : U → Int) : List U → Int
  | [] => 0
  | u :: us =>
    (match inF u with | true => 0 | false => (w u : Int) * C u) +
    complWeightedSum19 w inF C us

def crossInner19 {U : Type} (w : U → Nat) (inF : U → Bool) (C : U → Int)
    (u : U) : List U → Int
  | [] => 0
  | v :: vs =>
    (match inF v with
     | true => 0
     | false => ((w u : Int) * (w v : Int)) * (C u - C v)) +
    crossInner19 w inF C u vs

/-- Exact double sum `\sum_{u \in F} \sum_{v \notin F} w(u) w(v) (C(u) - C(v))` over `outer x inner`. -/
def crossCovSum19 {U : Type} (w : U → Nat) (inF : U → Bool) (C : U → Int) :
    List U → List U → Int
  | [], _ => 0
  | u :: us, inner =>
    (match inF u with
     | true => crossInner19 w inF C u inner
     | false => 0) +
    crossCovSum19 w inF C us inner

private theorem totalWeight_split19 {U : Type} (w : U → Nat) (inF : U → Bool) (D : List U) :
    totalWeight19 w D = eventWeight19 w inF D + complWeight19 w inF D := by
  induction D with
  | nil => rfl
  | cons u us ih =>
    unfold totalWeight19 eventWeight19 complWeight19
    rw [ih]
    cases inF u <;> dsimp only <;> omega

private theorem weightedSum_split19 {U : Type}
    (w : U → Nat) (inF : U → Bool) (C : U → Int) (D : List U) :
    weightedSum19 w C D = eventWeightedSum19 w inF C D + complWeightedSum19 w inF C D := by
  induction D with
  | nil => rfl
  | cons u us ih =>
    unfold weightedSum19 eventWeightedSum19 complWeightedSum19
    rw [ih]
    cases inF u <;> dsimp only <;> omega

private theorem crossInner_eq19 {U : Type}
    (w : U → Nat) (inF : U → Bool) (C : U → Int) (u : U) (inner : List U) :
    crossInner19 w inF C u inner =
      ((w u : Int) * C u) * complWeight19 w inF inner -
      (w u : Int) * complWeightedSum19 w inF C inner := by
  induction inner with
  | nil =>
    unfold crossInner19 complWeight19 complWeightedSum19
    rw [Int.mul_zero, Int.mul_zero]
    rfl
  | cons v vs ih =>
    unfold crossInner19 complWeight19 complWeightedSum19
    rw [ih]
    cases hv : inF v with
    | true =>
      dsimp only
      rw [Int.zero_add, Int.zero_add, Int.zero_add]
    | false =>
      dsimp only
      let wu := (w u : Int)
      let wv := (w v : Int)
      let cu := C u
      let cv := C v
      let Wc := complWeight19 w inF vs
      let Sc := complWeightedSum19 w inF C vs
      have e1 : (wu * wv) * (cu - cv) = (wu * cu) * wv - wu * (wv * cv) := by
        rw [Int.mul_sub]
        have e1a : (wu * wv) * cu = (wu * cu) * wv := by
          rw [Int.mul_assoc, Int.mul_comm wv cu, ← Int.mul_assoc]
        have e1b : (wu * wv) * cv = wu * (wv * cv) := by
          rw [Int.mul_assoc]
        rw [e1a, e1b]
      have e2 : (wu * cu) * (wv + Wc) = (wu * cu) * wv + (wu * cu) * Wc :=
        Int.mul_add (wu * cu) wv Wc
      have e3 : wu * (wv * cv + Sc) = wu * (wv * cv) + wu * Sc :=
        Int.mul_add wu (wv * cv) Sc
      change (wu * wv) * (cu - cv) + ((wu * cu) * Wc - wu * Sc) =
        (wu * cu) * (wv + Wc) - wu * (wv * cv + Sc)
      rw [e1, e2, e3]
      omega

private theorem crossCovSum_eq19 {U : Type}
    (w : U → Nat) (inF : U → Bool) (C : U → Int) (outer inner : List U) :
    crossCovSum19 w inF C outer inner =
      eventWeightedSum19 w inF C outer * complWeight19 w inF inner -
      eventWeight19 w inF outer * complWeightedSum19 w inF C inner := by
  induction outer with
  | nil =>
    unfold crossCovSum19 eventWeightedSum19 eventWeight19
    rw [Int.zero_mul, Int.zero_mul]
    rfl
  | cons u us ih =>
    unfold crossCovSum19 eventWeightedSum19 eventWeight19
    rw [ih]
    cases hu : inF u with
    | false =>
      dsimp only
      rw [Int.zero_add, Int.zero_add, Int.zero_add]
    | true =>
      dsimp only
      rw [crossInner_eq19]
      let wu := (w u : Int)
      let cu := C u
      let Wc := complWeight19 w inF inner
      let Sc := complWeightedSum19 w inF C inner
      let Sf := eventWeightedSum19 w inF C us
      let Wf := eventWeight19 w inF us
      have d1 : (wu * cu + Sf) * Wc = (wu * cu) * Wc + Sf * Wc :=
        Int.add_mul (wu * cu) Sf Wc
      have d2 : (wu + Wf) * Sc = wu * Sc + Wf * Sc :=
        Int.add_mul wu Wf Sc
      change ((wu * cu) * Wc - wu * Sc) + (Sf * Wc - Wf * Sc) =
        (wu * cu + Sf) * Wc - (wu + Wf) * Sc
      rw [d1, d2]
      omega

/-- Exact denominator-cleared finite-distribution covariance identity:
    `W_P * \sum_{u \in F} w(u) C(u) = W_F * \sum_{u \in D} w(u) C(u) + \sum_{u \in F} \sum_{v \notin F} w(u) w(v) (C(u) - C(v))`. -/
theorem fallbackCovarianceIdentity19 {U : Type}
    (w : U → Nat) (inF : U → Bool) (C : U → Int) (D : List U) :
    totalWeight19 w D * eventWeightedSum19 w inF C D =
      eventWeight19 w inF D * weightedSum19 w C D + crossCovSum19 w inF C D D := by
  rw [totalWeight_split19 w inF D, weightedSum_split19 w inF C D, crossCovSum_eq19 w inF C D D]
  let Wf := eventWeight19 w inF D
  let Wc := complWeight19 w inF D
  let Sf := eventWeightedSum19 w inF C D
  let Sc := complWeightedSum19 w inF C D
  have m1 : (Wf + Wc) * Sf = Wf * Sf + Sf * Wc := by
    rw [Int.add_mul, Int.mul_comm Wc Sf]
  have m2 : Wf * (Sf + Sc) = Wf * Sf + Wf * Sc := Int.mul_add Wf Sf Sc
  change (Wf + Wc) * Sf = Wf * (Sf + Sc) + (Sf * Wc - Wf * Sc)
  rw [m1, m2]
  omega

/-- Whenever fallback events correlate positively with rescue cost (`0 < crossCovSum19`),
    the naive independent product `W_F * \sum_D w(u) C(u)` strictly underestimates true fallback cost. -/
theorem positiveCovUnderestimatesFallback19 {U : Type}
    (w : U → Nat) (inF : U → Bool) (C : U → Int) (D : List U)
    (hPosCov : 0 < crossCovSum19 w inF C D D) :
    eventWeight19 w inF D * weightedSum19 w C D <
      totalWeight19 w D * eventWeightedSum19 w inF C D := by
  have hId := fallbackCovarianceIdentity19 w inF C D
  omega

/-- Candidate integer cost decomposition `candFast u + 1_{u \in F} * fbPenalty u`. -/
def candDecompCostInt19 {U : Type} (inF : U → Bool) (candFast fbPenalty : U → Int) (u : U) : Int :=
  candFast u + (match inF u with | true => fbPenalty u | false => 0)

private theorem weightedSum_candDecomp19 {U : Type}
    (w : U → Nat) (inF : U → Bool) (candFast fbPenalty : U → Int) (D : List U) :
    weightedSum19 w (candDecompCostInt19 inF candFast fbPenalty) D =
      weightedSum19 w candFast D + eventWeightedSum19 w inF fbPenalty D := by
  induction D with
  | nil => rfl
  | cons u us ih =>
    unfold weightedSum19 eventWeightedSum19
    rw [ih]
    unfold candDecompCostInt19
    cases inF u with
    | false =>
      dsimp only
      rw [Int.add_zero]
      omega
    | true =>
      dsimp only
      rw [Int.mul_add]
      omega

private theorem weightedSum_diff19 {U : Type}
    (w : U → Nat) (A B : U → Int) (D : List U) :
    weightedSum19 w (fun u => A u - B u) D =
      weightedSum19 w A D - weightedSum19 w B D := by
  induction D with
  | nil => rfl
  | cons u us ih =>
    unfold weightedSum19
    rw [ih, Int.mul_sub]
    omega

/-- Exact expected break-even equivalence (critical hit-rate condition):
    expected candidate cost is strictly below expected native cost if and only if
    true correlated fallback expenditure `\sum_{u \in F} w(u) fbPenalty(u)` is strictly below
    fast-path gross saving `\sum_{u \in D} w(u) (natCost(u) - candFast(u))`. -/
theorem expectedFallbackBreakevenIff19 {U : Type}
    (w : U → Nat) (inF : U → Bool) (natCost candFast fbPenalty : U → Int) (D : List U) :
    weightedSum19 w (candDecompCostInt19 inF candFast fbPenalty) D < weightedSum19 w natCost D ↔
    eventWeightedSum19 w inF fbPenalty D < weightedSum19 w (fun u => natCost u - candFast u) D := by
  rw [weightedSum_candDecomp19, weightedSum_diff19]
  omega

private theorem eventWeightedSum_le_mul_max19 {U : Type}
    (w : U → Nat) (inF : U → Bool) (fbPenalty : U → Int)
    (maxPenalty : Int) (D : List U)
    (hEnv : ∀ u ∈ D, inF u = true → fbPenalty u ≤ maxPenalty) :
    eventWeightedSum19 w inF fbPenalty D ≤ eventWeight19 w inF D * maxPenalty := by
  induction D with
  | nil =>
    unfold eventWeightedSum19 eventWeight19
    rw [Int.zero_mul]
    omega
  | cons u us ih =>
    unfold eventWeightedSum19 eventWeight19
    have hTail := ih (fun v hv => hEnv v (List.mem_cons_of_mem u hv))
    cases hu : inF u with
    | false =>
      dsimp only
      rw [Int.zero_add, Int.zero_add]
      exact hTail
    | true =>
      dsimp only
      have hHead := Int.mul_le_mul_of_nonneg_left
        (hEnv u List.mem_cons_self hu) (show 0 ≤ (w u : Int) by omega)
      rw [Int.add_mul]
      omega

/-- Auditable upper-envelope sufficient condition: if every fallback penalty on `F` is bounded by
    `maxPenalty`, then `W_F * maxPenalty < \sum_{u \in D} w(u) (natCost(u) - candFast(u))` suffices
    for expected strict dominance without knowing the exact conditional fallback mean. -/
theorem boundedEnvelopeExpectedSaving19 {U : Type}
    (w : U → Nat) (inF : U → Bool) (natCost candFast fbPenalty : U → Int)
    (maxPenalty : Int) (D : List U)
    (hEnv : ∀ u ∈ D, inF u = true → fbPenalty u ≤ maxPenalty)
    (hGain : eventWeight19 w inF D * maxPenalty <
      weightedSum19 w (fun u => natCost u - candFast u) D) :
    weightedSum19 w (candDecompCostInt19 inF candFast fbPenalty) D < weightedSum19 w natCost D := by
  have hBound := eventWeightedSum_le_mul_max19 w inF fbPenalty maxPenalty D hEnv
  exact (expectedFallbackBreakevenIff19 w inF natCost candFast fbPenalty D).mpr (by omega)

/-- Equal-weight `{1, 100}` correlated fallback counterexample:
    `D = [false, true]` (`w = 1` each, `W_P = 2`) with `C_nat(false) = 1`, `C_nat(true) = 100`,
    fallback exclusively on hard task `F = {true}` (`W_F = 1`), and fast/sunk try cost `10`:
    1. `4 * E[1_F C_nat] = 200 > 101 = 4 * P(F) * E[C_nat]` (exact covariance term `= 99`);
    2. Naive independent product formula `4 * (10 + P(F) * E[C_nat]) = 141 < 202 = 4 * E[C_nat]`
       falsely claims a `30.2%` saving (`35.25 < 50.5`);
    3. True expected candidate cost `2 * E[C_cand] = 120 > 101 = 2 * E[C_nat]` (`60 > 50.5`) is strictly worse. -/
theorem correlatedFallbackCounterexample19 :
    let D : List Bool := [false, true]
    let w : Bool → Nat := fun _ => 1
    let inF : Bool → Bool := fun b => b
    let cNat : Bool → Int := fun b => match b with | false => 1 | true => 100
    let cFast : Bool → Int := fun _ => 10
    let cCand : Bool → Int := candDecompCostInt19 inF cFast cNat
    let Wp := totalWeight19 w D
    let Wf := eventWeight19 w inF D
    Wp * eventWeightedSum19 w inF cNat D = 200 ∧
    Wf * weightedSum19 w cNat D = 101 ∧
    crossCovSum19 w inF cNat D D = 99 ∧
    Wf * weightedSum19 w cNat D < Wp * eventWeightedSum19 w inF cNat D ∧
    (Wp * Wp) * 10 + Wf * weightedSum19 w cNat D = 141 ∧
    Wp * weightedSum19 w cNat D = 202 ∧
    (Wp * Wp) * 10 + Wf * weightedSum19 w cNat D < Wp * weightedSum19 w cNat D ∧
    weightedSum19 w cCand D = 120 ∧
    weightedSum19 w cNat D = 101 ∧
    weightedSum19 w cNat D < weightedSum19 w cCand D := by
  dsimp only
  decide

/-! ### Complete Three-Regime Dominance Hierarchy (Forward Implications & Three Separations) -/

/-- Regime I: Per-input deterministic strict dominance across all `u \in D`. -/
def DeterministicDominance19 {U : Type} (D : List U) (candCost natCost : U → Int) : Prop :=
  ∀ u ∈ D, candCost u < natCost u

/-- Probability mass of the strict-saving event `{u \in D | candCost u < natCost u}`. -/
def strictWinMass19 {U : Type} (w : U → Nat) (candCost natCost : U → Int) : List U → Nat
  | [] => 0
  | u :: us =>
    (if candCost u < natCost u then w u else 0) + strictWinMass19 w candCost natCost us

/-- Regime II: `(1 - delta)` high-probability strict dominance for rational `delta = deltaNum / deltaDen >= 0`
    (`P[candCost < natCost] >= 1 - deltaNum / deltaDen`, cleared of division and underflow). -/
def HighProbDominance19 {U : Type} (D : List U) (w : U → Nat)
    (candCost natCost : U → Int) (deltaNum deltaDen : Nat) : Prop :=
  0 < deltaDen ∧
  0 < totalMassNat19 w D ∧
  deltaDen * totalMassNat19 w D ≤
    deltaDen * strictWinMass19 w candCost natCost D + deltaNum * totalMassNat19 w D

/-- Regime III: Expected strict dominance on positive-total-weight finite distribution `(D, w)`. -/
def ExpectedDominance19 {U : Type} (D : List U) (w : U → Nat)
    (candCost natCost : U → Int) : Prop :=
  0 < totalMassNat19 w D ∧
  weightedSum19 w candCost D < weightedSum19 w natCost D

private theorem strictWinMass_eq_totalMass_of_det19 {U : Type}
    (D : List U) (w : U → Nat) (candCost natCost : U → Int)
    (hDet : DeterministicDominance19 D candCost natCost) :
    strictWinMass19 w candCost natCost D = totalMassNat19 w D := by
  induction D with
  | nil => rfl
  | cons u us ih =>
    unfold strictWinMass19 totalMassNat19
    have hu : candCost u < natCost u := hDet u List.mem_cons_self
    have hTail := ih (fun v hv => hDet v (List.mem_cons_of_mem u hv))
    rw [if_pos hu, hTail]

private theorem weightedSum_le_of_forall_le19 {U : Type}
    (D : List U) (w : U → Nat) (candCost natCost : U → Int)
    (hLe : ∀ u ∈ D, candCost u ≤ natCost u) :
    weightedSum19 w candCost D ≤ weightedSum19 w natCost D := by
  induction D with
  | nil =>
    unfold weightedSum19
    omega
  | cons u us ih =>
    unfold weightedSum19
    have hHead := Int.mul_le_mul_of_nonneg_left
      (hLe u List.mem_cons_self) (show 0 ≤ (w u : Int) by omega)
    have hTail := ih (fun v hv => hLe v (List.mem_cons_of_mem u hv))
    omega

private theorem weightedSum_lt_of_forall_lt19 {U : Type}
    (D : List U) (w : U → Nat) (candCost natCost : U → Int)
    (hPos : 0 < totalMassNat19 w D)
    (hDet : DeterministicDominance19 D candCost natCost) :
    weightedSum19 w candCost D < weightedSum19 w natCost D := by
  induction D with
  | nil =>
    unfold totalMassNat19 at hPos
    omega
  | cons u us ih =>
    unfold totalMassNat19 at hPos
    unfold weightedSum19
    cases hw : w u with
    | zero =>
      rw [hw] at hPos
      have hPosTail : 0 < totalMassNat19 w us := by omega
      have hTail := ih hPosTail (fun v hv => hDet v (List.mem_cons_of_mem u hv))
      have hZeroA : ((0 : Nat) : Int) * candCost u = 0 := Int.zero_mul (candCost u)
      have hZeroB : ((0 : Nat) : Int) * natCost u = 0 := Int.zero_mul (natCost u)
      rw [hZeroA, hZeroB]
      omega
    | succ k =>
      have hStep : candCost u + 1 ≤ natCost u := by
        have hLt := hDet u List.mem_cons_self
        omega
      have hMul := Int.mul_le_mul_of_nonneg_left hStep
        (show 0 ≤ ((k + 1 : Nat) : Int) by omega)
      rw [Int.mul_add, Int.mul_one] at hMul
      have hTailLe := weightedSum_le_of_forall_le19 us w candCost natCost
        (fun v hv => by
          have hLtV := hDet v (List.mem_cons_of_mem u hv)
          omega)
      omega

/-- Forward implication 1: on any positive-total-weight finite distribution, per-input deterministic
    strict dominance implies `(1 - delta)` high-probability dominance for every rational `delta >= 0`. -/
theorem deterministicImpliesHighProb19 {U : Type}
    (D : List U) (w : U → Nat) (candCost natCost : U → Int)
    (deltaNum deltaDen : Nat)
    (hDen : 0 < deltaDen)
    (hPos : 0 < totalMassNat19 w D)
    (hDet : DeterministicDominance19 D candCost natCost) :
    HighProbDominance19 D w candCost natCost deltaNum deltaDen := by
  unfold HighProbDominance19
  rw [strictWinMass_eq_totalMass_of_det19 D w candCost natCost hDet]
  exact ⟨hDen, hPos, by omega⟩

/-- Forward implication 2: on any positive-total-weight finite distribution, per-input deterministic
    strict dominance implies expected strict dominance. -/
theorem deterministicImpliesExpected19 {U : Type}
    (D : List U) (w : U → Nat) (candCost natCost : U → Int)
    (hPos : 0 < totalMassNat19 w D)
    (hDet : DeterministicDominance19 D candCost natCost) :
    ExpectedDominance19 D w candCost natCost :=
  ⟨hPos, weightedSum_lt_of_forall_lt19 D w candCost natCost hPos hDet⟩

/-- Combined forward implication: Regime I implies both Regime II (`forall delta >= 0`) and Regime III. -/
theorem deterministicImpliesBothRegimes19 {U : Type}
    (D : List U) (w : U → Nat) (candCost natCost : U → Int)
    (hPos : 0 < totalMassNat19 w D)
    (hDet : DeterministicDominance19 D candCost natCost) :
    (∀ deltaNum deltaDen, 0 < deltaDen →
      HighProbDominance19 D w candCost natCost deltaNum deltaDen) ∧
    ExpectedDominance19 D w candCost natCost :=
  ⟨fun dn dd hdd => deterministicImpliesHighProb19 D w candCost natCost dn dd hdd hPos hDet,
   deterministicImpliesExpected19 D w candCost natCost hPos hDet⟩

/-- Separation counterexample 1: expected dominance does NOT imply high-probability dominance
    (`10%` mass saves `10 vs 1000`, `90%` mass regresses `20 vs 10`: expected `19 < 109`,
    yet `P[cand < nat] = 0.10 < 0.90`). -/
theorem expectedNotImpliesHighProb19 :
    let D : List Bool := [false, true]
    let w : Bool → Nat := fun b => match b with | false => 1 | true => 9
    let cand : Bool → Int := fun b => match b with | false => 10 | true => 20
    let nat : Bool → Int := fun b => match b with | false => 1000 | true => 10
    ExpectedDominance19 D w cand nat ∧
    ¬ HighProbDominance19 D w cand nat 1 10 := by
  dsimp only
  unfold ExpectedDominance19 HighProbDominance19
  decide

/-- Separation counterexample 2: high-probability dominance does NOT imply expected dominance
    (`99%` mass saves `5 vs 10`, `1%` heavy-tail fallback spike costs `1000 vs 10`:
    `99%` quantile passes at `delta = 0.01`, yet expected cost `14.95 > 10` strictly degrades). -/
theorem highProbNotImpliesExpected19 :
    let D : List Bool := [false, true]
    let w : Bool → Nat := fun b => match b with | false => 99 | true => 1
    let cand : Bool → Int := fun b => match b with | false => 5 | true => 1000
    let nat : Bool → Int := fun _ => 10
    HighProbDominance19 D w cand nat 1 100 ∧
    ¬ ExpectedDominance19 D w cand nat := by
  dsimp only
  unfold HighProbDominance19 ExpectedDominance19
  decide

/-- Separation counterexample 3: joint expected AND `(1 - delta)` high-probability dominance
    still does NOT imply per-input deterministic dominance (`99%` mass saves `5 vs 10`,
    `1%` fallback costs `15 vs 10`: `99%` quantile and expected `5.10 < 10` both hold,
    yet deterministic dominance fails at `true`). -/
theorem expectedAndHighProbNotImpliesDeterministic19 :
    let D : List Bool := [false, true]
    let w : Bool → Nat := fun b => match b with | false => 99 | true => 1
    let cand : Bool → Int := fun b => match b with | false => 5 | true => 15
    let nat : Bool → Int := fun _ => 10
    ExpectedDominance19 D w cand nat ∧
    HighProbDominance19 D w cand nat 1 100 ∧
    ¬ DeterministicDominance19 D cand nat := by
  dsimp only
  refine ⟨by unfold ExpectedDominance19; decide, by unfold HighProbDominance19; decide, ?_⟩
  intro hDet
  have hBad := hDet true (List.mem_cons_of_mem false List.mem_cons_self)
  dsimp only at hBad
  omega

/-! ## 5. Certificate Criterion vs Concrete `MultiDAG19` Structural Saving & Hardware Obligations -/

/-- End-to-end cost certificate bundle separating the acceptance gate inequality (`CostCertificateCriterion19`)
    from constructive structural existence theorems. -/
structure CostCertificate19 where
  band         : HardwareBand19
  batchN       : Nat
  candOffUB    : OfflineCost19
  candRunUB    : CostVec19
  candRamPeak  : Nat
  candFastPeak : Nat
  natRunLB     : CostVec19
  ramCapBytes  : Nat
  deriving DecidableEq

/-- End-to-end cost certificate acceptance gate inequality:
    requires positive batch size, non-scalarized `MemGate19`, non-scalarized `HumanNonIncrease19`,
    and strict corner dominance `candCornerBatchUB19 < natCornerBatchLB19`. -/
def CostCertificateCriterion19 (cert : CostCertificate19) : Prop :=
  0 < cert.batchN ∧
  MemGate19 cert.candOffUB cert.candRunUB cert.candRamPeak cert.candFastPeak
    cert.ramCapBytes cert.band.fastCapBytes ∧
  HumanNonIncrease19 cert.candRunUB cert.natRunLB ∧
  candCornerBatchUB19 cert.band cert.batchN cert.candOffUB cert.candRunUB cert.natRunLB <
    natCornerBatchLB19 cert.band cert.batchN cert.candRunUB cert.natRunLB

theorem costCertificateSound19 (cert : CostCertificate19) (θ : HardwareTheta19)
    (candOffAct : OfflineCost19) (candAct natAct : CostVec19)
    (ramPeakAct fastPeakAct candActualTicks natActualTicks : Nat)
    (hCrit : CostCertificateCriterion19 cert)
    (hBand : InHardwareBand19 cert.band θ)
    (hOff : leOfflineCost19 candOffAct cert.candOffUB)
    (hCand : leCostVec19 candAct cert.candRunUB)
    (hNat : leCostVec19 cert.natRunLB natAct)
    (hRam : ramPeakAct ≤ cert.candRamPeak)
    (hFast : fastPeakAct ≤ cert.candFastPeak)
    (hCandPhys : candActualTicks ≤
      candBatchCeiling19 θ cert.band.fastCapBytes cert.batchN candOffAct candAct)
    (hNatPhys : natBatchFloor19 θ cert.batchN natAct ≤ natActualTicks) :
    MemGate19 candOffAct candAct ramPeakAct fastPeakAct cert.ramCapBytes cert.band.fastCapBytes ∧
    HumanNonIncrease19 candAct natAct ∧
    candActualTicks < natActualTicks :=
  rooflineBracketSound19 cert.band θ cert.batchN ramPeakAct cert.candRamPeak
    fastPeakAct cert.candFastPeak cert.ramCapBytes candOffAct cert.candOffUB
    candAct cert.candRunUB cert.natRunLB natAct candActualTicks natActualTicks
    hBand hOff hCand hNat hRam hFast hCrit.2.1 hCrit.2.2.1 hCandPhys hNatPhys hCrit.2.2.2

/-! ### Concrete Bounded-Array `MultiDAG19` Execution, Shared Fast `LayerNorm` & Widened Multi-Precision Billing -/

/-- Number of list-cell copies performed by `n` steps of naive `acc ++ [x]` tail-append
    (`0 + 1 + ... + (n - 1)`). -/
def listAppendCopyCount19 : Nat → Nat
  | 0 => 0
  | k + 1 => listAppendCopyCount19 k + k

/-- Quadratic `List` tail-append cost theorem: even on an `n`-node graph with zero edges (`|E| = 0`),
    naive `List` tail-append copies `n * (n - 1) / 2` cells (`2 * copies = n * (n - 1)`), proving why
    `O(|V| + |E|)` concrete billing must target bounded-array slot execution rather than `List` append. -/
theorem listTailAppendCopiesQuadratic19 (n : Nat) :
    2 * listAppendCopyCount19 n = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold listAppendCopyCount19
    rw [Nat.mul_add, ih]
    cases k with
    | zero => rfl
    | succ m =>
      have s1 : (m + 1) - 1 = m := by omega
      have s2 : (m + 2) - 1 = m + 1 := by omega
      change (m + 1) * ((m + 1) - 1) + 2 * (m + 1) = (m + 2) * ((m + 2) - 1)
      rw [s1, s2]
      have hR : (m + 2) * (m + 1) = (m + 1) * m + (m + 1) * 1 + 1 * (m + 1) := by
        rw [show m + 2 = (m + 1) + 1 by omega, Nat.add_mul, Nat.mul_add]
      rw [hR]
      omega

private theorem pow2Pos19 (b : Nat) : 1 ≤ 2 ^ b := by
  induction b with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ]
    omega

private theorem pow2Add19 (a b : Nat) : 2 ^ (a + b) = 2 ^ a * 2 ^ b := by
  induction b with
  | zero =>
    have hz : a + 0 = a := by omega
    have hp0 : 2 ^ 0 = 1 := rfl
    rw [hz, hp0]
    omega
  | succ m ih =>
    have hs : a + (m + 1) = (a + m) + 1 := by omega
    rw [hs, Nat.pow_succ, Nat.pow_succ, ih, Nat.mul_assoc]

private theorem natCastMul19 (a b : Nat) :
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

private theorem iabsSubLe19 (a b : Int) : iabs (a - b) ≤ iabs a + iabs b := by
  unfold iabs
  split <;> split <;> split <;> omega

private theorem expGapAux19 (d : Nat) : 4 * (d + 6) < 2 ^ (2 * d + 6) := by
  induction d with
  | zero => decide
  | succ m ih =>
    have hs : 2 * (m + 1) + 6 = ((2 * m + 6) + 1) + 1 := by omega
    rw [hs, Nat.pow_succ, Nat.pow_succ]
    omega

/-- Proves why unary decrement recursion on a variance value of scale `2^(2 * bw - 2)` grows
    exponentially in bitwidth `bw` and strictly exceeds linear `4 * (bw + 2)` step budgets for `bw >= 4`. -/
theorem refIntSqrtExponentialGap19 (bw : Nat) (hBw : 4 ≤ bw) :
    4 * (bw + 2) < 2 ^ (2 * bw - 2) := by
  have hAux := expGapAux19 (bw - 4)
  have hL : (bw - 4) + 6 = bw + 2 := by omega
  have hR : 2 * (bw - 4) + 6 = 2 * bw - 2 := by omega
  rw [hL, hR] at hAux
  exact hAux

/-- Bounded binary-search floor integer square-root loop executing exactly `steps` interval halvings. -/
def bisectSqrtInterval19 : Nat → Nat → Nat → Nat → Nat
  | 0, lo, _, _ => lo
  | steps + 1, lo, hi, n =>
    let mid := (lo + hi) / 2
    if mid * mid ≤ n then
      bisectSqrtInterval19 steps mid hi n
    else
      bisectSqrtInterval19 steps lo mid n

/-- Fast `accBits`-step binary-search integer square root (`O(accBits)` arithmetic ops). -/
def fastIntSqrt19 (accBits n : Nat) : Nat :=
  bisectSqrtInterval19 accBits 0 (2 ^ accBits) n

/-- Exact dynamic step counter for `bisectSqrtInterval19`. -/
def bisectSqrtSteps19 : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | steps + 1, lo, hi, n =>
    let mid := (lo + hi) / 2
    if mid * mid ≤ n then
      1 + bisectSqrtSteps19 steps mid hi n
    else
      1 + bisectSqrtSteps19 steps lo mid n

/-- Proves `bisectSqrtInterval19` executes in `steps` iterations independent of input magnitude `n`. -/
theorem bisectSqrtSteps19_eq (steps : Nat) :
    ∀ (lo hi n : Nat), bisectSqrtSteps19 steps lo hi n = steps := by
  induction steps with
  | zero =>
    intro _ _ _
    rfl
  | succ rem ih =>
    intro lo hi n
    unfold bisectSqrtSteps19
    dsimp only
    by_cases h : ((lo + hi) / 2) * ((lo + hi) / 2) ≤ n
    · rw [if_pos h, ih]
      omega
    · rw [if_neg h, ih]
      omega

private theorem bisectSqrtInterval19_spec (steps : Nat) :
    ∀ (lo hi n : Nat),
      hi = lo + 2 ^ steps →
      lo * lo ≤ n →
      n < hi * hi →
      bisectSqrtInterval19 steps lo hi n * bisectSqrtInterval19 steps lo hi n ≤ n ∧
      n < (bisectSqrtInterval19 steps lo hi n + 1) * (bisectSqrtInterval19 steps lo hi n + 1) := by
  induction steps with
  | zero =>
    intro lo hi n hHi hLo hHiSq
    unfold bisectSqrtInterval19
    have hp0 : 2 ^ 0 = 1 := rfl
    rw [hp0] at hHi
    rw [hHi] at hHiSq
    exact ⟨hLo, hHiSq⟩
  | succ rem ih =>
    intro lo hi n hHi hLo hHiSq
    unfold bisectSqrtInterval19
    dsimp only
    have hPow : 2 ^ (rem + 1) = 2 ^ rem + 2 ^ rem := by
      rw [Nat.pow_succ]
      omega
    rw [hPow] at hHi
    have hMidEq : (lo + hi) / 2 = lo + 2 ^ rem := by omega
    have hHiFromMid : hi = (lo + hi) / 2 + 2 ^ rem := by omega
    by_cases hCmp : ((lo + hi) / 2) * ((lo + hi) / 2) ≤ n
    · rw [if_pos hCmp]
      exact ih ((lo + hi) / 2) hi n hHiFromMid hCmp hHiSq
    · rw [if_neg hCmp]
      have hLtMid : n < ((lo + hi) / 2) * ((lo + hi) / 2) := by omega
      exact ih lo ((lo + hi) / 2) n hMidEq hLo hLtMid

private theorem floorSqrtUnique19 {s1 s2 n : Nat}
    (h1 : s1 * s1 ≤ n ∧ n < (s1 + 1) * (s1 + 1))
    (h2 : s2 * s2 ≤ n ∧ n < (s2 + 1) * (s2 + 1)) :
    s1 = s2 := by
  rcases h1 with ⟨h1Lo, h1Hi⟩
  rcases h2 with ⟨h2Lo, h2Hi⟩
  by_cases hlt1 : s1 < s2
  · have hle1 : s1 + 1 ≤ s2 := by omega
    have hm1 : (s1 + 1) * (s1 + 1) ≤ s2 * s2 := mul_le_mul_nat19 hle1 hle1
    omega
  · by_cases hlt2 : s2 < s1
    · have hle2 : s2 + 1 ≤ s1 := by omega
      have hm2 : (s2 + 1) * (s2 + 1) ≤ s1 * s1 := mul_le_mul_nat19 hle2 hle2
      omega
    · omega

/-- Exact equivalence between `O(accBits)` binary-search `fastIntSqrt19` and inductive reference
    `intSqrt19` whenever `n < (2 ^ accBits) * (2 ^ accBits)`. -/
theorem fastIntSqrt19_eq_intSqrt19 (accBits n : Nat)
    (hBound : n < (2 ^ accBits) * (2 ^ accBits)) :
    fastIntSqrt19 accBits n = intSqrt19 n := by
  unfold fastIntSqrt19
  have hHi : 2 ^ accBits = 0 + 2 ^ accBits := by omega
  have hLo : 0 * 0 ≤ n := by omega
  have hFast := bisectSqrtInterval19_spec accBits 0 (2 ^ accBits) n hHi hLo hBound
  exact floorSqrtUnique19 hFast (intSqrt19_spec n)

/-- Single-pass centered square accumulation sharing precomputed vector sum `sumX` once. -/
def sumSqCenteredShared19 (k : Nat) (sumX : Int) : List Int → Int
  | [] => 0
  | x :: rest =>
    let c := centerCoord19 k sumX x
    c * c + sumSqCenteredShared19 k sumX rest

private theorem sumSqCenteredShared19_eq (k : Nat) (sumX : Int) (ys : List Int) :
    sumSqCenteredShared19 k sumX ys = sumSqInt19 (ys.map (centerCoord19 k sumX)) := by
  induction ys with
  | nil => rfl
  | cons y rest ih =>
    simp only [sumSqCenteredShared19, List.map_cons, sumSqInt19, ih]

/-- Fast `O(k + accBits)` vector `LayerNorm` executor: computes `sumX`, centered variance `varNat`,
    and binary-search `fastIntSqrt19` ONCE per vector rather than recomputing them inside `xs.map`. -/
def execSharedLayerNormVec19 (accBits scaleDiv epsFloor : Nat)
    (gamma beta : Int) (xs : List Int) : List Int :=
  let k := xs.length
  let sumX := listSumInt xs
  let varNat := k * (sumSqCenteredShared19 k sumX xs).toNat
  let f := if epsFloor = 0 then 1 else epsFloor
  let sigma := (fastIntSqrt19 accBits (varNat + f * f) : Int)
  let den := sigma * effScale19 scaleDiv
  xs.map (fun xi =>
    beta + Delta.nearest den (gamma * (k : Int) * centerCoord19 k sumX xi))

/-- Widened half-variance bitwidth `bw + 2 * lnDimBits + 2` accommodating `4 * k^4 * M^2 + floor^2`. -/
def layerNormWidenedAccBits19 (bitWidth lnDimBits : Nat) : Nat :=
  bitWidth + 2 * lnDimBits + 2

/-- Widened dot-product accumulator bitwidth `2 * bw + fanBits + 1` accommodating fan-in sums. -/
def dotWidenedAccBits19 (bitWidth fanBits : Nat) : Nat :=
  2 * bitWidth + fanBits + 1

private theorem listSumIntIabsLe19 (ys : List Int) (mBound : Nat)
    (hB : ∀ y ∈ ys, iabs y ≤ (mBound : Int)) :
    iabs (listSumInt ys) ≤ ((ys.length * mBound : Nat) : Int) := by
  induction ys with
  | nil =>
    simp [listSumInt, iabs_zero]
  | cons y rest ih =>
    have hy : iabs y ≤ (mBound : Int) := hB y List.mem_cons_self
    have hRest := ih (fun z hz => hB z (List.mem_cons_of_mem y hz))
    simp only [listSumInt_cons, List.length_cons]
    have hTri := iabs_add_le y (listSumInt rest)
    have h1m : 1 * mBound = mBound := by omega
    rw [Nat.add_mul, h1m]
    omega

private theorem centerCoordIabsLe19 (k mBound : Nat) (sumX x : Int)
    (hSum : iabs sumX ≤ ((k * mBound : Nat) : Int))
    (hx : iabs x ≤ (mBound : Int)) :
    iabs (centerCoord19 k sumX x) ≤ ((2 * k * mBound : Nat) : Int) := by
  unfold centerCoord19
  have hSub := iabsSubLe19 ((k : Int) * x) sumX
  have hMul : iabs ((k : Int) * x) ≤ ((k * mBound : Nat) : Int) := by
    rw [iabs_mul, natCastMul19]
    have hkAbs : iabs (k : Int) = (k : Int) := by
      unfold iabs
      split <;> omega
    rw [hkAbs]
    exact Int.mul_le_mul_of_nonneg_left hx (by omega : 0 ≤ (k : Int))
  have h2Nat : 2 * k * mBound = k * mBound + k * mBound := by
    rw [Nat.mul_assoc 2 k mBound]
    omega
  have h2Cast : ((k * mBound + k * mBound : Nat) : Int) =
      ((k * mBound : Nat) : Int) + ((k * mBound : Nat) : Int) := by
    omega
  rw [h2Nat, h2Cast]
  omega

private theorem sqLeOfIabsLeNat19 (c : Int) (cBound : Nat)
    (hc : iabs c ≤ (cBound : Int)) :
    c * c ≤ ((cBound * cBound : Nat) : Int) := by
  have hEq : c * c = iabs c * iabs c := by
    unfold iabs
    split
    · rfl
    · exact (Int.neg_mul_neg c c).symm
  rw [hEq, natCastMul19]
  have h1 : iabs c * iabs c ≤ (cBound : Int) * iabs c :=
    Int.mul_le_mul_of_nonneg_right hc (iabs_nonneg c)
  have h2 : (cBound : Int) * iabs c ≤ (cBound : Int) * (cBound : Int) :=
    Int.mul_le_mul_of_nonneg_left hc (by omega : 0 ≤ (cBound : Int))
  exact Int.le_trans h1 h2

private theorem toNatLeOfLeNatCast19 (z : Int) (N : Nat) (h : z ≤ (N : Int)) :
    z.toNat ≤ N := by
  omega

private theorem sumSqCenteredLeNat19 (k mBound : Nat) (sumX : Int) (ys : List Int)
    (hSum : iabs sumX ≤ ((k * mBound : Nat) : Int))
    (hYs : ∀ y ∈ ys, iabs y ≤ (mBound : Int)) :
    sumSqCenteredShared19 k sumX ys ≤
      ((ys.length * ((2 * k * mBound) * (2 * k * mBound)) : Nat) : Int) := by
  induction ys with
  | nil =>
    simp [sumSqCenteredShared19]
  | cons y rest ih =>
    have hyC := centerCoordIabsLe19 k mBound sumX y hSum (hYs y List.mem_cons_self)
    have hySq := sqLeOfIabsLeNat19 (centerCoord19 k sumX y) (2 * k * mBound) hyC
    have hRest := ih (fun z hz => hYs z (List.mem_cons_of_mem y hz))
    simp only [sumSqCenteredShared19, List.length_cons]
    have h1u : 1 * ((2 * k * mBound) * (2 * k * mBound)) =
        (2 * k * mBound) * (2 * k * mBound) := by omega
    rw [Nat.add_mul, h1u]
    omega

/-- Proves the true widened intermediate `Int` magnitude and variance bitwidth bound for `LayerNorm`
    (`accBits = bitWidth + 2 * lnDimBits + 2`), together with exact semantic equivalence between
    single-pass shared `execSharedLayerNormVec19` and reference `fullLayerNormVec19`. -/
theorem execSharedLayerNormVec19_eq_and_bitBound19
    (bitWidth lnDimBits scaleDiv epsFloor : Nat)
    (gamma beta : Int) (xs : List Int)
    (hLen : xs.length ≤ 2 ^ lnDimBits)
    (hIn : ∀ x ∈ xs, iabs x ≤ ((2 ^ bitWidth : Nat) : Int))
    (hEps : (if epsFloor = 0 then 1 else epsFloor) ≤ 2 ^ (bitWidth + 2 * lnDimBits + 1)) :
    let accBits := layerNormWidenedAccBits19 bitWidth lnDimBits
    let f := if epsFloor = 0 then 1 else epsFloor
    (∀ x ∈ xs, iabs (centerCoord19 xs.length (listSumInt xs) x) ≤
      ((2 * xs.length * 2 ^ bitWidth : Nat) : Int)) ∧
    fullLayerNormVarNat19 xs + f * f < (2 ^ accBits) * (2 ^ accBits) ∧
    execSharedLayerNormVec19 accBits scaleDiv epsFloor gamma beta xs =
      fullLayerNormVec19 scaleDiv epsFloor gamma beta xs := by
  dsimp only
  let k := xs.length
  let mBound := 2 ^ bitWidth
  have hSum := listSumIntIabsLe19 xs mBound hIn
  have hCenterAll : ∀ x ∈ xs, iabs (centerCoord19 k (listSumInt xs) x) ≤
      ((2 * k * mBound : Nat) : Int) :=
    fun x hx => centerCoordIabsLe19 k mBound (listSumInt xs) x hSum (hIn x hx)
  have hSqShared := sumSqCenteredLeNat19 k mBound (listSumInt xs) xs hSum hIn
  have hSharedEq : sumSqCenteredShared19 k (listSumInt xs) xs =
      sumSqInt19 (centerVec19 xs) := by
    unfold centerVec19
    exact sumSqCenteredShared19_eq k (listSumInt xs) xs
  rw [hSharedEq] at hSqShared
  have hToNatLe : (sumSqInt19 (centerVec19 xs)).toNat ≤
      k * ((2 * k * mBound) * (2 * k * mBound)) :=
    toNatLeOfLeNatCast19 (sumSqInt19 (centerVec19 xs))
      (k * ((2 * k * mBound) * (2 * k * mBound))) hSqShared
  have hVarLe1 : fullLayerNormVarNat19 xs ≤
      k * (k * ((2 * k * mBound) * (2 * k * mBound))) := by
    unfold fullLayerNormVarNat19
    exact Nat.mul_le_mul_left k hToNatLe
  have hFactor : (2 * k * k * mBound) * (2 * k * k * mBound) =
      k * (k * ((2 * k * mBound) * (2 * k * mBound))) := by
    let u := 2 * k * mBound
    have hu : 2 * k * k * mBound = k * u := by
      rw [Nat.mul_comm (2 * k) k, Nat.mul_assoc]
    rw [hu, Nat.mul_assoc k u (k * u), ← Nat.mul_assoc u k u,
        Nat.mul_comm u k, Nat.mul_assoc k u u]
  rw [← hFactor] at hVarLe1
  let H := 2 ^ (bitWidth + 2 * lnDimBits + 1)
  have hBaseLeH : 2 * k * k * mBound ≤ H := by
    have hkSq : k * k ≤ 2 ^ lnDimBits * 2 ^ lnDimBits := mul_le_mul_nat19 hLen hLen
    have h2kSq : 2 * (k * k) ≤ 2 * (2 ^ lnDimBits * 2 ^ lnDimBits) :=
      Nat.mul_le_mul_left 2 hkSq
    have hProd : (2 * (k * k)) * mBound ≤ (2 * (2 ^ lnDimBits * 2 ^ lnDimBits)) * mBound :=
      Nat.mul_le_mul_right mBound h2kSq
    have hLhsAssoc : 2 * k * k * mBound = (2 * (k * k)) * mBound := by
      rw [Nat.mul_assoc 2 k k]
    have hHExpand : H = (2 * (2 ^ lnDimBits * 2 ^ lnDimBits)) * mBound := by
      change 2 ^ (bitWidth + 2 * lnDimBits + 1) =
        (2 * (2 ^ lnDimBits * 2 ^ lnDimBits)) * 2 ^ bitWidth
      rw [show bitWidth + 2 * lnDimBits + 1 = ((bitWidth + lnDimBits) + lnDimBits) + 1 by omega,
          Nat.pow_succ, pow2Add19 (bitWidth + lnDimBits) lnDimBits,
          pow2Add19 bitWidth lnDimBits,
          Nat.mul_comm ((2 ^ bitWidth * 2 ^ lnDimBits) * 2 ^ lnDimBits) 2,
          Nat.mul_assoc (2 ^ bitWidth) (2 ^ lnDimBits) (2 ^ lnDimBits),
          Nat.mul_comm (2 ^ bitWidth) (2 ^ lnDimBits * 2 ^ lnDimBits),
          ← Nat.mul_assoc 2 (2 ^ lnDimBits * 2 ^ lnDimBits) (2 ^ bitWidth)]
    rw [hLhsAssoc, hHExpand]
    exact hProd
  have hVarLeHSq : fullLayerNormVarNat19 xs ≤ H * H :=
    Nat.le_trans hVarLe1 (mul_le_mul_nat19 hBaseLeH hBaseLeH)
  let f := if epsFloor = 0 then 1 else epsFloor
  have hfSq : f * f ≤ H * H := mul_le_mul_nat19 hEps hEps
  have hHPos : 1 ≤ H := pow2Pos19 (bitWidth + 2 * lnDimBits + 1)
  have hHSqPos : 1 * 1 ≤ H * H := mul_le_mul_nat19 hHPos hHPos
  have hAccPow : 2 ^ layerNormWidenedAccBits19 bitWidth lnDimBits = H * 2 := by
    unfold layerNormWidenedAccBits19
    rw [show bitWidth + 2 * lnDimBits + 2 = (bitWidth + 2 * lnDimBits + 1) + 1 by omega,
        Nat.pow_succ]
  have hVarStrict :
      fullLayerNormVarNat19 xs + f * f <
      (2 ^ layerNormWidenedAccBits19 bitWidth lnDimBits) *
        (2 ^ layerNormWidenedAccBits19 bitWidth lnDimBits) := by
    rw [hAccPow]
    have hH2 : H * 2 = H + H := by omega
    rw [hH2, Nat.add_mul, Nat.mul_add]
    omega
  refine ⟨hCenterAll, hVarStrict, ?_⟩
  have hVarNatEq : k * (sumSqCenteredShared19 k (listSumInt xs) xs).toNat =
      fullLayerNormVarNat19 xs := by
    unfold fullLayerNormVarNat19
    rw [hSharedEq]
  have hFastEq :
      fastIntSqrt19 (layerNormWidenedAccBits19 bitWidth lnDimBits)
        (k * (sumSqCenteredShared19 k (listSumInt xs) xs).toNat + f * f) =
      intSqrt19 (fullLayerNormVarNat19 xs + f * f) := by
    rw [hVarNatEq]
    exact fastIntSqrt19_eq_intSqrt19 (layerNormWidenedAccBits19 bitWidth lnDimBits)
      (fullLayerNormVarNat19 xs + f * f) hVarStrict
  exact congrArg (fun (s : Nat) =>
    xs.map (fun xi =>
      beta + Delta.nearest ((s : Int) * effScale19 scaleDiv)
        (gamma * (xs.length : Int) * centerCoord19 xs.length (listSumInt xs) xi))) hFastEq

/-- Direct equivalence bridge aligning `GroupE19`'s widened accumulator formulas, binary-search
    `fastIntSqrt19`, and shared-once `execSharedLayerNormVec19` with `Spine19`'s `layerNormAccBits19`,
    `dotAccBits19`, `intSqrtFast19`, and `fullLayerNormVecFast19`. -/
theorem spineFastSqrtAndLayerNormBridge19
    (bw kBits fanBits accBits n scaleDiv epsFloor : Nat)
    (gamma beta : Int) (xs : List Int)
    (hSqrtDom : n < (2 ^ accBits) * (2 ^ accBits))
    (hk : xs.length ≤ 2 ^ kBits)
    (hcoords : ∀ x ∈ xs, iabs x ≤ ((2 ^ bw : Nat) : Int))
    (heps : epsFloor ≤ 2 ^ (bw + kBits)) :
    layerNormWidenedAccBits19 bw kBits = layerNormAccBits19 bw kBits ∧
    dotWidenedAccBits19 bw fanBits = dotAccBits19 bw fanBits ∧
    fastIntSqrt19 accBits n = intSqrtFast19 accBits n ∧
    execSharedLayerNormVec19 (layerNormWidenedAccBits19 bw kBits) scaleDiv epsFloor gamma beta xs =
      fullLayerNormVecFast19 (layerNormAccBits19 bw kBits) scaleDiv epsFloor gamma beta xs := by
  have hSqrtEq : fastIntSqrt19 accBits n = intSqrtFast19 accBits n :=
    (fastIntSqrt19_eq_intSqrt19 accBits n hSqrtDom).trans
      (intSqrtFast19_eq_intSqrt19 accBits n hSqrtDom).symm
  have hEpsWide : (if epsFloor = 0 then 1 else epsFloor) ≤ 2 ^ (bw + 2 * kBits + 1) := by
    by_cases h0 : epsFloor = 0
    · rw [if_pos h0]
      exact pow2Pos19 (bw + 2 * kBits + 1)
    · rw [if_neg h0]
      have hGrow : 2 ^ (bw + kBits) ≤ 2 ^ (bw + 2 * kBits + 1) := by
        have hSplit : 2 ^ (bw + 2 * kBits + 1) = 2 ^ (bw + kBits) * 2 ^ (kBits + 1) := by
          rw [show bw + 2 * kBits + 1 = (bw + kBits) + (kBits + 1) by omega,
              pow2Add19 (bw + kBits) (kBits + 1)]
        have hPos := pow2Pos19 (kBits + 1)
        have hMul := Nat.mul_le_mul_left (2 ^ (bw + kBits)) hPos
        rw [hSplit]
        omega
      exact Nat.le_trans heps hGrow
  have hGroupE := (execSharedLayerNormVec19_eq_and_bitBound19
    bw kBits scaleDiv epsFloor gamma beta xs hk hcoords hEpsWide).2.2
  have hSpine := fullLayerNormVecFast19_certified_on_bitBox19
    scaleDiv epsFloor bw kBits gamma beta xs hk hcoords heps
  exact ⟨rfl, rfl, hSqrtEq, hGroupE.trans hSpine.symm⟩

/-- Certified pre-rounding dot-product magnitude bound from `domainBox` capacities. -/
def boxBoundDotMag19 : List Int → List Cell18.Box → Int
  | [], _ => 0
  | _, [] => 0
  | w :: ws, bx :: bxs => iabs w * bx.mag + boxBoundDotMag19 ws bxs

private theorem dotIntLeBoxBoundMag19 (weights : List Int) :
    ∀ (boxes : List Cell18.Box) (pVals : List Int),
      checkDomainBoxes19 boxes pVals = true →
      iabs (dotInt weights pVals) ≤ boxBoundDotMag19 weights boxes := by
  induction weights with
  | nil =>
    intro _ _ _
    simp [dotInt, boxBoundDotMag19, iabs_zero]
  | cons w ws ih =>
    intro boxes pVals hBoxes
    cases boxes with
    | nil =>
      cases pVals with
      | nil => simp [dotInt, boxBoundDotMag19, iabs_zero]
      | cons _ _ => simp [checkDomainBoxes19] at hBoxes
    | cons bx bxs =>
      cases pVals with
      | nil => simp [checkDomainBoxes19] at hBoxes
      | cons x xs =>
        simp only [checkDomainBoxes19, Bool.and_eq_true, decide_eq_true_eq] at hBoxes
        have hMag : iabs x ≤ bx.mag := Cell18.magnitude bx x hBoxes.1
        have hTail := ih bxs xs hBoxes.2
        simp only [dotInt_cons, boxBoundDotMag19]
        have hTri := iabs_add_le (w * x) (dotInt ws xs)
        have hHead : iabs (w * x) ≤ iabs w * bx.mag := by
          rw [iabs_mul]
          exact Int.mul_le_mul_of_nonneg_left hMag (iabs_nonneg w)
        omega

private theorem boxBoundDotMagLeCap19 (bitWidth : Nat) (weights : List Int) :
    ∀ (boxes : List Cell18.Box),
      (∀ w ∈ weights, iabs w ≤ ((2 ^ bitWidth : Nat) : Int)) →
      (∀ bx ∈ boxes, bx.mag ≤ ((2 ^ bitWidth : Nat) : Int)) →
      boxBoundDotMag19 weights boxes ≤
        ((weights.length * (2 ^ bitWidth * 2 ^ bitWidth) : Nat) : Int) := by
  induction weights with
  | nil =>
    intro _ _ _
    simp [boxBoundDotMag19]
  | cons w ws ih =>
    intro boxes hW hB
    cases boxes with
    | nil =>
      unfold boxBoundDotMag19
      omega
    | cons bx bxs =>
      unfold boxBoundDotMag19
      have hw1 : iabs w ≤ ((2 ^ bitWidth : Nat) : Int) := hW w List.mem_cons_self
      have hbx1 : bx.mag ≤ ((2 ^ bitWidth : Nat) : Int) := hB bx List.mem_cons_self
      have hMagNonneg : 0 ≤ bx.mag := by
        unfold Cell18.Box.mag
        have hLo := iabs_nonneg bx.lo
        have hHi := iabs_nonneg bx.hi
        omega
      have hProd1 : iabs w * bx.mag ≤ ((2 ^ bitWidth : Nat) : Int) * bx.mag :=
        Int.mul_le_mul_of_nonneg_right hw1 hMagNonneg
      have hProd2 : ((2 ^ bitWidth : Nat) : Int) * bx.mag ≤
          ((2 ^ bitWidth : Nat) : Int) * ((2 ^ bitWidth : Nat) : Int) :=
        Int.mul_le_mul_of_nonneg_left hbx1 (by omega : 0 ≤ ((2 ^ bitWidth : Nat) : Int))
      rw [← natCastMul19 (2 ^ bitWidth) (2 ^ bitWidth)] at hProd2
      have hTail := ih bxs
        (fun w' hw' => hW w' (List.mem_cons_of_mem w hw'))
        (fun bx' hbx' => hB bx' (List.mem_cons_of_mem bx hbx'))
      simp only [List.length_cons]
      have h1 : 1 * (2 ^ bitWidth * 2 ^ bitWidth) = 2 ^ bitWidth * 2 ^ bitWidth := by omega
      rw [Nat.add_mul, h1]
      omega

/-- Proves that on any checked in-box `.affineDot` evaluation (`checkDomainBoxes19 boxes pVals = true`),
    the unrounded `Int` dot-product accumulator fits strictly inside `2 ^ (2 * bitWidth + fanBits + 1)`
    (`dotWidenedAccBits19 bitWidth fanBits`), justifying widened multi-precision accumulator billing. -/
theorem affineDotCertifiedAccBitBound19
    (bitWidth fanBits : Nat) (bias : Int) (weights : List Int)
    (boxes : List Cell18.Box) (pVals : List Int)
    (hFan : weights.length ≤ 2 ^ fanBits)
    (hBias : iabs bias ≤ ((2 ^ (2 * bitWidth + fanBits) : Nat) : Int))
    (hWeights : ∀ w ∈ weights, iabs w ≤ ((2 ^ bitWidth : Nat) : Int))
    (hBoxes : ∀ bx ∈ boxes, bx.mag ≤ ((2 ^ bitWidth : Nat) : Int))
    (hCheckedBoxes : checkDomainBoxes19 boxes pVals = true) :
    iabs (bias + dotInt weights pVals) ≤
      ((2 ^ dotWidenedAccBits19 bitWidth fanBits : Nat) : Int) := by
  have hTri := iabs_add_le bias (dotInt weights pVals)
  have hDot1 := dotIntLeBoxBoundMag19 weights boxes pVals hCheckedBoxes
  have hDot2 := boxBoundDotMagLeCap19 bitWidth weights boxes hWeights hBoxes
  have hNatCap : weights.length * (2 ^ bitWidth * 2 ^ bitWidth) ≤
      2 ^ (2 * bitWidth + fanBits) := by
    have hMul := Nat.mul_le_mul_right (2 ^ bitWidth * 2 ^ bitWidth) hFan
    have hPowEq : 2 ^ fanBits * (2 ^ bitWidth * 2 ^ bitWidth) =
        2 ^ (2 * bitWidth + fanBits) := by
      rw [show 2 * bitWidth + fanBits = (bitWidth + bitWidth) + fanBits by omega,
          pow2Add19 (bitWidth + bitWidth) fanBits,
          pow2Add19 bitWidth bitWidth,
          Nat.mul_comm]
    rw [hPowEq] at hMul
    exact hMul
  have hAccPow : 2 ^ dotWidenedAccBits19 bitWidth fanBits =
      2 ^ (2 * bitWidth + fanBits) + 2 ^ (2 * bitWidth + fanBits) := by
    unfold dotWidenedAccBits19
    rw [Nat.pow_succ]
    omega
  rw [hAccPow]
  omega

/-- Computable per-node weight, bias, fan-in, and domain-box magnitude check ensuring all operands
    respect `bitWidth` and widened accumulator width `dotWidenedAccBits19 bitWidth fanBits`. -/
def nodeWeightsAndBoxesFit19 (bitWidth fanBits : Nat) (node : MultiNode19) : Bool :=
  let elemCap : Int := ((2 ^ bitWidth : Nat) : Int)
  let biasCap : Int := ((2 ^ (2 * bitWidth + fanBits) : Nat) : Int)
  let boxesOk := node.domainBox.all (fun bx => decide (bx.mag ≤ elemCap))
  let fanOk := decide (node.parents.length ≤ 2 ^ fanBits)
  let opOk :=
    match node.op with
    | .affineDot _ bias weights =>
      decide (weights.length ≤ 2 ^ fanBits ∧ iabs bias ≤ biasCap) &&
      weights.all (fun w => decide (iabs w ≤ elemCap))
    | .constVal w => decide (iabs w ≤ elemCap)
    | _ => true
  boxesOk && fanOk && opOk

def DAGWeightsAndBoxesFitBitWidth19 (bitWidth fanBits : Nat) (g : MultiDAG19) : Bool :=
  g.all (nodeWeightsAndBoxesFit19 bitWidth fanBits)

/-- Outcome classifier ensuring primary DAG cost billing applies ONLY to checked in-box success
    runs (`evalMultiArrayChecked19 g inputs = some outArr`), routing `none` to fallback or abort. -/
def classifyCheckedArrayRun19 (g : MultiDAG19) (inputs : Array Int)
    (hasFallbackRescue : Bool) : OutcomeTag19 :=
  match evalMultiArrayChecked19 g inputs with
  | some _ => .primarySuccess
  | none => if hasFallbackRescue then .fallbackSuccess else .faultOrBudgetAbort

/-- Checked success-path-only soundness theorem:
    1. A run counts as an independent primary success if and only if `evalMultiArrayChecked19` returns `some`;
    2. Every `some outArr` run satisfies `WellFormedDAG19` (zero `getD 0` default, zero `dotInt` truncation),
       `AllNodesInDomainBox19`, and exact value agreement with `evalMulti19`. -/
theorem checkedSuccessPathOnlyBilling19 (g : MultiDAG19) (inputs : Array Int)
    (hasFallbackRescue : Bool) :
    ((classifyCheckedArrayRun19 g inputs hasFallbackRescue).isIndependentPrimary = true ↔
      ∃ outArr, evalMultiArrayChecked19 g inputs = some outArr) ∧
    (∀ outArr, evalMultiArrayChecked19 g inputs = some outArr →
      WellFormedDAG19 inputs.size g = true ∧
      AllNodesInDomainBox19 g inputs.toList = true ∧
      outArr.toList = evalMulti19 g inputs.toList) := by
  refine ⟨?_, ?_⟩
  · unfold classifyCheckedArrayRun19
    cases hRun : evalMultiArrayChecked19 g inputs with
    | none =>
      dsimp only
      constructor
      · intro hTrue
        cases hasFallbackRescue <;> contradiction
      · rintro ⟨_, hSome⟩
        contradiction
    | some arr =>
      dsimp only
      constructor
      · intro _
        exact ⟨arr, rfl⟩
      · intro _
        rfl
  · intro outArr hSome
    have hBridge := evalMultiArrayChecked19_toList_eq g inputs
    rw [hSome] at hBridge
    change some outArr.toList = evalMultiChecked19 g inputs.toList at hBridge
    exact evalMultiChecked19_sound hBridge.symm

def totalEdges19 : MultiDAG19 → Nat
  | [] => 0
  | node :: rest => node.parents.length + totalEdges19 rest

/-- Per-node resource billing for bounded-array checked execution (`evalMultiArrayChecked19`) of
    `MultiNode19`, incorporating widened multi-precision accumulator bitwidth
    `dotAccBits = dotWidenedAccBits19 bitWidth fanBits` for dot-product additions, post-dot
    `Delta.nearest` rounding, products, guarded quotients, and PWL interpolation. -/
def dagNodeArrayCost19 (wordBytes bitWidth fanBits roundCostCoeff : Nat)
    (node : MultiNode19) : CostVec19 :=
  let deg := node.parents.length
  let bitSq := bitWidth * bitWidth
  let dotAccBits := dotWidenedAccBits19 bitWidth fanBits
  let dotAccSq := dotAccBits * dotAccBits
  let slotBytes := (1 + deg) * wordBytes
  let slotCert := 1 + deg
  match node.op with
  | .inputSlot _ =>
    ⟨1, bitWidth, slotBytes + wordBytes, 0, slotCert, 0, 0⟩
  | .constVal _ =>
    ⟨1, bitWidth, slotBytes, 0, slotCert, 0, 0⟩
  | .affineDot _ _ weights =>
    ⟨weights.length + 1,
     weights.length * bitSq + weights.length * dotAccBits + roundCostCoeff * dotAccSq,
     slotBytes + weights.length * wordBytes, 0, slotCert, 0, 0⟩
  | .elemMul _ =>
    ⟨2, bitSq + roundCostCoeff * dotAccSq, slotBytes, 0, slotCert, 0, 0⟩
  | .layerNorm _ _ _ _ =>
    ⟨4, (3 + roundCostCoeff) * dotAccSq, slotBytes + 2 * wordBytes, 0, slotCert + 1, 0, 0⟩
  | .pwlUnary _ _ knots =>
    ⟨knots.length + 2, (knots.length + 2) * dotAccSq, slotBytes,
     2 * knots.length * wordBytes, slotCert, 0, 0⟩
  | .residualAdd =>
    ⟨deg, deg * dotAccBits, slotBytes, 0, slotCert, 0, 0⟩

def dagNodesCost19 (wordBytes bitWidth fanBits roundCostCoeff : Nat) : MultiDAG19 → CostVec19
  | [] => CostVec19.zero
  | node :: rest =>
    CostVec19.add (dagNodeArrayCost19 wordBytes bitWidth fanBits roundCostCoeff node)
      (dagNodesCost19 wordBytes bitWidth fanBits roundCostCoeff rest)

/-- Full resource accounting for shared-once `dimK`-vector `execSharedLayerNormVec19`
    (`lnAccBits = layerNormWidenedAccBits19 bitWidth lnDimBits`), billing centering, squaring,
    variance accumulation, `lnAccBits` binary-search `fastIntSqrt19` steps, and `Delta.nearest`
    normalization at widened multi-precision bit-cost `lnAccBits * lnAccBits`. -/
def fullVectorLayerNormCost19 (dimK bitWidth lnDimBits wordBytes : Nat) : CostVec19 :=
  let lnAccBits := layerNormWidenedAccBits19 bitWidth lnDimBits
  let lnAccSq := lnAccBits * lnAccBits
  { arithOps  := 8 * dimK + 3 * lnAccBits
    bitOps    := (6 * dimK + 3 * lnAccBits) * lnAccSq
    memBytes  := (4 * dimK + 4) * wordBytes
    lutBytes  := 0
    certOps   := 2 * dimK + 2 * lnAccBits + 1
    rescueOps := 0
    humanOps  := 0 }

/-- Complete single-pass execution cost upper bound for concrete checked bounded-array `MultiDAG19`
    evaluation (`numInputs` input buffer checks + all `g` nodes + `lnBlocks` shared fast `LayerNorm`
    blocks with widened `lnAccBits` and `dotAccBits` multi-precision bitwidth accounting). -/
def dagExecutionCostUB19
    (numInputs wordBytes bitWidth fanBits roundCostCoeff lnBlocks lnDim lnDimBits : Nat)
    (g : MultiDAG19) : CostVec19 :=
  let inputInit : CostVec19 := ⟨0, 0, numInputs * wordBytes, 0, numInputs, 0, 0⟩
  let lnTotal := CostVec19.scale lnBlocks
    (fullVectorLayerNormCost19 lnDim bitWidth lnDimBits wordBytes)
  CostVec19.add inputInit
    (CostVec19.add (dagNodesCost19 wordBytes bitWidth fanBits roundCostCoeff g) lnTotal)

abbrev dagArrayExecCostUB19 := dagExecutionCostUB19

private theorem costVec19ZeroAdd (v : CostVec19) :
    CostVec19.add CostVec19.zero v = v := by
  cases v
  unfold CostVec19.add CostVec19.zero
  simp only [Nat.zero_add]

private theorem costVec19AddAssoc (a b c : CostVec19) :
    CostVec19.add (CostVec19.add a b) c = CostVec19.add a (CostVec19.add b c) := by
  cases a; cases b; cases c
  unfold CostVec19.add
  simp only [Nat.add_assoc]

theorem dagNodesCost_append19 (wordBytes bitWidth fanBits roundCostCoeff : Nat)
    (g1 g2 : MultiDAG19) :
    dagNodesCost19 wordBytes bitWidth fanBits roundCostCoeff (g1 ++ g2) =
      CostVec19.add (dagNodesCost19 wordBytes bitWidth fanBits roundCostCoeff g1)
        (dagNodesCost19 wordBytes bitWidth fanBits roundCostCoeff g2) := by
  induction g1 with
  | nil =>
    simp only [List.nil_append, dagNodesCost19, costVec19ZeroAdd]
  | cons node rest ih =>
    simp only [List.cons_append, dagNodesCost19, ih, costVec19AddAssoc]

private theorem dagNodesCost_rescueZero19 (wordBytes bitWidth fanBits roundCostCoeff : Nat)
    (g : MultiDAG19) :
    (dagNodesCost19 wordBytes bitWidth fanBits roundCostCoeff g).rescueOps = 0 := by
  induction g with
  | nil => rfl
  | cons node rest ih =>
    unfold dagNodesCost19 CostVec19.add dagNodeArrayCost19
    cases node.op <;> dsimp only <;> omega

private theorem dagNodesCost_humanZero19 (wordBytes bitWidth fanBits roundCostCoeff : Nat)
    (g : MultiDAG19) :
    (dagNodesCost19 wordBytes bitWidth fanBits roundCostCoeff g).humanOps = 0 := by
  induction g with
  | nil => rfl
  | cons node rest ih =>
    unfold dagNodesCost19 CostVec19.add dagNodeArrayCost19
    cases node.op <;> dsimp only <;> omega

private theorem addMulSuccLeft19 (m u : Nat) : u + m * u = (m + 1) * u := by
  rw [Nat.add_mul m 1 u, Nat.one_mul, Nat.add_comm]

/-- Bounded-array checked execution performs at least `|V| + |E|` online well-formedness and
    domain-box checks in `certOps`. -/
theorem arrayDAGCertGeNodesPlusEdges19 (wordBytes bitWidth fanBits roundCostCoeff : Nat)
    (g : MultiDAG19) :
    g.length + totalEdges19 g ≤
      (dagNodesCost19 wordBytes bitWidth fanBits roundCostCoeff g).certOps := by
  induction g with
  | nil =>
    simp [totalEdges19, dagNodesCost19, CostVec19.zero]
  | cons node rest ih =>
    unfold totalEdges19 dagNodesCost19 CostVec19.add dagNodeArrayCost19
    rw [List.length_cons]
    cases node.op <;> dsimp only at ih ⊢ <;> omega

theorem fullVectorLayerNormCostStrictPos19 (dimK bitWidth lnDimBits wordBytes : Nat)
    (hDim : 0 < dimK) (hWord : 0 < wordBytes) :
    dimK < (fullVectorLayerNormCost19 dimK bitWidth lnDimBits wordBytes).arithOps ∧
    0 < (fullVectorLayerNormCost19 dimK bitWidth lnDimBits wordBytes).bitOps ∧
    0 < (fullVectorLayerNormCost19 dimK bitWidth lnDimBits wordBytes).memBytes ∧
    0 < (fullVectorLayerNormCost19 dimK bitWidth lnDimBits wordBytes).certOps := by
  unfold fullVectorLayerNormCost19 layerNormWidenedAccBits19
  dsimp only
  have hAccPos : 1 ≤ bitWidth + 2 * lnDimBits + 2 := by omega
  have hAccSq : 1 * 1 ≤ (bitWidth + 2 * lnDimBits + 2) * (bitWidth + 2 * lnDimBits + 2) :=
    mul_le_mul_nat19 hAccPos hAccPos
  have h6 : 1 ≤ 6 * dimK + 3 * (bitWidth + 2 * lnDimBits + 2) := by omega
  have hBitProd : 1 * 1 ≤
      (6 * dimK + 3 * (bitWidth + 2 * lnDimBits + 2)) *
        ((bitWidth + 2 * lnDimBits + 2) * (bitWidth + 2 * lnDimBits + 2)) :=
    mul_le_mul_nat19 h6 hAccSq
  have h4 : 1 ≤ 4 * dimK + 4 := by omega
  have hMemProd : 1 * 1 ≤ (4 * dimK + 4) * wordBytes :=
    mul_le_mul_nat19 h4 hWord
  omega

/-- Constructively builds concrete single-post-dot-rounded `.affineDot` output-head nodes in
    `MultiDAG19` for the grammar-permitted active vocabulary rows `(bias, weights)`. -/
def mkGrammarHeadNodes19 (parentIds : List Nat) (scaleDiv : Nat)
    (defaultBox : Cell18.Box) : List (Int × List Int) → MultiDAG19
  | [] => []
  | (bias, weights) :: rows =>
    { parents   := parentIds
      op        := .affineDot scaleDiv bias weights
      domainBox := List.replicate parentIds.length defaultBox
      localDef  := 1
      jacobian  := weights
      hessian2  := 0 } :: mkGrammarHeadNodes19 parentIds scaleDiv defaultBox rows

/-- Exact closed-form widened bounded-array `CostVec19` of `mkGrammarHeadNodes19`. -/
theorem dagNodesCost_mkGrammarHeadNodes19
    (wordBytes bitWidth fanBits roundCostCoeff scaleDiv outDim : Nat)
    (parentIds : List Nat) (defaultBox : Cell18.Box)
    (rows : List (Int × List Int))
    (hPar : parentIds.length = outDim)
    (hRows : ∀ r ∈ rows, r.2.length = outDim) :
    let bitSq := bitWidth * bitWidth
    let dotAcc := dotWidenedAccBits19 bitWidth fanBits
    let dotAccSq := dotAcc * dotAcc
    dagNodesCost19 wordBytes bitWidth fanBits roundCostCoeff
      (mkGrammarHeadNodes19 parentIds scaleDiv defaultBox rows) =
    { arithOps  := rows.length * (outDim + 1)
      bitOps    := rows.length * (outDim * bitSq + outDim * dotAcc + roundCostCoeff * dotAccSq)
      memBytes  := rows.length * ((2 * outDim + 1) * wordBytes)
      lutBytes  := 0
      certOps   := rows.length * (1 + outDim)
      rescueOps := 0
      humanOps  := 0 } := by
  dsimp only
  induction rows with
  | nil =>
    simp [mkGrammarHeadNodes19, dagNodesCost19, CostVec19.zero]
  | cons hd tl ih =>
    obtain ⟨bias, ws⟩ := hd
    have hHeadLen : ws.length = outDim := hRows (bias, ws) List.mem_cons_self
    have hTail := ih (fun r hr => hRows r (List.mem_cons_of_mem (bias, ws) hr))
    unfold mkGrammarHeadNodes19 dagNodesCost19
    rw [hTail]
    unfold dagNodeArrayCost19 CostVec19.add
    dsimp only
    rw [hPar, hHeadLen, List.length_cons]
    let rowBits := outDim * (bitWidth * bitWidth) +
      outDim * dotWidenedAccBits19 bitWidth fanBits +
      roundCostCoeff * (dotWidenedAccBits19 bitWidth fanBits * dotWidenedAccBits19 bitWidth fanBits)
    have f1 : (outDim + 1) + tl.length * (outDim + 1) = (tl.length + 1) * (outDim + 1) :=
      addMulSuccLeft19 tl.length (outDim + 1)
    have f2 : rowBits + tl.length * rowBits = (tl.length + 1) * rowBits :=
      addMulSuccLeft19 tl.length rowBits
    have f3 : ((1 + outDim) * wordBytes + outDim * wordBytes) +
        tl.length * ((2 * outDim + 1) * wordBytes) =
        (tl.length + 1) * ((2 * outDim + 1) * wordBytes) := by
      have hSlot : (1 + outDim) * wordBytes + outDim * wordBytes = (2 * outDim + 1) * wordBytes := by
        rw [← Nat.add_mul (1 + outDim) outDim wordBytes]
        exact congrArg (fun k => k * wordBytes) (by omega : (1 + outDim) + outDim = 2 * outDim + 1)
      rw [hSlot]
      exact addMulSuccLeft19 tl.length ((2 * outDim + 1) * wordBytes)
    have f5 : (1 + outDim) + tl.length * (1 + outDim) = (tl.length + 1) * (1 + outDim) :=
      addMulSuccLeft19 tl.length (1 + outDim)
    change CostVec19.mk
      ((outDim + 1) + tl.length * (outDim + 1))
      (rowBits + tl.length * rowBits)
      (((1 + outDim) * wordBytes + outDim * wordBytes) + tl.length * ((2 * outDim + 1) * wordBytes))
      0
      ((1 + outDim) + tl.length * (1 + outDim))
      0 0 =
      CostVec19.mk
      ((tl.length + 1) * (outDim + 1))
      ((tl.length + 1) * rowBits)
      ((tl.length + 1) * ((2 * outDim + 1) * wordBytes))
      0
      ((tl.length + 1) * (1 + outDim))
      0 0
    rw [f1, f2, f3, f5]

/-! ### Concrete Native Graph Lower-Bound & Candidate Offline Graph-Build Cost Functions -/

/-- Irreducible per-node native arithmetic, bit-op, and weight-read lower bound on a concrete `MultiNode19`. -/
def dagNodeNatCostLB19 (natWordBytes natBitWidth : Nat) (node : MultiNode19) : CostVec19 :=
  let wNatSq := natBitWidth * natBitWidth
  match node.op with
  | .inputSlot _ => CostVec19.zero
  | .constVal _ => CostVec19.zero
  | .affineDot _ _ weights =>
    ⟨weights.length, weights.length * wNatSq, weights.length * natWordBytes, 0, 0, 0, 0⟩
  | .elemMul _ =>
    ⟨1, wNatSq, 0, 0, 0, 0, 0⟩
  | .layerNorm _ _ _ _ =>
    ⟨3, 3 * wNatSq, 2 * natWordBytes, 0, 0, 0, 0⟩
  | .pwlUnary _ _ _ =>
    ⟨1, wNatSq, 0, 0, 0, 0, 0⟩
  | .residualAdd =>
    ⟨node.parents.length, node.parents.length * natBitWidth, 0, 0, 0, 0, 0⟩

def dagNatNodesCostLB19 (natWordBytes natBitWidth : Nat) : MultiDAG19 → CostVec19
  | [] => CostVec19.zero
  | node :: rest =>
    CostVec19.add (dagNodeNatCostLB19 natWordBytes natBitWidth node)
      (dagNatNodesCostLB19 natWordBytes natBitWidth rest)

theorem dagNatNodesCostLB_append19 (natWordBytes natBitWidth : Nat) (g1 g2 : MultiDAG19) :
    dagNatNodesCostLB19 natWordBytes natBitWidth (g1 ++ g2) =
      CostVec19.add (dagNatNodesCostLB19 natWordBytes natBitWidth g1)
        (dagNatNodesCostLB19 natWordBytes natBitWidth g2) := by
  induction g1 with
  | nil =>
    simp only [List.nil_append, dagNatNodesCostLB19, costVec19ZeroAdd]
  | cons node rest ih =>
    simp only [List.cons_append, dagNatNodesCostLB19, ih, costVec19AddAssoc]

theorem dagNatNodesCostLB_mkGrammarHeadNodes19
    (natWordBytes natBitWidth scaleDiv outDim : Nat)
    (parentIds : List Nat) (defaultBox : Cell18.Box)
    (rows : List (Int × List Int))
    (hRows : ∀ r ∈ rows, r.2.length = outDim) :
    dagNatNodesCostLB19 natWordBytes natBitWidth
      (mkGrammarHeadNodes19 parentIds scaleDiv defaultBox rows) =
    { arithOps  := rows.length * outDim
      bitOps    := rows.length * (outDim * (natBitWidth * natBitWidth))
      memBytes  := rows.length * (outDim * natWordBytes)
      lutBytes  := 0
      certOps   := 0
      rescueOps := 0
      humanOps  := 0 } := by
  induction rows with
  | nil =>
    simp [mkGrammarHeadNodes19, dagNatNodesCostLB19, CostVec19.zero]
  | cons hd tl ih =>
    obtain ⟨bias, ws⟩ := hd
    have hHeadLen : ws.length = outDim := hRows (bias, ws) List.mem_cons_self
    have hTail := ih (fun r hr => hRows r (List.mem_cons_of_mem (bias, ws) hr))
    unfold mkGrammarHeadNodes19 dagNatNodesCostLB19
    rw [hTail]
    unfold dagNodeNatCostLB19 CostVec19.add
    dsimp only
    rw [hHeadLen, List.length_cons]
    have g1 : outDim + tl.length * outDim = (tl.length + 1) * outDim :=
      addMulSuccLeft19 tl.length outDim
    have g2 : outDim * (natBitWidth * natBitWidth) +
        tl.length * (outDim * (natBitWidth * natBitWidth)) =
        (tl.length + 1) * (outDim * (natBitWidth * natBitWidth)) :=
      addMulSuccLeft19 tl.length (outDim * (natBitWidth * natBitWidth))
    have g3 : outDim * natWordBytes + tl.length * (outDim * natWordBytes) =
        (tl.length + 1) * (outDim * natWordBytes) :=
      addMulSuccLeft19 tl.length (outDim * natWordBytes)
    change CostVec19.mk
      (outDim + tl.length * outDim)
      (outDim * (natBitWidth * natBitWidth) + tl.length * (outDim * (natBitWidth * natBitWidth)))
      (outDim * natWordBytes + tl.length * (outDim * natWordBytes))
      0 0 0 0 =
      CostVec19.mk
      ((tl.length + 1) * outDim)
      ((tl.length + 1) * (outDim * (natBitWidth * natBitWidth)))
      ((tl.length + 1) * (outDim * natWordBytes))
      0 0 0 0
    rw [g1, g2, g3]

/-- Concrete native irreducible execution lower bound computed directly over `gNat : MultiDAG19`
    across `stepsK` steps (charging parameter weight bytes once per item, zero LUT/cert/fallback padding). -/
def dagNatExecCostLB19
    (stepsK natWordBytes natBitWidth lnBlocks outDim sharedToolCalls humanFlag : Nat)
    (gNat : MultiDAG19) : CostVec19 :=
  let nc := dagNatNodesCostLB19 natWordBytes natBitWidth gNat
  let lnArith := lnBlocks * (6 * outDim)
  let wNatSq := natBitWidth * natBitWidth
  { arithOps  := stepsK * (nc.arithOps + lnArith)
    bitOps    := stepsK * (nc.bitOps + lnArith * wNatSq)
    memBytes  := nc.memBytes + (lnBlocks * (2 * outDim)) * natWordBytes
    lutBytes  := 0
    certOps   := 0
    rescueOps := sharedToolCalls
    humanOps  := humanFlag }

/-- Concrete parameter & knot word count serialized inside `gCand : MultiDAG19`. -/
def nodeParamWords19 (node : MultiNode19) : Nat :=
  match node.op with
  | .inputSlot _ => 0
  | .constVal _ => 1
  | .affineDot _ _ weights => weights.length
  | .elemMul _ => 0
  | .layerNorm _ _ _ _ => 2
  | .pwlUnary _ _ knots => 2 * knots.length
  | .residualAdd => 0

def dagParamWords19 : MultiDAG19 → Nat
  | [] => 0
  | node :: rest => nodeParamWords19 node + dagParamWords19 rest

theorem dagParamWords_append19 (g1 g2 : MultiDAG19) :
    dagParamWords19 (g1 ++ g2) = dagParamWords19 g1 + dagParamWords19 g2 := by
  induction g1 with
  | nil =>
    simp only [List.nil_append, dagParamWords19, Nat.zero_add]
  | cons node rest ih =>
    simp only [List.cons_append, dagParamWords19, ih, Nat.add_assoc]

theorem dagParamWords_mkGrammarHeadNodes19
    (scaleDiv outDim : Nat) (parentIds : List Nat) (defaultBox : Cell18.Box)
    (rows : List (Int × List Int))
    (hRows : ∀ r ∈ rows, r.2.length = outDim) :
    dagParamWords19 (mkGrammarHeadNodes19 parentIds scaleDiv defaultBox rows) =
      rows.length * outDim := by
  induction rows with
  | nil =>
    simp [mkGrammarHeadNodes19, dagParamWords19]
  | cons hd tl ih =>
    obtain ⟨bias, ws⟩ := hd
    have hHeadLen : ws.length = outDim := hRows (bias, ws) List.mem_cons_self
    have hTail := ih (fun r hr => hRows r (List.mem_cons_of_mem (bias, ws) hr))
    unfold mkGrammarHeadNodes19 dagParamWords19 nodeParamWords19
    dsimp only
    rw [hHeadLen, hTail, List.length_cons]
    exact addMulSuccLeft19 tl.length outDim

/-- Concrete offline graph extraction, static `WellFormedDAG19` validation, PWL table synthesis,
    and resident asset byte cost computed directly over `gCand : MultiDAG19`. -/
def dagOfflineBuildCostUB19
    (candWordBytes extractBitsPerEdge lnBlocks outDim buildPeakFloorBytes : Nat)
    (gCand : MultiDAG19) : OfflineCost19 :=
  let graphSize := gCand.length + totalEdges19 gCand
  let totalWords := dagParamWords19 gCand + lnBlocks * (2 * outDim)
  { buildBitOps    := (graphSize + totalWords) * extractBitsPerEdge
    buildMemBytes  := (graphSize + totalWords) * candWordBytes
    buildPeakBytes := buildPeakFloorBytes + (graphSize + totalWords) * candWordBytes
    offCertOps     := graphSize + 1
    assetBytes     := totalWords * candWordBytes }

def nodeRetainedUnits19 (node : MultiNode19) : Nat :=
  match node.op with
  | .inputSlot _ => 0
  | .constVal _ => 0
  | .affineDot _ _ weights => weights.length
  | .elemMul _ => 1
  | .layerNorm _ _ _ _ => 3
  | .pwlUnary _ _ _ => 1
  | .residualAdd => 0

def dagRetainedUnits19 : MultiDAG19 → Nat
  | [] => 0
  | node :: rest => nodeRetainedUnits19 node + dagRetainedUnits19 rest

def nodeAddedBitOps19 (bitWidth fanBits roundCostCoeff : Nat) (node : MultiNode19) : Nat :=
  let wSq := bitWidth * bitWidth
  let dotAcc := dotWidenedAccBits19 bitWidth fanBits
  let dotAccSq := dotAcc * dotAcc
  match node.op with
  | .inputSlot _ => bitWidth
  | .constVal _ => bitWidth
  | .affineDot _ _ weights => weights.length * dotAcc + roundCostCoeff * dotAccSq
  | .elemMul _ => roundCostCoeff * dotAccSq
  | .layerNorm _ _ _ _ => 3 * (dotAccSq - wSq) + roundCostCoeff * dotAccSq
  | .pwlUnary _ _ knots => (dotAccSq - wSq) + (knots.length + 1) * dotAccSq
  | .residualAdd => node.parents.length * dotAcc

def dagAddedBitOps19 (bitWidth fanBits roundCostCoeff : Nat) : MultiDAG19 → Nat
  | [] => 0
  | node :: rest =>
    nodeAddedBitOps19 bitWidth fanBits roundCostCoeff node +
      dagAddedBitOps19 bitWidth fanBits roundCostCoeff rest

private theorem dagNodesBitOpsSplit19 (wordBytes bitWidth fanBits roundCostCoeff : Nat)
    (g : MultiDAG19) :
    (dagNodesCost19 wordBytes bitWidth fanBits roundCostCoeff g).bitOps =
      dagRetainedUnits19 g * (bitWidth * bitWidth) +
      dagAddedBitOps19 bitWidth fanBits roundCostCoeff g := by
  have hLe : bitWidth ≤ dotWidenedAccBits19 bitWidth fanBits := by
    unfold dotWidenedAccBits19
    omega
  have hSqLe : bitWidth * bitWidth ≤
      dotWidenedAccBits19 bitWidth fanBits * dotWidenedAccBits19 bitWidth fanBits :=
    mul_le_mul_nat19 hLe hLe
  induction g with
  | nil =>
    simp [dagNodesCost19, dagRetainedUnits19, dagAddedBitOps19, CostVec19.zero]
  | cons node rest ih =>
    unfold dagNodesCost19 dagRetainedUnits19 dagAddedBitOps19 CostVec19.add
    dsimp only
    rw [ih, Nat.add_mul]
    unfold dagNodeArrayCost19 nodeRetainedUnits19 nodeAddedBitOps19
    cases node.op with
    | inputSlot _ =>
      dsimp only
      omega
    | constVal _ =>
      dsimp only
      omega
    | affineDot _ _ weights =>
      dsimp only
      omega
    | elemMul _ =>
      dsimp only
      omega
    | layerNorm _ _ _ _ =>
      dsimp only
      have h3 :
          3 * (bitWidth * bitWidth) +
            3 * (dotWidenedAccBits19 bitWidth fanBits * dotWidenedAccBits19 bitWidth fanBits -
              bitWidth * bitWidth) =
          3 * (dotWidenedAccBits19 bitWidth fanBits * dotWidenedAccBits19 bitWidth fanBits) := by
        rw [← Nat.mul_add]
        exact congrArg (fun t => 3 * t) (by omega)
      rw [Nat.add_mul 3 roundCostCoeff
        (dotWidenedAccBits19 bitWidth fanBits * dotWidenedAccBits19 bitWidth fanBits), ← h3]
      omega
    | pwlUnary _ _ knots =>
      dsimp only
      have hK :
          (knots.length + 2) *
            (dotWidenedAccBits19 bitWidth fanBits * dotWidenedAccBits19 bitWidth fanBits) =
          1 * (dotWidenedAccBits19 bitWidth fanBits * dotWidenedAccBits19 bitWidth fanBits) +
            (knots.length + 1) *
              (dotWidenedAccBits19 bitWidth fanBits * dotWidenedAccBits19 bitWidth fanBits) := by
        rw [show knots.length + 2 = 1 + (knots.length + 1) by omega,
            Nat.add_mul 1 (knots.length + 1)]
      have h1 :
          1 * (bitWidth * bitWidth) +
            (dotWidenedAccBits19 bitWidth fanBits * dotWidenedAccBits19 bitWidth fanBits -
              bitWidth * bitWidth) =
          1 * (dotWidenedAccBits19 bitWidth fanBits * dotWidenedAccBits19 bitWidth fanBits) := by
        rw [Nat.one_mul, Nat.one_mul]
        omega
      rw [hK, ← h1]
      omega
    | residualAdd =>
      dsimp only
      omega

private theorem dagNatNodesBitOpsGeRetained19 (natWordBytes natBitWidth : Nat)
    (g : MultiDAG19) :
    dagRetainedUnits19 g * (natBitWidth * natBitWidth) ≤
      (dagNatNodesCostLB19 natWordBytes natBitWidth g).bitOps := by
  induction g with
  | nil =>
    unfold dagRetainedUnits19 dagNatNodesCostLB19 CostVec19.zero
    omega
  | cons node rest ih =>
    unfold dagRetainedUnits19 dagNatNodesCostLB19 CostVec19.add
    dsimp only
    rw [Nat.add_mul]
    unfold nodeRetainedUnits19 dagNodeNatCostLB19
    cases node.op <;> dsimp only <;> omega

/-! ### Structural Architecture Parameters Connected to Checked `evalMultiArrayChecked19` Execution -/

/-- Structural parameters of a grammar-sliced, single-post-dot-rounded (`MultiOp19.affineDot`),
    shared-once fast vector-LayerNorm operator graph over `stepsK >= 1` evaluation steps, with
    explicit `fanInBits` and `lnDimBits` determining widened accumulator bitwidths. -/
structure GrammarDotArch19 where
  numInputs               : Nat
  stepsK                  : Nat
  vocabTotal              : Nat
  activeRows              : Nat
  outDim                  : Nat
  fanInBits               : Nat := 1
  lnDimBits               : Nat := 1
  bodyMAC                 : Nat
  prunedBodyMAC           : Nat
  bodyWeightWords         : Nat
  prunedBodyWords         : Nat
  lnBlocks                : Nat
  natBitWidth             : Nat
  candBitWidth            : Nat
  natWordBytes            : Nat
  candWordBytes           : Nat
  trunkDotRows            : Nat
  roundCostCoeff          : Nat
  lutCallsPerStep         : Nat
  lutCostCoeff            : Nat
  lutWords                : Nat
  trunkSlotMoveWords      : Nat
  trunkCertOps            : Nat
  guardBitOpsPerStep      : Nat
  condFallbackBitOps      : Nat
  condFallbackBytes       : Nat
  sharedToolCalls         : Nat
  candFallbackRescueCalls : Nat
  humanFlag               : Nat
  offlineBuildBitOps      : Nat
  offlineBuildBytes       : Nat
  offlineCertOps          : Nat
  buildPeakBytes          : Nat
  runLiveWords            : Nat
  fastLiveWords           : Nat
  deriving DecidableEq

/-- Native per-step irreducible bit-square work units (trunk + full `LayerNorm` core + all `V` rows). -/
def natStepUnits19 (a : GrammarDotArch19) : Nat :=
  a.bodyMAC + a.lnBlocks * (6 * a.outDim) + a.outDim * a.vocabTotal

/-- Retained per-step bit-square work units shared by candidate and native. -/
def retainedStepUnits19 (a : GrammarDotArch19) : Nat :=
  (a.bodyMAC - a.prunedBodyMAC) + a.lnBlocks * (6 * a.outDim) + a.outDim * a.activeRows

/-- Eliminated per-step bit-square work units removed by trunk pruning and grammar output-row slicing. -/
def eliminatedStepUnits19 (a : GrammarDotArch19) : Nat :=
  a.prunedBodyMAC + a.outDim * (a.vocabTotal - a.activeRows)

/-- Candidate per-step added bit-ops beyond retained `candBitWidth^2` MACs, incorporating widened
    `dotAccBits = 2 * candBitWidth + fanInBits + 1` accumulator additions and post-dot rounding,
    plus widened `lnAccBits = candBitWidth + 2 * lnDimBits + 2` shared binary-search `LayerNorm`
    multi-precision growth, PWL LUT interpolation, and guards. -/
def addedStepBitOps19 (a : GrammarDotArch19) : Nat :=
  let wSq := a.candBitWidth * a.candBitWidth
  let dotAcc := dotWidenedAccBits19 a.candBitWidth a.fanInBits
  let dotAccSq := dotAcc * dotAcc
  let lnAcc := layerNormWidenedAccBits19 a.candBitWidth a.lnDimBits
  let lnAccSq := lnAcc * lnAcc
  ((a.bodyMAC - a.prunedBodyMAC) + a.activeRows * a.outDim) * dotAcc +
  (a.trunkDotRows + a.activeRows) * (a.roundCostCoeff * dotAccSq) +
  a.lnBlocks * ((6 * a.outDim) * (lnAccSq - wSq) + (3 * lnAcc) * lnAccSq) +
  (a.lutCallsPerStep * a.lutCostCoeff) * dotAccSq +
  a.guardBitOpsPerStep

/-- Native irreducible lower-bound `CostVec19` derived from `GrammarDotArch19`
    (`rescueOps := a.sharedToolCalls`, zero padding from candidate fallback rescues). -/
def natLBFromGrammarArch19 (a : GrammarDotArch19) : CostVec19 :=
  { arithOps  := a.stepsK * natStepUnits19 a
    bitOps    := a.stepsK * (natStepUnits19 a * (a.natBitWidth * a.natBitWidth))
    memBytes  := (a.bodyWeightWords + a.lnBlocks * (2 * a.outDim) + a.outDim * a.vocabTotal) * a.natWordBytes
    lutBytes  := 0
    certOps   := 0
    rescueOps := a.sharedToolCalls
    humanOps  := a.humanFlag }

/-- Candidate total upper-bound `CostVec19` aligned with `stepsK` checked bounded-array
    `dagExecutionCostUB19` invocations (with widened `dotAccBits` and `lnAccBits`) plus fallback envelope. -/
def candUBFromGrammarArch19 (a : GrammarDotArch19) : CostVec19 :=
  let wSq := a.candBitWidth * a.candBitWidth
  let lnAcc := layerNormWidenedAccBits19 a.candBitWidth a.lnDimBits
  { arithOps  := a.stepsK * ((a.bodyMAC - a.prunedBodyMAC) + a.trunkDotRows + a.lutCallsPerStep +
                   a.lnBlocks * (8 * a.outDim + 3 * lnAcc) + a.activeRows * (a.outDim + 1))
    bitOps    := a.stepsK * (retainedStepUnits19 a * wSq + addedStepBitOps19 a) + a.condFallbackBitOps
    memBytes  := a.stepsK * ((a.numInputs + a.trunkSlotMoveWords +
                   a.lnBlocks * (4 * a.outDim + 4) + a.activeRows * (2 * a.outDim + 1)) * a.candWordBytes) +
                 a.condFallbackBytes
    lutBytes  := a.stepsK * (a.lutWords * a.candWordBytes)
    certOps   := a.stepsK * (a.numInputs + a.trunkCertOps +
                   a.lnBlocks * (2 * a.outDim + 2 * lnAcc + 1) + a.activeRows * (1 + a.outDim))
    rescueOps := a.sharedToolCalls + a.candFallbackRescueCalls
    humanOps  := a.humanFlag }

def candOffFromGrammarArch19 (a : GrammarDotArch19) : OfflineCost19 :=
  let survWeightWords := (a.bodyWeightWords - a.prunedBodyWords) +
    a.lnBlocks * (2 * a.outDim) + a.outDim * a.activeRows
  { buildBitOps    := a.offlineBuildBitOps
    buildMemBytes  := a.offlineBuildBytes
    buildPeakBytes := a.buildPeakBytes
    offCertOps     := a.offlineCertOps
    assetBytes     := survWeightWords * a.candWordBytes }

def certFromGrammarArch19 (a : GrammarDotArch19) (b : HardwareBand19)
    (batchN ramCapBytes : Nat) : CostCertificate19 :=
  { band         := b
    batchN       := batchN
    candOffUB    := candOffFromGrammarArch19 a
    candRunUB    := candUBFromGrammarArch19 a
    candRamPeak  := a.runLiveWords * a.candWordBytes
    candFastPeak := a.fastLiveWords * a.candWordBytes
    natRunLB     := natLBFromGrammarArch19 a
    ramCapBytes  := ramCapBytes }

/-- Structural budget compliance of a concrete trunk `gTrunk : MultiDAG19` with `GrammarDotArch19`
    under widened `dotAccBits` multi-precision node billing. -/
def TrunkFitsGrammarArch19 (a : GrammarDotArch19) (gTrunk : MultiDAG19) : Prop :=
  let tc := dagNodesCost19 a.candWordBytes a.candBitWidth a.fanInBits a.roundCostCoeff gTrunk
  let wSq := a.candBitWidth * a.candBitWidth
  let dotAcc := dotWidenedAccBits19 a.candBitWidth a.fanInBits
  let dotAccSq := dotAcc * dotAcc
  tc.arithOps ≤ (a.bodyMAC - a.prunedBodyMAC) + a.trunkDotRows + a.lutCallsPerStep ∧
  tc.bitOps ≤ (a.bodyMAC - a.prunedBodyMAC) * wSq +
    (a.bodyMAC - a.prunedBodyMAC) * dotAcc +
    a.trunkDotRows * (a.roundCostCoeff * dotAccSq) +
    (a.lutCallsPerStep * a.lutCostCoeff) * dotAccSq +
    a.guardBitOpsPerStep ∧
  tc.memBytes ≤ a.trunkSlotMoveWords * a.candWordBytes ∧
  tc.lutBytes ≤ a.lutWords * a.candWordBytes ∧
  tc.certOps ≤ a.trunkCertOps ∧
  tc.rescueOps = 0 ∧
  tc.humanOps = 0

private theorem grammarStepBitBoundAux19
    (trunkBits bodyRet activeRows outDim trunkDotRows roundCoeff
     lnBlocks lutCalls lutCoeff guardBits condFbBits stepsK
     wSq dotAcc dotAccSq lnAcc lnAccSq : Nat)
    (hSqLeLn : wSq ≤ lnAccSq)
    (htBit : trunkBits ≤ bodyRet * wSq + bodyRet * dotAcc +
      trunkDotRows * (roundCoeff * dotAccSq) +
      (lutCalls * lutCoeff) * dotAccSq + guardBits) :
    stepsK * (0 + (trunkBits +
      activeRows * (outDim * wSq + outDim * dotAcc + roundCoeff * dotAccSq) +
      lnBlocks * ((6 * outDim + 3 * lnAcc) * lnAccSq))) + condFbBits ≤
    stepsK * ((bodyRet + lnBlocks * (6 * outDim) + outDim * activeRows) * wSq +
      ((bodyRet + activeRows * outDim) * dotAcc +
       (trunkDotRows + activeRows) * (roundCoeff * dotAccSq) +
       lnBlocks * ((6 * outDim) * (lnAccSq - wSq) + (3 * lnAcc) * lnAccSq) +
       (lutCalls * lutCoeff) * dotAccSq + guardBits)) + condFbBits := by
  have hHead :
      activeRows * (outDim * wSq + outDim * dotAcc + roundCoeff * dotAccSq) =
      (outDim * activeRows) * wSq + (activeRows * outDim) * dotAcc +
      activeRows * (roundCoeff * dotAccSq) := by
    have hc : (activeRows * outDim) * wSq = (outDim * activeRows) * wSq := by
      rw [Nat.mul_comm activeRows outDim]
    rw [Nat.mul_add activeRows (outDim * wSq + outDim * dotAcc) (roundCoeff * dotAccSq),
        Nat.mul_add activeRows (outDim * wSq) (outDim * dotAcc),
        ← Nat.mul_assoc activeRows outDim wSq,
        ← Nat.mul_assoc activeRows outDim dotAcc,
        hc]
  have hLn1 :
      (6 * outDim + 3 * lnAcc) * lnAccSq =
      (6 * outDim) * wSq + ((6 * outDim) * (lnAccSq - wSq) + (3 * lnAcc) * lnAccSq) := by
    rw [Nat.add_mul (6 * outDim) (3 * lnAcc) lnAccSq]
    have h6 : (6 * outDim) * lnAccSq =
        (6 * outDim) * wSq + (6 * outDim) * (lnAccSq - wSq) := by
      rw [← Nat.mul_add (6 * outDim) wSq (lnAccSq - wSq)]
      exact congrArg (fun t => (6 * outDim) * t) (by omega : lnAccSq = wSq + (lnAccSq - wSq))
    rw [h6, Nat.add_assoc]
  have hLn :
      lnBlocks * ((6 * outDim + 3 * lnAcc) * lnAccSq) =
      (lnBlocks * (6 * outDim)) * wSq +
      lnBlocks * ((6 * outDim) * (lnAccSq - wSq) + (3 * lnAcc) * lnAccSq) := by
    rw [hLn1,
        Nat.mul_add lnBlocks ((6 * outDim) * wSq)
          ((6 * outDim) * (lnAccSq - wSq) + (3 * lnAcc) * lnAccSq),
        ← Nat.mul_assoc lnBlocks (6 * outDim) wSq]
  have hRhs :
      (bodyRet + lnBlocks * (6 * outDim) + outDim * activeRows) * wSq +
      ((bodyRet + activeRows * outDim) * dotAcc +
       (trunkDotRows + activeRows) * (roundCoeff * dotAccSq) +
       lnBlocks * ((6 * outDim) * (lnAccSq - wSq) + (3 * lnAcc) * lnAccSq) +
       (lutCalls * lutCoeff) * dotAccSq + guardBits) =
      (bodyRet * wSq + bodyRet * dotAcc +
       trunkDotRows * (roundCoeff * dotAccSq) +
       (lutCalls * lutCoeff) * dotAccSq + guardBits) +
      ((outDim * activeRows) * wSq + (activeRows * outDim) * dotAcc +
       activeRows * (roundCoeff * dotAccSq)) +
      ((lnBlocks * (6 * outDim)) * wSq +
       lnBlocks * ((6 * outDim) * (lnAccSq - wSq) + (3 * lnAcc) * lnAccSq)) := by
    rw [Nat.add_mul (bodyRet + lnBlocks * (6 * outDim)) (outDim * activeRows) wSq,
        Nat.add_mul bodyRet (lnBlocks * (6 * outDim)) wSq,
        Nat.add_mul bodyRet (activeRows * outDim) dotAcc,
        Nat.add_mul trunkDotRows activeRows (roundCoeff * dotAccSq)]
    omega
  rw [hHead, hLn, hRhs]
  have hStep :
      0 + (trunkBits +
        ((outDim * activeRows) * wSq + (activeRows * outDim) * dotAcc +
         activeRows * (roundCoeff * dotAccSq)) +
        ((lnBlocks * (6 * outDim)) * wSq +
         lnBlocks * ((6 * outDim) * (lnAccSq - wSq) + (3 * lnAcc) * lnAccSq))) ≤
      (bodyRet * wSq + bodyRet * dotAcc +
       trunkDotRows * (roundCoeff * dotAccSq) +
       (lutCalls * lutCoeff) * dotAccSq + guardBits) +
      ((outDim * activeRows) * wSq + (activeRows * outDim) * dotAcc +
       activeRows * (roundCoeff * dotAccSq)) +
      ((lnBlocks * (6 * outDim)) * wSq +
       lnBlocks * ((6 * outDim) * (lnAccSq - wSq) + (3 * lnAcc) * lnAccSq)) := by
    omega
  have hMul := Nat.mul_le_mul_left stepsK hStep
  omega

/-- Binds `candUBFromGrammarArch19` strictly to the checked in-box success path
    (`evalMultiArrayChecked19 gCand inputs = some outArr` and `DAGWeightsAndBoxesFitBitWidth19`)
    of `gCand = gTrunk ++ mkGrammarHeadNodes19 ... activeRowList`, proving both checked execution
    integrity and `leCostVec19` under widened `dotAccBits` and `lnAccBits` billing. -/
theorem dagExecutionBoundedByGrammarArch19
    (a : GrammarDotArch19)
    (gTrunk : MultiDAG19)
    (parentIds : List Nat) (scaleDiv : Nat) (defaultBox : Cell18.Box)
    (activeRowList : List (Int × List Int))
    (inputs : Array Int) (outArr : Array Int)
    (hChecked : evalMultiArrayChecked19
      (gTrunk ++ mkGrammarHeadNodes19 parentIds scaleDiv defaultBox activeRowList) inputs = some outArr)
    (hFitBits : DAGWeightsAndBoxesFitBitWidth19 a.candBitWidth a.fanInBits
      (gTrunk ++ mkGrammarHeadNodes19 parentIds scaleDiv defaultBox activeRowList) = true)
    (hInSize : inputs.size = a.numInputs)
    (hTrunk : TrunkFitsGrammarArch19 a gTrunk)
    (hActiveLen : activeRowList.length = a.activeRows)
    (hParLen : parentIds.length = a.outDim)
    (hRowWidths : ∀ r ∈ activeRowList, r.2.length = a.outDim) :
    let gCand := gTrunk ++ mkGrammarHeadNodes19 parentIds scaleDiv defaultBox activeRowList
    let stepExec := dagExecutionCostUB19 a.numInputs a.candWordBytes a.candBitWidth
      a.fanInBits a.roundCostCoeff a.lnBlocks a.outDim a.lnDimBits gCand
    let caseEnvelope : CostVec19 :=
      ⟨0, a.condFallbackBitOps, a.condFallbackBytes, 0, 0,
       a.sharedToolCalls + a.candFallbackRescueCalls, a.humanFlag⟩
    WellFormedDAG19 a.numInputs gCand = true ∧
    AllNodesInDomainBox19 gCand inputs.toList = true ∧
    outArr.toList = evalMulti19 gCand inputs.toList ∧
    DAGWeightsAndBoxesFitBitWidth19 a.candBitWidth a.fanInBits gCand = true ∧
    leCostVec19 (CostVec19.add (CostVec19.scale a.stepsK stepExec) caseEnvelope)
      (candUBFromGrammarArch19 a) := by
  dsimp only
  let gCand := gTrunk ++ mkGrammarHeadNodes19 parentIds scaleDiv defaultBox activeRowList
  have hSound := (checkedSuccessPathOnlyBilling19 gCand inputs false).2 outArr hChecked
  rw [hInSize] at hSound
  refine ⟨hSound.1, hSound.2.1, hSound.2.2, hFitBits, ?_⟩
  unfold TrunkFitsGrammarArch19 at hTrunk
  dsimp only at hTrunk
  unfold dagExecutionCostUB19 fullVectorLayerNormCost19 candUBFromGrammarArch19
    retainedStepUnits19 addedStepBitOps19
  rw [dagNodesCost_append19,
      dagNodesCost_mkGrammarHeadNodes19 a.candWordBytes a.candBitWidth a.fanInBits a.roundCostCoeff
        scaleDiv a.outDim parentIds defaultBox activeRowList hParLen hRowWidths,
      hActiveLen]
  unfold leCostVec19 CostVec19.add CostVec19.scale
  dsimp only
  rcases hTrunk with ⟨htArith, htBit, htMem, htLut, htCert, htRes, htHum⟩
  let lnAcc := layerNormWidenedAccBits19 a.candBitWidth a.lnDimBits
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have s1 : 0 + ((dagNodesCost19 a.candWordBytes a.candBitWidth a.fanInBits a.roundCostCoeff gTrunk).arithOps +
        a.activeRows * (a.outDim + 1) + a.lnBlocks * (8 * a.outDim + 3 * lnAcc)) ≤
        (a.bodyMAC - a.prunedBodyMAC) + a.trunkDotRows + a.lutCallsPerStep +
        a.lnBlocks * (8 * a.outDim + 3 * lnAcc) + a.activeRows * (a.outDim + 1) := by
      omega
    exact Nat.mul_le_mul_left a.stepsK s1
  · have hLeAcc : a.candBitWidth ≤ layerNormWidenedAccBits19 a.candBitWidth a.lnDimBits := by
      unfold layerNormWidenedAccBits19
      omega
    exact grammarStepBitBoundAux19
      (dagNodesCost19 a.candWordBytes a.candBitWidth a.fanInBits a.roundCostCoeff gTrunk).bitOps
      (a.bodyMAC - a.prunedBodyMAC) a.activeRows a.outDim a.trunkDotRows a.roundCostCoeff
      a.lnBlocks a.lutCallsPerStep a.lutCostCoeff a.guardBitOpsPerStep a.condFallbackBitOps a.stepsK
      (a.candBitWidth * a.candBitWidth)
      (dotWidenedAccBits19 a.candBitWidth a.fanInBits)
      (dotWidenedAccBits19 a.candBitWidth a.fanInBits * dotWidenedAccBits19 a.candBitWidth a.fanInBits)
      (layerNormWidenedAccBits19 a.candBitWidth a.lnDimBits)
      (layerNormWidenedAccBits19 a.candBitWidth a.lnDimBits * layerNormWidenedAccBits19 a.candBitWidth a.lnDimBits)
      (mul_le_mul_nat19 hLeAcc hLeAcc) htBit
  · have hMemRhs :
        (a.numInputs + a.trunkSlotMoveWords + a.lnBlocks * (4 * a.outDim + 4) +
          a.activeRows * (2 * a.outDim + 1)) * a.candWordBytes =
        a.numInputs * a.candWordBytes + a.trunkSlotMoveWords * a.candWordBytes +
        a.lnBlocks * ((4 * a.outDim + 4) * a.candWordBytes) +
        a.activeRows * ((2 * a.outDim + 1) * a.candWordBytes) := by
      simp only [Nat.add_mul, Nat.mul_assoc]
    rw [hMemRhs]
    have s3 : a.numInputs * a.candWordBytes +
        ((dagNodesCost19 a.candWordBytes a.candBitWidth a.fanInBits a.roundCostCoeff gTrunk).memBytes +
         a.activeRows * ((2 * a.outDim + 1) * a.candWordBytes) +
         a.lnBlocks * ((4 * a.outDim + 4) * a.candWordBytes)) ≤
        a.numInputs * a.candWordBytes + a.trunkSlotMoveWords * a.candWordBytes +
        a.lnBlocks * ((4 * a.outDim + 4) * a.candWordBytes) +
        a.activeRows * ((2 * a.outDim + 1) * a.candWordBytes) := by
      omega
    have m3 := Nat.mul_le_mul_left a.stepsK s3
    omega
  · have hZLn : a.lnBlocks * 0 = 0 := by omega
    have s4 : 0 + ((dagNodesCost19 a.candWordBytes a.candBitWidth a.fanInBits a.roundCostCoeff gTrunk).lutBytes +
        0 + a.lnBlocks * 0) ≤ a.lutWords * a.candWordBytes := by
      rw [hZLn]
      omega
    exact Nat.mul_le_mul_left a.stepsK s4
  · have s5 : a.numInputs +
        ((dagNodesCost19 a.candWordBytes a.candBitWidth a.fanInBits a.roundCostCoeff gTrunk).certOps +
         a.activeRows * (1 + a.outDim) + a.lnBlocks * (2 * a.outDim + 2 * lnAcc + 1)) ≤
        a.numInputs + a.trunkCertOps +
        a.lnBlocks * (2 * a.outDim + 2 * lnAcc + 1) + a.activeRows * (1 + a.outDim) := by
      omega
    exact Nat.mul_le_mul_left a.stepsK s5
  · rw [htRes]
    omega
  · rw [htHum]
    omega

private theorem mulLtCancelLeftNat19 {g x y : Nat} (hg : 0 < g) (h : g * x < g * y) : x < y := by
  cases g with
  | zero => exact False.elim (Nat.lt_irrefl 0 hg)
  | succ k =>
    by_cases hlt : x < y
    · exact hlt
    · have hge : y ≤ x := by omega
      have hmul := Nat.mul_le_mul_left (k + 1) hge
      omega

private theorem grammarStepUnitsSplit19 (a : GrammarDotArch19)
    (hGrammarSlice : a.activeRows < a.vocabTotal)
    (hPruneMAC : a.prunedBodyMAC ≤ a.bodyMAC) :
    retainedStepUnits19 a + eliminatedStepUnits19 a = natStepUnits19 a := by
  unfold retainedStepUnits19 eliminatedStepUnits19 natStepUnits19
  have hHead : a.outDim * a.activeRows + a.outDim * (a.vocabTotal - a.activeRows) =
      a.outDim * a.vocabTotal := by
    rw [← Nat.mul_add]
    exact congrArg (fun k => a.outDim * k) (by omega : a.activeRows + (a.vocabTotal - a.activeRows) = a.vocabTotal)
  omega

private theorem fallbackRescueCornerExact19
    (b : HardwareBand19) (shared fb : Nat) :
    fb * (if shared + fb ≤ shared then b.rescueMin else b.rescueMax) =
      fb * b.rescueMax := by
  cases fb with
  | zero => omega
  | succ k =>
    have hNot : ¬ (shared + (k + 1) ≤ shared) := by omega
    rw [if_neg hNot]

/-- Denominator-cleared ISA retention threshold lemma:
    when `0 < gammaNum`, `gammaNum * candBitMax <= gammaDen * natBitMin`, and
    `gammaDen * (natBitMin * candBitOps) + gammaNum * (extraTicks + perItemGain) <= gammaNum * (natBitMin * natBitOps)`,
    it follows that `candBitMax * candBitOps + extraTicks + perItemGain <= natBitMin * natBitOps`. -/
theorem isaRetentionClearsArithThreshold19
    (gammaNum gammaDen candBitMax natBitMin candBitOps extraTicks natBitOps perItemGain : Nat)
    (hGammaPos : 0 < gammaNum)
    (hIsa : gammaNum * candBitMax ≤ gammaDen * natBitMin)
    (hCleared : gammaDen * (natBitMin * candBitOps) + gammaNum * (extraTicks + perItemGain) ≤
      gammaNum * (natBitMin * natBitOps)) :
    candBitMax * candBitOps + extraTicks + perItemGain ≤ natBitMin * natBitOps := by
  have hMul := Nat.mul_le_mul_right candBitOps hIsa
  rw [Nat.mul_assoc gammaNum candBitMax candBitOps,
      Nat.mul_assoc gammaDen natBitMin candBitOps] at hMul
  have hSum : gammaNum * (candBitMax * candBitOps + extraTicks + perItemGain) ≤
      gammaNum * (natBitMin * natBitOps) := by
    rw [Nat.add_assoc (candBitMax * candBitOps) extraTicks perItemGain,
        Nat.mul_add gammaNum (candBitMax * candBitOps) (extraTicks + perItemGain)]
    omega
  by_cases hGoal : candBitMax * candBitOps + extraTicks + perItemGain ≤ natBitMin * natBitOps
  · exact hGoal
  · have hStep : natBitMin * natBitOps + 1 ≤
        candBitMax * candBitOps + extraTicks + perItemGain := by omega
    have hContra := Nat.mul_le_mul_left gammaNum hStep
    rw [Nat.mul_add, Nat.mul_one] at hContra
    omega

/-- Conditional mathematical cost-certificate sufficient-condition theorem (`structuralGrammarDotSaving19`):
    under the bounded-array checked execution and shared binary-search `LayerNorm` cost model
    (with widened `dotAccBits` and `lnAccBits` multi-precision billing), derives strict bit-op
    reduction, strict asset-byte shrinkage, and `CostCertificateCriterion19` purely by cancelling
    retained trunk/LayerNorm/active-head MACs and requiring eliminated `(vocabTotal - activeRows)`
    grammar-row work to cover widened multi-precision, LUT, cert, I/O, dispatch, and fallback-rescue
    overheads amortized over `batchN`. Note: this is a conditional mathematical cost-certificate
    theorem, not an empirical silicon wall-clock measurement; real-machine deployment requires
    discharging `ExternalHardwareObligations19`. -/
theorem structuralGrammarDotSaving19
    (a : GrammarDotArch19) (b : HardwareBand19)
    (gammaNum gammaDen perItemGain batchN ramCapBytes : Nat)
    (hBatch : 0 < batchN)
    (hSteps : 0 < a.stepsK)
    (hGrammarSlice : a.activeRows < a.vocabTotal)
    (hOutDim : 0 < a.outDim)
    (hFanCover : a.outDim ≤ 2 ^ a.fanInBits)
    (hLnCover : a.outDim ≤ 2 ^ a.lnDimBits)
    (hPruneMAC : a.prunedBodyMAC ≤ a.bodyMAC)
    (hPruneWords : a.prunedBodyWords ≤ a.bodyWeightWords)
    (hBitWidth : a.candBitWidth ≤ a.natBitWidth)
    (hCandWordPos : 0 < a.candWordBytes)
    (hWordBytes : a.candWordBytes ≤ a.natWordBytes)
    (hNatBitPos : 0 < b.natBitMin)
    (hGammaPos : 0 < gammaNum)
    (hGammaLe : gammaNum ≤ gammaDen)
    (hIsaRetention : gammaNum * b.candBitMax ≤ gammaDen * b.natBitMin)
    (hGainPos : 0 < perItemGain)
    (hNetEliminatedSaving :
      let wCandSq := a.candBitWidth * a.candBitWidth
      let wNatSq := a.natBitWidth * a.natBitWidth
      let retU := retainedStepUnits19 a
      let elimU := eliminatedStepUnits19 a
      let addedBits := a.stepsK * addedStepBitOps19 a + a.condFallbackBitOps
      let candV := candUBFromGrammarArch19 a
      let lutUnit := effLutMemUnit19 b.fastCapBytes candV.lutBytes b.candFastMemMax b.candDramMemMax
      let sysOverTicks := b.candDramMemMax * candV.memBytes + lutUnit * candV.lutBytes +
        b.certMax * candV.certOps + b.dispatchMax + a.candFallbackRescueCalls * b.rescueMax
      let isaLossTerm := (gammaDen - gammaNum) * (b.natBitMin * (a.stepsK * (retU * wCandSq)))
      isaLossTerm + gammaDen * (b.natBitMin * addedBits) + gammaNum * (sysOverTicks + perItemGain) ≤
        gammaNum * (b.natBitMin * (a.stepsK * (retU * (wNatSq - wCandSq)) +
          a.stepsK * (elimU * wCandSq))))
    (hAmortized :
      candOfflineTicks19 b.candBitMax b.candDramMemMax b.certMax (candOffFromGrammarArch19 a) <
        batchN * perItemGain)
    (hBuildRam : a.buildPeakBytes ≤ ramCapBytes)
    (hRunRam : (candOffFromGrammarArch19 a).assetBytes + (candUBFromGrammarArch19 a).lutBytes +
      a.runLiveWords * a.candWordBytes ≤ ramCapBytes)
    (hFastRam : a.fastLiveWords * a.candWordBytes ≤ b.fastCapBytes) :
    a.outDim ≤ 2 ^ a.fanInBits ∧
    a.outDim ≤ 2 ^ a.lnDimBits ∧
    0 < a.stepsK * eliminatedStepUnits19 a ∧
    (candUBFromGrammarArch19 a).bitOps < (natLBFromGrammarArch19 a).bitOps ∧
    (candOffFromGrammarArch19 a).assetBytes < (natLBFromGrammarArch19 a).memBytes ∧
    CostCertificateCriterion19 (certFromGrammarArch19 a b batchN ramCapBytes) := by
  let wCandSq := a.candBitWidth * a.candBitWidth
  let wNatSq := a.natBitWidth * a.natBitWidth
  let retU := retainedStepUnits19 a
  let elimU := eliminatedStepUnits19 a
  let addedBits := a.stepsK * addedStepBitOps19 a + a.condFallbackBitOps
  let candV := candUBFromGrammarArch19 a
  let natV := natLBFromGrammarArch19 a
  have hElimPos : 0 < a.stepsK * elimU := by
    unfold elimU eliminatedStepUnits19
    have hRowDiff : 1 ≤ a.vocabTotal - a.activeRows := by omega
    have hProd1 : 1 * 1 ≤ a.outDim * (a.vocabTotal - a.activeRows) :=
      mul_le_mul_nat19 hOutDim hRowDiff
    have hProd2 : 1 * 1 ≤ a.stepsK * (a.prunedBodyMAC + a.outDim * (a.vocabTotal - a.activeRows)) :=
      mul_le_mul_nat19 hSteps (by omega)
    omega
  have hSplit : retU + elimU = natStepUnits19 a :=
    grammarStepUnitsSplit19 a hGrammarSlice hPruneMAC
  have hSqLe : wCandSq ≤ wNatSq :=
    mul_le_mul_nat19 hBitWidth hBitWidth
  have hSqSplit : wCandSq + (wNatSq - wCandSq) = wNatSq := by omega
  have hCandBitsEq : candV.bitOps = a.stepsK * (retU * wCandSq) + addedBits := by
    change a.stepsK * (retU * wCandSq + addedStepBitOps19 a) + a.condFallbackBitOps =
      a.stepsK * (retU * wCandSq) + (a.stepsK * addedStepBitOps19 a + a.condFallbackBitOps)
    rw [Nat.mul_add, Nat.add_assoc]
  have hNatBitsLB :
      a.stepsK * (retU * wCandSq) +
        (a.stepsK * (retU * (wNatSq - wCandSq)) + a.stepsK * (elimU * wCandSq)) ≤
      natV.bitOps := by
    have hRetSplit : retU * wCandSq + retU * (wNatSq - wCandSq) = retU * wNatSq := by
      rw [← Nat.mul_add, hSqSplit]
    have hElimSq : elimU * wCandSq ≤ elimU * wNatSq :=
      Nat.mul_le_mul_left elimU hSqLe
    have hStepLe : (retU * wCandSq + retU * (wNatSq - wCandSq)) + elimU * wCandSq ≤
        natStepUnits19 a * wNatSq := by
      rw [hRetSplit, ← hSplit, Nat.add_mul]
      omega
    have hMulK := Nat.mul_le_mul_left a.stepsK hStepLe
    rw [Nat.mul_add, Nat.mul_add] at hMulK
    change a.stepsK * (retU * wCandSq) +
        (a.stepsK * (retU * (wNatSq - wCandSq)) + a.stepsK * (elimU * wCandSq)) ≤
      a.stepsK * (natStepUnits19 a * wNatSq)
    omega
  let lutUnit := effLutMemUnit19 b.fastCapBytes candV.lutBytes b.candFastMemMax b.candDramMemMax
  let ioAndCertTicks := b.candDramMemMax * candV.memBytes + lutUnit * candV.lutBytes +
    b.certMax * candV.certOps + b.dispatchMax
  let sysOverTicks := ioAndCertTicks + a.candFallbackRescueCalls * b.rescueMax
  change (gammaDen - gammaNum) * (b.natBitMin * (a.stepsK * (retU * wCandSq))) +
      gammaDen * (b.natBitMin * addedBits) +
      gammaNum * (sysOverTicks + perItemGain) ≤
    gammaNum * (b.natBitMin * (a.stepsK * (retU * (wNatSq - wCandSq)) +
      a.stepsK * (elimU * wCandSq))) at hNetEliminatedSaving
  have hBitOpsStrict : candV.bitOps < natV.bitOps := by
    have hAddedScale : gammaNum * (b.natBitMin * addedBits) ≤
        gammaDen * (b.natBitMin * addedBits) :=
      Nat.mul_le_mul_right (b.natBitMin * addedBits) hGammaLe
    have hGainScale : 1 * 1 ≤ gammaNum * (sysOverTicks + perItemGain) :=
      mul_le_mul_nat19 hGammaPos (by omega)
    have hScaledLt :
        gammaNum * (b.natBitMin * addedBits) <
        gammaNum * (b.natBitMin * (a.stepsK * (retU * (wNatSq - wCandSq)) +
          a.stepsK * (elimU * wCandSq))) := by
      omega
    have hCancel1 := mulLtCancelLeftNat19 hGammaPos hScaledLt
    have hCancel2 := mulLtCancelLeftNat19 hNatBitPos hCancel1
    omega
  have hAssetShrink :
      (candOffFromGrammarArch19 a).assetBytes < natV.memBytes := by
    unfold candOffFromGrammarArch19
    change ((a.bodyWeightWords - a.prunedBodyWords) +
        a.lnBlocks * (2 * a.outDim) + a.outDim * a.activeRows) * a.candWordBytes <
      (a.bodyWeightWords + a.lnBlocks * (2 * a.outDim) + a.outDim * a.vocabTotal) * a.natWordBytes
    have hWordsStrict :
        ((a.bodyWeightWords - a.prunedBodyWords) +
          a.lnBlocks * (2 * a.outDim) + a.outDim * a.activeRows) + 1 ≤
        a.bodyWeightWords + a.lnBlocks * (2 * a.outDim) + a.outDim * a.vocabTotal := by
      have hHead : a.outDim * a.activeRows + a.outDim * (a.vocabTotal - a.activeRows) =
          a.outDim * a.vocabTotal := by
        rw [← Nat.mul_add]
        exact congrArg (fun k => a.outDim * k) (by omega : a.activeRows + (a.vocabTotal - a.activeRows) = a.vocabTotal)
      have hProd : 1 * 1 ≤ a.outDim * (a.vocabTotal - a.activeRows) :=
        mul_le_mul_nat19 hOutDim (by omega)
      have hPruneLe := Nat.add_le_add_right hPruneWords (a.lnBlocks * (2 * a.outDim))
      omega
    have hBytes1 := Nat.mul_le_mul_right a.candWordBytes hWordsStrict
    rw [Nat.add_mul] at hBytes1
    have hBytes2 := Nat.mul_le_mul_left
      (a.bodyWeightWords + a.lnBlocks * (2 * a.outDim) + a.outDim * a.vocabTotal) hWordBytes
    have h1w : 1 * a.candWordBytes = a.candWordBytes := by omega
    rw [h1w] at hBytes1
    omega
  refine ⟨hFanCover, hLnCover, hElimPos, hBitOpsStrict, hAssetShrink, ?_⟩
  unfold CostCertificateCriterion19 certFromGrammarArch19
  dsimp only
  have hMem : MemGate19 (candOffFromGrammarArch19 a) candV
      (a.runLiveWords * a.candWordBytes) (a.fastLiveWords * a.candWordBytes)
      ramCapBytes b.fastCapBytes :=
    ⟨hBuildRam, hRunRam, hFastRam⟩
  have hHum : HumanNonIncrease19 candV natV := by
    unfold HumanNonIncrease19
    exact Nat.le_refl a.humanFlag
  refine ⟨hBatch, hMem, hHum, ?_⟩
  have hGammaSplit :
      gammaDen * (b.natBitMin * candV.bitOps) =
      gammaNum * (b.natBitMin * (a.stepsK * (retU * wCandSq))) +
      (gammaDen - gammaNum) * (b.natBitMin * (a.stepsK * (retU * wCandSq))) +
      gammaDen * (b.natBitMin * addedBits) := by
    have hGAdd : gammaNum + (gammaDen - gammaNum) = gammaDen := by omega
    rw [hCandBitsEq, Nat.mul_add, Nat.mul_add, ← hGAdd, Nat.add_mul]
    rw [hGAdd]
  have hNatScaledLB :
      gammaNum * (b.natBitMin * (a.stepsK * (retU * wCandSq))) +
      gammaNum * (b.natBitMin * (a.stepsK * (retU * (wNatSq - wCandSq)) +
        a.stepsK * (elimU * wCandSq))) ≤
      gammaNum * (b.natBitMin * natV.bitOps) := by
    have m1 := Nat.mul_le_mul_left b.natBitMin hNatBitsLB
    rw [Nat.mul_add] at m1
    have m2 := Nat.mul_le_mul_left gammaNum m1
    rw [Nat.mul_add] at m2
    exact m2
  have hCleared :
      gammaDen * (b.natBitMin * candV.bitOps) + gammaNum * (sysOverTicks + perItemGain) ≤
      gammaNum * (b.natBitMin * natV.bitOps) := by
    omega
  have hSingleArith := isaRetentionClearsArithThreshold19
    gammaNum gammaDen b.candBitMax b.natBitMin candV.bitOps sysOverTicks natV.bitOps perItemGain
    hGammaPos hIsaRetention hCleared
  have hSysEq : sysOverTicks =
      b.candDramMemMax * candV.memBytes + lutUnit * candV.lutBytes +
      b.certMax * candV.certOps + b.dispatchMax +
      a.candFallbackRescueCalls * b.rescueMax := rfl
  rw [hSysEq] at hSingleArith
  have hRoof := roofMax19_left (b.natBitMin * natV.bitOps) (b.natMemMin * natV.memBytes)
  have hPerItem :
      candNonRescueSingle19 b.candBitMax b.candDramMemMax b.candFastMemMax
        b.certMax b.dispatchMax b.fastCapBytes candV +
      a.candFallbackRescueCalls * b.rescueMax + perItemGain ≤
      natSingleRoofline19 b.natBitMin b.natMemMin natV := by
    unfold candNonRescueSingle19 natSingleRoofline19
    dsimp only
    change b.candBitMax * candV.bitOps + b.candDramMemMax * candV.memBytes +
      lutUnit * candV.lutBytes + b.certMax * candV.certOps + b.dispatchMax +
      a.candFallbackRescueCalls * b.rescueMax + perItemGain ≤
      roofMax19 (b.natBitMin * natV.bitOps) (b.natMemMin * natV.memBytes)
    omega
  have hBatchPerItem := Nat.mul_le_mul_left batchN hPerItem
  rw [Nat.mul_add, Nat.mul_add] at hBatchPerItem
  let rCorner := cornerRescueRate19 b candV natV
  have hRescueSplit :
      (batchN * candV.rescueOps) * rCorner =
      (batchN * natV.rescueOps) * rCorner +
      batchN * (a.candFallbackRescueCalls * b.rescueMax) := by
    change (batchN * (a.sharedToolCalls + a.candFallbackRescueCalls)) *
        (if a.sharedToolCalls + a.candFallbackRescueCalls ≤ a.sharedToolCalls
         then b.rescueMin else b.rescueMax) =
      (batchN * a.sharedToolCalls) *
        (if a.sharedToolCalls + a.candFallbackRescueCalls ≤ a.sharedToolCalls
         then b.rescueMin else b.rescueMax) +
      batchN * (a.candFallbackRescueCalls * b.rescueMax)
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc batchN a.candFallbackRescueCalls _,
        fallbackRescueCornerExact19 b a.sharedToolCalls a.candFallbackRescueCalls]
  unfold candCornerBatchUB19 natCornerBatchLB19
  dsimp only
  change candOfflineTicks19 b.candBitMax b.candDramMemMax b.certMax (candOffFromGrammarArch19 a) +
    batchN * candNonRescueSingle19 b.candBitMax b.candDramMemMax b.candFastMemMax
      b.certMax b.dispatchMax b.fastCapBytes candV +
    (batchN * candV.rescueOps) * rCorner <
    batchN * natSingleRoofline19 b.natBitMin b.natMemMin natV +
    (batchN * natV.rescueOps) * rCorner
  rw [hRescueSplit]
  omega

/-- Direct concrete `MultiDAG19` graph-pair conditional cost-certificate theorem
    (`concreteGraphPairGrammarCert19`):
    operates directly on any concrete trunk `gTrunk`, native output-head rows `fullVocabRows`,
    and sliced grammar-active rows `activeVocabRows` (`activeVocabRows.length < fullVocabRows.length`),
    binding online candidate cost directly to `dagArrayExecCostUB19` on the checked in-box success
    path `evalMultiArrayChecked19 gCand inputs = some outArr`, offline construction cost directly to
    `dagOfflineBuildCostUB19 ... gCand`, and native lower bound directly to `dagNatExecCostLB19 ... gNat`.
    Note: this is a conditional mathematical cost-certificate theorem over bounded-array execution
    semantics; physical target-machine wall-clock saving remains gated by `ExternalHardwareObligations19`. -/
theorem concreteGraphPairGrammarCert19
    (gTrunk : MultiDAG19)
    (parentIds : List Nat) (scaleDiv : Nat) (defaultBox : Cell18.Box)
    (fullVocabRows activeVocabRows : List (Int × List Int))
    (inputs : Array Int) (outArr : Array Int)
    (b : HardwareBand19)
    (stepsK outDim fanBits lnDimBits lnBlocks roundCostCoeff : Nat)
    (candWordBytes natWordBytes candBitWidth natBitWidth : Nat)
    (extractBitsPerEdge buildPeakFloorBytes : Nat)
    (condFallbackBitOps condFallbackBytes sharedToolCalls candFallbackRescueCalls humanFlag : Nat)
    (gammaNum gammaDen perItemGain batchN candRamPeak candFastPeak ramCapBytes : Nat)
    (hChecked : evalMultiArrayChecked19
      (gTrunk ++ mkGrammarHeadNodes19 parentIds scaleDiv defaultBox activeVocabRows) inputs = some outArr)
    (hFitBits : DAGWeightsAndBoxesFitBitWidth19 candBitWidth fanBits
      (gTrunk ++ mkGrammarHeadNodes19 parentIds scaleDiv defaultBox activeVocabRows) = true)
    (hBatch : 0 < batchN)
    (hSteps : 0 < stepsK)
    (hSlice : activeVocabRows.length < fullVocabRows.length)
    (hOutDim : 0 < outDim)
    (hParLen : parentIds.length = outDim)
    (hFullWidths : ∀ r ∈ fullVocabRows, r.2.length = outDim)
    (hActiveWidths : ∀ r ∈ activeVocabRows, r.2.length = outDim)
    (hBitWidth : candBitWidth ≤ natBitWidth)
    (hNatBitPos : 0 < b.natBitMin)
    (hGammaPos : 0 < gammaNum)
    (hGammaLe : gammaNum ≤ gammaDen)
    (hIsaRetention : gammaNum * b.candBitMax ≤ gammaDen * b.natBitMin)
    (hGainPos : 0 < perItemGain)
    (hConcreteGraphCleared :
      let gCand := gTrunk ++ mkGrammarHeadNodes19 parentIds scaleDiv defaultBox activeVocabRows
      let wCandSq := candBitWidth * candBitWidth
      let wNatSq := natBitWidth * natBitWidth
      let dotAcc := dotWidenedAccBits19 candBitWidth fanBits
      let dotAccSq := dotAcc * dotAcc
      let lnAcc := layerNormWidenedAccBits19 candBitWidth lnDimBits
      let lnAccSq := lnAcc * lnAcc
      let retGraphU := dagRetainedUnits19 gTrunk + lnBlocks * (6 * outDim) +
        activeVocabRows.length * outDim
      let elimGraphU := (fullVocabRows.length - activeVocabRows.length) * outDim
      let stepAddedGraphBits := dagAddedBitOps19 candBitWidth fanBits roundCostCoeff gTrunk +
        activeVocabRows.length * (outDim * dotAcc + roundCostCoeff * dotAccSq) +
        lnBlocks * ((6 * outDim) * (lnAccSq - wCandSq) + (3 * lnAcc) * lnAccSq)
      let totalAddedBits := stepsK * stepAddedGraphBits + condFallbackBitOps
      let stepExec := dagArrayExecCostUB19 inputs.size candWordBytes candBitWidth fanBits
        roundCostCoeff lnBlocks outDim lnDimBits gCand
      let candRunV := CostVec19.add (CostVec19.scale stepsK stepExec)
        ⟨0, condFallbackBitOps, condFallbackBytes, 0, 0,
         sharedToolCalls + candFallbackRescueCalls, humanFlag⟩
      let lutUnit := effLutMemUnit19 b.fastCapBytes candRunV.lutBytes
        b.candFastMemMax b.candDramMemMax
      let sysOverTicks := b.candDramMemMax * candRunV.memBytes + lutUnit * candRunV.lutBytes +
        b.certMax * candRunV.certOps + b.dispatchMax + candFallbackRescueCalls * b.rescueMax
      let isaLoss := (gammaDen - gammaNum) * (b.natBitMin * (stepsK * (retGraphU * wCandSq)))
      isaLoss + gammaDen * (b.natBitMin * totalAddedBits) + gammaNum * (sysOverTicks + perItemGain) ≤
        gammaNum * (b.natBitMin * (stepsK * (retGraphU * (wNatSq - wCandSq)) +
          stepsK * (elimGraphU * wCandSq))))
    (hConcreteBuildAmortized :
      let gCand := gTrunk ++ mkGrammarHeadNodes19 parentIds scaleDiv defaultBox activeVocabRows
      let candOff := dagOfflineBuildCostUB19 candWordBytes extractBitsPerEdge
        lnBlocks outDim buildPeakFloorBytes gCand
      candOfflineTicks19 b.candBitMax b.candDramMemMax b.certMax candOff <
        batchN * perItemGain)
    (hBuildRam :
      let gCand := gTrunk ++ mkGrammarHeadNodes19 parentIds scaleDiv defaultBox activeVocabRows
      (dagOfflineBuildCostUB19 candWordBytes extractBitsPerEdge
        lnBlocks outDim buildPeakFloorBytes gCand).buildPeakBytes ≤ ramCapBytes)
    (hRunRam :
      let gCand := gTrunk ++ mkGrammarHeadNodes19 parentIds scaleDiv defaultBox activeVocabRows
      let candOff := dagOfflineBuildCostUB19 candWordBytes extractBitsPerEdge
        lnBlocks outDim buildPeakFloorBytes gCand
      let stepExec := dagArrayExecCostUB19 inputs.size candWordBytes candBitWidth fanBits
        roundCostCoeff lnBlocks outDim lnDimBits gCand
      let candRunV := CostVec19.add (CostVec19.scale stepsK stepExec)
        ⟨0, condFallbackBitOps, condFallbackBytes, 0, 0,
         sharedToolCalls + candFallbackRescueCalls, humanFlag⟩
      candOff.assetBytes + candRunV.lutBytes + candRamPeak ≤ ramCapBytes)
    (hFastRam : candFastPeak ≤ b.fastCapBytes) :
    let gCand := gTrunk ++ mkGrammarHeadNodes19 parentIds scaleDiv defaultBox activeVocabRows
    let gNat := gTrunk ++ mkGrammarHeadNodes19 parentIds scaleDiv defaultBox fullVocabRows
    let candOff := dagOfflineBuildCostUB19 candWordBytes extractBitsPerEdge
      lnBlocks outDim buildPeakFloorBytes gCand
    let stepExec := dagArrayExecCostUB19 inputs.size candWordBytes candBitWidth fanBits
      roundCostCoeff lnBlocks outDim lnDimBits gCand
    let candRunV := CostVec19.add (CostVec19.scale stepsK stepExec)
      ⟨0, condFallbackBitOps, condFallbackBytes, 0, 0,
       sharedToolCalls + candFallbackRescueCalls, humanFlag⟩
    let natRunV := dagNatExecCostLB19 stepsK natWordBytes natBitWidth
      lnBlocks outDim sharedToolCalls humanFlag gNat
    let cert : CostCertificate19 :=
      ⟨b, batchN, candOff, candRunV, candRamPeak, candFastPeak, natRunV, ramCapBytes⟩
    WellFormedDAG19 inputs.size gCand = true ∧
    AllNodesInDomainBox19 gCand inputs.toList = true ∧
    outArr.toList = evalMulti19 gCand inputs.toList ∧
    DAGWeightsAndBoxesFitBitWidth19 candBitWidth fanBits gCand = true ∧
    candRunV.bitOps < natRunV.bitOps ∧
    CostCertificateCriterion19 cert := by
  dsimp only
  let gCand := gTrunk ++ mkGrammarHeadNodes19 parentIds scaleDiv defaultBox activeVocabRows
  let gNat := gTrunk ++ mkGrammarHeadNodes19 parentIds scaleDiv defaultBox fullVocabRows
  have hSound := (checkedSuccessPathOnlyBilling19 gCand inputs false).2 outArr hChecked
  let wCandSq := candBitWidth * candBitWidth
  let wNatSq := natBitWidth * natBitWidth
  let dotAcc := dotWidenedAccBits19 candBitWidth fanBits
  let dotAccSq := dotAcc * dotAcc
  let lnAcc := layerNormWidenedAccBits19 candBitWidth lnDimBits
  let lnAccSq := lnAcc * lnAcc
  let retGraphU := dagRetainedUnits19 gTrunk + lnBlocks * (6 * outDim) +
    activeVocabRows.length * outDim
  let elimGraphU := (fullVocabRows.length - activeVocabRows.length) * outDim
  let stepAddedGraphBits := dagAddedBitOps19 candBitWidth fanBits roundCostCoeff gTrunk +
    activeVocabRows.length * (outDim * dotAcc + roundCostCoeff * dotAccSq) +
    lnBlocks * ((6 * outDim) * (lnAccSq - wCandSq) + (3 * lnAcc) * lnAccSq)
  let totalAddedBits := stepsK * stepAddedGraphBits + condFallbackBitOps
  let stepExec := dagArrayExecCostUB19 inputs.size candWordBytes candBitWidth fanBits
    roundCostCoeff lnBlocks outDim lnDimBits gCand
  let candRunV := CostVec19.add (CostVec19.scale stepsK stepExec)
    ⟨0, condFallbackBitOps, condFallbackBytes, 0, 0,
     sharedToolCalls + candFallbackRescueCalls, humanFlag⟩
  let natRunV := dagNatExecCostLB19 stepsK natWordBytes natBitWidth
    lnBlocks outDim sharedToolCalls humanFlag gNat
  let candOff := dagOfflineBuildCostUB19 candWordBytes extractBitsPerEdge
    lnBlocks outDim buildPeakFloorBytes gCand
  have hCandBitsEq : candRunV.bitOps = stepsK * (retGraphU * wCandSq) + totalAddedBits := by
    have hLeAcc : candBitWidth ≤ lnAcc := by
      unfold lnAcc layerNormWidenedAccBits19
      omega
    have hSqLeLn : wCandSq ≤ lnAccSq := mul_le_mul_nat19 hLeAcc hLeAcc
    have hTrunkSplit := dagNodesBitOpsSplit19 candWordBytes candBitWidth fanBits roundCostCoeff gTrunk
    change (dagNodesCost19 candWordBytes candBitWidth fanBits roundCostCoeff gTrunk).bitOps =
      dagRetainedUnits19 gTrunk * wCandSq +
      dagAddedBitOps19 candBitWidth fanBits roundCostCoeff gTrunk at hTrunkSplit
    have hHeadEq := dagNodesCost_mkGrammarHeadNodes19 candWordBytes candBitWidth fanBits
      roundCostCoeff scaleDiv outDim parentIds defaultBox activeVocabRows hParLen hActiveWidths
    dsimp only at hHeadEq
    have hCandNodes :
        (dagNodesCost19 candWordBytes candBitWidth fanBits roundCostCoeff gCand).bitOps =
        (dagNodesCost19 candWordBytes candBitWidth fanBits roundCostCoeff gTrunk).bitOps +
        activeVocabRows.length * (outDim * wCandSq + outDim * dotAcc + roundCostCoeff * dotAccSq) := by
      unfold gCand
      rw [dagNodesCost_append19, hHeadEq]
      rfl
    have hHeadSplit :
        activeVocabRows.length * (outDim * wCandSq + outDim * dotAcc + roundCostCoeff * dotAccSq) =
        (activeVocabRows.length * outDim) * wCandSq +
        activeVocabRows.length * (outDim * dotAcc + roundCostCoeff * dotAccSq) := by
      have hAssocSum : outDim * wCandSq + outDim * dotAcc + roundCostCoeff * dotAccSq =
          outDim * wCandSq + (outDim * dotAcc + roundCostCoeff * dotAccSq) := by omega
      rw [hAssocSum,
          Nat.mul_add activeVocabRows.length (outDim * wCandSq)
            (outDim * dotAcc + roundCostCoeff * dotAccSq),
          ← Nat.mul_assoc activeVocabRows.length outDim wCandSq]
    have hLnSplit :
        lnBlocks * ((6 * outDim + 3 * lnAcc) * lnAccSq) =
        (lnBlocks * (6 * outDim)) * wCandSq +
        lnBlocks * ((6 * outDim) * (lnAccSq - wCandSq) + (3 * lnAcc) * lnAccSq) := by
      have hOne : (6 * outDim + 3 * lnAcc) * lnAccSq =
          (6 * outDim) * wCandSq + ((6 * outDim) * (lnAccSq - wCandSq) + (3 * lnAcc) * lnAccSq) := by
        rw [Nat.add_mul (6 * outDim) (3 * lnAcc) lnAccSq]
        have h6 : (6 * outDim) * lnAccSq =
            (6 * outDim) * wCandSq + (6 * outDim) * (lnAccSq - wCandSq) := by
          rw [← Nat.mul_add (6 * outDim) wCandSq (lnAccSq - wCandSq)]
          exact congrArg (fun t => (6 * outDim) * t) (by omega : lnAccSq = wCandSq + (lnAccSq - wCandSq))
        rw [h6, Nat.add_assoc]
      rw [hOne,
          Nat.mul_add lnBlocks ((6 * outDim) * wCandSq)
            ((6 * outDim) * (lnAccSq - wCandSq) + (3 * lnAcc) * lnAccSq),
          ← Nat.mul_assoc lnBlocks (6 * outDim) wCandSq]
    have hStepEq :
        0 + ((dagNodesCost19 candWordBytes candBitWidth fanBits roundCostCoeff gCand).bitOps +
          lnBlocks * ((6 * outDim + 3 * lnAcc) * lnAccSq)) =
        retGraphU * wCandSq + stepAddedGraphBits := by
      rw [hCandNodes, hTrunkSplit, hHeadSplit, hLnSplit]
      unfold retGraphU stepAddedGraphBits
      rw [Nat.add_mul (dagRetainedUnits19 gTrunk + lnBlocks * (6 * outDim))
            (activeVocabRows.length * outDim) wCandSq,
          Nat.add_mul (dagRetainedUnits19 gTrunk) (lnBlocks * (6 * outDim)) wCandSq]
      omega
    change stepsK * (0 + ((dagNodesCost19 candWordBytes candBitWidth fanBits roundCostCoeff gCand).bitOps +
        lnBlocks * ((6 * outDim + 3 * lnAcc) * lnAccSq))) + condFallbackBitOps =
      stepsK * (retGraphU * wCandSq) + (stepsK * stepAddedGraphBits + condFallbackBitOps)
    rw [hStepEq, Nat.mul_add, Nat.add_assoc]
  have hSqLe : wCandSq ≤ wNatSq := mul_le_mul_nat19 hBitWidth hBitWidth
  have hNatBitsLB :
      stepsK * (retGraphU * wCandSq) +
        (stepsK * (retGraphU * (wNatSq - wCandSq)) + stepsK * (elimGraphU * wCandSq)) ≤
      natRunV.bitOps := by
    have hTrunkNat := dagNatNodesBitOpsGeRetained19 natWordBytes natBitWidth gTrunk
    change dagRetainedUnits19 gTrunk * wNatSq ≤
      (dagNatNodesCostLB19 natWordBytes natBitWidth gTrunk).bitOps at hTrunkNat
    have hHeadNat := dagNatNodesCostLB_mkGrammarHeadNodes19 natWordBytes natBitWidth
      scaleDiv outDim parentIds defaultBox fullVocabRows hFullWidths
    have hNatNodes :
        (dagNatNodesCostLB19 natWordBytes natBitWidth gNat).bitOps =
        (dagNatNodesCostLB19 natWordBytes natBitWidth gTrunk).bitOps +
        fullVocabRows.length * (outDim * wNatSq) := by
      unfold gNat
      rw [dagNatNodesCostLB_append19, hHeadNat]
      rfl
    have hRowsSplit :
        (activeVocabRows.length * outDim + elimGraphU) * wNatSq =
        fullVocabRows.length * (outDim * wNatSq) := by
      unfold elimGraphU
      rw [← Nat.add_mul activeVocabRows.length
            (fullVocabRows.length - activeVocabRows.length) outDim,
          show activeVocabRows.length + (fullVocabRows.length - activeVocabRows.length) =
            fullVocabRows.length by omega,
          Nat.mul_assoc fullVocabRows.length outDim wNatSq]
    have hRetSplit : retGraphU * wCandSq + retGraphU * (wNatSq - wCandSq) =
        retGraphU * wNatSq := by
      rw [← Nat.mul_add retGraphU wCandSq (wNatSq - wCandSq)]
      exact congrArg (fun t => retGraphU * t) (by omega : wCandSq + (wNatSq - wCandSq) = wNatSq)
    have hElimLe : elimGraphU * wCandSq ≤ elimGraphU * wNatSq :=
      Nat.mul_le_mul_left elimGraphU hSqLe
    have hStepNatLe :
        (retGraphU * wCandSq + retGraphU * (wNatSq - wCandSq)) + elimGraphU * wCandSq ≤
        (dagNatNodesCostLB19 natWordBytes natBitWidth gNat).bitOps +
          (lnBlocks * (6 * outDim)) * wNatSq := by
      rw [hRetSplit, hNatNodes]
      have hRetExpand : retGraphU * wNatSq + elimGraphU * wNatSq =
          dagRetainedUnits19 gTrunk * wNatSq + (lnBlocks * (6 * outDim)) * wNatSq +
          fullVocabRows.length * (outDim * wNatSq) := by
        unfold retGraphU
        rw [Nat.add_mul (dagRetainedUnits19 gTrunk + lnBlocks * (6 * outDim))
              (activeVocabRows.length * outDim) wNatSq,
            Nat.add_mul (dagRetainedUnits19 gTrunk) (lnBlocks * (6 * outDim)) wNatSq,
            Nat.add_assoc (dagRetainedUnits19 gTrunk * wNatSq + (lnBlocks * (6 * outDim)) * wNatSq)
              ((activeVocabRows.length * outDim) * wNatSq) (elimGraphU * wNatSq),
            ← Nat.add_mul (activeVocabRows.length * outDim) elimGraphU wNatSq,
            hRowsSplit]
      omega
    have hMulK := Nat.mul_le_mul_left stepsK hStepNatLe
    rw [Nat.mul_add, Nat.mul_add] at hMulK
    change stepsK * (retGraphU * wCandSq) +
        (stepsK * (retGraphU * (wNatSq - wCandSq)) + stepsK * (elimGraphU * wCandSq)) ≤
      stepsK * ((dagNatNodesCostLB19 natWordBytes natBitWidth gNat).bitOps +
        (lnBlocks * (6 * outDim)) * wNatSq)
    omega
  let lutUnit := effLutMemUnit19 b.fastCapBytes candRunV.lutBytes b.candFastMemMax b.candDramMemMax
  let sysOverTicks := b.candDramMemMax * candRunV.memBytes + lutUnit * candRunV.lutBytes +
    b.certMax * candRunV.certOps + b.dispatchMax + candFallbackRescueCalls * b.rescueMax
  change (gammaDen - gammaNum) * (b.natBitMin * (stepsK * (retGraphU * wCandSq))) +
      gammaDen * (b.natBitMin * totalAddedBits) +
      gammaNum * (sysOverTicks + perItemGain) ≤
    gammaNum * (b.natBitMin * (stepsK * (retGraphU * (wNatSq - wCandSq)) +
      stepsK * (elimGraphU * wCandSq))) at hConcreteGraphCleared
  have hBitStrict : candRunV.bitOps < natRunV.bitOps := by
    have hAddedScale : gammaNum * (b.natBitMin * totalAddedBits) ≤
        gammaDen * (b.natBitMin * totalAddedBits) :=
      Nat.mul_le_mul_right (b.natBitMin * totalAddedBits) hGammaLe
    have hGainScale : 1 * 1 ≤ gammaNum * (sysOverTicks + perItemGain) :=
      mul_le_mul_nat19 hGammaPos (by omega)
    have hScaledLt :
        gammaNum * (b.natBitMin * totalAddedBits) <
        gammaNum * (b.natBitMin * (stepsK * (retGraphU * (wNatSq - wCandSq)) +
          stepsK * (elimGraphU * wCandSq))) := by
      omega
    have hC1 := mulLtCancelLeftNat19 hGammaPos hScaledLt
    have hC2 := mulLtCancelLeftNat19 hNatBitPos hC1
    omega
  have hElimGraphPos : 0 < stepsK * elimGraphU := by
    unfold elimGraphU
    have hRowDiff : 1 ≤ fullVocabRows.length - activeVocabRows.length := by omega
    have h1 : 1 * 1 ≤ (fullVocabRows.length - activeVocabRows.length) * outDim :=
      mul_le_mul_nat19 hRowDiff hOutDim
    have h2 : 1 * 1 ≤ stepsK * ((fullVocabRows.length - activeVocabRows.length) * outDim) :=
      mul_le_mul_nat19 hSteps (by omega)
    omega
  have hBitStrictChecked : candRunV.bitOps < natRunV.bitOps :=
    Nat.lt_of_lt_of_le hBitStrict
      (Nat.le_of_eq
        ((if_pos hElimGraphPos :
            (if 0 < stepsK * elimGraphU then natRunV.bitOps else 0) = natRunV.bitOps).symm.trans
          (if_pos hElimGraphPos)))
  refine ⟨hSound.1, hSound.2.1, hSound.2.2, hFitBits, hBitStrictChecked, ?_⟩
  unfold CostCertificateCriterion19
  dsimp only
  have hMem : MemGate19 candOff candRunV candRamPeak candFastPeak ramCapBytes b.fastCapBytes :=
    ⟨hBuildRam, hRunRam, hFastRam⟩
  have hHum : HumanNonIncrease19 candRunV natRunV := by
    unfold HumanNonIncrease19
    change stepsK * (0 + ((dagNodesCost19 candWordBytes candBitWidth fanBits roundCostCoeff gCand).humanOps +
        lnBlocks * 0)) + humanFlag ≤ humanFlag
    rw [dagNodesCost_humanZero19]
    omega
  refine ⟨hBatch, hMem, hHum, ?_⟩
  have hGammaSplit :
      gammaDen * (b.natBitMin * candRunV.bitOps) =
      gammaNum * (b.natBitMin * (stepsK * (retGraphU * wCandSq))) +
      (gammaDen - gammaNum) * (b.natBitMin * (stepsK * (retGraphU * wCandSq))) +
      gammaDen * (b.natBitMin * totalAddedBits) := by
    have hGAdd : gammaNum + (gammaDen - gammaNum) = gammaDen := by omega
    rw [hCandBitsEq, Nat.mul_add, Nat.mul_add, ← hGAdd, Nat.add_mul]
    rw [hGAdd]
  have hNatScaledLB :
      gammaNum * (b.natBitMin * (stepsK * (retGraphU * wCandSq))) +
      gammaNum * (b.natBitMin * (stepsK * (retGraphU * (wNatSq - wCandSq)) +
        stepsK * (elimGraphU * wCandSq))) ≤
      gammaNum * (b.natBitMin * natRunV.bitOps) := by
    have m1 := Nat.mul_le_mul_left b.natBitMin hNatBitsLB
    rw [Nat.mul_add] at m1
    have m2 := Nat.mul_le_mul_left gammaNum m1
    rw [Nat.mul_add] at m2
    exact m2
  have hCleared :
      gammaDen * (b.natBitMin * candRunV.bitOps) + gammaNum * (sysOverTicks + perItemGain) ≤
      gammaNum * (b.natBitMin * natRunV.bitOps) := by
    omega
  have hSingleArith := isaRetentionClearsArithThreshold19
    gammaNum gammaDen b.candBitMax b.natBitMin candRunV.bitOps sysOverTicks natRunV.bitOps perItemGain
    hGammaPos hIsaRetention hCleared
  have hSysEq : sysOverTicks =
      b.candDramMemMax * candRunV.memBytes + lutUnit * candRunV.lutBytes +
      b.certMax * candRunV.certOps + b.dispatchMax +
      candFallbackRescueCalls * b.rescueMax := rfl
  rw [hSysEq] at hSingleArith
  have hRoof := roofMax19_left (b.natBitMin * natRunV.bitOps) (b.natMemMin * natRunV.memBytes)
  have hPerItem :
      candNonRescueSingle19 b.candBitMax b.candDramMemMax b.candFastMemMax
        b.certMax b.dispatchMax b.fastCapBytes candRunV +
      candFallbackRescueCalls * b.rescueMax + perItemGain ≤
      natSingleRoofline19 b.natBitMin b.natMemMin natRunV := by
    unfold candNonRescueSingle19 natSingleRoofline19
    dsimp only
    change b.candBitMax * candRunV.bitOps + b.candDramMemMax * candRunV.memBytes +
      lutUnit * candRunV.lutBytes + b.certMax * candRunV.certOps + b.dispatchMax +
      candFallbackRescueCalls * b.rescueMax + perItemGain ≤
      roofMax19 (b.natBitMin * natRunV.bitOps) (b.natMemMin * natRunV.memBytes)
    omega
  have hBatchPerItem := Nat.mul_le_mul_left batchN hPerItem
  rw [Nat.mul_add, Nat.mul_add] at hBatchPerItem
  have hCandResEq : candRunV.rescueOps = sharedToolCalls + candFallbackRescueCalls := by
    change stepsK * (0 + ((dagNodesCost19 candWordBytes candBitWidth fanBits roundCostCoeff gCand).rescueOps +
        lnBlocks * 0)) + (sharedToolCalls + candFallbackRescueCalls) =
      sharedToolCalls + candFallbackRescueCalls
    rw [dagNodesCost_rescueZero19]
    omega
  have hNatResEq : natRunV.rescueOps = sharedToolCalls := rfl
  let rCorner := cornerRescueRate19 b candRunV natRunV
  have hRescueSplit :
      (batchN * candRunV.rescueOps) * rCorner =
      (batchN * natRunV.rescueOps) * rCorner +
      batchN * (candFallbackRescueCalls * b.rescueMax) := by
    have hRC : rCorner =
        (if sharedToolCalls + candFallbackRescueCalls ≤ sharedToolCalls
         then b.rescueMin else b.rescueMax) := by
      unfold rCorner cornerRescueRate19
      rw [hCandResEq, hNatResEq]
    rw [hCandResEq, hNatResEq, hRC, Nat.mul_add, Nat.add_mul,
        Nat.mul_assoc batchN candFallbackRescueCalls _,
        fallbackRescueCornerExact19 b sharedToolCalls candFallbackRescueCalls]
  unfold candCornerBatchUB19 natCornerBatchLB19
  dsimp only
  change candOfflineTicks19 b.candBitMax b.candDramMemMax b.certMax candOff +
    batchN * candNonRescueSingle19 b.candBitMax b.candDramMemMax b.candFastMemMax
      b.certMax b.dispatchMax b.fastCapBytes candRunV +
    (batchN * candRunV.rescueOps) * rCorner <
    batchN * natSingleRoofline19 b.natBitMin b.natMemMin natRunV +
    (batchN * natRunV.rescueOps) * rCorner
  rw [hRescueSplit]
  change candOfflineTicks19 b.candBitMax b.candDramMemMax b.certMax candOff <
    batchN * perItemGain at hConcreteBuildAmortized
  omega

/-- Concrete inhabited structured-parameter generation architecture (`V = 32000 -> u_act = 64`,
    `D_out = 512`, `fanInBits = 9`, `lnDimBits = 9` giving widened `dotAccBits = 42` and
    `lnAccBits = 36` binary-search steps, `K = 4`, `4` full `512`-vector LayerNorm blocks,
    `int16` non-widening post-dot single rounding, `8 KiB` LUT inside `256 KiB` fast cache,
    `2` shared external tool calls, and `1` bounded fallback rescue allowance). -/
def legalGrammarWitnessArch19 : GrammarDotArch19 :=
  { numInputs               := 16
    stepsK                  := 4
    vocabTotal              := 32000
    activeRows              := 64
    outDim                  := 512
    fanInBits               := 9
    lnDimBits               := 9
    bodyMAC                 := 2000000
    prunedBodyMAC           := 0
    bodyWeightWords         := 2000000
    prunedBodyWords         := 0
    lnBlocks                := 4
    natBitWidth             := 16
    candBitWidth            := 16
    natWordBytes            := 2
    candWordBytes           := 2
    trunkDotRows            := 192
    roundCostCoeff          := 2
    lutCallsPerStep         := 2048
    lutCostCoeff            := 4
    lutWords                := 4096
    trunkSlotMoveWords      := 16384
    trunkCertOps            := 10000
    guardBitOpsPerStep      := 10000
    condFallbackBitOps      := 50000000
    condFallbackBytes       := 100000
    sharedToolCalls         := 2
    candFallbackRescueCalls := 1
    humanFlag               := 0
    offlineBuildBitOps      := 50000000000
    offlineBuildBytes       := 50000000
    offlineCertOps          := 100000
    buildPeakBytes          := 16777216
    runLiveWords            := 65536
    fastLiveWords           := 16384 }

def legalGrammarWitnessBand19 : HardwareBand19 :=
  { natBitMin      := 1
    natBitMax      := 2
    natMemMin      := 20
    natMemMax      := 40
    candBitMin     := 1
    candBitMax     := 1
    candDramMemMin := 20
    candDramMemMax := 40
    candFastMemMin := 1
    candFastMemMax := 2
    certMin        := 10
    certMax        := 20
    rescueMin      := 100
    rescueMax      := 200
    dispatchMin    := 1000
    dispatchMax    := 2000
    fastCapBytes   := 262144 }

/-- Non-vacuity witness theorem: proves `structuralGrammarDotSaving19` on `legalGrammarWitnessArch19`
    (`batchN = 16`, `ramCapBytes = 64 MiB`, widened `lnAccBits = 36` and `dotAccBits = 42`),
    deriving strict bit-op reduction, strict asset shrinkage, and `CostCertificateCriterion19`. -/
theorem structuralGrammarSavingWitness19 :
    let a := legalGrammarWitnessArch19
    let b := legalGrammarWitnessBand19
    a.outDim ≤ 2 ^ a.fanInBits ∧
    a.outDim ≤ 2 ^ a.lnDimBits ∧
    0 < a.stepsK * eliminatedStepUnits19 a ∧
    (candUBFromGrammarArch19 a).bitOps < (natLBFromGrammarArch19 a).bitOps ∧
    (candOffFromGrammarArch19 a).assetBytes < (natLBFromGrammarArch19 a).memBytes ∧
    CostCertificateCriterion19 (certFromGrammarArch19 a b 16 67108864) :=
  structuralGrammarDotSaving19
    legalGrammarWitnessArch19 legalGrammarWitnessBand19
    1 1 10000000000 16 67108864
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by dsimp only; decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)

private theorem memReplicateEq19 {α : Type} (n : Nat) (x y : α)
    (h : y ∈ List.replicate n x) : y = x := by
  induction n with
  | zero => cases h
  | succ m ih =>
    rcases List.mem_cons.mp h with rfl | htl
    · rfl
    · exact ih htl

private theorem listReplicateLen19 {α : Type} (n : Nat) (x : α) :
    (List.replicate n x).length = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate, List.length_cons, ih]

private def smallWitnessArch19 : GrammarDotArch19 :=
  { numInputs               := 2
    stepsK                  := 2
    vocabTotal              := 256
    activeRows              := 2
    outDim                  := 2
    fanInBits               := 1
    lnDimBits               := 1
    bodyMAC                 := 4
    prunedBodyMAC           := 0
    bodyWeightWords         := 4
    prunedBodyWords         := 0
    lnBlocks                := 1
    natBitWidth             := 16
    candBitWidth            := 16
    natWordBytes            := 2
    candWordBytes           := 2
    trunkDotRows            := 2
    roundCostCoeff          := 2
    lutCallsPerStep         := 1
    lutCostCoeff            := 4
    lutWords                := 8
    trunkSlotMoveWords      := 16
    trunkCertOps            := 16
    guardBitOpsPerStep      := 64
    condFallbackBitOps      := 0
    condFallbackBytes       := 0
    sharedToolCalls         := 1
    candFallbackRescueCalls := 0
    humanFlag               := 0
    offlineBuildBitOps      := 10000
    offlineBuildBytes       := 200
    offlineCertOps          := 50
    buildPeakBytes          := 4096
    runLiveWords            := 64
    fastLiveWords           := 32 }

private def smallWitnessBand19 : HardwareBand19 :=
  { natBitMin      := 1
    natBitMax      := 2
    natMemMin      := 2
    natMemMax      := 4
    candBitMin     := 1
    candBitMax     := 1
    candDramMemMin := 2
    candDramMemMax := 2
    candFastMemMin := 1
    candFastMemMax := 1
    certMin        := 1
    certMax        := 1
    rescueMin      := 10
    rescueMax      := 20
    dispatchMin    := 5
    dispatchMax    := 10
    fastCapBytes   := 4096 }

private def smallWitnessBox019 : Cell18.Box := ⟨-1024, 1024⟩

private def smallWitnessTrunk19 : MultiDAG19 :=
  [ { parents := [], op := .inputSlot 0, domainBox := [], localDef := 0, jacobian := [], hessian2 := 0 },
    { parents := [], op := .inputSlot 1, domainBox := [], localDef := 0, jacobian := [], hessian2 := 0 } ]

private def smallWitnessActiveRows19 : List (Int × List Int) :=
  [(0, [3, -1]), (1, [-2, 4])]

private def smallWitnessCandDAG19 : MultiDAG19 :=
  smallWitnessTrunk19 ++ mkGrammarHeadNodes19 [0, 1] 1 smallWitnessBox019 smallWitnessActiveRows19

private def smallWitnessInputs19 : Array Int := #[10, -5]

private def pairWitnessFullVocabRows19 : List (Int × List Int) :=
  List.replicate 256 ((0 : Int), ([3, -1] : List Int))

private theorem pairWitnessFullVocabLen19 : pairWitnessFullVocabRows19.length = 256 :=
  listReplicateLen19 256 ((0 : Int), ([3, -1] : List Int))

/-- Concrete checked `MultiDAG19` execution witness: instantiates an explicit `MultiDAG19`
    (`gTrunk ++ mkGrammarHeadNodes19 ...`) on concrete input `#[10, -5]`, proves checked in-box
    array execution `evalMultiArrayChecked19 gCand #[10, -5] = some outArr` with
    `outArr.toList = [10, -5, 35, -39]` and `DAGWeightsAndBoxesFitBitWidth19`, and proves both
    `leCostVec19` (under widened `lnAccBits = 20`, `dotAccBits = 34`) and `CostCertificateCriterion19`. -/
theorem concreteDAGStructuralSavingWitness19 :
    let smallArch : GrammarDotArch19 :=
      { numInputs               := 2
        stepsK                  := 2
        vocabTotal              := 256
        activeRows              := 2
        outDim                  := 2
        fanInBits               := 1
        lnDimBits               := 1
        bodyMAC                 := 4
        prunedBodyMAC           := 0
        bodyWeightWords         := 4
        prunedBodyWords         := 0
        lnBlocks                := 1
        natBitWidth             := 16
        candBitWidth            := 16
        natWordBytes            := 2
        candWordBytes           := 2
        trunkDotRows            := 2
        roundCostCoeff          := 2
        lutCallsPerStep         := 1
        lutCostCoeff            := 4
        lutWords                := 8
        trunkSlotMoveWords      := 16
        trunkCertOps            := 16
        guardBitOpsPerStep      := 64
        condFallbackBitOps      := 0
        condFallbackBytes       := 0
        sharedToolCalls         := 1
        candFallbackRescueCalls := 0
        humanFlag               := 0
        offlineBuildBitOps      := 10000
        offlineBuildBytes       := 200
        offlineCertOps          := 50
        buildPeakBytes          := 4096
        runLiveWords            := 64
        fastLiveWords           := 32 }
    let b : HardwareBand19 :=
      { natBitMin      := 1
        natBitMax      := 2
        natMemMin      := 2
        natMemMax      := 4
        candBitMin     := 1
        candBitMax     := 1
        candDramMemMin := 2
        candDramMemMax := 2
        candFastMemMin := 1
        candFastMemMax := 1
        certMin        := 1
        certMax        := 1
        rescueMin      := 10
        rescueMax      := 20
        dispatchMin    := 5
        dispatchMax    := 10
        fastCapBytes   := 4096 }
    let box0 : Cell18.Box := ⟨-1024, 1024⟩
    let gTrunk : MultiDAG19 :=
      [ { parents := [], op := .inputSlot 0, domainBox := [], localDef := 0, jacobian := [], hessian2 := 0 },
        { parents := [], op := .inputSlot 1, domainBox := [], localDef := 0, jacobian := [], hessian2 := 0 } ]
    let activeRowList : List (Int × List Int) := [(0, [3, -1]), (1, [-2, 4])]
    let gCand := gTrunk ++ mkGrammarHeadNodes19 [0, 1] 1 box0 activeRowList
    let inputs : Array Int := #[10, -5]
    let stepExec := dagExecutionCostUB19 smallArch.numInputs smallArch.candWordBytes
      smallArch.candBitWidth smallArch.fanInBits smallArch.roundCostCoeff smallArch.lnBlocks
      smallArch.outDim smallArch.lnDimBits gCand
    let caseEnv : CostVec19 := ⟨0, 0, 0, 0, 0, 1, 0⟩
    (∃ outArr : Array Int,
      evalMultiArrayChecked19 gCand inputs = some outArr ∧
      outArr.toList = [10, -5, 35, -39] ∧
      WellFormedDAG19 smallArch.numInputs gCand = true ∧
      AllNodesInDomainBox19 gCand inputs.toList = true) ∧
    DAGWeightsAndBoxesFitBitWidth19 smallArch.candBitWidth smallArch.fanInBits gCand = true ∧
    leCostVec19 (CostVec19.add (CostVec19.scale smallArch.stepsK stepExec) caseEnv)
      (candUBFromGrammarArch19 smallArch) ∧
    CostCertificateCriterion19 (certFromGrammarArch19 smallArch b 8 65536) := by
  dsimp only
  have hListEval : evalMultiChecked19 smallWitnessCandDAG19 [10, -5] = some [10, -5, 35, -39] := rfl
  have hFit : DAGWeightsAndBoxesFitBitWidth19 16 1 smallWitnessCandDAG19 = true := rfl
  have hArrEx : ∃ outArr : Array Int,
      evalMultiArrayChecked19 smallWitnessCandDAG19 smallWitnessInputs19 = some outArr ∧
      outArr.toList = [10, -5, 35, -39] := by
    have hBridge := evalMultiArrayChecked19_toList_eq smallWitnessCandDAG19 smallWitnessInputs19
    cases hRun : evalMultiArrayChecked19 smallWitnessCandDAG19 smallWitnessInputs19 with
    | none =>
      rw [hRun] at hBridge
      change none = evalMultiChecked19 smallWitnessCandDAG19 [10, -5] at hBridge
      rw [hListEval] at hBridge
      contradiction
    | some outArr =>
      rw [hRun] at hBridge
      change some outArr.toList = evalMultiChecked19 smallWitnessCandDAG19 [10, -5] at hBridge
      rw [hListEval] at hBridge
      exact ⟨outArr, rfl, Option.some.inj hBridge⟩
  rcases hArrEx with ⟨outArr, hChecked, hOutList⟩
  have hBounded := dagExecutionBoundedByGrammarArch19
    smallWitnessArch19
    smallWitnessTrunk19 [0, 1] 1 smallWitnessBox019 smallWitnessActiveRows19
    smallWitnessInputs19 outArr hChecked hFit rfl
    (by
      dsimp only [TrunkFitsGrammarArch19]
      decide)
    rfl rfl
    (by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | htail
      · rfl
      · rcases List.mem_cons.mp htail with rfl | hnil
        · rfl
        · cases hnil)
  refine ⟨⟨outArr, hChecked, hOutList, hBounded.1, hBounded.2.1⟩, hFit, hBounded.2.2.2.2, ?_⟩
  exact (structuralGrammarDotSaving19
    smallWitnessArch19 smallWitnessBand19 1 1 50000 8 65536
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by dsimp only; decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)).2.2.2.2.2

/-- Inhabited concrete `(gNat, gCand)` graph-pair witness discharging `concreteGraphPairGrammarCert19`
    directly on `gNat` (`256` output-head nodes) vs `gCand` (`2` active output-head nodes) with
    checked execution `evalMultiArrayChecked19 gCand #[10, -5] = some outArr`, concrete
    `dagArrayExecCostUB19`, concrete `dagOfflineBuildCostUB19`, and concrete `dagNatExecCostLB19`. -/
theorem concreteCheckedGraphPairSavingWitness19 :
    let box0 : Cell18.Box := ⟨-1024, 1024⟩
    let gTrunk : MultiDAG19 :=
      [ { parents := [], op := .inputSlot 0, domainBox := [], localDef := 0, jacobian := [], hessian2 := 0 },
        { parents := [], op := .inputSlot 1, domainBox := [], localDef := 0, jacobian := [], hessian2 := 0 } ]
    let fullVocabRows : List (Int × List Int) := List.replicate 256 ((0 : Int), ([3, -1] : List Int))
    let activeVocabRows : List (Int × List Int) := [(0, [3, -1]), (1, [-2, 4])]
    let gCand := gTrunk ++ mkGrammarHeadNodes19 [0, 1] 1 box0 activeVocabRows
    let gNat := gTrunk ++ mkGrammarHeadNodes19 [0, 1] 1 box0 fullVocabRows
    let inputs : Array Int := #[10, -5]
    let b : HardwareBand19 :=
      { natBitMin      := 1
        natBitMax      := 2
        natMemMin      := 2
        natMemMax      := 4
        candBitMin     := 1
        candBitMax     := 1
        candDramMemMin := 2
        candDramMemMax := 2
        candFastMemMin := 1
        candFastMemMax := 1
        certMin        := 1
        certMax        := 1
        rescueMin      := 10
        rescueMax      := 20
        dispatchMin    := 5
        dispatchMax    := 10
        fastCapBytes   := 4096 }
    let candOff := dagOfflineBuildCostUB19 2 100 1 2 1024 gCand
    let stepExec := dagArrayExecCostUB19 inputs.size 2 16 1 2 1 2 1 gCand
    let candRunV := CostVec19.add (CostVec19.scale 2 stepExec) ⟨0, 0, 0, 0, 0, 1, 0⟩
    let natRunV := dagNatExecCostLB19 2 2 16 1 2 1 0 gNat
    let cert : CostCertificate19 := ⟨b, 8, candOff, candRunV, 128, 64, natRunV, 65536⟩
    (∃ outArr : Array Int, evalMultiArrayChecked19 gCand inputs = some outArr) ∧
    candRunV.bitOps < natRunV.bitOps ∧
    candOff.assetBytes < natRunV.memBytes ∧
    CostCertificateCriterion19 cert := by
  dsimp only
  have hListEval : evalMultiChecked19 smallWitnessCandDAG19 [10, -5] = some [10, -5, 35, -39] := rfl
  have hFit : DAGWeightsAndBoxesFitBitWidth19 16 1 smallWitnessCandDAG19 = true := rfl
  have hArrEx : ∃ outArr : Array Int,
      evalMultiArrayChecked19 smallWitnessCandDAG19 smallWitnessInputs19 = some outArr := by
    have hBridge := evalMultiArrayChecked19_toList_eq smallWitnessCandDAG19 smallWitnessInputs19
    cases hRun : evalMultiArrayChecked19 smallWitnessCandDAG19 smallWitnessInputs19 with
    | none =>
      rw [hRun] at hBridge
      change none = evalMultiChecked19 smallWitnessCandDAG19 [10, -5] at hBridge
      rw [hListEval] at hBridge
      contradiction
    | some outArr =>
      exact ⟨outArr, rfl⟩
  rcases hArrEx with ⟨outArr, hChecked⟩
  have hFullW : ∀ r ∈ pairWitnessFullVocabRows19, r.2.length = 2 := by
    intro r hr
    have hEq := memReplicateEq19 256 ((0 : Int), ([3, -1] : List Int)) r hr
    rw [hEq]
    rfl
  have hActW : ∀ r ∈ smallWitnessActiveRows19, r.2.length = 2 := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | htl
    · rfl
    · rcases List.mem_cons.mp htl with rfl | hnil
      · rfl
      · cases hnil
  have hMain := concreteGraphPairGrammarCert19
    smallWitnessTrunk19 [0, 1] 1 smallWitnessBox019
    pairWitnessFullVocabRows19 smallWitnessActiveRows19 smallWitnessInputs19 outArr
    smallWitnessBand19
    2 2 1 1 1 2
    2 2 16 16
    100 1024
    0 0 1 0 0
    1 1 50000 8 128 64 65536
    hChecked hFit
    (by decide) (by decide)
    (by rw [pairWitnessFullVocabLen19]; decide)
    (by decide) rfl hFullW hActW
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      dsimp only
      rw [pairWitnessFullVocabLen19]
      decide)
    (by dsimp only; decide)
    (by dsimp only; decide)
    (by dsimp only; decide)
    (by decide)
  have hAssetLt :
      (dagOfflineBuildCostUB19 2 100 1 2 1024 smallWitnessCandDAG19).assetBytes <
      (dagNatExecCostLB19 2 2 16 1 2 1 0
        (smallWitnessTrunk19 ++
          mkGrammarHeadNodes19 [0, 1] 1 smallWitnessBox019 pairWitnessFullVocabRows19)).memBytes := by
    have hOffA : (dagOfflineBuildCostUB19 2 100 1 2 1024 smallWitnessCandDAG19).assetBytes = 16 := by
      decide
    unfold dagNatExecCostLB19
    rw [dagNatNodesCostLB_append19,
        dagNatNodesCostLB_mkGrammarHeadNodes19 2 16 1 2 [0, 1] smallWitnessBox019
          pairWitnessFullVocabRows19 hFullW,
        pairWitnessFullVocabLen19, hOffA]
    have hTrMem : (dagNatNodesCostLB19 2 16 smallWitnessTrunk19).memBytes = 0 := by decide
    unfold CostVec19.add
    dsimp only
    rw [hTrMem]
    omega
  exact ⟨⟨outArr, hChecked⟩, hMain.2.2.2.2.1, hAssetLt, hMain.2.2.2.2.2⟩

/-- Structural diagnostic theorem explaining why `vision-instance-20261230` (`98529d2`) lies outside
    `structuralGrammarDotSaving19`: bitwidth doubled (`64 > 32`), word bytes doubled (`8 > 4`), and the
    `6.82 MB` unary LUT overflows a `2 MiB` L2 fast cache triggering DRAM cache thrashing. -/
theorem vision98529ViolatesStructuralPremises19 :
    let natBitWidth := 32
    let candBitWidth := 64
    let natWordBytes := 4
    let candWordBytes := 8
    let l2FastCapBytes := 2097152
    ¬ (candBitWidth ≤ natBitWidth) ∧
    ¬ (candWordBytes ≤ natWordBytes) ∧
    ¬ (vision98529Instance.candKnotValues * candWordBytes ≤ l2FastCapBytes) := by
  unfold vision98529Instance
  dsimp only
  omega

/-- Small-batch `N = 3 < 6` unamortized version-churn failure counterexample:
    with per-run structural saving `gain = 10 - 6 = 4 > 0` and offline construction cost `off = 20`,
    break-even requires `batchN >= 6` (`20 / 4 + 1 = 6`, matching `Compare18.breakeven`).
    At `batchN = 3 < 6`, total candidate cost `20 + 3 * 6 = 38` strictly exceeds native cost `3 * 10 = 30`,
    whereas `batchN = 6` achieves `20 + 6 * 6 = 56 < 60`. -/
theorem smallBatchUnamortizedFailure19 :
    let offCost := 20
    let candRun := 6
    let natRun := 10
    let gain := natRun - candRun
    0 < gain ∧
    natRun * 3 < offCost + candRun * 3 ∧
    offCost + candRun * 6 < natRun * 6 ∧
    (0 + offCost + 6 * candRun < 0 + 6 * (candRun + gain) ↔ offCost / gain < 6) := by
  dsimp only
  refine ⟨by omega, by omega, by omega, ?_⟩
  exact Compare18.breakeven 0 6 20 4 6 (by omega)

/-! ### Synthetic Model Consistency vs Uninstantiated External Hardware Obligations -/

/-- Dedicated synthetic witness marker ensuring synthetic algebraic consistency checks never
    hold or impersonate an empirical hardware measurement tag. -/
inductive SyntheticModelTag19 where
  | syntheticModelWitness
  deriving DecidableEq

/-- Purely synthetic mathematical parameter bundle used strictly to verify internal consistency
    and refutability of the six hardware constraint inequalities without claiming or fabricating
    empirical target-machine measurements. -/
structure SyntheticHardwareModel19 where
  witnessTag                    : SyntheticModelTag19
  modeledTheta                  : HardwareTheta19
  modeledIrreducibleNatBitOps   : Nat
  claimedNatBitOpsLB            : Nat
  modeledIrreducibleNatMemBytes : Nat
  claimedNatMemBytesLB          : Nat
  modeledRuntimeRamPeakBytes    : Nat
  certifiedRamPeakUB            : Nat
  ramCapBytes                   : Nat
  modeledRuntimeFastPeakBytes   : Nat
  modeledCondFallbackCost       : Int
  certifiedFallbackEnvelopeUB   : Int
  modeledRunsBeforeStampChange  : Nat
  requiredBreakevenBatch        : Nat
  deriving DecidableEq

/-- Six-inequality consistency schema evaluated on a `SyntheticHardwareModel19`. -/
structure SyntheticHardwareSchemaConsistent19
    (b : HardwareBand19) (m : SyntheticHardwareModel19) : Prop where
  syntheticWitnessTagged :
    m.witnessTag = .syntheticModelWitness
  hardwareBandConsistent :
    InHardwareBand19 b m.modeledTheta
  nativeScheduleLowerBoundConsistent :
    m.claimedNatBitOpsLB ≤ m.modeledIrreducibleNatBitOps ∧
    m.claimedNatMemBytesLB ≤ m.modeledIrreducibleNatMemBytes
  peakMemoryEnvelopeConsistent :
    m.modeledRuntimeRamPeakBytes ≤ m.certifiedRamPeakUB ∧
    m.modeledRuntimeRamPeakBytes ≤ m.ramCapBytes ∧
    m.modeledRuntimeFastPeakBytes ≤ b.fastCapBytes
  fallbackEnvelopeConsistent :
    m.modeledCondFallbackCost ≤ m.certifiedFallbackEnvelopeUB
  versionLifetimeConsistent :
    0 < m.requiredBreakevenBatch ∧
    m.requiredBreakevenBatch ≤ m.modeledRunsBeforeStampChange

private def synthWitnessTheta19 : HardwareTheta19 :=
  { natBitUnit      := 1
    natMemUnit      := 25
    candBitUnit     := 1
    candDramMemUnit := 30
    candFastMemUnit := 2
    certUnit        := 15
    rescueUnit      := 150
    dispatchTicks   := 1500 }

private def synthWitnessModel19 : SyntheticHardwareModel19 :=
  { witnessTag                    := .syntheticModelWitness
    modeledTheta                  := synthWitnessTheta19
    modeledIrreducibleNatBitOps   := 18825216000
    claimedNatBitOpsLB            := 18825216000
    modeledIrreducibleNatMemBytes := 36768000
    claimedNatMemBytesLB          := 36768000
    modeledRuntimeRamPeakBytes    := 20000000
    certifiedRamPeakUB            := 21000000
    ramCapBytes                   := 67108864
    modeledRuntimeFastPeakBytes   := 32768
    modeledCondFallbackCost       := 40
    certifiedFallbackEnvelopeUB   := 50
    modeledRunsBeforeStampChange  := 32
    requiredBreakevenBatch        := 16 }

private def synthChurnModel19 : SyntheticHardwareModel19 :=
  { synthWitnessModel19 with
    modeledRunsBeforeStampChange := 3
    requiredBreakevenBatch       := 6 }

/-- Proves that the six hardware constraint inequalities are mathematically self-consistent
    (satisfiable on an explicitly labeled `.syntheticModelWitness`) and non-trivial (refuted when
    version churn `3 < 6` violates the batch amortization floor), without constructing any
    empirical-layer measurement record. -/
theorem externalHardwareSchemaConsistentOnSyntheticModel19 :
    (∃ (b : HardwareBand19) (m : SyntheticHardwareModel19),
      m.witnessTag = .syntheticModelWitness ∧
      SyntheticHardwareSchemaConsistent19 b m) ∧
    (∃ (b : HardwareBand19) (badM : SyntheticHardwareModel19),
      ¬ SyntheticHardwareSchemaConsistent19 b badM) := by
  refine ⟨⟨legalGrammarWitnessBand19, synthWitnessModel19, rfl, ?_⟩,
          ⟨legalGrammarWitnessBand19, synthChurnModel19, ?_⟩⟩
  · refine ⟨rfl, ?_, ⟨by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
      by decide, ⟨by decide, by decide⟩⟩
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide⟩
  · intro hBad
    have hChurn : 6 ≤ 3 := hBad.versionLifetimeConsistent.2
    omega

/-- External target-machine and live-workload telemetry carrier, kept strictly uninstantiated in
    mathematical proofs and supplied only after real physical benchmarking on target silicon. -/
structure EmpiricalHardwareReadings19 where
  layerTag                      : ConclusionLayer19
  measuredTheta                 : HardwareTheta19
  trueIrreducibleNatBitOps      : Nat
  claimedNatBitOpsLB            : Nat
  trueIrreducibleNatMemBytes    : Nat
  claimedNatMemBytesLB          : Nat
  osMeasuredRamPeakBytes        : Nat
  modeledRamPeakBytes           : Nat
  ramCapBytes                   : Nat
  osMeasuredFastPeakBytes       : Nat
  actualScaledCondFallbackCost  : Int
  certifiedFallbackEnvelopeUB   : Int
  actualRunsBeforeStampChange   : Nat
  requiredBreakevenBatch        : Nat
  deriving DecidableEq

/-- Explicit `: Prop`-parameterized external physical/engineering obligation record required as
    an external premise in `verifiedEndToEndResourceDominance19` before claiming real-silicon
    wall-clock resource reduction:
    1. Telemetry record is externally authenticated at `.engineeringEmpirical`;
    2. Target hardware unit durations (compute, DRAM/cache bandwidth, cert, rescue, dispatch) lie in `b`;
    3. Claimed native baseline `bitOps` and `memBytes` lower bounds are genuinely irreducible in production;
    4. OS allocator / runtime peak RAM and fast-memory footprints stay within modeled bounds and hardware caps;
    5. Live workload correlated fallback cost stays within the certified upper envelope;
    6. Frozen `Panel.Stamp` lifetime achieves at least `requiredBreakevenBatch >= 1` runs before version churn. -/
structure ExternalHardwareObligations19
    (b : HardwareBand19) (obs : EmpiricalHardwareReadings19) : Prop where
  empiricalLayerTagged :
    obs.layerTag = .engineeringEmpirical
  hardwareBandCalibrated :
    InHardwareBand19 b obs.measuredTheta
  nativeScheduleIrreducible :
    obs.claimedNatBitOpsLB ≤ obs.trueIrreducibleNatBitOps ∧
    obs.claimedNatMemBytesLB ≤ obs.trueIrreducibleNatMemBytes
  osAllocatorPeakSound :
    obs.osMeasuredRamPeakBytes ≤ obs.modeledRamPeakBytes ∧
    obs.osMeasuredRamPeakBytes ≤ obs.ramCapBytes ∧
    obs.osMeasuredFastPeakBytes ≤ b.fastCapBytes
  empiricalFallbackWithinEnvelope :
    obs.actualScaledCondFallbackCost ≤ obs.certifiedFallbackEnvelopeUB
  versionLifetimeMeetsBatchFloor :
    0 < obs.requiredBreakevenBatch ∧
    obs.requiredBreakevenBatch ≤ obs.actualRunsBeforeStampChange

/-- End-to-end Group E bridge theorem (`verifiedEndToEndResourceDominance19`):
    combines mathematical certificate acceptance (`CostCertificateCriterion19`) with fulfilled
    empirical hardware obligations (`ExternalHardwareObligations19`) to guarantee strict actual
    resource dominance, OS memory safety, and non-degraded human review boundary on the target machine. -/
theorem verifiedEndToEndResourceDominance19
    (cert : CostCertificate19)
    (obs : EmpiricalHardwareReadings19)
    (candOffAct : OfflineCost19)
    (candAct natAct : CostVec19)
    (candActualTicks natActualTicks : Nat)
    (hCert : CostCertificateCriterion19 cert)
    (hExt : ExternalHardwareObligations19 cert.band obs)
    (hRamCapEq : obs.ramCapBytes = cert.ramCapBytes)
    (hBatchSponsored : cert.batchN = obs.requiredBreakevenBatch)
    (hOff : leOfflineCost19 candOffAct cert.candOffUB)
    (hCand : leCostVec19 candAct cert.candRunUB)
    (hNat : leCostVec19 cert.natRunLB natAct)
    (hModeledRam : obs.modeledRamPeakBytes ≤ cert.candRamPeak)
    (hFastBound : obs.osMeasuredFastPeakBytes ≤ cert.candFastPeak)
    (hCandPhys : candActualTicks ≤
      candBatchCeiling19 obs.measuredTheta cert.band.fastCapBytes cert.batchN candOffAct candAct)
    (hNatPhys : natBatchFloor19 obs.measuredTheta cert.batchN natAct ≤ natActualTicks) :
    obs.layerTag = .engineeringEmpirical ∧
    cert.batchN ≤ obs.actualRunsBeforeStampChange ∧
    obs.osMeasuredRamPeakBytes ≤ cert.ramCapBytes ∧
    MemGate19 candOffAct candAct obs.osMeasuredRamPeakBytes obs.osMeasuredFastPeakBytes
      cert.ramCapBytes cert.band.fastCapBytes ∧
    HumanNonIncrease19 candAct natAct ∧
    candActualTicks < natActualTicks := by
  have hRamAct : obs.osMeasuredRamPeakBytes ≤ cert.candRamPeak :=
    Nat.le_trans hExt.osAllocatorPeakSound.1 hModeledRam
  have hSound := costCertificateSound19 cert obs.measuredTheta candOffAct candAct natAct
    obs.osMeasuredRamPeakBytes obs.osMeasuredFastPeakBytes candActualTicks natActualTicks
    hCert hExt.hardwareBandCalibrated hOff hCand hNat hRamAct hFastBound hCandPhys hNatPhys
  have hBatchLe : cert.batchN ≤ obs.actualRunsBeforeStampChange := by
    rw [hBatchSponsored]
    exact hExt.versionLifetimeMeetsBatchFloor.2
  have hOsRamCap : obs.osMeasuredRamPeakBytes ≤ cert.ramCapBytes := by
    rw [← hRamCapEq]
    exact hExt.osAllocatorPeakSound.2.1
  exact ⟨hExt.empiricalLayerTagged, hBatchLe, hOsRamCap, hSound.1, hSound.2.1, hSound.2.2⟩

/-- Per-case batch cost summation over an explicit non-empty case list `batch : List W`,
    enabling heterogeneous per-case accounting (primary widened-bitwidth fast path, full fallback
    `sunk + rescue`, and non-zero already-spent `hold` inspection costs) on the same batch list. -/
def batchCaseCostSum19 {W : Type} (costOf : W → Nat) : List W → Nat
  | [] => 0
  | w :: ws => costOf w + batchCaseCostSum19 costOf ws

private theorem batchCaseCostSum19_mono {W : Type}
    (f g : W → Nat) (batch : List W)
    (hLe : ∀ w ∈ batch, f w ≤ g w) :
    batchCaseCostSum19 f batch ≤ batchCaseCostSum19 g batch := by
  induction batch with
  | nil =>
    unfold batchCaseCostSum19
    omega
  | cons w ws ih =>
    unfold batchCaseCostSum19
    have hHead := hLe w List.mem_cons_self
    have hTail := ih (fun v hv => hLe v (List.mem_cons_of_mem w hv))
    omega

/-- Heterogeneous batch summation dominance theorem (`batchListSummedCostDominance19`):
    over any explicit non-empty batch `batch : List W` (`0 < batch.length`), when per-case
    candidate upper bounds `caseCandUB w` (including full fallback `sunk + rescue` and non-zero
    `hold` inspection cost) and one-time `candOffUB` satisfy the batch certificate inequality
    `candOffUB + \sum_{w \in batch} caseCandUB(w) < \sum_{w \in batch} caseNatLB(w)`,
    actual batch resource consumption strictly decreases (`candOffAct + \sum caseCandAct < \sum caseNatAct`). -/
theorem batchListSummedCostDominance19 {W : Type}
    (batch : List W)
    (candOffAct candOffUB : Nat)
    (caseCandAct caseCandUB caseNatLB caseNatAct : W → Nat)
    (hNonempty : 0 < batch.length)
    (hOff : candOffAct ≤ candOffUB)
    (hCand : ∀ w ∈ batch, caseCandAct w ≤ caseCandUB w)
    (hNat : ∀ w ∈ batch, caseNatLB w ≤ caseNatAct w)
    (hCert : candOffUB + batchCaseCostSum19 caseCandUB batch <
      batchCaseCostSum19 caseNatLB batch) :
    0 < batch.length ∧
    candOffAct + batchCaseCostSum19 caseCandAct batch <
      batchCaseCostSum19 caseNatAct batch := by
  have hCandSum := batchCaseCostSum19_mono caseCandAct caseCandUB batch hCand
  have hNatSum := batchCaseCostSum19_mono caseNatLB caseNatAct batch hNat
  exact ⟨hNonempty, by omega⟩

end GroupE19
