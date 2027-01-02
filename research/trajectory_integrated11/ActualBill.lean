import GraphTrace

namespace ActualBill
open Spine19 GroupE19 PrimitiveWidth GraphTrace

def isKernelWidth (p : Primitive) : Bool :=
  match p with | .mul .. | .round .. => true | _ => false

def kernelWidths (xs : List Primitive) : Nat := (xs.filter isKernelWidth).length

def reportWidths (xs : List Primitive) : Nat := xs.length

def totalWidthQueries (xs : List Primitive) : Nat := kernelWidths xs+reportWidths xs

theorem width_queries_bounded (xs : List Primitive) :
    totalWidthQueries xs ≤ 2*xs.length := by
  have h := List.length_filter_le isKernelWidth xs
  unfold totalWidthQueries kernelWidths reportWidths
  omega

def feeAt (w : Nat) (p : Primitive) : Nat :=
  match p with
  | .mul _ _ t => Binary.scanFee w t.calls
  | .round _ _ t => Binary.scanFee w t.calls
  | _ => 128*Binary.frameBits (w+1)

theorem feeAt_exact (p : Primitive) : feeAt (bitWidth p) p = fee p := by cases p <;> rfl

structure Ledger where
  scanFrames : Nat
  primitiveCalls : Nat
  logicalBitCharge : Nat
  maxOperandWidth : Nat
  widthDiscoveryQueries : Nat
  deriving DecidableEq

def summarize : List Primitive → Ledger
  | [] => ⟨0,0,0,0,0⟩
  | p::ps =>
      let w := bitWidth p
      let r := summarize ps
      ⟨scans p+r.scanFrames,1+r.primitiveCalls,feeAt w p+r.logicalBitCharge,
       max w r.maxOperandWidth,(if isKernelWidth p then 2 else 1)+r.widthDiscoveryQueries⟩

theorem ledger_exact (xs : List Primitive) :
    (summarize xs).scanFrames = scanCalls xs ∧
    (summarize xs).primitiveCalls = xs.length ∧
    (summarize xs).logicalBitCharge = bitBill xs ∧
    (summarize xs).widthDiscoveryQueries = totalWidthQueries xs := by
  induction xs with
  | nil => simp [summarize,scanCalls,bitBill,totalWidthQueries,kernelWidths,reportWidths]
  | cons p ps ih =>
      cases h : isKernelWidth p <;> simp [summarize,scanCalls,bitBill,totalWidthQueries,kernelWidths,
        reportWidths,feeAt_exact,h,ih.1,ih.2.1,ih.2.2.1] at *
      all_goals omega

theorem ledger_covers_every_operand_width (xs : List Primitive) (p : Primitive) (h : p ∈ xs) :
    bitWidth p ≤ (summarize xs).maxOperandWidth := by
  induction xs with
  | nil => simp at h
  | cons q qs ih =>
      rcases List.mem_cons.mp h with rfl|h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

-- Other axes do not silently vanish or get added to the bit count.
-- Width discovery and external rescue/verification may have independently
-- supplied actual fees; hardware CPU and memory metrics must be observations.
structure FullLedger where
  logical : Ledger
  addressEvents : List PrefixMeter481.Event
  measuredWidthFee : Option Nat
  externalCertificateFee : Option Nat
  externalRescueFee : Option Nat
  observedCPU : Option Nat
  observedMemoryPeak : Option Nat

def report (r : GraphTrace.Result) (widthFee cert rescue cpu mem : Option Nat) : FullLedger :=
  ⟨summarize r.arithmetic,r.access,widthFee,cert,rescue,cpu,mem⟩

theorem report_keeps_actual_prefix (r : GraphTrace.Result) (w c e cpu mem : Option Nat) :
    (report r w c e cpu mem).addressEvents = r.access ∧
    (report r w c e cpu mem).measuredWidthFee = w ∧
    (report r w c e cpu mem).externalCertificateFee = c ∧
    (report r w c e cpu mem).externalRescueFee = e ∧
    (report r w c e cpu mem).observedCPU = cpu ∧
    (report r w c e cpu mem).observedMemoryPeak = mem := by simp [report]

-- The original per-node guard did not inspect the norm parameters. This
-- explicit execution refutes interpreting the old fixed allowance as a
-- universal bound for the selected binary fee convention.
def normNode (sc eps : Nat) (g b : Int) : MultiNode19 :=
  ⟨[0,1],.layerNorm sc eps g b,[⟨0,1⟩,⟨0,1⟩],0,[0,0],0⟩

theorem old_guard_ignores_norm_parameters (sc eps : Nat) (g b : Int) :
    nodeWeightsAndBoxesFit19 1 1 (normNode sc eps g b) = true := by rfl

theorem old_fixed_bit_budget_ignores_norm_parameters (wb bw fan coeff sc eps : Nat) (g b : Int) :
    (dagNodeArrayCost19 wb bw fan coeff (normNode sc eps g b)).bitOps =
    (dagNodeArrayCost19 wb bw fan coeff (normNode 1 1 1 0)).bitOps := by rfl

def concrete : GraphTrace.Result := GraphTrace.step #[] #[1,1] (normNode 1 1 1024 0)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 1500000 in
theorem old_bound_is_not_universal :
    nodeWeightsAndBoxesFit19 1 1 (normNode 1 1 1024 0) = true ∧
    concrete.result = some #[1,1,1024] ∧
    (dagNodeArrayCost19 1 1 1 1 (normNode 1 1 1024 0)).bitOps < bitBill concrete.arithmetic := by
  decide

end ActualBill
