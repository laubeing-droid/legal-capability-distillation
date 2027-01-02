import ActualIncrement471

namespace ActualUnified471
open Spine19 PrimitiveWidth OperatorTrace GraphTrace PrefixMeter481 ActualCost471 ActualIncrement471

-- Explicit binary-width discovery by repeated right-shift. Each shift/
-- comparison is charged in logical bits of the currently remaining word.
-- This is a reference algorithm equivalent to Lean Nat.log2, not a claim
-- about the native runtime's own implementation.
def widthScan (n : Nat) : Nat×Nat :=
  if h:2≤n then
    let rest:=widthScan (n/2)
    (rest.1+1,rest.2+rest.1+1)
  else (1,1)
termination_by n
decreasing_by exact Nat.log2_terminates n h

theorem widthScan_spec (n : Nat) :
    (widthScan n).1=n.log2+1 ∧ (widthScan n).2≤(widthScan n).1*(widthScan n).1 := by
  rw [widthScan,Nat.log2_def]
  by_cases h:2≤n
  · simp only [h,dif_pos,if_true]
    have ih:=widthScan_spec (n/2)
    constructor
    · omega
    · nlinarith [ih.2]
  · simp [h]
termination_by n
decreasing_by exact Nat.log2_terminates n h

theorem actual_discovery_width (e : Primitive) :
    (widthScan (inputMag e)).1=bitWidth e := by
  rw [(widthScan_spec _).1,width_exact]

def discoveryFee (e : Primitive) : Nat :=
  (if ActualBill.isKernelWidth e then 2 else 1)*(widthScan (inputMag e)).2

theorem discovery_bound (e : Primitive) :
    discoveryFee e≤2*bitWidth e*bitWidth e := by
  have h:=(widthScan_spec (inputMag e)).2
  rw [actual_discovery_width] at h
  unfold discoveryFee
  split
  · rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h
  · simp; nlinarith

-- Transform the existing actual-per-primitive scan theorem into a
-- uniform-width upper bound without assuming that old declared costs
-- already dominate these actual operations.
theorem native_fee_bound (e : Primitive) (hs:Sound e) :
    fee e≤Binary.fee (bitWidth e) := by
  cases e with
  | mul a b t => exact mul_fee_by_actual_scan _ _ _ hs
  | round d a t => exact round_fee_by_actual_scan _ _ _ hs
  | _ => simp [PrimitiveWidth.fee,Binary.fee,Binary.scanFee,Binary.frameBits] <;> nlinarith

theorem binary_fee_monotone {a b : Nat} (h:a≤b) : Binary.fee a≤Binary.fee b := by
  unfold Binary.fee Binary.scanFee Binary.frameBits
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))

def arithmeticBill (es : List Primitive) : Nat :=
  (es.map (fun e=>fee e+discoveryFee e)).sum

theorem arithmeticBill_append (a b : List Primitive) :
    arithmeticBill (a++b)=arithmeticBill a+arithmeticBill b := by simp [arithmeticBill,List.sum_append]

theorem arithmetic_bound (es : List Primitive) (w : Nat)
    (hs:∀ e∈es,Sound e) (hw:∀ e∈es,bitWidth e≤w) :
    arithmeticBill es≤es.length*(Binary.fee w+2*w*w) := by
  induction es with
  | nil => simp [arithmeticBill]
  | cons e es ih =>
    have he:=(native_fee_bound e (hs e (by simp))).trans (binary_fee_monotone (hw e (by simp)))
    have hd:=discovery_bound e
    have hd':2*bitWidth e*bitWidth e≤2*w*w := by gcongr; all_goals exact hw e (by simp)
    have ht:=ih (fun e h=>hs e (by simp [h])) (fun e h=>hw e (by simp [h]))
    simp [arithmeticBill,Nat.add_mul] at *
    omega

def achievedWidth (es : List Primitive) := (ActualBill.summarize es).maxOperandWidth

theorem actual_bill_bounded (es : List Primitive) (hs:∀ e∈es,Sound e) :
    arithmeticBill es≤es.length*(Binary.fee (achievedWidth es)+2*achievedWidth es*achievedWidth es) :=
  arithmetic_bound es _ hs (fun e he=>ActualBill.ledger_covers_every_operand_width es e he)

-- Access tariffs are in the SAME logical bit units. Operator entry is
-- zero here because its reached arithmetic is charged separately. The
-- address and data width are explicit, supplied representation widths.
-- Physical array copying/allocator/CPU measurements are separate axes.
def accessTariff (dataBits addrBits : Nat) : Stage→Nat
  | .structural => 4*(dataBits+addrBits+1)
  | .lengthCheck => 2*(addrBits+1)
  | .parentRead => dataBits+addrBits+1
  | .domainCheck => 2*(dataBits+1)
  | .operator => 0
  | .slotWrite => dataBits+addrBits+1

theorem no_double_operator (b a : Nat) : accessTariff b a .operator=0 := rfl

structure BitAttempt where
  inputs : Array Int
  graph : MultiDAG19
  dataBits : Nat
  addrBits : Nat
  certificateBits : Nat
  fallbackBits : Nat
  retryBits : Nat

def attemptAccess (a : BitAttempt) : Nat :=
  accessBill (accessTariff a.dataBits a.addrBits) (GraphTrace.run a.inputs a.graph)

def attemptArithmetic (a : BitAttempt) : Nat :=
  arithmeticBill (GraphTrace.run a.inputs a.graph).arithmetic

def attemptBill (a : BitAttempt) : Nat :=
  attemptAccess a+attemptArithmetic a+a.certificateBits+a.fallbackBits+a.retryBits

def attemptUpper (a : BitAttempt) : Nat :=
  let p:=accessTariff a.dataBits a.addrBits
  let es:=(GraphTrace.run a.inputs a.graph).arithmetic
  let w:=achievedWidth es
  staticBound p a.graph+evalBound p a.graph+es.length*(Binary.fee w+2*w*w)+
    a.certificateBits+a.fallbackBits+a.retryBits

theorem full_attempt_bound (a : BitAttempt) : attemptBill a≤attemptUpper a := by
  have ha:=PrefixMeter481.run_bound (accessTariff a.dataBits a.addrBits) a.inputs a.graph
  rw [← GraphTrace.old_prefix_access_exact] at ha
  have hb:=actual_bill_bounded (GraphTrace.run a.inputs a.graph).arithmetic (GraphTrace.run_sound _ _)
  unfold attemptBill attemptAccess attemptArithmetic attemptUpper
  dsimp only; omega

def batchBill (xs : List BitAttempt) := (xs.map attemptBill).sum
def batchUpper (xs : List BitAttempt) := (xs.map attemptUpper).sum
theorem batch_conservation (a : BitAttempt) (xs : List BitAttempt) :
    batchBill (a::xs)=attemptBill a+batchBill xs := rfl
theorem batch_upper (xs : List BitAttempt) : batchBill xs≤batchUpper xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact Nat.add_le_add (full_attempt_bound a) ih

-- Same-unit certificate for genuine saving: a measured native lower
-- bound and candidate upper bound must be on the same fixed task/units.
theorem strict_saving_from_sandwich (native lower upper : Nat) (xs : List BitAttempt)
    (hNative:lower≤native) (hCandidate:batchUpper xs≤upper) (hGap:upper<lower) :
    batchBill xs<native :=
  ((batch_upper xs).trans hCandidate).trans_lt (hGap.trans_le hNative)

-- Incremental run uses precisely its reached arithmetic trace and
-- selected-address prefix, while the global marking scan is billed once.
def incrementalBill (g : MultiDAG19) (inputs old : Array Int) (seed cut : Nat→Bool) (b a : Nat) :=
  let r:=ActualIncrement471.run g inputs old seed cut
  r.2.bits b b a + PrefixMeter481.bill (accessTariff b a) r.1.access+arithmeticBill r.1.arithmetic

theorem incremental_actual_upper (g : MultiDAG19) (inputs old : Array Int) (seed cut : Nat→Bool) (b a : Nat) :
    let r:=ActualIncrement471.run g inputs old seed cut
    let w:=achievedWidth r.1.arithmetic
    incrementalBill g inputs old seed cut b a≤
       r.2.bits b b a+PrefixMeter481.bill (accessTariff b a) r.1.access+
       r.1.arithmetic.length*(Binary.fee w+2*w*w) := by
  dsimp only [incrementalBill]
  exact Nat.add_le_add_left (actual_bill_bounded _ (run_arithmetic_sound g inputs old seed cut)) _

-- Independent explicit anti-shortcut calculations. Repeated full prefix
-- copying is not constant-time logical array writing, and enumerating every
-- b-bit value is not linear bit complexity.
def copyBill : Nat→Nat
  | 0=>0
  | n+1=>copyBill n+n

theorem repeated_prefix_copy_exact (n : Nat) : 2*copyBill n=n*(n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero=>rfl
    | succ n =>
      simp [copyBill] at ih ⊢
      nlinarith

theorem repeated_prefix_copy_quadratic (n : Nat) : n*n≤copyBill (2*n) := by
  have h:=repeated_prefix_copy_exact (2*n)
  by_cases hn:n=0
  · simp [hn,copyBill]
  · have ht:2*n-1+1=2*n:=by omega
    nlinarith

theorem pow_dominates_square (b : Nat) (hb:4≤b) : b*b≤2^b := by
  induction b with
  | zero=>omega
  | succ b ih =>
    by_cases ht:4≤b
    · have h:=ih ht
      rw [Nat.pow_succ]
      nlinarith
    · have he:b=3:=by omega
      rw [he]
      decide

theorem exhaustive_values_not_linear (K : Nat) : ∃ b, K*b<2^b := by
  refine ⟨K+4,?_⟩
  have h:=pow_dominates_square (K+4) (by omega)
  exact lt_of_lt_of_le (by nlinarith) h

end ActualUnified471
