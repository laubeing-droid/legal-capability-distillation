import LastUseStorage
import Spine19
import Std

namespace ResourceLedger472

/-! Actual event stream with nonoverlapping classes and explicit memory snapshots.
No claim that a historical CostVec19 alone carries nonrecorded tool fees/peaks. -/
structure Frame where
  mainActive : Nat
  mainCert : Nat
  mainTmp : Nat
  mainFallback : Nat
  fastActive : Nat
  fastCert : Nat
  fastTmp : Nat
  fastFallback : Nat
 deriving DecidableEq, Repr

def Frame.main (f : Frame) : Nat := f.mainActive+f.mainCert+f.mainTmp+f.mainFallback
def Frame.fast (f : Frame) : Nat := f.fastActive+f.fastCert+f.fastTmp+f.fastFallback

inductive Event where
  | arithmetic (shapeCount bitWork : Nat)
  | readRegular (bytes : Nat)
  | readLookup (bytes : Nat)
  | writeOrMove (bytes : Nat)
  | certify (work : Nat)
  | toolAttempt (rescueOps fee : Nat) -- attempted calls billed even if no output
  | human (work : Nat)
  | snapshot (resident : Frame)
 deriving DecidableEq, Repr

-- Compatible field views of old CostVec19; memBytes/lutBytes are tagged IO
-- events here, not assumed equivalent to historical snapshots.
abbrev OldFields := Spine19.CostVec19

def Event.old : Event → OldFields
  | .arithmetic s b => ⟨s,b,0,0,0,0,0⟩
  | .readRegular b | .writeOrMove b => ⟨0,0,b,0,0,0,0⟩
  | .readLookup b => ⟨0,0,0,b,0,0,0⟩
  | .certify n => ⟨0,0,0,0,n,0,0⟩
  | .toolAttempt n _ => ⟨0,0,0,0,0,n,0⟩
  | .human n => ⟨0,0,0,0,0,0,n⟩
  | .snapshot _ => Spine19.CostVec19.zero

def oldFold : List Event → OldFields
  | [] => Spine19.CostVec19.zero
  | e::es => e.old.add (oldFold es)

-- New seven axes. Peaks are maxima of dynamic bytes; permanent resident
-- assets added once by the gate. Static energy and peak bytes not IO traffic.
structure Bill where
  arith : Nat
  io : Nat
  mainPeak : Nat
  fastPeak : Nat
  cert : Nat
  tool : Nat
  human : Nat
 deriving DecidableEq, Repr

def Bill.zero : Bill := ⟨0,0,0,0,0,0,0⟩
def Bill.combine (a b : Bill) : Bill :=
  ⟨a.arith+b.arith,a.io+b.io,max a.mainPeak b.mainPeak,max a.fastPeak b.fastPeak,
   a.cert+b.cert,a.tool+b.tool,a.human+b.human⟩

def Event.bill : Event → Bill
  | .arithmetic _ b => ⟨b,0,0,0,0,0,0⟩
  | .readRegular b | .readLookup b | .writeOrMove b => ⟨0,b,0,0,0,0,0⟩
  | .certify n => ⟨0,0,0,0,n,0,0⟩
  | .toolAttempt _ fee => ⟨0,0,0,0,0,fee,0⟩
  | .human n => ⟨0,0,0,0,0,0,n⟩
  | .snapshot f => ⟨0,0,f.main,f.fast,0,0,0⟩

def bill : List Event → Bill
  | [] => Bill.zero
  | e::es => e.bill.combine (bill es)

theorem bill_combine_assoc (a b c : Bill) :
    (a.combine b).combine c = a.combine (b.combine c) := by
  cases a; cases b; cases c
  simp [Bill.combine,Nat.add_assoc,Nat.max_assoc]

theorem bill_combine_zero (b : Bill) : Bill.zero.combine b = b := by
  cases b
  simp [Bill.zero,Bill.combine]

theorem sequential_bill (xs ys : List Event) :
    bill (xs++ys) = (bill xs).combine (bill ys) := by
  induction xs with
  | nil => exact (bill_combine_zero _).symm
  | cons x xs ih =>
    change x.bill.combine (bill (xs++ys)) = (x.bill.combine (bill xs)).combine (bill ys)
    rw [ih,bill_combine_assoc]

theorem every_tool_attempt_counts (n fee : Nat) (xs : List Event) :
    (bill (.toolAttempt n fee :: xs)).tool = fee+(bill xs).tool := rfl

theorem non_tool_event_not_tool_fee (e : Event) (h : ∀ n f, e ≠ .toolAttempt n f) :
    e.bill.tool = 0 := by
  cases e <;> simp [Event.bill] at *

def toolFees (xs : List Event) : Nat :=
  (xs.map fun e => match e with | .toolAttempt _ f => f | _ => 0).sum
def framePeak (f : Frame → Nat) : List Event → Nat
  | [] => 0
  | .snapshot s :: tail => max (f s) (framePeak f tail)
  | _ :: tail => framePeak f tail

-- Exact accounting of the corresponding old event representation, no hidden
-- inference from a bare historic vector of operation counts.
theorem old_fields_bridge (xs : List Event) :
    (bill xs).arith = (oldFold xs).bitOps ∧
    (bill xs).io = (oldFold xs).memBytes + (oldFold xs).lutBytes ∧
    (bill xs).cert = (oldFold xs).certOps ∧
    (bill xs).human = (oldFold xs).humanOps ∧
    (bill xs).tool = toolFees xs ∧
    (bill xs).mainPeak = framePeak Frame.main xs ∧
    (bill xs).fastPeak = framePeak Frame.fast xs := by
  induction xs with
  | nil => simp [bill,oldFold,Bill.zero,Spine19.CostVec19.zero,toolFees,framePeak]
  | cons e es ih =>
    rcases ih with ⟨h1,h2,h3,h4,h5,h6,h7⟩
    cases e <;>
      simp only [bill,oldFold,Event.bill,Event.old,Bill.combine,Spine19.CostVec19.add,Spine19.CostVec19.zero,
        toolFees,List.map_cons,List.sum_cons,framePeak,
        Nat.zero_add,Nat.zero_max] at *
    all_goals omega

theorem old_vector_cannot_recover_tool_fee :
    oldFold [.toolAttempt 1 3] = oldFold [.toolAttempt 1 9] ∧
    (bill [.toolAttempt 1 3]).tool ≠ (bill [.toolAttempt 1 9]).tool := by decide +kernel

theorem old_vector_cannot_recover_peak :
   let small : Frame := ⟨1,0,0,0,0,0,0,0⟩
   let large : Frame := ⟨5,2,1,3,0,0,0,0⟩
   oldFold [.snapshot small] = oldFold [.snapshot large] ∧
     (bill [.snapshot small]).mainPeak ≠ (bill [.snapshot large]).mainPeak := by decide +kernel

def bytes (bits : Nat) : Nat := (bits+7)/8
theorem bytes_rounding (bits : Nat) : bits ≤ 8*bytes bits ∧ 8*bytes bits < bits+8 := by
  unfold bytes
  omega

theorem separately_allocated_bytes_may_exceed_packed :
    bytes 1 + bytes 1 > bytes (1+1) := by decide

-- Old exact live write load (simultaneous output+resident previous items),
-- fixed permanent/certificate bytes counted at every snapshot incl. t=0.
def combinedPeakFrom (p : LastUseStorage.Program) (old : Nat → Nat → Bool)
    (resident : Nat) : Nat → Nat
  | 0 => resident
  | n+1 => max (combinedPeakFrom p old resident n)
           (resident + LastUseStorage.writeLoad p old n)

theorem constant_resident_adds_once (p : LastUseStorage.Program)
    (old : Nat → Nat → Bool) (resident n : Nat) :
    combinedPeakFrom p old resident n =
      resident + LastUseStorage.peakFrom p old n := by
  induction n with
  | zero => simp [combinedPeakFrom,LastUseStorage.peakFrom]
  | succ n ih =>
    unfold combinedPeakFrom LastUseStorage.peakFrom
    rw [ih]
    unfold LastUseStorage.maxNat
    by_cases h : LastUseStorage.peakFrom p old n ≤ LastUseStorage.writeLoad p old n
    · have h' : resident + LastUseStorage.peakFrom p old n ≤ resident+LastUseStorage.writeLoad p old n := by omega
      simp [h,Nat.max_eq_right h']
    · have h' : resident+LastUseStorage.writeLoad p old n ≤ resident+LastUseStorage.peakFrom p old n := by omega
      simp [h,Nat.max_eq_left h']

theorem canonical_total_uses_existing_last_use_proof
    (p : LastUseStorage.Program) (pol : LastUseStorage.LegalPolicy p) (assets cert : Nat) :
    combinedPeakFrom p (LastUseStorage.canonOld p) (assets+cert) p.nodes.length ≤
    combinedPeakFrom p (LastUseStorage.policyOld pol) (assets+cert) p.nodes.length := by
  rw [constant_resident_adds_once,constant_resident_adds_once]
  have hh := LastUseStorage.canonicalPeak_is_min p pol
  change LastUseStorage.peakFrom p (LastUseStorage.canonOld p) p.nodes.length ≤
    LastUseStorage.peakFrom p (LastUseStorage.policyOld pol) p.nodes.length at hh
  omega

structure OfflineBill where
  buildArith : Nat
  buildIO : Nat
  buildMainPeak : Nat
  buildFastPeak : Nat
  buildCert : Nat
  storeMain : Nat
  storeFast : Nat
  buildTool : Nat
  buildHuman : Nat
 deriving DecidableEq, Repr

def offlineBill (events : List Event) (assetMain assetFast : Nat) : OfflineBill :=
  let b := bill events
  ⟨b.arith,b.io,b.mainPeak,b.fastPeak,b.cert,assetMain,assetFast,b.tool,b.human⟩

theorem offline_build_retains_tool_and_human (events : List Event) (assetMain assetFast : Nat) :
  (offlineBill events assetMain assetFast).buildTool = (bill events).tool ∧
  (offlineBill events assetMain assetFast).buildHuman = (bill events).human ∧
  (offlineBill events assetMain assetFast).storeMain = assetMain ∧
  (offlineBill events assetMain assetFast).storeFast = assetFast := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def memoryGate (buildPeak mainAsset fastAsset mainCap fastCap : Nat) (b : Bill) : Prop :=
  max buildPeak (mainAsset+b.mainPeak) ≤ mainCap ∧ fastAsset+b.fastPeak ≤ fastCap
def hardGate (buildPeak mainAsset fastAsset mainCap fastCap : Nat) (c base : Bill) : Prop :=
  memoryGate buildPeak mainAsset fastAsset mainCap fastCap c ∧ c.human ≤ base.human

theorem arithmetic_saving_does_not_override_memory
    (buildPeak mainAsset fastAsset mainCap fastCap : Nat) (c base : Bill)
    (h : mainCap < mainAsset+c.mainPeak) :
    ¬ hardGate buildPeak mainAsset fastAsset mainCap fastCap c base := by
  intro hg
  obtain ⟨⟨hmain,_⟩,_⟩ := hg
  omega

theorem arithmetic_saving_does_not_override_human
    (buildPeak mainAsset fastAsset mainCap fastCap : Nat) (c base : Bill)
    (h : base.human < c.human) :
    ¬ hardGate buildPeak mainAsset fastAsset mainCap fastCap c base := by
  intro hg
  exact (Nat.not_lt_of_ge hg.2) h

theorem overlapping_peak_not_stagewise_sum :
   let x : Frame := ⟨4,2,3,5,1,0,0,0⟩
   let y : Frame := ⟨7,1,0,0,0,1,0,0⟩
   (bill [.snapshot x,.snapshot y]).mainPeak = 14 ∧
   (bill [.snapshot x,.snapshot y]).mainPeak ≠ x.main+y.main := by decide +kernel

theorem retry_charge_with_failed_attempt_example :
    (bill [.toolAttempt 1 12,.certify 1,.toolAttempt 1 19]).tool = 31 := by decide +kernel

end ResourceLedger472
