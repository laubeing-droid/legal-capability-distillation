import Bill78

namespace Ledger78
open Bill78

-- The serialized reference convention of the manuscript. A prefix length
-- and a fresh length avoid truncated subtraction on malformed input.
structure Model where
  active : Nat
  coeff : Nat
  weightBytes : Nat
  cacheBytes : Nat

structure Call where
  model : Model
  cached : Nat
  fresh : Nat
  gen : Nat

-- Count reads of previously present positions before each sequential append.
def before (p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => before p n + (p+n)

theorem pairsTwice (p n : Nat) :
    2 * before p n + n = 2 * (p*n) + n*n := by
  induction n with
  | zero => simp [before]
  | succ n h =>
    rw [before, Nat.mul_succ p, Nat.mul_succ (n+1),Nat.succ_mul n n]
    omega

def tri (n : Nat) := n * (n+1) / 2
def prev (n : Nat) := n * (n-1) / 2

theorem pairs (p n : Nat) :
    before (p+1) n = n*p + tri n ∧ before p n = n*p + prev n := by
  have a := pairsTwice (p+1) n
  have b := pairsTwice p n
  rw [Nat.succ_mul p n] at a
  have sq : n ≤ n*n := by
    cases n with
    | zero => exact Nat.le_refl 0
    | succ n => rw [Nat.mul_succ]; omega
  unfold tri prev
  rw [Nat.mul_succ, Nat.mul_sub, Nat.mul_one, Nat.mul_comm n p]
  omega

def flops (c : Call) :=
  2 * c.model.active * (c.fresh+c.gen) + c.model.coeff *
  (before (c.cached+1) c.fresh + before (c.cached+c.fresh+1) c.gen)

def bytes (c : Call) :=
  (1+c.gen) * c.model.weightBytes * c.model.active + c.model.cacheBytes *
  (c.fresh+c.gen+c.cached+before (c.cached+c.fresh) c.gen)

def fullFlops (c : Call) :=
  2 * c.model.active * (c.fresh+c.gen) + c.model.coeff *
  (c.fresh*c.cached + tri c.fresh + c.gen*(c.cached+c.fresh) + tri c.gen)

def fullHbmBytes (c : Call) :=
  (1+c.gen) * c.model.weightBytes * c.model.active + c.model.cacheBytes *
  (c.fresh+c.gen+c.cached+c.gen*(c.cached+c.fresh)+prev c.gen)

theorem closed (c : Call) : flops c = fullFlops c ∧ bytes c = fullHbmBytes c := by
  unfold flops bytes fullFlops fullHbmBytes
  rw [(pairs c.cached c.fresh).1, (pairs (c.cached+c.fresh) c.gen).1,
    (pairs (c.cached+c.fresh) c.gen).2]
  constructor <;> simp only [Nat.add_assoc]

-- Splitting a sequence with the same mathematical prefix does not change
-- the causal pairs. It need not preserve the number of weight sweeps.
theorem splitReads (p a b : Nat) :
    before p (a+b) = before p a + before (p+a) b := by
  induction b with
  | zero => simp [before]
  | succ b ih =>
    rw [Nat.add_succ,before,ih,before]
    omega

structure Ledger where
  calls : List Call
  launches : Nat
  launchTicks : Nat
  maskTicks : Nat
  deviceTicks : Nat
  cpuTicks : Nat
  rttTicks : Nat
  other : Axis → Nat

def bill (l : Ledger) : Axis → Nat
  | .ops => (l.calls.map fullFlops).sum + l.other .ops
  | .traffic => (l.calls.map fullHbmBytes).sum + l.other .traffic
  | .elapsed => l.launches * l.launchTicks + l.deviceTicks +
    (l.calls.map Call.gen).sum * l.maskTicks + l.cpuTicks + l.rttTicks + l.other .elapsed

structure Trial where
  mass : Nat
  teacher : Ledger
  primary : Ledger
  rescue : Option Ledger

def charge (t : Trial) : Case :=
  ⟨t.mass,t.rescue.isSome,bill t.teacher,bill t.primary,
    fun d => (t.rescue.map (fun l => bill l d)).getD 0⟩

def actual (t : Trial) (d : Axis) :=
  match t.rescue with
  | none => bill t.primary d
  | some s => bill t.primary d + bill s d

theorem audit (ts : List Trial) (d : Axis) :
    run (ts.map charge) d = (ts.map (fun t => t.mass * actual t d)).sum ∧
    refBill (ts.map charge) d = (ts.map (fun t => t.mass * bill t.teacher d)).sum := by
  induction ts with
  | nil => exact ⟨rfl,rfl⟩
  | cons t ts ih =>
    rcases t with ⟨m,ref,main,drop⟩
    cases drop <;> simp only [List.map_cons,run,refBill,total,List.sum_cons] at * <;>
      rw [ih.1,ih.2] <;> exact ⟨rfl,rfl⟩

theorem comparison (ts : List Trial) :
    (∀ d, (ts.map (fun t => t.mass * actual t d)).sum <
      (ts.map (fun t => t.mass * bill t.teacher d)).sum) ↔
      0 < minimumGap (ts.map charge) := by
  rw [← joint]
  unfold cheaper
  apply forall_congr'
  intro d
  rw [(audit ts d).1,(audit ts d).2]

def brief (p cache out : Nat) : Call :=
  ⟨⟨p,100,1,cache⟩,0,16000,out⟩

theorem shortTask :
    fullHbmBytes (brief 5000000000 100000 2) <
      fullHbmBytes (brief 4000000000 100000 80) ∧
    fullHbmBytes (brief 4000000000 100000 80) <
      fullHbmBytes (brief 5000000000 20000000 2) := by
  decide +kernel

theorem latencyNotDetermined :
    let t : Ledger := ⟨[brief 5000000000 100000 2],1,1,0,100,5,2,fun _ => 0⟩
    let c : Ledger := ⟨[brief 4000000000 100000 80],1,1,0,80,5,2,fun _ => 0⟩
    bill t .traffic < bill c .traffic ∧ bill c .elapsed < bill t .elapsed := by
  decide +kernel

end Ledger78
