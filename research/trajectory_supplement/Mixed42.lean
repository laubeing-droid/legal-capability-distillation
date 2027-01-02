import Cohort40

namespace Mixed42
open ManifestAudit37 Cohort40

-- Extra cases do not enter the strictly solvable denominator. Each represents
-- a whole task. A mixed task can contain several different kinds of issues.
inductive Finding where
  | gap (issue : Nat) (axis : Fin 4) (item : Nat)
  | clash (issue sourceA sourceB : Nat)
  | band (issue branch lo hi : Nat)
  | exactValue (issue result : Nat)
  deriving DecidableEq

def sensible : Finding → Bool
  | .clash _ a b => decide (a < b)
  | .band _ _ l h => decide (l ≤ h)
  | _ => true

structure Truth where
  task : Nat
  version : Nat
  needed : List Finding

structure Ticket where
  bill : Ledger
  findings : List Finding
  red : List (Fin 6)
  faults : List (Fin 8)
  processFault : Bool

structure Batch where
  solved : List Spec
  other : List Truth

structure System where
  core : Side
  other : List Ticket

def validOther (x : Truth) :=
  decide (x.needed ≠ [] ∧ x.needed.Nodup) && x.needed.all sensible

def keys (xs : List Truth) := xs.map fun x => (x.task, x.version)
def ids (xs : List Truth) := xs.map Truth.task
def pairId (k : Stamp) := (k.task, k.version)
def attach (i : Nat) (xs : List Truth) (ts : List Ticket) :=
  decide ((ts.map fun t => pairId t.bill.key).Perm (keys xs)) &&
  ts.all (fun t => decide (t.bill.key.side = i))

-- No pointwise mixing of alternate archives. Compare whole, normalized
-- sets. The attempt number remains in the bill; it is not a truth key.
def exactRow (x : Truth) (t : Ticket) :=
  decide (pairId t.bill.key = (x.task, x.version) ∧ t.findings.Perm x.needed ∧
    t.red = [] ∧ t.faults = [] ∧ t.processFault = false ∧ t.bill.watchTokens = 0)

def extraOK (b : Batch) (s t d : System) :=
  decide (b.other ≠ [] ∧ (idsOf b.solved ++ ids b.other).Nodup) &&
  b.other.all validOther &&
  attach 0 b.other s.other && attach 1 b.other t.other && attach 2 b.other d.other &&
  b.other.all (fun x => s.other.any (exactRow x))

theorem reference_cover {b : Batch} {s t d : System} (h : extraOK b s t d = true)
    (x : Truth) (hx : x ∈ b.other) :
    x.needed ≠ [] ∧ x.needed.Nodup ∧
    (∀ f ∈ x.needed, sensible f = true) ∧
    ∃ r ∈ s.other, r.bill.key.side = 0 ∧
      pairId r.bill.key = (x.task, x.version) ∧ r.findings.Perm x.needed ∧
      r.red = [] ∧ r.faults = [] ∧ r.processFault = false ∧ r.bill.watchTokens = 0 := by
  simp only [extraOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨_, good⟩, left⟩, _⟩, _⟩, rows⟩ := h
  have g := List.all_eq_true.mp good x hx
  simp only [validOther, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at g
  obtain ⟨r, hr, ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp rows x hx)
  simp only [attach, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at left
  simp only [exactRow, decide_eq_true_eq] at ok
  exact ⟨g.1.1, g.1.2, g.2, r, hr, left.2 r hr, ok⟩

-- Reverse coverage uses the actual permutation of bills. A missing,
-- duplicate or orphan bill cannot be used to supply an extra comparison.
theorem no_orphan {i : Nat} {xs : List Truth} {ts : List Ticket}
    (h : attach i xs ts = true) (r : Ticket) (hr : r ∈ ts) :
    ∃ x ∈ xs, (x.task, x.version) = pairId r.bill.key := by
  simp only [attach, Bool.and_eq_true, decide_eq_true_eq] at h
  have mem : pairId r.bill.key ∈ keys xs :=
    h.1.mem_iff.mp (List.mem_map.mpr ⟨r, hr, rfl⟩)
  unfold keys at mem
  exact List.mem_map.mp mem

def surcharge (s : System) (i : Axis) :=
  (s.other.map fun r => spend r.bill i).sum

def priced (s : System) : Side :=
  {s.core with maintain := fun i => s.core.maintain i + surcharge s i}

theorem all_bills (s : System) (n : Nat) (i : Axis) :
    total (priced s) n i = total s.core n i + n * surcharge s i := by
  have r : runCost (priced s) i = runCost s.core i + surcharge s i := by
    simp only [runCost, priced]
    omega
  unfold total
  rw [r, Nat.mul_add]
  change s.core.setup i + _ = _
  omega

def fixed (b : Batch) (s t d : System) (δ : Vector4) (n : Nat) :=
  extraOK b s t d && atCount b.solved (priced s) (priced t) (priced d) δ n

theorem fixed_spec (b : Batch) (s t d : System) (δ : Vector4) (n : Nat) :
    fixed b s t d δ n = true ↔
      extraOK b s t d = true ∧ outcome b.solved s.core t.core d.core ∧
      0 < n ∧
      (∀ i, total s.core n i + n * surcharge s i ≤
            total t.core n i + n * surcharge t i) ∧
      ∃ j, total s.core n j + n * surcharge s j + δ j <
            total t.core n j + n * surcharge t j := by
  simp only [fixed, Bool.and_eq_true, fixed_iff, all_bills]
  <;> rfl

-- Only the reference findings and solvable truths may vary. The same three
-- submissions, archives and actual bills are used in all possible worlds.
def robust (ws : List Batch) (s t d : System) (δ : Vector4) (H : Nat) :=
  match ws with
  | [] => false
  | b :: bs =>
      (b :: bs).all (fun w => extraOK w s t d &&
        quality w.solved (priced s) (priced t) (priced d)) &&
      affordable (priced s) (priced t) δ H

theorem same_count (ws : List Batch) (s t d : System) (δ : Vector4) (H : Nat) :
    robust ws s t d δ H = true ↔
      ws ≠ [] ∧ ∃ n, 0 < n ∧ n ≤ H ∧ ∀ w ∈ ws, fixed w s t d δ n = true := by
  cases ws with
  | nil => simp [robust]
  | cons b bs =>
    change (((b :: bs).all (fun w => extraOK w s t d &&
      quality w.solved (priced s) (priced t) (priced d))) &&
      affordable (priced s) (priced t) δ H) = true ↔ _
    rw [Bool.and_eq_true, List.all_eq_true, affordable_iff]
    constructor
    · rintro ⟨h, n, hn, le, all, one⟩
      refine ⟨by simp, n, hn, le, ?_⟩
      intro w hw
      obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp (h w hw)
      exact Bool.and_eq_true_iff.mpr ⟨x, (fixed_iff _ _ _ _ _ _).mpr
        ⟨(quality_iff _ _ _ _).mp y, hn, all, one⟩⟩
    · rintro ⟨_, n, hn, le, h⟩
      have hb := h b (by simp)
      unfold fixed at hb
      obtain ⟨_, _, cost, better⟩ := (fixed_iff _ _ _ _ _ _).mp
        (Bool.and_eq_true_iff.mp hb).2
      refine ⟨?_, n, hn, le, cost, better⟩
      intro w hw
      have hwf := h w hw
      unfold fixed at hwf
      obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp hwf
      exact Bool.and_eq_true_iff.mpr ⟨x, (quality_iff _ _ _ _).mpr
        ((fixed_iff _ _ _ _ _ _).mp y).1⟩

end Mixed42
