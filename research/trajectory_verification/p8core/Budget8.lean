import Init

namespace Budget8

-- Enumerate mutually exclusive paths, not unconditional average fallback prices.
structure Visit where
  resident : Nat
  tool : Nat
  io : Nat
  generated : Nat
  maintenance : Nat
  extra : Nat
  retry : Option Nat
  peak : Nat

def cpu (x : Visit) :=
  x.resident+x.tool+x.io+x.generated+x.maintenance+x.extra+x.retry.getD 0

def charge (setup : Nat) (xs : List Visit) := setup+(xs.map cpu).sum
def peak (scratch : Nat) (xs : List Visit) :=
  xs.foldl (fun a b => max a b.peak) scratch

theorem sequential (scratch : Nat) (xs : List Visit) (limit : Nat) :
    peak scratch xs ≤ limit ↔ scratch ≤ limit ∧ ∀ x ∈ xs, x.peak ≤ limit := by
  induction xs generalizing scratch with
  | nil => simp [peak]
  | cons x xs ih =>
    change peak (max scratch x.peak) xs ≤ limit ↔ _
    simp [ih,Nat.max_le,and_assoc]

theorem conditional (setup : Nat) (xs : List Visit) :
    charge setup xs = setup + (xs.map (fun x => x.resident+x.tool+x.io+
      x.generated+x.maintenance+x.extra)).sum + (xs.filterMap Visit.retry).sum := by
  induction xs with
  | nil => simp [charge]
  | cons x xs ih =>
    unfold charge at ih ⊢
    simp only [List.map_cons,List.sum_cons,List.filterMap_cons,cpu] at ih ⊢
    cases x.retry <;> simp <;> omega

-- Express thresholds by multiplication, so there is no rounding in a ratio.
theorem residual (base fixed other : Nat) (one : 100*fixed = base) :
    base ≤ 100*(fixed+other) ∧
    (base < 100*(fixed+other) ↔ 0 < other) := by omega

theorem extraTerms (tool io decode64 updates : Nat) :
    (100 * (25+1+40+34 + tool+io+decode64+updates) ≤ 10000 ↔
      tool = 0 ∧ io = 0 ∧ decode64 = 0 ∧ updates = 0) := by omega

-- Fallback and all other variable work are per-case upper bounds here.
def ceiling : Nat := 7390000000000 + 500000000 + 34800000000000 + 6000000000000
def base : Nat := 11780000000000000
def build : Nat := 24000000000000000

theorem cutoff (n : Nat) :
    100*(build+n*ceiling) ≤ n*base ↔ 345 ≤ n := by
  unfold build ceiling base
  omega

theorem cap (n missed : Nat) :
    100*(build+n*ceiling+missed) ≤ n*base ↔
      build+missed ≤ n*69609500000000 := by
  unfold build ceiling base
  omega

theorem sufficient (xs : List Visit) (setup missed : Nat)
    (ok : ∀ x ∈ xs, cpu x ≤ ceiling)
    (off : setup ≤ build+missed)
    (room : build+missed ≤ xs.length*69609500000000) :
    100*charge setup xs ≤ xs.length*base := by
  have h : (xs.map cpu).sum ≤ xs.length*ceiling := by
    clear room
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have a := ok x (by simp)
      have b := ih (fun y hy => ok y (by simp [hy]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  apply Nat.le_trans _ ((cap _ _).mpr room)
  unfold charge
  omega

theorem exampleSlack :
    345*69609500000000-build = 15277500000000 ∧
    344*69609500000000 < build ∧
    460*69609500000000-build = 8020370000000000 := by decide

-- A shared operation cannot be removed twice. Slower paths stay admissible.
theorem overlap (left right both kept : Nat) :
    let total := left+right+both+kept
    (total-(left+both))-(right+both) = kept-both ∧
    total-(left+right+both) = kept := by omega

end Budget8
