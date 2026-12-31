import Repair78
import Limits21
import Review20

namespace Choice20

abbrev Word := Nat → Bool

def dist (x y : Word) : List Nat → Nat
  | [] => 0
  | i::is => (if x i = y i then 0 else 1) + dist x y is

private theorem via (x y z : Word) (ks : List Nat) :
    dist x z ks ≤ dist x y ks + dist z y ks := by
  induction ks with
  | nil => simp [dist]
  | cons i is ih =>
    simp only [dist]
    cases h : x i <;> cases k : y i <;> cases m : z i <;> simp <;> omega

def hits (ks : List Nat) (tag : Nat → Word) (r : Nat) (ys : List Nat) (x : Word) :=
  ys.filter fun y => decide (dist (tag y) x ks ≤ r)

theorem radius (ks : List Nat) (tag : Nat → Word) (r : Nat) (ys : List Nat) (x : Word)
    (truth : Nat) (inside : truth ∈ ys)
    (space : ∀ y ∈ ys, y ≠ truth → 2*r < dist (tag truth) (tag y) ks)
    (noise : dist (tag truth) x ks ≤ r) :
    ∀ y, y ∈ hits ks tag r ys x ↔ y = truth := by
  intro y
  simp only [hits,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨m,h⟩
    by_cases e : y = truth
    · exact e
    · have a := space y m e
      have b := via (tag truth) x (tag y) ks
      omega
  · rintro rfl; exact ⟨inside,noise⟩

theorem tie :
    let code := fun n (_ : Nat) => n == 1
    hits [0,1] code 1 [0,1] (fun i => i == 1) = [0,1] ∧
    hits [0,1] code 1 [1] (fun i => i == 1) = [1] := by decide +kernel

open Repair78

-- A finite list of offered paths, already distinguished by actual history.
structure Route where
  path : List Nat
  admitted : Bool
  lo : Nat
  hi : Nat
  delay : Nat
  diagnosis : Nat
  search : Nat
  work : List Episode
  gaps : List (Fin 4)

def charge (p : Route) := p.diagnosis + p.search + sumOf total p.work

theorem bill (p : Route) :
    charge p = p.diagnosis + p.search + sumOf Entry.paid (p.work.flatMap calls) +
      sumOf Episode.audit p.work + sumOf Episode.rebuild p.work := by
  rw [charge,fullBill]; omega

def within (time cost : Nat) (p : Route) :=
  p.admitted && decide (p.lo ≤ p.hi ∧ p.delay ≤ time ∧ charge p ≤ cost) &&
    p.work.all (fun e => decide (e.first.permitted = true)) &&
    decide (emit [] (p.work.flatMap calls) = p.work.flatMap calls)

def weak (x y : Route) :=
  decide (y.lo ≤ x.lo ∧ y.hi ≤ x.hi ∧ x.delay ≤ y.delay ∧
    charge x ≤ charge y ∧ x.gaps ⊆ y.gaps)

def better (x y : Route) := weak x y && !weak y x

def frontier (time cost : Nat) (ps : List Route) :=
  let candidates := ps.filter (within time cost)
  candidates.filter fun p => candidates.all fun q => !better q p

theorem maximal (time cost : Nat) (ps : List Route) (p : Route) :
    p ∈ frontier time cost ps ↔ p ∈ ps ∧ within time cost p = true ∧
    ∀ q ∈ ps, within time cost q = true → better q p = false := by
  simp only [frontier,List.mem_filter,List.all_eq_true,Bool.not_eq_true']
  grind

private theorem trans (x y z : Route) (p : weak x y = true) (q : weak y z = true) :
    weak x z = true := by
  simp only [weak,decide_eq_true_eq] at *
  exact ⟨Nat.le_trans q.1 p.1,Nat.le_trans q.2.1 p.2.1,Nat.le_trans p.2.2.1 q.2.2.1,
    Nat.le_trans p.2.2.2.1 q.2.2.2.1,p.2.2.2.2.trans q.2.2.2.2⟩

theorem keepBoth (time cost : Nat) (ps : List Route) (a b : Route)
    (h : a ∈ frontier time cost ps) (m : b ∈ ps) (ok : within time cost b = true)
    (ba : weak b a = true) : b ∈ frontier time cost ps := by
  rw [maximal] at h ⊢
  refine ⟨m,ok,?_⟩
  intro q e v
  have z := h.2.2 q e v
  have p := trans q b a
  have u := trans b a q
  simp only [better] at z ⊢
  grind

-- Distinct unmet conditions need not partition the cases.
def flags4 (ps : List Route) := ps.flatMap fun p => Identity18.unique (p.gaps.map Fin.val)

private def attempt (price : Nat) (ok : Bool) : Entry :=
  ⟨1,[],true,if ok then .ok else .failed,price⟩
private def part : Route :=
  ⟨[1],true,8,10,2,4,3,[⟨1,attempt 2 false,1,[attempt 1 false],
    some (attempt 2 true),1,1⟩],[0,1,2,3]⟩
private def wholePath : Route :=
  ⟨[2],true,8,10,2,0,0,[⟨1,attempt 10 true,0,[],none,0,0⟩],[]⟩

theorem localLoss :
    charge part = 14 ∧ charge wholePath = 10 ∧ flags4 [part] = [0,1,2,3] ∧
    (frontier 2 14 [part,wholePath,{wholePath with path := [3]}]).map Route.path =
      [[2],[3]] ∧
    (frontier 2 14 [{wholePath with admitted := false}]).isEmpty = true := by
  decide +kernel

end Choice20
