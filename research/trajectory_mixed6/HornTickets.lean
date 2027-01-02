import FairSweeps
import Portfolio21

namespace HornTickets
open ScopeSix Portfolio21
variable {n : Nat}

def truth : Domain Bool where
  le := fun a b => a = true → b = true
  refl := fun _ h => h
  trans := fun h k t => k (h t)
  antisym := fun h k => Bool.eq_iff_iff.mpr ⟨h,k⟩
  bot := false
  top := true
  low := by simp
  high := by simp
  join := (· || ·)
  lub := by simp [or_imp]
  probes := [id]
  reflect := by simp

-- Compile guards anew at each completion. Recursion *within* a completion is positive.
abbrev Rules (n : Nat) := Fin n → List (List (Fin n))
variable (r : Rules n)

inductive Derivable : Fin n → Prop
  | use (i : Fin n) (body : List (Fin n)) (atHead : body ∈ r i)
      (sub : ∀ a ∈ body, Derivable a) : Derivable i

def fire (x : Fin n → Bool) (i : Fin n) :=
  (r i).any fun body => body.all x

theorem forward : FairSweeps.monotonic truth (fire r) := by
  intro x y sub i
  change fire r x i = true → fire r y i = true
  simp only [fire,List.any_eq_true,List.all_eq_true]
  rintro ⟨b,m,h⟩
  exact ⟨b,m,fun a k => sub a (h a k)⟩

def run := FairSweeps.applyAll (fire r) (fun _ => false)
  (List.replicate n (List.finRange n))

theorem solves : FairSweeps.minimal truth (fire r) (run r) := by
  apply FairSweeps.bounded _ _ (forward r)
  constructor
  · have cnt (xs : List (Fin n)) :
        (xs.flatMap (fun i => truth.probes.map (fun f => (i,f)))).length = xs.length := by
      induction xs <;> simp_all [truth]
    simp [tests,cnt]
  · intro is m i
    rw [(List.mem_replicate.mp m).2]
    exact List.mem_finRange i

theorem proofTree (i : Fin n) : run r i = true ↔ Derivable r i := by
  obtain ⟨stable,low⟩ := solves r
  constructor
  · classical
    let z := fun a => decide (Derivable r a)
    have closed : ScopeSix.below truth (fire r z) z := by
      intro a
      change fire r z a = true → z a = true
      simp only [fire,List.any_eq_true,List.all_eq_true,z,decide_eq_true_eq]
      rintro ⟨b,m,h⟩
      exact .use a b m h
    exact fun k => of_decide_eq_true (low z closed i k)
  · intro h
    induction h with
    | use u b m _ ih =>
      rw [← stable]
      exact List.any_eq_true.mpr ⟨b,m,List.all_eq_true.mpr ih⟩

structure Problem (n : Nat) where
  pool : Plan
  goal : Fin n
  active : Plan → Rules n
  consistent : Plan → Bool
  weight : Nat → Nat

variable (p : Problem n)

def good (a : Plan) := p.consistent a = true ∧ Derivable (p.active a) p.goal
def accepts (a : Plan) := p.consistent a && run (p.active a) p.goal
def cost (a : Plan) := (a.map p.weight).sum
def answers :=
  (Guard21.minimal (((lists p.pool).filter (accepts p)).map fun a => (cost p a,a))).mergeSort
    (fun u v => decide (u.1 ≤ v.1))

theorem tickets (w : Nat) (a : Plan) :
    (w,a) ∈ answers p ↔ w = cost p a ∧ a.Sublist p.pool ∧ good p a ∧
      ∀ b, b.Sublist p.pool → good p b → b ⊆ a → a ⊆ b := by
  simp only [answers,List.mem_mergeSort,Guard21.kept,List.mem_map,List.mem_filter,
    catalog,accepts,Bool.and_eq_true,proofTree,good,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨v,⟨s,h⟩,k,rfl⟩,lo⟩
    exact ⟨k.symm,s,h,fun b sub g => lo _ ⟨b,⟨sub,g⟩,rfl⟩⟩
  · rintro ⟨rfl,s,h,lo⟩
    refine ⟨⟨_,⟨s,h⟩,rfl,rfl⟩,?_⟩
    rintro _ ⟨b,⟨sub,g⟩,rfl⟩
    exact lo b sub g

theorem ranked : (answers p).Pairwise (fun u v => u.1 ≤ v.1) := by
  unfold answers
  rw [show (fun u v : Nat × Plan => u.1 ≤ v.1) = (fun u v => decide (u.1 ≤ v.1) = true) by funext u v; simp]
  exact List.pairwise_mergeSort (le := fun u v : Nat × Plan => decide (u.1 ≤ v.1))
    (by simp; omega) (by simp; omega) _

def loop (a : Plan) : Rules 3 := fun i =>
  if i = 0 then [[1,2]]
  else if i = 1 then [[0]] ++ (if 1 ∈ a ∨ 2 ∈ a then [[]] else [])
  else if 1 ∈ a ∨ 3 ∈ a then [[]] else []

def illustration : Problem 3 :=
  ⟨[1,2,3],0,loop,fun a => decide (¬(1 ∈ a ∧ 3 ∈ a)),fun i => if i = 1 then 5 else 3⟩

theorem shared :
    run (loop [3]) 0 = false ∧ run (loop [1,3]) 0 = true ∧
    accepts illustration [1,3] = false ∧ (5,[1]) ∈ answers illustration ∧ (6,[2,3]) ∈ answers illustration := by
  simp only [answers,List.mem_mergeSort]
  decide +kernel

end HornTickets
