import Guard21
import Fixed18

namespace Portfolio21
open Guard21
abbrev Plan := List Nat

structure Job where
  ticket : Nat
  ways : List (Row Nat)
  benefit : Nat

def covers (g : Plan) (j : Job) :=
  (minimal j.ways).any fun a => decide (a.2 ⊆ g)

theorem covered (g : Plan) (j : Job) :
    covers g j = true ↔ ∃ a ∈ j.ways, a.2 ⊆ g := by
  have mono (a b : Plan) (h : a ⊆ b) (s : decide (b ⊆ g) = true) :
      decide (a ⊆ g) = true := decide_eq_true (h.trans (of_decide_eq_true s))
  unfold covers
  rw [thin _ (fun r => decide (r ⊆ g)) mono,List.any_eq_true]
  simp only [decide_eq_true_eq]

structure Ledger where
  jobs : List Job
  once : (jobs.map Job.ticket).Nodup
  fee : Nat → Nat

def gross (d : Ledger) (g : Plan) :=
  (d.jobs.map fun j => if covers g j then j.benefit else 0).sum

-- Already covered work, including an empty alternative, cannot be credited.
def net (d : Ledger) (g : Plan) : Int :=
  (gross d g : Int) - gross d [] - (g.map d.fee).sum

def lists : Plan → List Plan
  | [] => [[]]
  | i::is =>
    let z := lists is
    z ++ z.map (i :: ·)

theorem catalog (g a : Plan) : a ∈ lists g ↔ a.Sublist g := by
  induction g generalizing a with
  | nil => simp [lists]
  | cons i is ih =>
    simp only [lists,List.mem_append,List.mem_map,ih,List.sublist_cons_iff]
    grind

theorem count (g : Plan) : (lists g).length = 2^g.length := by
  induction g with
  | nil => rfl
  | cons i is ih => simp [lists,ih,Nat.pow_succ]; omega

-- The incumbent is retained on ties. The input contains the empty plan.
def best (f : Plan → Int) (inc : Plan) : List Plan → Plan
  | [] => inc
  | g::gs => best f (if f inc < f g then g else inc) gs

private theorem wins (f : Plan → Int) (a : Plan) (xs : List Plan) :
    let y := best f a xs
    (y = a ∨ y ∈ xs) ∧ (y = a ∨ f a < f y) ∧ ∀ g ∈ xs, f g ≤ f y := by
  induction xs generalizing a with
  | nil => simp [best]
  | cons x xs ih =>
    simp only [best,List.mem_cons]
    split
    · have h := ih x
      grind
    · have h := ih a
      grind

def recommend (d : Ledger) (g : Plan) := best (net d) [] (lists g)

theorem optimum (d : Ledger) (g : Plan) (ok : g.Nodup) :
    let a := recommend d g
    a.Sublist g ∧ a.Nodup ∧ (a = [] ∨ 0 < net d a) ∧
      ∀ v, v.Sublist g → net d v ≤ net d a := by
  obtain ⟨h,b,w⟩ := wins (net d) [] (lists g)
  have m : (recommend d g).Sublist g := by
    rcases h with e|t
    · rw [recommend,e]; exact List.nil_sublist _
    · exact (catalog _ _).mp t
  have z : net d [] = 0 := by simp [net]
  rw [z] at b
  exact ⟨m,ok.sublist m,b,fun v hv => w v ((catalog _ _).mpr hv)⟩

-- Mandatory review can bypass efficiency screening only.
def gate (mandatory authority tested approved : Bool) (delta : Int) :=
  authority && tested && approved && (mandatory || decide (0 < delta))

theorem compliance (m a t p : Bool) (v : Int) :
    gate m a t p v = true ↔
      a = true ∧ t = true ∧ p = true ∧ (m = true ∨ 0 < v) := by
  simp [gate,and_assoc]

private def batch : Ledger :=
  ⟨[⟨0,[(7,[1,2]),(8,[3]),(9,[1,2,3])],11⟩,⟨1,[(10,[2,4])],5⟩,
    ⟨2,[(11,[])],37⟩],by decide,fun i => if i=3 then 9 else 4⟩

theorem joint :
    gross batch [] = 37 ∧ net batch [3] = 2 ∧
    net batch [1,2,4] = 4 ∧ recommend batch [1,2,3,4] = [1,2,4] ∧
    recommend {batch with fee := fun _ => 11} [3] = [] ∧
    net {batch with fee := fun _ => 11} [3] = 0 ∧
    gate true true false true 4 = false := by decide +kernel

-- Fixed base can contain previously deployed or mandatory operations.
def extra (d : Ledger) (base g : Plan) := net d (base ++ g) - net d base

theorem relative (d : Ledger) (base g : Plan) :
    extra d base g = (gross d (base ++ g) : Int) - gross d base - (g.map d.fee).sum := by
  simp only [extra,net,List.map_append,List.sum_append,Int.natCast_add]
  omega

def winners (d : Ledger) (base g : Plan) :=
  let score := extra d base
  let xs := lists g
  let ans := score (best score [] xs)
  xs.filter fun a => decide (score a = ans)

theorem ties (d : Ledger) (base g a : Plan) :
    a ∈ winners d base g ↔ a.Sublist g ∧
      ∀ v, v.Sublist g → extra d base v ≤ extra d base a := by
  let f := extra d base
  obtain ⟨m,_,u⟩ := wins f [] (lists g)
  have mb : best f [] (lists g) ∈ lists g := by
    rcases m with e | h
    · rw [e]; exact (catalog _ _).mpr (List.nil_sublist _)
    · exact h
  simp only [winners,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨h,e⟩
    refine ⟨(catalog _ _).mp h,?_⟩
    intro v w
    rw [e]
    exact u v ((catalog _ _).mpr w)
  · rintro ⟨h,e⟩
    exact ⟨(catalog _ _).mpr h,Int.le_antisymm (u _ ((catalog _ _).mpr h))
      (e _ ((catalog _ _).mp mb))⟩

theorem already :
    let d : Ledger := ⟨[⟨8,[(11,[1,2])],9⟩],by decide,fun i => if i=1 then 1 else 3⟩
    recommend d [2] = [] ∧ winners d [1] [2] = [[2]] ∧ extra d [1] [2] = 6 ∧
    winners {d with fee := fun _ => 9} [1] [2] = [[],[2]] := by decide +kernel

end Portfolio21
