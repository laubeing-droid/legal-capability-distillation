import Guard21

namespace Permit21
open Guard21 Increment18 Frontier17

-- Positive witnesses must be authorized at every depth.
-- An opposing live attack remains even without such authority.
def low (v : View) : World := fun i => decide (i ∈ v.allowed) && ready v.p v.s i
def run (v : View) := stages v.g (low v) (live v.p v.s)

def tree (v : View) : Nat → Nat → Prop
  | 0, _ => False
  | n+1, i => i ∈ v.allowed ∧ ready v.p v.s i = true ∧
    ∀ j ∈ v.g i, live v.p v.s j = true → ∃ k ∈ v.g j, tree v n k

theorem authorized (v : View) (n i : Nat) : run v n i = true ↔ tree v n i := by
  induction n generalizing i with
  | zero => simp [run,stages,tree]
  | succ n ih =>
    have step : run v (n+1) i =
        (low v i && (v.g i).all fun j => !live v.p v.s j || (v.g j).any (run v n)) := rfl
    rw [step,tree]
    simp only [low,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
      Bool.or_eq_true,Bool.not_eq_true',List.any_eq_true,ih]
    grind

theorem robust (v : View) (w : World) (extension : extendsInfo v.s w) (n i : Nat)
    (ok : run v n i = true) : truth v.g v.p w n i = true := by
  apply sufficient v.g v.p v.s w extension n i
  exact Frontier17.refine v.g (low v) _ _ _
    (fun _ h => (Bool.and_eq_true_iff.mp h).2) (fun _ h => h) n i ok

def enabled (v : View) (n d : Nat) := (v.g d).filter fun i =>
  decide (i ∈ v.allowed) && (v.g i).all fun j =>
    !live v.p v.s j || (v.g j).any (run v n)

def check (s : Info) (v : View) (n d : Nat) :=
  (minimal (alternatives v.p s (enabled v n d))).any fun z => covers v.s z.2

theorem guarded (s : Info) (v : View) (add : Adds s v.s) (n d : Nat) :
    check s v n d = true ↔ ∃ i ∈ v.g d, tree v (n+1) i := by
  have mono (a b : List Lit) (m : a ⊆ b) (e : covers v.s b = true) :
      covers v.s a = true := List.all_eq_true.mpr fun l hl => List.all_eq_true.mp e l (m hl)
  unfold check
  rw [thin _ (covers v.s) mono,someWay _ _ _ add]
  simp only [enabled,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Bool.or_eq_true,Bool.not_eq_true',List.any_eq_true,authorized,tree]
  grind

-- This is a gain in the specified derivation, not merely a lower gap count.
def newProof (a b : View) (n : Nat) (ids : List Nat) :=
  ids.filter fun i => !run a n i && run b n i

theorem delta (a b : View) (n : Nat) (ids : List Nat) (i : Nat) :
    i ∈ newProof a b n ids ↔ i ∈ ids ∧ ¬tree a n i ∧ tree b n i := by
  simp only [newProof,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff,ne_eq,authorized]

theorem inner :
    let v : View := ⟨fun i => if i < 3 then [i+1] else [],fun _ => [],fun _ => none,[1]⟩
    let w := {v with allowed := [1,3]}
    blocked v 1 0 = true ∧ check v.s v 1 0 = false ∧ check v.s w 1 0 = true ∧
    newProof v w 2 [1] = [1] ∧ newProof w v 2 [1] = [] := by decide +kernel

end Permit21
