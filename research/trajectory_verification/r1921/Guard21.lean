import Increment18

namespace Guard21
open Frontier17 Increment18

variable {A : Type} [DecidableEq A]
abbrev Row (α : Type) := Nat × List α

def minimal (rows : List (Row A)) :=
  rows.filter fun a => rows.all fun b => decide (b.2 ⊆ a.2 → a.2 ⊆ b.2)

theorem kept (rs : List (Row A)) (a : Row A) :
    a ∈ minimal rs ↔ a ∈ rs ∧ ∀ b ∈ rs, b.2 ⊆ a.2 → a.2 ⊆ b.2 := by
  simp only [minimal,List.mem_filter,List.all_eq_true,decide_eq_true_eq]

-- An equal row with a different witness remains available.
theorem below (rs : List (Row A)) (x : Row A) (hx : x ∈ rs) :
    ∃ a ∈ minimal rs, a.2 ⊆ x.2 := by
  induction rs generalizing x with
  | nil => contradiction
  | cons h rs ih =>
    by_cases q : ∃ r ∈ rs, r.2 ⊆ x.2
    · obtain ⟨r,m,s⟩ := q
      obtain ⟨a,k,t⟩ := ih r m
      obtain ⟨am,ak⟩ := (kept _ _).mp k
      by_cases v : h.2 ⊆ a.2
      · refine ⟨h,(kept _ _).mpr ⟨List.mem_cons_self,?_⟩,v.trans (t.trans s)⟩
        intro b mb z
        rcases List.mem_cons.mp mb with rfl|w
        · exact List.Subset.refl _
        · exact v.trans (ak b w (z.trans v))
      · refine ⟨a,(kept _ _).mpr ⟨List.mem_cons_of_mem _ am,?_⟩,t.trans s⟩
        intro b mb z
        rcases List.mem_cons.mp mb with rfl|w
        · exact (v z).elim
        · exact ak b w z
    · refine ⟨x,(kept _ _).mpr ⟨hx,?_⟩,List.Subset.refl _⟩
      rcases List.mem_cons.mp hx with rfl|m
      · intro b mb z
        rcases List.mem_cons.mp mb with rfl|w
        · exact List.Subset.refl _
        · exact (q ⟨_,w,z⟩).elim
      · exact (q ⟨_,m,List.Subset.refl _⟩).elim

theorem thin (rs : List (Row A)) (ok : List A → Bool)
    (mono : ∀ a b : List A, a ⊆ b → ok b = true → ok a = true) :
    (minimal rs).any (fun z => ok z.2) = rs.any (fun z => ok z.2) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,List.any_eq_true]
  constructor
  · rintro ⟨z,m,t⟩
    exact ⟨z,((kept _ _).mp m).1,t⟩
  · rintro ⟨x,m,t⟩
    obtain ⟨a,k,u⟩ := below rs x m
    exact ⟨a,k,mono _ _ u t⟩

-- Check counter-attacks at the new snapshot before comparing missing sets.
def defended (g : Graph) (p : Premises) (t : Info) (n i : Nat) :=
  (g i).all fun j => !live p t j || (g j).any (secure g p t n)

def eligible (g : Graph) (p : Premises) (t : Info) (n d : Nat) (allowed : List Nat) :=
  (g d).filter fun i => decide (i ∈ allowed) && defended g p t n i

def stop (g : Graph) (p : Premises) (s t : Info) (n d : Nat) (allowed : List Nat) :=
  (minimal (alternatives p s (eligible g p t n d allowed))).any fun z => covers t z.2

theorem counter (g : Graph) (p : Premises) (s t : Info) (add : Adds s t)
    (n d : Nat) (allowed : List Nat) :
    stop g p s t n d allowed = true ↔
      ∃ i ∈ g d, i ∈ allowed ∧ secure g p t (n+1) i = true := by
  have h (a b : List Lit) (m : a ⊆ b) (e : covers t b = true) : covers t a = true :=
    List.all_eq_true.mpr fun l hl => List.all_eq_true.mp e l (m hl)
  unfold stop
  rw [thin _ (covers t) h,someWay _ _ _ add]
  simp only [eligible,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq]
  have step (i : Nat) : secure g p t (n+1) i = (ready p t i && defended g p t n i) := rfl
  simp only [step,Bool.and_eq_true]
  grind

-- Recompute the complete old and new tests, even under retraction.
structure View where
  g : Graph
  p : Premises
  s : Info
  allowed : List Nat

def blocked (v : View) (n d : Nat) := stop v.g v.p v.s v.s n d v.allowed

def changed (v w : View) (n : Nat) (ds : List Nat) :=
  ds.filter fun i => !blocked v n i && blocked w n i

theorem transition (v w : View) (n : Nat) (ds : List Nat) (d : Nat) :
    d ∈ changed v w n ds ↔ d ∈ ds ∧
      (¬ ∃ i ∈ v.g d, i ∈ v.allowed ∧ secure v.g v.p v.s (n+1) i = true) ∧
      ∃ i ∈ w.g d, i ∈ w.allowed ∧ secure w.g w.p w.s (n+1) i = true := by
  have step (u : View) := counter u.g u.p u.s u.s (fun _ _ h => h) n d u.allowed
  simp only [changed,blocked,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff,ne_eq,step]

private def edges : Graph := fun i => if i = 0 then [1,2] else if i = 1 then [3] else []
private def rules : Premises := fun i =>
  if i = 1 then [(7,false)] else if i = 2 then [(7,false),(8,true)] else []
private def empty : Info := fun _ => none
private def now : Info := fun i => if i = 7 then some false else some true

theorem premature :
    let rs := alternatives rules empty [1,2]
    minimal rs = [(1,[(7,false)])] ∧
    secure edges rules now 1 1 = false ∧ secure edges rules now 1 2 = true ∧
    stop edges rules empty now 0 0 [1,2] = true ∧
    stop edges rules empty now 0 0 [1] = false ∧
    minimal ([] : List Path) = [] ∧
    minimal ([(3,[]),(4,[]),(5,[(1,true)])] : List Path) = [(3,[]),(4,[])] := by
  decide +kernel

theorem negative :
    let g : Graph := fun i => if i = 0 then [1] else []
    let v : View := ⟨g,rules,empty,[1]⟩
    let w : View := ⟨g,rules,now,[1]⟩
    (rules 1).filter Prod.snd = [] ∧ changed v w 0 [0] = [0] ∧
    changed {w with allowed := []} w 0 [0] = [0] ∧
    changed w {w with allowed := []} 0 [0] = [] := by decide +kernel

end Guard21
