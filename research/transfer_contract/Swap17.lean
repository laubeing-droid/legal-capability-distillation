import Agreement

namespace Swap17
open Clocked Bridge Kernel17 LegalAnonymizer.Spec.DistillationBound
variable {f : Origin.Image} {A : Type}
variable (a : Slice f) (r : Row f)
abbrev Bank (f : Origin.Image) := List (Reg f × Surface.Model)

-- The installed data carry no row for the replaced output.
def reduced : Bank f := (Dispatch.image a).filter (fun p => decide (p.1 ≠ r.target))

theorem absent : ∀ p ∈ reduced a r, p.1 ≠ r.target :=
  fun _ h => of_decide_eq_true (List.mem_filter.mp h).2

def shadow (bank : Bank f) (t : Nat) (i : Reg f) :=
  if i = r.target then 0 else Capacity16.run ((Dispatch.find i bank).getD ⟨0,0,[]⟩) t

private theorem keep (bank : Bank f) (i : Reg f) (ne : i ≠ r.target) :
    Dispatch.find i (bank.filter (fun p => decide (p.1 ≠ r.target))) = Dispatch.find i bank := by
  induction bank with
  | nil => rfl
  | cons h l ih =>
    obtain ⟨j,w⟩ := h
    simp only [ne_eq,decide_not] at ih
    by_cases t : j = r.target
    · subst j
      simp [Dispatch.find,Ne.symm ne,ih]
    · simp [Dispatch.find,t,ih]

theorem fixed (heads : Tickets.full a = true) (t : Nat) (i : Reg f) (ne : i ≠ r.target) :
    shadow r (reduced a r) t i = Cut.score a t i := by
  unfold shadow reduced
  rw [if_neg ne,keep r _ i ne,Tickets.readBack a heads i]
  rfl

def ballot (x : A → Int) : List A → Option A
  | [] => none
  | i::l => some (Rate.pick (fun (_ : Unit) j => -x j) () i l)

theorem order (x y : A → Int) (apart : ∀ i j, i ≠ j → y i < y j → x i < x j)
    (strict : ∀ i j, i ≠ j → y i < y j ∨ y j < y i) (l : List A) :
    ballot x l = ballot y l := by
  cases l with
  | nil => rfl
  | cons i l =>
    have b := Rate.pickBest (fun (_ : Unit) j => -x j) () i l
    have c := Rate.pickBest (fun (_ : Unit) j => -y j) () i l
    let m := Rate.pick (fun (_ : Unit) j => -x j) () i l
    let n := Rate.pick (fun (_ : Unit) j => -y j) () i l
    have le : -x m ≤ -x n := b.2 _ c.1
    have ge : -y n ≤ -y m := c.2 _ b.1
    change some m = some n
    apply congrArg some
    apply Classical.byContradiction
    intro ne
    have lt := (strict m n ne).resolve_right (by omega)
    have bad := apart m n ne lt
    omega

def select (stamp current : Panel.Stamp) (live : Bool) (bank : Bank f)
    (t : Nat) (menu : List (Reg f)) : Option (Option (Reg f)) :=
  if Panel.renew stamp current live then
    let x := shadow r bank t
    (issue r x).map fun v => ballot (fun i => if i = r.target then v.1 else x i) menu
  else none

def bench (t : Nat) (E : Int) :=
  let x := shadow r (reduced a r) t
  ready r x && decide (iabs (out r x - Cut.score a t r.target) ≤ 2*E)

def check (chart : Window.Chart f) (E : Int) :=
  chart.rows.all fun z => bench a r (pos a z) E

variable {J Y : Type} [DecidableEq J] {d : Rig f J} {c : Window.Chart f}
variable {g : Panel.Registry f Y} {F E : Int} {x : State f Y}

private theorem oldBallot (t : Nat) (menu : List (Reg f)) :
    ballot (Panel.value a t) menu =
     Shadow.chooseAt (Surface.extract (Tickets.frozen a).c) t menu := by
  cases menu with
  | nil => rfl
  | cons i l =>
    rw [ballot,Shadow.chooseAt]
    apply congrArg some
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [Rate.pick,ih]
      rfl

theorem same (heads : Tickets.full a = true)
    (eq : ∀ i j, Cut.score a j i = Panel.value a j i)
    (hit : Panel.Hit d a c g F E x) (cert : check a r c E = true)
    (menu : List (Reg f)) :
    let t := Panel.coordinate a c.k x.1
    select r g.bound (g.current x) (g.live x) (reduced a r) t menu =
      some (Shadow.chooseAt (Surface.extract (Tickets.frozen a).c) t menu) := by
  let t := Panel.coordinate a c.k x.1
  let ports := shadow r (reduced a r) t
  let y := Panel.value a t
  let w := fun i => if i = r.target then out r ports else ports i
  obtain ⟨z,mem,_,_,loc⟩ := hit.witness
  have test := List.all_eq_true.mp cert _ mem
  change bench a r (pos a z) E = true at test
  rw [loc] at test
  have fine : ready r ports = true ∧ iabs (out r ports - Cut.score a t r.target) ≤ 2*E := by
    simpa only [bench,Bool.and_eq_true,decide_eq_true_eq] using test
  have close : iabs (out r ports - y r.target) ≤ 2*E := by
    unfold y
    rw [← eq]
    exact fine.2
  have bounds := (iabs_le_iff _ _).mp close
  have gap (i j : Reg f) (ne : i ≠ j) : y i < y j ∨ 2*E < y i - y j := by
    have h := hit.apart
    simp only [Panel.separate,List.all_eq_true,decide_eq_true_eq] at h
    exact (h i (Tickets.allHeads a heads i) j (Tickets.allHeads a heads j)).resolve_left (Ne.symm ne)
  have keepScore (i) (ne : i ≠ r.target) : w i = y i := by
    unfold w
    rw [if_neg ne]
    exact (fixed a r heads t i ne).trans (eq i t)
  have target : w r.target = out r ports := by simp [w]
  have strict : ∀ i j, i ≠ j → y i < y j ∨ y j < y i := by
    intro i j ne
    have h := gap i j ne
    omega
  have apart : ∀ i j, i ≠ j → y i < y j → w i < w j := by
    intro i j ne lt
    have gt := gap j i (Ne.symm ne)
    by_cases hi : i = r.target
    · subst i
      rw [target,keepScore _ (Ne.symm ne)]
      omega
    · rw [keepScore _ hi]
      by_cases hj : j = r.target
      · subst j
        rw [target]
        omega
      · rw [keepScore _ hj]
        exact lt
  have go := Panel.fresh.mpr ⟨hit.stable,hit.live⟩
  change select r g.bound (g.current x) (g.live x) (reduced a r) t menu = _
  rw [select,if_pos go,← oldBallot]
  change (issue r ports).map _ = some (ballot y menu)
  rw [issued r ports fine.1]
  exact congrArg some (order w y apart strict menu)

end Swap17
