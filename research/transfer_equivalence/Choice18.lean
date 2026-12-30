import Heads18

namespace Choice18
open Cell18 Graph18 Clocked Bridge Flow Heads18 LegalAnonymizer.Spec.DistillationBound
variable {f : Origin.Image} {X Y J K : Type}

abbrev Reader := Origin.Packet → Option (List Int)

def teacher (m : Sem X) (sens : Origin.Packet → List X) (g : Graph) : Reader :=
  fun z => (eval m.atom (source g) (sens z)).map (List.map m.project)

def student (g : Graph) : Reader := fun z => play (lower g) (raw z)

def Inputs (m : Sem X) (sens : Origin.Packet → List X) (r : Nat) (z : Origin.Packet) :=
  (sens z).length = (raw z).length ∧ encloses m (sens z) (seed z r)

variable (a : Slice f) (c : Window.Chart f)

private theorem asBallot (t : Nat) (l : List (Reg f)) :
    Swap17.ballot (Panel.value a t) l =
     Shadow.chooseAt (Surface.extract (Tickets.frozen a).c) t l := by
  cases l with
  | nil => rfl
  | cons i l =>
    rw [Swap17.ballot,Shadow.chooseAt]
    apply congrArg some
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [Rate.pick,ih]
      rfl

theorem agrees (t : Nat) (E : Int) (hd : Tickets.full a = true)
    (gap : Panel.separate a E t = true) (scores : Reg f → Int)
    (near : Heads18.Near scores (Panel.value a t) E) (l : List (Reg f)) :
    Swap17.ballot scores l =
     Shadow.chooseAt (Surface.extract (Tickets.frozen a).c) t l := by
  rw [← asBallot]
  simp only [Panel.separate,List.all_eq_true,decide_eq_true_eq] at gap
  have all := Tickets.allHeads a hd
  apply Swap17.order
  · intro i j ne h
    have b := (gap j (all j) i (all i)).resolve_left ne
    have left := (iabs_le_iff _ _).mp (near i)
    have right := (iabs_le_iff _ _).mp (near j)
    omega
  · intro i j ne
    have b := (gap j (all j) i (all i)).resolve_left ne
    have pos := Int.le_trans (iabs_nonneg _) (near i)
    omega

variable (m : Sem X) (sens : Origin.Packet → List X) (g : Graph) (r : Nat)
variable (q : Clocked.Task f Y K) (reg : Panel.Registry f Y)

def Consistent (readout : Reader) :=
  ∀ s, Reach q s → ∀ y, s y →
    ∃ cells, readout (Window.trim c.k y.1.val) = some cells ∧
      Swap17.ballot (Heads18.read cells) (menu q s) = select q s

def Paired (E : Int) :=
  Consistent c q (teacher m sens g) ∧ Consistent c q (student g) ∧
  ∀ s, Reach q s → ∀ y, s y →
    let z := Window.trim c.k y.1.val
    Enclosed m g r z (Cut.score a (Panel.coordinate a c.k y.1)) E (sens z)

theorem pair [DecidableEq J] {d : Rig f J} {F E : Int}
    (valid : Valid m g) (base : ∀ z ∈ c.rows, Inputs m sens r z.val)
    (hd : Tickets.full a = true) (ok : Heads18.checks g r a c E = true)
    (same : ∀ i j, Cut.score a j i = Panel.value a j i)
    (observed : ∀ s, Reach q s →
      Shadow.choose q (Tickets.frozen a).c (Panel.index a c q) s = select q s ∧
        ∀ y, s y → Panel.Hit d a c reg F E y)
    (encoded : ∀ s, Reach q s → ∀ y, s y → q.encode s = y.1) :
    Paired a c m sens g r q E := by
  have cover (s) (rs : Reach q s) (y) (hy : s y) :
      Enclosed m g r (Window.trim c.k y.1.val)
        (Cut.score a (Panel.coordinate a c.k y.1)) E (sens (Window.trim c.k y.1.val)) := by
    have h := (observed _ rs).2 _ hy
    obtain ⟨z,mem,eq,_,_⟩ := h.witness
    have h0 := base z mem
    rw [eq] at h0
    exact Heads18.transfer m g r a c valid hd ok h _ h0.2
  have choose (s) (rs : Reach q s) (y) (hy : s y) (v : Reg f → Int)
      (near : Heads18.Near v (Cut.score a (Panel.coordinate a c.k y.1)) E) :
      Swap17.ballot v (menu q s) = select q s := by
    have old := (observed s rs).1
    unfold Shadow.choose Panel.index at old
    rw [encoded s rs y hy] at old
    refine (agrees a _ _ hd ((observed _ rs).2 _ hy).apart v ?_ _).trans old
    intro i
    rw [← same]
    exact near i
  refine ⟨?_,?_,cover⟩
  · intro s rs y hy
    obtain ⟨bs,ys,us,_,_,ev,_,_,_,_,v,_⟩ := cover s rs y hy
    exact ⟨ys.map m.project,by simp only [teacher,ev,Option.map_some],choose s rs y hy _ v⟩
  · intro s rs y hy
    obtain ⟨bs,ys,us,_,run,_,_,_,_,v,_⟩ := cover s rs y hy
    exact ⟨us,run,choose s rs y hy _ v⟩

end Choice18
