import Cover18

namespace Heads18
open Cell18 Graph18 Clocked Bridge LegalAnonymizer.Spec.DistillationBound
variable {f : Origin.Image} {X J Y : Type}

-- Public, prefix-bounded framing. No predicted score or future suffix.
def raw (z : Origin.Packet) :=
  (z.raw.length : Int) :: (z.seen.length : Int) :: (z.raw ++ z.seen)

def seed (z : Origin.Packet) (r : Nat) : List Band :=
  (raw z).map fun v => ⟨v,r⟩

-- Outputs occupy the first f.code.length slots of the final bank. Heads
-- are indexed by the same frozen action and parameter identities as before.
def read (s : List Int) (i : Reg f) := (s[i.val]?).getD 0

def matchHead (bs : List Band) (target : Reg f → Int) (E : Int) (i : Reg f) :=
  match bs[i.val]? with
  | none => false
  | some b => decide (0 ≤ b.rad ∧ iabs (b.center-target i) + b.rad ≤ E)

def bundle (g : Graph) (r : Nat) (heads : List (Reg f)) (z : Origin.Packet)
    (target : Reg f → Int) (E : Int) :=
  match audit g (seed z r) with
  | none => false
  | some bs => heads.all (matchHead bs target E)

def Near (v ref : Reg f → Int) (E : Int) := ∀ i, iabs (v i-ref i) ≤ E

variable (m : Sem X) (g : Graph) (r : Nat)

def Enclosed (z : Origin.Packet) (target : Reg f → Int) (E : Int) (xs : List X) :=
  ∃ bs ys us, audit g (seed z r) = some bs ∧
    play (lower g) (raw z) = some us ∧ eval m.atom (source g) xs = some ys ∧
    us = bs.map Band.center ∧ bs.length = g.length + (raw z).length ∧
    encloses m ys bs ∧ Near (read us) target E ∧ Near (read (ys.map m.project)) target E ∧
    ∀ i : Reg f, ∃ p y, bs[i.val]? = some p ∧ ys[i.val]? = some y ∧
      close m y p ∧ iabs (p.center-target i) + p.rad ≤ E

theorem allHeads (law : Valid m g) (hs : List (Reg f)) (full : ∀ i, i ∈ hs)
    (z : Origin.Packet) (target : Reg f → Int) (E : Int) (xs : List X)
    (base : encloses m xs (seed z r)) (ok : bundle g r hs z target E = true) :
    Enclosed m g r z target E xs := by
  cases a : audit g (seed z r) with
  | none => simp [bundle,a] at ok
  | some bs =>
    simp only [bundle,a,List.all_eq_true] at ok
    obtain ⟨exec,len,ys,real,h⟩ := refineGraph m g law xs _ _ base a
    have rawEq : (seed z r).map Band.center = raw z := by
      simp [seed,List.map_map,Function.comp_def]
    rw [rawEq] at exec
    simp only [seed,List.length_map] at len
    have cell (i : Reg f) : ∃ p y, bs[i.val]? = some p ∧ ys[i.val]? = some y ∧
        close m y p ∧ 0 ≤ p.rad ∧ iabs (p.center-target i) + p.rad ≤ E := by
      have sel := ok i (full i)
      cases e : bs[i.val]? with
      | none => simp [matchHead,e] at sel
      | some p =>
        obtain ⟨y,idx,n⟩ := h _ _ e
        simp only [matchHead,e,decide_eq_true_eq] at sel
        exact ⟨p,y,rfl,idx,n,sel⟩
    refine ⟨bs,ys,_,a,exec,real,rfl,len,h,?_,?_,?_⟩
    · intro i
      obtain ⟨p,_,hit,_,_,nn,bound⟩ := cell i
      simp only [read,List.getElem?_map,hit,Option.map_some,Option.getD_some]
      omega
    · intro i
      obtain ⟨p,y,_,hit,cl,_,bound⟩ := cell i
      simp only [read,List.getElem?_map,hit,Option.map_some,Option.getD_some]
      have v := iabs_triangle (m.project y) p.center (target i)
      unfold close at cl
      omega
    · intro i
      obtain ⟨p,y,u,v,n,_,bound⟩ := cell i
      exact ⟨p,y,u,v,n,bound⟩

variable (a : Slice f) (c : Window.Chart f)

def checks (E : Int) :=
  c.rows.all fun z => bundle g r a.c.heads z.val (Cut.score a (pos a z)) E

theorem transfer [DecidableEq J] {d : Rig f J} {reg : Panel.Registry f Y} {F E : Int}
    (law : Valid m g) (heads : Tickets.full a = true) (ok : checks g r a c E = true)
    {y : State f Y} (hit : Panel.Hit d a c reg F E y)
    (xs : List X) (inputs : encloses m xs (seed (Window.trim c.k y.1.val) r)) :
    Enclosed m g r (Window.trim c.k y.1.val)
      (Cut.score a (Panel.coordinate a c.k y.1)) E xs := by
  obtain ⟨z,mem,eq,_,loc⟩ := hit.witness
  have v := List.all_eq_true.mp ok z mem
  change bundle g r a.c.heads z.val (Cut.score a (pos a z)) E = true at v
  rw [eq,loc] at v
  exact allHeads m g r law _ (Tickets.allHeads a heads) _ _ _ _ inputs v

end Heads18
