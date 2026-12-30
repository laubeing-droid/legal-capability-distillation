import Extract18
import Zero18
import Routes18
import Meter18

namespace Pack18
open Cell18 Graph18 Choice18 Slice18 Clocked Bridge Flow
variable {f : Origin.Image} {X Y K : Type}

structure Package where
  program : List (Node Code)
  ports : List Nat

def roots (f : Origin.Image) (extra : List Nat) := List.range f.code.length ++ extra

def gate (f : Origin.Image) (extra : List Nat) (g : Graph) :=
  (roots f extra).all fun i => decide (i < g.length)

def pack (f : Origin.Image) (extra : List Nat) (g : Graph) : Package :=
  let l := Zero18.shrink (lower g)
  let ds := roots f extra
  ⟨thin l ds,ds.map (port l ds)⟩

def gather (p : Package) (zs : List Int) :=
  p.ports.map (fun j => (zs[j]?).getD 0)

def exec (p : Package) : Reader :=
  fun z => (play p.program (Heads18.raw z)).map (gather p)

variable (extra : List Nat) (g : Graph)

theorem lengthBound (f : Origin.Image) :
    (pack f extra g).program.length +
      freed (fun _ => 1) (mark (roots f extra) (Zero18.shrink (lower g))).2 = g.length := by
  exact (slots _ _).trans ((Zero18.size _).trans (by simp [lower]))

def Keeps (f : Origin.Image) (xs us : List Int) :=
  let p := pack f extra g
  ∃ zs, play p.program xs = some zs ∧
    (∀ i ∈ roots f extra, i < g.length ∧
      ∃ v, us[i]? = some v ∧ zs[port (Zero18.shrink (lower g)) (roots f extra) i]? = some v) ∧
    (Heads18.read (gather p zs) : Reg f → Int) = Heads18.read us

theorem preserve (f : Origin.Image) (xs us : List Int)
    (safe : gate f extra g = true) (run : play (lower g) xs = some us) :
    Keeps extra g f xs us := by
  let l := Zero18.shrink (lower g)
  let ds := roots f extra
  have len : g.length ≤ us.length := by
    have h := ((Meter18.visits (fun (op : Code) x y => Cell18.run x y op)
      (lower g) xs).2.2 us run).2
    simp only [lower,List.length_map] at h
    omega
  obtain ⟨zs,go,same⟩ := relocate (fun (op : Code) x y => Cell18.run x y op)
    ds l id xs xs us (fun _ _ _ h => h) (Zero18.preserve _ _ _ run)
  have real (i) (mem : i ∈ ds) : i < g.length := by
    simp only [gate,List.all_eq_true,decide_eq_true_eq] at safe
    exact safe i mem
  refine ⟨zs,go,?_,?_⟩
  · intro i mem
    have idx := Nat.lt_of_lt_of_le (real i mem) len
    exact ⟨real i mem,_,List.getElem?_eq_getElem idx,
      same _ mem _ (List.getElem?_eq_getElem idx)⟩
  · funext i
    have hi := i.isLt
    have mem : i.val ∈ ds := List.mem_append.mpr (.inl (List.mem_range.mpr hi))
    have pos := Nat.lt_of_lt_of_le (real i.val mem) len
    have atI := List.getElem?_eq_getElem pos
    have target : zs[port l ds i.val]? = some us[i.val] := same _ mem _ atI
    have addr : ds[i.val]? = some i.val := by
      rw [show ds = List.range f.code.length ++ extra from rfl,
        List.getElem?_append_left (by simpa using hi)]
      simp [List.getElem?_range,hi]
    change (((ds.map (port l ds)).map (fun j => (zs[j]?).getD 0))[i.val]?).getD 0 =
      (us[i.val]?).getD 0
    simp only [List.getElem?_map,addr,Option.map_some,target,atI,Option.getD_some]

theorem accept (c : Window.Chart f) (q : Task f Y K)
    (safe : gate f extra g = true) (ok : Consistent c q (student g)) :
    Consistent c q (exec (pack f extra g)) := by
  intro s rs y hy
  obtain ⟨us,run,agree⟩ := ok s rs y hy
  obtain ⟨zs,go,_,eq⟩ := preserve extra g f _ _ safe run
  refine ⟨gather (pack f extra g) zs,?_,?_⟩
  · exact congrArg (Option.map (gather (pack f extra g))) go
  · rw [eq]
    exact agree

end Pack18
