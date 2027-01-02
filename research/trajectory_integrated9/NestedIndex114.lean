import NestedLayer114
namespace NestedIndex114
open TripleFront NestedLayer114

-- k nested middle axes, followed by one scalar maximum coordinate.
abbrev Key : Nat → Type
  | 0 => Int
  | k+1 => Int × Key k

abbrev Index : Nat → Type
  | 0 => Option Int
  | k+1 => Layer (Index k)

abbrev Axes : Nat → Type
  | 0 => Unit
  | k+1 => List Int × Axes k

instance keyDecEq (k : Nat) : DecidableEq (Key k) := by
  induction k with
  | zero => infer_instance
  | succ k ih => exact instDecidableEqProd

def last : (k : Nat) → Key k → Int
  | 0,p => p
  | k+1,p => last k p.2

def Sat : (k : Nat) → Key k → Key k → Int → Prop
  | 0,_,p,w => w≤p
  | k+1,q,p,w => q.1≤p.1 ∧ Sat k q.2 p.2 w

def covered : (k : Nat) → Axes k → Key k → Prop
  | 0,_,_ => True
  | k+1,a,p => p.1∈a.1 ∧ covered k a.2 p.2

def axesSorted : (k : Nat) → Axes k → Prop
  | 0,_ => True
  | k+1,a => a.1.Pairwise (·<·) ∧ axesSorted k a.2

def Good : (k : Nat) → Index k → Axes k → List (Key k) → Prop
  | 0,t,_,ps => ∀ w, hit t w ↔ ∃ p∈ps, w≤p
  | k+1,t,a,ps => coordsL t=a.1 ∧ GoodL (fun s pts => Good k s a.2 pts) t ps

def emptyIndex : (k : Nat) → Axes k → Index k
  | 0,_ => none
  | k+1,a =>
    let inner := emptyIndex k a.2
    attach inner (buildInitial a.1)

def queryN : (k : Nat) → Index k → Key k → Option Int
  | 0,t,_ => t
  | k+1,t,q => queryL (queryN k) t q.1 q.2

def updateN : (k : Nat) → Index k → Key k → Index k
  | 0,t,p => joinMax t (some p)
  | k+1,t,p => updateL (updateN k) t p

theorem empty_good (k : Nat) (a : Axes k) (hs : axesSorted k a) :
    Good k (emptyIndex k a) a [] := by
  induction k with
  | zero => simp [Good,emptyIndex,hit]
  | succ k ih =>
    obtain ⟨h1,h2⟩ := hs
    obtain ⟨hc,hw,_,_⟩ := buildInitial_spec a.1 h1
    exact ⟨by simp [emptyIndex,attach_coords,hc],
      attach_good _ _ _ (ih a.2 h2) hw⟩

theorem query_exactN (k : Nat) (t : Index k) (a : Axes k) (past : List (Key k))
    (h : Good k t a past) (q : Key k) (w : Int) :
    hit (queryN k t q) w ↔ ∃ p∈past, Sat k q p w := by
  induction k generalizing w with
  | zero => exact h w
  | succ k ih =>
    exact layer_query_exact (fun s pts => Good k s a.2 pts) (queryN k)
      (Sat k) (fun s pts hg q w => ih s a.2 pts hg q w) t past h.2 q.1 q.2 w

private theorem join_hit (a b : Option Int) (w : Int) :
    hit (joinMax a b) w ↔ hit a w ∨ hit b w := by
  cases a <;> cases b <;> simp [joinMax,hit]
  split <;> omega

theorem update_goodN (k : Nat) (t : Index k) (a : Axes k) (past : List (Key k))
    (h : Good k t a past) (p : Key k) (hp : covered k a p) :
    Good k (updateN k t p) a (p::past) := by
  induction k with
  | zero =>
    intro w
    change hit (joinMax t (some p)) w ↔ _
    rw [join_hit,h w]
    simp [hit]
    exact ⟨fun h => h.elim Or.inr Or.inl,fun h => h.elim Or.inr Or.inl⟩
  | succ k ih =>
    refine ⟨(NestedLayer114.update_coords (updateN k) t p).trans h.1,?_⟩
    exact layer_update_good (fun s pts => Good k s a.2 pts) (updateN k) p
      (fun s pts hg => ih s a.2 pts hg p.2 hp.2) t past h.2 (h.1.symm ▸ hp.1)

def projected (xs : List Int) : List TripleFront.Pt :=
  xs.map fun x => ⟨0,⟨0,x,0⟩⟩

def compress (xs : List Int) := compressedY (projected xs)

theorem compress_exact (xs : List Int) :
    (compress xs).Pairwise (·<·) ∧ (∀ x, x∈compress xs ↔ x∈xs) ∧ (compress xs).length≤xs.length := by
  obtain ⟨_,sort,mem⟩ := compressedY_spec (projected xs)
  refine ⟨sort,?_,by simpa [compress,projected] using compressedY_length (projected xs)⟩
  intro x
  rw [compress,mem]
  constructor
  · rintro ⟨p,hp,hx⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hp
    change y = x at hx
    exact hx ▸ hy
  · intro hx
    exact ⟨⟨0,⟨0,x,0⟩⟩,List.mem_map_of_mem hx,rfl⟩

def compressAxes : (k : Nat) → List (Key k) → Axes k
  | 0,_ => ()
  | k+1,ps => (compress (ps.map Prod.fst),compressAxes k (ps.map Prod.snd))

theorem compress_axes_correct (k : Nat) (ps : List (Key k)) :
    axesSorted k (compressAxes k ps) ∧ ∀ p∈ps, covered k (compressAxes k ps) p := by
  induction k with
  | zero => simp [axesSorted,covered]
  | succ k ih =>
    obtain ⟨s,c⟩ := ih (ps.map Prod.snd)
    refine ⟨⟨(compress_exact _).1,s⟩,?_⟩
    intro p hp
    exact ⟨((compress_exact _).2.1 _).mpr (List.mem_map_of_mem hp),c _ (List.mem_map_of_mem hp)⟩

def axesLengthLE : (k : Nat) → Axes k → Nat → Prop
  | 0,_,_ => True
  | k+1,a,n => a.1.length≤n ∧ axesLengthLE k a.2 n

theorem compress_axes_length (k : Nat) (ps : List (Key k)) :
    axesLengthLE k (compressAxes k ps) ps.length := by
  induction k with
  | zero => trivial
  | succ k ih =>
    refine ⟨by simpa using (compress_exact (ps.map Prod.fst)).2.2,?_⟩
    simpa using ih (ps.map Prod.snd)

theorem nested_five_dimensional_example :
    let ps : List (Key 3) := [(1,2,3,4),(2,1,4,8)]
    let t := emptyIndex 3 (compressAxes 3 ps)
    let t' := updateN 3 (updateN 3 t (1,2,3,4)) (2,1,4,8)
    queryN 3 t' (1,1,3,0) = some 8 ∧ queryN 3 t' (1,2,3,0) = some 4 := by decide +kernel
end NestedIndex114
