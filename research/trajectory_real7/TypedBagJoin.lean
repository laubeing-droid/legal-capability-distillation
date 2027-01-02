import TypedFactor
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
open scoped BigOperators
namespace TypedBagJoin
open TypedFactor
variable {n : Nat} (D : Vertex n→Type) [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]

abbrev BagRow (D : Vertex n→Type) (S : Finset (Vertex n)) := ∀ p : {p // p∈S},D p.1

def enumerate (S : Finset (Vertex n)) : Finset (BagRow D S) :=
  Fintype.piFinset (fun p : {p // p∈S}=>(Finset.univ : Finset (D p.1)))

theorem enumerate_complete (S : Finset (Vertex n)) (r : BagRow D S) :
    r∈enumerate D S := by simp [enumerate]

theorem enumerate_card (S : Finset (Vertex n)) :
    (enumerate D S).card=∏ p∈S,Fintype.card (D p) := by
  simp only [enumerate,Fintype.card_piFinset,Finset.card_univ]
  exact Finset.prod_coe_sort S (fun p=>Fintype.card (D p))

def restrict {S T : Finset (Vertex n)} (h : T⊆S) (r : BagRow D S) : BagRow D T :=
  fun p=>r ⟨p.1,h p.2⟩

theorem restrict_twice {S T U : Finset (Vertex n)} (h1 : T⊆S) (h2 : U⊆T) (r : BagRow D S) :
    restrict D h2 (restrict D h1 r)=restrict D (h2.trans h1) r := rfl

theorem parent_before {i : Vertex n} (g : Gate D i) (p : Vertex n) (hp : p∈parents D g) :
    p.val<i.val := by
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hp)
  rw [←hk]
  exact g.topo k

theorem output_not_parent {i : Vertex n} (g : Gate D i) : i∉parents D g :=
  fun h=>(Nat.lt_irrefl i.val) (parent_before D g i h)

def extendGate {i : Vertex n} (g : Gate D i) (rv : Row D g × D i) :
    BagRow D (insert i (parents D g)) :=
  fun p => if he : p.1=i then he.symm ▸ rv.2
    else rv.1 ⟨p.1,(Finset.mem_insert.mp p.2).resolve_left he⟩

theorem extend_output {i : Vertex n} (g : Gate D i) (rv : Row D g × D i) :
    extendGate D g rv ⟨i,Finset.mem_insert_self _ _⟩=rv.2 := by
  simp [extendGate]

theorem extend_parent {i : Vertex n} (g : Gate D i) (rv : Row D g × D i)
    (p : {p // p∈parents D g}) :
    extendGate D g rv ⟨p.1,Finset.mem_insert_of_mem p.2⟩=rv.1 p := by
  have hn : p.1≠i := by
    intro he
    have hp : p.1∈parents D g := p.2
    rw [he] at hp
    exact output_not_parent D g hp
  simp [extendGate,hn]

theorem extend_injective {i : Vertex n} (g : Gate D i) : Function.Injective (extendGate D g) := by
  intro x y h
  apply Prod.ext
  · funext p
    have he := congrFun h ⟨p.1,Finset.mem_insert_of_mem p.2⟩
    rw [extend_parent D g x p,extend_parent D g y p] at he
    exact he
  · have he := congrFun h ⟨i,Finset.mem_insert_self _ _⟩
    simpa [extend_output] using he

def gateBag {i : Vertex n} (g : Gate D i) : Finset (BagRow D (insert i (parents D g))) :=
  (localTable D g).map ⟨extendGate D g,extend_injective D g⟩

theorem gateBag_card {i : Vertex n} (g : Gate D i) :
    (gateBag D g).card=∏ p∈parents D g,Fintype.card (D p) := by
  rw [gateBag,Finset.card_map,local_card]
  exact Finset.prod_coe_sort (parents D g) (fun p=>Fintype.card (D p))

theorem gateBag_exact {i : Vertex n} (g : Gate D i)
    (r : BagRow D (insert i (parents D g))) :
    r∈gateBag D g ↔ r ⟨i,Finset.mem_insert_self _ _⟩=
      g.op (orderedPorts D g (restrict D (Finset.subset_insert _ _) r)) := by
  constructor
  · intro h
    obtain ⟨rv,hr,he⟩ := Finset.mem_map.mp h
    change extendGate D g rv=r at he
    have ho := (table_exact D g rv.1 rv.2).mp hr
    subst r
    rw [extend_output]
    have hh : restrict D (Finset.subset_insert _ _) (extendGate D g rv)=rv.1 := by
      funext p
      exact extend_parent D g rv p
    rw [hh]
    exact ho
  · intro h
    let rv : Row D g × D i := (restrict D (Finset.subset_insert _ _) r,r ⟨i,Finset.mem_insert_self _ _⟩)
    apply Finset.mem_map.mpr
    refine ⟨rv,(table_exact D g _ _).mpr h,?_⟩
    change extendGate D g rv=r
    funext p
    by_cases hp : p.1=i
    · have he : p=⟨i,Finset.mem_insert_self _ _⟩ := Subtype.ext hp
      subst p
      exact extend_output D g rv
    · have hm : p.1∈parents D g := (Finset.mem_insert.mp p.2).resolve_left hp
      exact extend_parent D g rv ⟨p.1,hm⟩

/-- Actual finite natural join: enumerate one assignment per distinct
union identity, retain exactly the rows accepted by the two factors. -/
def join {S T : Finset (Vertex n)} (A : Finset (BagRow D S)) (B : Finset (BagRow D T)) :
    Finset (BagRow D (S∪T)) :=
  (enumerate D (S∪T)).filter (fun r =>
    restrict D Finset.subset_union_left r ∈ A ∧ restrict D Finset.subset_union_right r ∈ B)

theorem join_exact {S T : Finset (Vertex n)} (A : Finset (BagRow D S)) (B : Finset (BagRow D T))
    (r : BagRow D (S∪T)) :
    r∈join D A B ↔ restrict D Finset.subset_union_left r∈A ∧
      restrict D Finset.subset_union_right r∈B := by
  simp [join,enumerate_complete]

def project {S T : Finset (Vertex n)} (h : T⊆S) (A : Finset (BagRow D S)) :
    Finset (BagRow D T) := A.image (restrict D h)

theorem project_exact {S T : Finset (Vertex n)} (h : T⊆S) (A : Finset (BagRow D S))
    (r : BagRow D T) : r∈project D h A ↔ ∃ q∈A,restrict D h q=r :=
  Finset.mem_image

/-- Elimination uses exact witness existence on the actual shared bag.
This is composable with the existing BagPass elimination theorem. -/
theorem joined_elimination_exact {S T U : Finset (Vertex n)} (h : U⊆S∪T)
    (A : Finset (BagRow D S)) (B : Finset (BagRow D T)) (r : BagRow D U) :
    r∈project D h (join D A B) ↔ ∃ q : BagRow D (S∪T),
      restrict D Finset.subset_union_left q∈A ∧
      restrict D Finset.subset_union_right q∈B ∧ restrict D h q=r := by
  rw [project_exact]
  constructor
  · rintro ⟨q,hq,he⟩
    exact ⟨q,(join_exact D A B q).mp hq |>.1,(join_exact D A B q).mp hq |>.2,he⟩
  · rintro ⟨q,h1,h2,he⟩
    exact ⟨q,(join_exact D A B q).mpr ⟨h1,h2⟩,he⟩

theorem join_card_bound {S T : Finset (Vertex n)}
    (A : Finset (BagRow D S)) (B : Finset (BagRow D T)) :
    (join D A B).card≤∏ p∈S∪T,Fintype.card (D p) := by
  rw [←enumerate_card D (S∪T)]
  exact Finset.card_filter_le _ _

theorem projection_card_bound {S T : Finset (Vertex n)} (h : T⊆S) (A : Finset (BagRow D S)) :
    (project D h A).card≤A.card := Finset.card_image_le

/-- Budget for a full linear membership scan of both actual row tables.
Comparing one row inspects at most its scope cardinal; actual output
generation also charges the union tuple. -/
def joinBudget {S T : Finset (Vertex n)} (A : Finset (BagRow D S)) (B : Finset (BagRow D T)) : Nat :=
  (enumerate D (S∪T)).card*((S∪T).card+A.card*S.card+B.card*T.card+1)

theorem join_budget_exact {S T : Finset (Vertex n)} (A : Finset (BagRow D S)) (B : Finset (BagRow D T)) :
    joinBudget D A B=(∏ p∈S∪T,Fintype.card (D p))*
      ((S∪T).card+A.card*S.card+B.card*T.card+1) := by rw [joinBudget,enumerate_card]

/-- Conservative deduplication budget: all pair comparisons plus extraction. -/
def projectBudget {S T : Finset (Vertex n)} (A : Finset (BagRow D S)) : Nat :=
  A.card*T.card + A.card*A.card*T.card

theorem join_stage_budget_bound {S T U : Finset (Vertex n)} (h : U⊆S∪T)
    (A : Finset (BagRow D S)) (B : Finset (BagRow D T)) :
    joinBudget D A B + projectBudget D (T:=U) (join D A B) ≤
    let v:=∏ p∈S∪T,Fintype.card (D p)
    joinBudget D A B+v*U.card+v*v*U.card := by
  have hb := join_card_bound D A B
  have h1 := Nat.mul_le_mul_right U.card hb
  have h2 := Nat.mul_le_mul_right U.card (Nat.mul_le_mul hb hb)
  unfold projectBudget
  dsimp
  omega

end TypedBagJoin
