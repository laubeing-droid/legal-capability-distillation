import Mathlib.Data.List.Chain
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Defs

namespace GraphPaths
variable {V : Type} [DecidableEq V]

abbrev Adj (V : Type) := V→V→Bool

def chainB (G : Adj V) : List V→Bool
  | [] => true
  | [_] => true
  | x::y::xs => G x y && chainB G (y::xs)

abbrev Chain (G : Adj V) := List.IsChain (fun a b => G a b=true)

theorem chain_exact (G : Adj V) (p : List V) : chainB G p=true ↔ Chain G p := by
  induction p using List.twoStepInduction with
  | nil => simp [chainB,Chain]
  | singleton a => simp [chainB,Chain,List.IsChain.singleton]
  | cons_cons a b l ih₁ ih₂ =>
    simp only [chainB,Bool.and_eq_true,List.isChain_cons_cons] at *
    exact and_congr_right' (ih₂ b)

theorem simple_length_bound (p U : List V) (hp : p.Nodup) (hU : p⊆U) : p.length≤U.length := by
  have hs : p.toFinset⊆U.toFinset := by
    intro a ha;exact List.mem_toFinset.mpr (hU (List.mem_toFinset.mp ha))
  exact (List.toFinset_card_of_nodup hp).symm.trans_le
    ((Finset.card_le_card hs).trans (List.toFinset_card_le U))

/-- Any walk between two given endpoints can be shortened to a simple
path with the same endpoints by retaining a suffix when the first
vertex already occurs in the recursively simplified path. -/
theorem compress (G : Adj V) (p U : List V) (x y : V)
    (hx : p.head?=some x) (hy : p.getLast?=some y) (hc : Chain G p) (hU : p⊆U) :
    ∃ q : List V,q.head?=some x ∧ q.getLast?=some y ∧ Chain G q ∧ q.Nodup ∧ q⊆U := by
  induction p generalizing x with
  | nil => simp at hx
  | cons a p ih =>
    cases p with
    | nil =>
      have hax : a=x := by simpa using hx
      have hay : a=y := by simpa using hy
      exact ⟨[a],hx,hy,hc,by simp,hU⟩
    | cons b ps =>
      have hax : a=x := by simpa using hx
      subst x
      have hab : G a b=true := (List.isChain_cons_cons.mp hc).1
      have hc' := (List.isChain_cons_cons.mp hc).2
      have hy' : (b::ps).getLast?=some y := by simpa using hy
      have hs' : b::ps⊆U := fun _ hm=>hU (List.mem_cons_of_mem a hm)
      obtain ⟨q,hqh,hql,hqc,hqn,hqs⟩ := ih b rfl hy' hc' hs'
      by_cases hmem : a∈q
      · obtain ⟨front,tail,hq⟩ := List.mem_iff_append.mp hmem
        refine ⟨a::tail,rfl,?_,?_,?_,?_⟩
        · rw [hq,List.getLast?_append_cons] at hql
          exact hql
        · rw [hq] at hqc
          exact hqc.right_of_append
        · rw [hq,List.nodup_append] at hqn
          exact hqn.2.1
        · intro v hv
          exact hqs (by rw [hq];exact List.mem_append_right _ hv)
      · cases q with
        | nil => simp at hqh
        | cons c qs =>
          have hcb : c=b := by simpa using hqh
          subst c
          refine ⟨a::b::qs,rfl,?_,List.isChain_cons_cons.mpr ⟨hab,hqc⟩,?_,?_⟩
          · simpa using hql
          · exact List.nodup_cons.mpr ⟨hmem,hqn⟩
          · intro v hv
            rcases List.mem_cons.mp hv with rfl|hv
            · exact hU (by simp)
            · exact hqs hv

/-- Enumerate all words of exactly k vertices from U, including repeats.
This is a finite candidate superset of all paths, not arbitrary walk depth. -/
def words (U : List V) : Nat→List (List V)
  | 0 => [[]]
  | k+1 => U.flatMap (fun x=>(words U k).map (List.cons x))

theorem words_exact (U : List V) (k : Nat) (p : List V) :
    p∈words U k ↔ p.length=k ∧ p⊆U := by
  induction k generalizing p with
  | zero => simp [words,List.length_eq_zero_iff]; intro h; subst p; simp
  | succ k ih =>
    constructor
    · intro h
      obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp h
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
      obtain ⟨hlen,hsub⟩ := (ih r).mp hr
      refine ⟨by simp [hlen],?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hm
      · exact ha
      · exact hsub hm
    · intro h
      cases p with
      | nil => simp at h
      | cons a r =>
        apply List.mem_flatMap.mpr
        refine ⟨a,h.2 (by simp),List.mem_map.mpr ⟨r,?_,rfl⟩⟩
        apply (ih r).mpr
        exact ⟨by simpa using h.1,fun _ hm=>h.2 (List.mem_cons_of_mem a hm)⟩

def candidates (U : List V) : List (List V) :=
  (List.range (U.length+1)).flatMap (words U)

theorem candidates_exact (U : List V) (p : List V) :
    p∈candidates U ↔ p.length≤U.length∧p⊆U := by
  simp only [candidates,List.mem_flatMap,List.mem_range,words_exact]
  constructor
  · rintro ⟨k,hk,hp,hU⟩
    exact ⟨by omega,hU⟩
  · rintro ⟨hp,hU⟩
    exact ⟨p.length,by omega,rfl,hU⟩

def uniqueB : List V→Bool
  | [] => true
  | x::xs => !(xs.any (fun y=>decide (y=x))) && uniqueB xs

theorem unique_exact (p : List V) : uniqueB p=true ↔ p.Nodup := by
  induction p with
  | nil => simp [uniqueB]
  | cons x xs ih =>
    simp [uniqueB,List.any_eq_true,ih,List.nodup_cons]
    intro _; constructor
    · intro h hx; exact h x hx rfl
    · intro h y hy he; exact h (he ▸ hy)

def simpleSearch (G : Adj V) (U : List V) (threshold : Nat) : Bool :=
  (candidates U).any (fun p=>decide (threshold<p.length) && uniqueB p && chainB G p)

theorem simpleSearch_exact (G : Adj V) (U : List V) (threshold : Nat) :
    simpleSearch G U threshold=true ↔ ∃ p : List V,p⊆U ∧ p.Nodup ∧ Chain G p ∧ threshold<p.length := by
  simp only [simpleSearch,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,unique_exact,chain_exact,candidates_exact]
  constructor
  · rintro ⟨p,⟨_,hU⟩,⟨hk,hn⟩,hc⟩
    exact ⟨p,hU,hn,hc,hk⟩
  · rintro ⟨p,hU,hn,hc,hk⟩
    exact ⟨p,⟨simple_length_bound p U hn hU,hU⟩,⟨hk,hn⟩,hc⟩

/-- A nonempty edge walk is closed exactly when the trail ends at start.
Only the supplied U vertices may occur; graph edges are Boolean so
multiplicity of matching edge rows cannot create new paths. -/
def Closed (G : Adj V) (U : List V) (x : V) : Prop :=
  x∈U ∧ ∃ p : List V,p≠[] ∧ p.getLast?=some x ∧ Chain G (x::p) ∧ p⊆U

def cycleSearch (G : Adj V) (U : List V) (x : V) : Bool :=
  (U.any (fun z=>decide (z=x))) &&
    (candidates U).any (fun p=>decide (p≠[]) && decide (p.getLast?=some x) && chainB G (x::p))

theorem bounded_cycle (G : Adj V) (U : List V) (x : V) (h : Closed G U x) :
    ∃ p : List V,p≠[]∧p.getLast?=some x∧Chain G (x::p)∧p⊆U∧p.length≤U.length := by
  obtain ⟨hx,p,hne,hl,hc,hsub⟩ := h
  cases p with
  | nil => exact False.elim (hne rfl)
  | cons a ps =>
    obtain ⟨q,hh,hq,hchain,hn,hs⟩ := compress G (a::ps) U a x rfl hl (List.isChain_cons_cons.mp hc).2 hsub
    cases q with
    | nil => simp at hh
    | cons b bs =>
      have hba : b=a := by simpa using hh
      subst b
      exact ⟨a::bs,by simp,hq,List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp hc).1,hchain⟩,hs,simple_length_bound _ U hn hs⟩

theorem cycleSearch_exact (G : Adj V) (U : List V) (x : V) :
    cycleSearch G U x=true ↔ Closed G U x := by
  simp only [cycleSearch,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq,exists_eq_right,
    chain_exact,candidates_exact]
  constructor
  · rintro ⟨hx,p,⟨_,hs⟩,⟨hne,hl⟩,hc⟩
    exact ⟨hx,p,hne,hl,hc,hs⟩
  · intro h
    obtain ⟨p,hne,hl,hc,hs,hb⟩ := bounded_cycle G U x h
    exact ⟨h.1,p,⟨hb,hs⟩,⟨hne,hl⟩,hc⟩

theorem word_count (U : List V) (k : Nat) : (words U k).length=U.length^k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    simp only [words,List.length_flatMap,List.length_map,ih]
    have he : ∀ (xs : List V) (n : Nat), (xs.map (fun _=>n)).sum=xs.length*n := by
      intro xs n
      induction xs with
      | nil => simp
      | cons a xs ih => simp [ih,Nat.add_mul,Nat.add_comm,Nat.add_left_comm]
    rw [he,Nat.pow_succ,Nat.mul_comm]
    
end GraphPaths
