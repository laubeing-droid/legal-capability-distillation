import TripleFront
namespace NestedLayer114
open TripleFront

inductive Layer (A : Type) where
  | empty
  | leaf (coord : Int) (payload : A)
  | fork (pivot : Int) (payload : A) (left right : Layer A)

def coordsL : Layer A → List Int
  | .empty => []
  | .leaf y _ => [y]
  | .fork _ _ l r => coordsL l ++ coordsL r

def heightL : Layer A → Nat
  | .empty => 0
  | .leaf _ _ => 1
  | .fork _ _ l r => 1+max (heightL l) (heightL r)

def attach (inner : A) : TripleFront.Tree → Layer A
  | .empty => .empty
  | .leaf y _ => .leaf y inner
  | .fork p _ l r => .fork p inner (attach inner l) (attach inner r)

def below (pivot : Int) (ps : List (Int×K)) := ps.filter fun p => decide (p.1<pivot)
def above (pivot : Int) (ps : List (Int×K)) := ps.filter fun p => decide (pivot≤p.1)

def GoodL (G : A → List K → Prop) : Layer A → List (Int×K) → Prop
  | .empty,ps => ps=[]
  | .leaf y s,ps => G s (ps.map Prod.snd) ∧ ∀ p ∈ ps, p.1=y
  | .fork p s l r,ps => G s (ps.map Prod.snd) ∧ GoodL G l (below p ps) ∧ GoodL G r (above p ps) ∧
    (∀ y ∈ coordsL l, y<p) ∧ (∀ y ∈ coordsL r, p≤y)

theorem attach_coords (s : A) (t : TripleFront.Tree) : coordsL (attach s t) = coords t := by
  induction t <;> simp_all [attach,coordsL,coords]

theorem attach_height (s : A) (t : TripleFront.Tree) : heightL (attach s t) = height t := by
  induction t <;> simp_all [attach,heightL,height]

theorem attach_good (G : A → List K → Prop) (s : A) (t : TripleFront.Tree)
    (hs : G s []) (ht : WF t) : GoodL G (attach s t) ([] : List (Int×K)) := by
  induction t with
  | empty => rfl
  | leaf y v => exact ⟨hs,by simp⟩
  | fork p v l r ihl ihr =>
    obtain ⟨hl,hr,lo,hi,_⟩ := ht
    simp only [attach,GoodL,below,above,List.map_nil,List.filter_nil,attach_coords]
    exact ⟨hs,ihl hl,ihr hr,lo,hi⟩

def rootQuery (ask : A → K → Option Int) : Layer A → K → Option Int
  | .empty,_ => none
  | .leaf _ s,q | .fork _ s _ _,q => ask s q

def queryL (ask : A → K → Option Int) : Layer A → Int → K → Option Int
  | .empty,_,_ => none
  | .leaf y s,q,z => if q≤y then ask s z else none
  | .fork p _ l r,q,z =>
    if q<p then joinMax (queryL ask l q z) (rootQuery ask r z) else queryL ask r q z

def updateL (upd : A → K → A) : Layer A → Int×K → Layer A
  | .empty,_ => .empty
  | .leaf y s,k => .leaf y (upd s k.2)
  | .fork p s l r,k =>
    if k.1<p then .fork p (upd s k.2) (updateL upd l k) r
    else .fork p (upd s k.2) l (updateL upd r k)

theorem update_coords (upd : A → K → A) (t : Layer A) (k : Int×K) :
    coordsL (updateL upd t k) = coordsL t := by
  induction t with
  | empty => rfl
  | leaf y s => rfl
  | fork p s l r ihl ihr =>
    by_cases h : k.1<p <;> simp [updateL,h,coordsL,ihl,ihr]

theorem update_height (upd : A → K → A) (t : Layer A) (k : Int×K) :
    heightL (updateL upd t k) = heightL t := by
  induction t with
  | empty => rfl
  | leaf y s => rfl
  | fork p s l r ihl ihr => by_cases h : k.1<p <;> simp [updateL,h,heightL,ihl,ihr]

private theorem join_hit (a b : Option Int) (w : Int) :
    hit (joinMax a b) w ↔ hit a w ∨ hit b w := by
  cases a <;> cases b <;> simp [joinMax,hit]
  split <;> omega

theorem root_query_exact (G : A → List K → Prop) (ask : A → K → Option Int)
    (rel : K → K → Int → Prop)
    (correct : ∀ s ps, G s ps → ∀ q w, hit (ask s q) w ↔ ∃ p ∈ ps, rel q p w)
    (t : Layer A) (past : List (Int×K)) (h : GoodL G t past) (q : K) (w : Int) :
    hit (rootQuery ask t q) w ↔ ∃ p ∈ past, rel q p.2 w := by
  cases t with
  | empty => simp [GoodL] at h; simp [h,rootQuery,hit]
  | leaf y s =>
    rw [rootQuery,correct s (past.map Prod.snd) h.1]
    constructor
    · rintro ⟨p,hp,hrel⟩
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
      exact ⟨k,hk,hrel⟩
    · rintro ⟨p,hp,hrel⟩
      exact ⟨p.2,List.mem_map_of_mem hp,hrel⟩
  | fork p s l r =>
    rw [rootQuery,correct s (past.map Prod.snd) h.1]
    constructor
    · rintro ⟨p,hp,hrel⟩
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
      exact ⟨k,hk,hrel⟩
    · rintro ⟨p,hp,hrel⟩
      exact ⟨p.2,List.mem_map_of_mem hp,hrel⟩

theorem layer_query_exact (G : A → List K → Prop) (ask : A → K → Option Int)
    (rel : K → K → Int → Prop)
    (correct : ∀ s ps, G s ps → ∀ q w, hit (ask s q) w ↔ ∃ p ∈ ps, rel q p w)
    (t : Layer A) (past : List (Int×K)) (h : GoodL G t past) (q : Int) (z : K) (w : Int) :
    hit (queryL ask t q z) w ↔ ∃ p ∈ past, q≤p.1 ∧ rel z p.2 w := by
  induction t generalizing past with
  | empty => simp [GoodL] at h; simp [h,queryL,hit]
  | leaf y s =>
    obtain ⟨hs,hy⟩ := h
    by_cases hq : q≤y
    · rw [queryL,if_pos hq,correct _ _ hs]
      constructor
      · rintro ⟨p,hp,hrel⟩
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
        exact ⟨k,hk,hy k hk ▸ hq,hrel⟩
      · rintro ⟨p,hp,_,hrel⟩
        exact ⟨p.2,List.mem_map_of_mem hp,hrel⟩
    · rw [queryL,if_neg hq]
      change False ↔ _
      constructor
      · exact False.elim
      · rintro ⟨p,hp,hv,_⟩
        exact hq (hy p hp ▸ hv)
  | fork v s l r ihl ihr =>
    obtain ⟨hs,hl,hr,_,_⟩ := h
    by_cases hq : q<v
    · rw [queryL,if_pos hq,join_hit,ihl (below v past) hl,
        root_query_exact G ask rel correct r (above v past) hr]
      constructor
      · rintro (⟨p,hp,hy,hrel⟩ | ⟨p,hp,hrel⟩)
        · have pp : p∈past ∧ p.1<v := by simpa [below] using hp
          exact ⟨p,pp.1,hy,hrel⟩
        · have pp : p∈past ∧ v≤p.1 := by simpa [above] using hp
          exact ⟨p,pp.1,by omega,hrel⟩
      · rintro ⟨p,hp,hy,hrel⟩
        by_cases e : p.1<v
        · exact Or.inl ⟨p,by simp [below,hp,e],hy,hrel⟩
        · exact Or.inr ⟨p,by simp [above,hp,show v≤p.1 by omega],hrel⟩
    · rw [queryL,if_neg hq,ihr (above v past) hr]
      constructor
      · rintro ⟨p,hp,hy,hrel⟩
        exact ⟨p,(List.mem_filter.mp hp).1,hy,hrel⟩
      · rintro ⟨p,hp,hy,hrel⟩
        exact ⟨p,by simp [above,hp,show v≤p.1 by omega],hy,hrel⟩

theorem layer_update_good (G : A → List K → Prop) (upd : A → K → A)
    (k : Int×K) (ok : ∀ s ps, G s ps → G (upd s k.2) (k.2::ps))
    (t : Layer A) (past : List (Int×K)) (h : GoodL G t past) (hk : k.1∈coordsL t) :
    GoodL G (updateL upd t k) (k::past) := by
  induction t generalizing past with
  | empty => simp [coordsL] at hk
  | leaf y s =>
    have e : k.1=y := by simpa [coordsL] using hk
    refine ⟨ok _ _ h.1,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact e
    · exact h.2 q hq
  | fork p s l r ihl ihr =>
    obtain ⟨hs,hl,hr,lo,hi⟩ := h
    have cover : k.1 ∈ coordsL l ∨ k.1 ∈ coordsL r := by simpa [coordsL] using hk
    by_cases e : k.1<p
    · have ml := cover.resolve_right (fun hm => by have z := hi _ hm; omega)
      have nr : ¬p≤k.1 := by omega
      simp only [updateL,e,if_true,GoodL,below,above,List.filter_cons,List.map_cons,
        decide_eq_true_eq,if_neg nr,update_coords]
      exact ⟨ok _ _ hs,ihl (below p past) hl ml,hr,lo,hi⟩
    · have mr := cover.resolve_left (fun hm => e (lo _ hm))
      have er : p≤k.1 := by omega
      rw [updateL,if_neg e]
      change G (upd s k.2) (k.2::past.map Prod.snd) ∧
        GoodL G l (below p (k::past)) ∧ GoodL G (updateL upd r k) (above p (k::past)) ∧
        (∀ y∈coordsL l,y<p) ∧ (∀ y∈coordsL (updateL upd r k),p≤y)
      have bl : below p (k::past) = below p past := by simp [below,e]
      have ar : above p (k::past) = k::above p past := by simp [above,er]
      rw [bl,ar,update_coords]
      exact ⟨ok _ _ hs,hl,ihr (above p past) hr mr,lo,hi⟩

end NestedLayer114
