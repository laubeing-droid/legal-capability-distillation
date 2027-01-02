import PortMeet26

namespace DepthWires29
open PortMeet26

-- Birth 0 denotes a boundary wire. Neither its origin nor its value is its address.
structure Wire where
  birth : Nat
  slot : Nat
  depth : Nat
  val : Token
  deriving DecidableEq

abbrev Stock := List Wire

structure Op where
  key : Nat
  need : List Port
  compute : State → Option State

structure Job where
  scope : Scope
  lib : List Op
  fan : Nat

structure Event where
  key : Nat
  pins : Stock
  issued : Stock
  deriving DecidableEq

abbrev Pick := Stock × Stock
abbrev Step := Event × Stock
abbrev Trace := List Event
abbrev Path := Trace × Stock

-- A position is removed once. Other positions keep their relative order.
def Pluck (s : Stock) (x : Wire) (t : Stock) : Prop :=
  ∃ a b : Stock, s = a ++ x::b ∧ t = a ++ b

def cuts : Stock → List (Wire × Stock)
  | [] => []
  | x::s => (x,s) :: (cuts s).map (fun p => (p.1,x::p.2))

theorem cuts_exact (s : Stock) (x : Wire) (t : Stock) :
    (x,t) ∈ cuts s ↔ Pluck s x t := by
  induction s generalizing t with
  | nil =>
    constructor
    · simp [cuts]
    · rintro ⟨a,b,h,_⟩
      cases a <;> simp at h
  | cons y s ih =>
    rw [cuts,List.mem_cons]
    constructor
    · rintro (h | h)
      · have ex : x = y := congrArg Prod.fst h
        have et : t = s := congrArg Prod.snd h
        exact ⟨[],s,by simp [ex],et⟩
      · obtain ⟨⟨p,q⟩,hp,e⟩ := List.mem_map.mp h
        change (p,y::q) = (x,t) at e
        cases e
        obtain ⟨a,b,ha,hb⟩ := (ih q).mp hp
        exact ⟨y::a,b,by simp [ha],by simp [hb]⟩
    · rintro ⟨a,b,h,rfl⟩
      cases a with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at h
        exact Or.inl (Prod.ext h.1.symm h.2.symm)
      | cons v a =>
        simp only [List.cons_append,List.cons.injEq] at h
        refine Or.inr (List.mem_map.mpr ⟨(x,a++b),(ih _).mpr ⟨a,b,h.2,rfl⟩,?_⟩)
        simp [h.1]

def Draw : Nat → Stock → Stock → Stock → Prop
  | 0,s,u,t => u = [] ∧ t = s
  | k+1,s,u,t => ∃ x r v, Pluck s x r ∧ Draw k r v t ∧ u = x::v

def draw : Nat → Stock → List Pick
  | 0,s => [([],s)]
  | k+1,s => (cuts s).flatMap fun p =>
    (draw k p.2).map fun q => (p.1::q.1,q.2)

theorem draw_exact (k : Nat) (s u t : Stock) :
    (u,t) ∈ draw k s ↔ Draw k s u t := by
  induction k generalizing s u t with
  | zero => simp [draw,Draw]
  | succ k ih =>
    rw [draw,Draw]
    constructor
    · intro h
      obtain ⟨⟨x,r⟩,hx,b⟩ := List.mem_flatMap.mp h
      obtain ⟨⟨v,z⟩,hv,e⟩ := List.mem_map.mp b
      change (x::v,z) = (u,t) at e
      cases e
      exact ⟨x,r,v,(cuts_exact _ _ _).mp hx,(ih _ _ _).mp hv,rfl⟩
    · rintro ⟨x,r,v,hx,hv,rfl⟩
      exact List.mem_flatMap.mpr ⟨(x,r),(cuts_exact _ _ _).mpr hx,
        List.mem_map.mpr ⟨(v,t),(ih _ _ _).mpr hv,rfl⟩⟩

theorem draw_length (k : Nat) (s u t : Stock) (a : Draw k s u t) : u.length = k := by
  induction k generalizing s u t with
  | zero => rw [Draw] at a; simp [a.1]
  | succ k ih =>
    obtain ⟨_,_,_,_,h,rfl⟩ := a
    rw [List.length_cons,ih _ _ _ h]

def mint (b d : Nat) : Nat → State → Stock
  | _,[] => []
  | i,x::s => ⟨b,i,d,x⟩ :: mint b d (i+1) s

def tokens (s : Stock) := s.map Wire.val

theorem tokens_mint (b d i : Nat) (y : State) : tokens (mint b d i y) = y := by
  induction y generalizing i with
  | nil => rfl
  | cons x y ih =>
    change x :: tokens (mint b d (i+1) y) = x::y
    rw [ih]

-- An exit depth k is a witness, strictly below EVERY selected input's allowance.
-- Nonempty inputs and fan bound are enforced, not presumed of the library.
def move (o : Op) (u : Stock) (y : State) : Move :=
  ⟨o.key,List.zipWith Link.mk (tokens u) o.need,y,[]⟩

def ok (j : Job) (o : Op) (u : Stock) (y : State) (k : Nat) : Bool :=
  decide (y.length ≤ j.fan) && u.all (fun x => decide (k < x.depth)) &&
  legal j.scope (move o u y) &&
  y.all (fun z => u.any (fun x => decide (x.val.tag.grade = z.tag.grade)))

def post (b : Nat) (o : Op) (u t : Stock) (y : State) (k : Nat) : Step :=
  let w := mint b k 0 y
  (⟨o.key,u,w⟩,w++t)

def expand (j : Job) (b : Nat) (o : Op) (u t : Stock) : List Step :=
  match u,o.compute (tokens u) with
  | [],_ | _,none => []
  | x::_,some y =>
    ((List.range x.depth).filter (ok j o u y)).map (post b o u t y)

def choices (j : Job) (b : Nat) (s : Stock) : List Step :=
  j.lib.flatMap fun o => (draw o.need.length s).flatMap fun p => expand j b o p.1 p.2

def One (j : Job) (b : Nat) (s : Stock) (p : Step) : Prop :=
  ∃ o ∈ j.lib, ∃ x xs t y k,
    Draw o.need.length s (x::xs) t ∧ o.compute (tokens (x::xs)) = some y ∧
    ok j o (x::xs) y k = true ∧ p = post b o (x::xs) t y k

theorem choices_exact (j : Job) (b : Nat) (s : Stock) (p : Step) :
    p ∈ choices j b s ↔ One j b s p := by
  rw [choices]
  constructor
  · intro h
    obtain ⟨o,ho,g⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨u,t⟩,hu,e⟩ := List.mem_flatMap.mp g
    change p ∈ expand j b o u t at e
    cases u with
    | nil => simp [expand] at e
    | cons x xs =>
      cases hc : o.compute (tokens (x::xs)) with
      | none => simp [expand,hc] at e
      | some y =>
        simp only [expand,hc] at e
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp e
        exact ⟨o,ho,x,xs,t,y,k,(draw_exact _ _ _ _).mp hu,hc,
          (List.mem_filter.mp hk).2,rfl⟩
  · rintro ⟨o,ho,x,xs,t,y,k,a,c,h,rfl⟩
    refine List.mem_flatMap.mpr ⟨o,ho,List.mem_flatMap.mpr ⟨(x::xs,t),
      (draw_exact _ _ _ _).mpr a,?_⟩⟩
    change post b o (x::xs) t y k ∈ expand j b o (x::xs) t
    simp only [expand,c]
    have g := h
    simp only [ok,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at g
    exact List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨List.mem_range.mpr
      (g.1.1.2 x (by simp)),h⟩,rfl⟩

def tree (f : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 1+f*tree f k

def budget (f : Nat) : Stock → Nat
  | [] => 0
  | x::s => tree f x.depth + budget f s

theorem tree_mono (f a b : Nat) (h : a ≤ b) : tree f a ≤ tree f b := by
  induction b generalizing a with
  | zero =>
    have e : a = 0 := by omega
    rw [e]
    exact Nat.le_refl _
  | succ b ih =>
    cases a with
    | zero => simp [tree]
    | succ a =>
      rw [tree,tree]
      have e := Nat.mul_le_mul_left f (ih a (by omega))
      omega

theorem minted (f b d i : Nat) (y : State) :
    budget f (mint b d i y) = y.length * tree f d := by
  induction y generalizing i with
  | nil => simp [mint,budget]
  | cons x y ih =>
    rw [mint,budget,ih,List.length_cons,Nat.succ_mul]
    exact Nat.add_comm _ _

theorem budget_append (f : Nat) (a b : Stock) :
    budget f (a++b) = budget f a + budget f b := by
  induction a with
  | nil => simp [budget]
  | cons x a ih => simp only [List.cons_append,budget,ih,Nat.add_assoc]

theorem partition (f k : Nat) (s u t : Stock) (h : Draw k s u t) :
    budget f s = budget f u + budget f t := by
  induction k generalizing s u t with
  | zero =>
    rw [Draw] at h
    simp [h.1,h.2,budget]
  | succ k ih =>
    obtain ⟨x,r,v,⟨l,w,hs,hr⟩,a,rfl⟩ := h
    have e := ih r v t a
    rw [hs,budget_append,budget,budget]
    rw [hr,budget_append] at e
    omega

theorem progress (j : Job) (b : Nat) (s : Stock) (p : Step) (h : One j b s p) :
    budget j.fan p.2 < budget j.fan s := by
  obtain ⟨o,_,x,xs,t,y,k,a,_,e,rfl⟩ := h
  simp only [ok,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at e
  have le : k < x.depth := e.1.1.2 x (by simp)
  have g := tree_mono j.fan (k+1) x.depth le
  rw [tree] at g
  have m := Nat.mul_le_mul_right (tree j.fan k) e.1.1.1
  change budget j.fan (mint b k 0 y ++ t) < _
  rw [budget_append,minted,partition j.fan _ _ _ _ a,budget]
  omega

def Execution (j : Job) : Nat → Stock → Trace → Stock → Prop
  | _,s,[],z => z = s
  | b,s,e::es,z => ∃ t, One j b s (e,t) ∧ Execution j (b+1) t es z

theorem length_bound (j : Job) (b : Nat) (s : Stock) (w : Trace) (z : Stock)
    (h : Execution j b s w z) : w.length + budget j.fan z ≤ budget j.fan s := by
  induction w generalizing b s with
  | nil => rw [Execution] at h; simp [h]
  | cons e w ih =>
    obtain ⟨t,a,g⟩ := h
    have p := progress j b s (e,t) a
    have q := ih (b+1) t g
    change budget j.fan t < budget j.fan s at p
    rw [List.length_cons]
    omega

def allFrom (j : Job) : Nat → Nat → Stock → List Path
  | 0,_,s => [([],s)]
  | n+1,b,s => ([],s) :: (choices j b s).flatMap fun p =>
    (allFrom j n (b+1) p.2).map fun q => (p.1::q.1,q.2)

theorem all_exact (j : Job) (n b : Nat) (s z : Stock) (w : Trace) :
    (w,z) ∈ allFrom j n b s ↔ Execution j b s w z ∧ w.length ≤ n := by
  induction n generalizing b s w with
  | zero =>
    cases w with
    | nil => simp [allFrom,Execution]
    | cons => simp [allFrom]
  | succ n ih =>
    rw [allFrom,List.mem_cons]
    constructor
    · rintro (h | h)
      · cases h
        exact ⟨rfl,Nat.zero_le _⟩
      · obtain ⟨⟨e,t⟩,a,g⟩ := List.mem_flatMap.mp h
        obtain ⟨⟨v,r⟩,d,eq⟩ := List.mem_map.mp g
        change (e::v,r) = (w,z) at eq
        cases eq
        obtain ⟨hv,le⟩ := (ih _ _ _).mp d
        exact ⟨⟨t,(choices_exact _ _ _ _).mp a,hv⟩,Nat.succ_le_succ le⟩
    · rintro ⟨a,le⟩
      cases w with
      | nil =>
        rw [Execution] at a
        exact Or.inl (by rw [a])
      | cons e v =>
        obtain ⟨t,ht,hv⟩ := a
        exact Or.inr (List.mem_flatMap.mpr ⟨(e,t),(choices_exact _ _ _ _).mpr ht,
          List.mem_map.mpr ⟨(v,z),(ih (b+1) t v).mpr
            ⟨hv,Nat.le_of_succ_le_succ le⟩,rfl⟩⟩)

def search (j : Job) (d : Nat) (boundary : State) :=
  allFrom j (boundary.length * tree j.fan d) 1 (mint 0 d 0 boundary)

theorem depth_exact (j : Job) (d : Nat) (boundary : State) (w : Trace) (z : Stock) :
    (w,z) ∈ search j d boundary ↔ Execution j 1 (mint 0 d 0 boundary) w z := by
  rw [search,all_exact]
  refine ⟨And.left,fun a => ⟨a,?_⟩⟩
  have p := length_bound _ _ _ _ _ a
  rw [minted] at p
  omega

private theorem sum_join (i : Nat) (s t : Stock) :
    amount i (tokens (s++t)) = amount i (tokens s) + amount i (tokens t) := by
  simp only [tokens,List.map_append,appendAmount]

theorem sum_draw (i k : Nat) (s u t : Stock) (h : Draw k s u t) :
    amount i (tokens s) = amount i (tokens u) + amount i (tokens t) := by
  induction k generalizing s u t with
  | zero =>
    rw [Draw] at h
    simp [h.1,h.2,tokens,amount]
  | succ k ih =>
    obtain ⟨x,r,v,⟨l,w,hs,hr⟩,a,rfl⟩ := h
    have e := ih r v t a
    rw [hs,sum_join]
    rw [hr,sum_join] at e
    simp only [tokens,List.map_cons,amount] at e ⊢
    omega

private theorem zipped (s : State) (ps : List Port) (h : s.length = ps.length) :
    (List.zipWith Link.mk s ps).map Link.actual = s := by
  induction s generalizing ps with
  | nil => cases ps <;> rfl
  | cons x s ih =>
    cases ps with
    | nil => simp at h
    | cons p ps =>
      change x :: (List.zipWith Link.mk s ps).map Link.actual = x::s
      exact congrArg (List.cons x) (ih ps (Nat.succ.inj h))

theorem funds (j : Job) (b : Nat) (s : Stock) (p : Step) (h : One j b s p) (i : Nat) :
    amount i (tokens s) = amount i (tokens p.2) := by
  obtain ⟨o,_,x,xs,t,y,k,a,_,e,rfl⟩ := h
  have eq := sum_draw i _ _ _ _ a
  have len : (tokens (x::xs)).length = o.need.length := by
    rw [tokens,List.length_map]
    exact draw_length _ _ _ _ a
  simp only [ok,Bool.and_eq_true] at e
  have bal := balance _ _ e.1.2 i
  simp only [src,dst,move,used,List.append_nil,zipped _ _ len] at bal
  change amount i (tokens s) = amount i (tokens (mint b k 0 y ++ t))
  rw [sum_join,tokens_mint,eq,bal]

theorem no_double (j : Job) (d : Nat) (boundary : State) (w : Trace) (z : Stock)
    (found : (w,z) ∈ search j d boundary) (i : Nat) :
    amount i boundary = amount i (tokens z) := by
  have inv : ∀ (l : Trace) (b : Nat) (s : Stock), Execution j b s l z →
      amount i (tokens s) = amount i (tokens z) := by
    intro l
    induction l with
    | nil => intro b s h; rw [Execution] at h; rw [h]
    | cons v l ih =>
      intro b s h
      obtain ⟨t,q,r⟩ := h
      exact (funds j b s (v,t) q i).trans (ih _ _ r)
  have e := inv _ _ _ ((depth_exact _ _ _ _ _).mp found)
  rw [tokens_mint] at e
  exact e

end DepthWires29
