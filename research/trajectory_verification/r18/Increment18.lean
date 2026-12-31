import Frontier17

namespace Increment18
open Frontier17

abbrev Lit := Nat × Bool

structure Scan where
  gaps : List Lit
  blocked : Nat
  hits : Nat
  reads : Nat

-- One signed field lookup per occurrence. Keep the original order,
-- including repeated literals. An unknown is never a refutation.
def scan (s : Info) : List Lit → Scan
  | [] => ⟨[],0,0,0⟩
  | q::qs =>
    let r := scan s qs
    match s q.1 with
    | none => ⟨q::r.gaps,r.blocked,r.hits,r.reads+1⟩
    | some b =>
      if b = q.2 then ⟨r.gaps,r.blocked,r.hits+1,r.reads+1⟩
      else ⟨r.gaps,r.blocked+1,r.hits,r.reads+1⟩

theorem scanBill (s : Info) (xs : List Lit) :
    let a := scan s xs
    a.reads = xs.length ∧ a.gaps.length + a.blocked + a.hits = a.reads := by
  dsimp only
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons q qs ih =>
    cases e : s q.1 with
    | none => simp only [scan,e,List.length_cons]; omega
    | some b =>
      by_cases yes : b = q.2 <;> simp only [scan,e,yes,if_true,if_false,List.length_cons] <;> omega

def batch (p : Premises) (s : Info) (ids : List Nat) :=
  ids.map fun i => (i,scan s (p i))

theorem batchBill (p : Premises) (s : Info) (ids : List Nat) :
    (batch p s ids).map Prod.fst = ids ∧
    ((batch p s ids).map fun a => a.2.reads).sum = (ids.map fun i => (p i).length).sum ∧
    ((batch p s ids).map fun a => a.2.gaps.length).sum ≤ (ids.map fun i => (p i).length).sum := by
  induction ids with
  | nil => exact ⟨rfl,rfl,Nat.le_refl 0⟩
  | cons i is ih =>
    have b := scanBill s (p i)
    simp only [batch,List.map_cons,List.sum_cons] at ih ⊢
    exact ⟨by rw [ih.1],by rw [ih.2.1,b.1],Nat.add_le_add (by dsimp only at b; omega) ih.2.2⟩

theorem gapList (s : Info) (xs : List Lit) :
    (scan s xs).gaps = xs.filter (fun q => (s q.1).isNone) := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    cases e : s q.1 with
    | none => simp [scan,e,ih]
    | some b => by_cases yes : b = q.2 <;> simp [scan,e,yes,ih]

private theorem free (s : Info) (xs : List Lit) :
    (scan s xs).blocked = 0 ↔ ∀ q ∈ xs, s q.1 ≠ some (!q.2) := by
  induction xs with
  | nil => simp [scan]
  | cons q qs ih =>
    cases e : s q.1 with
    | none => simp [scan,e,ih]
    | some b => cases b <;> cases h : q.2 <;> simp [scan,e,h,ih]

theorem liveIff (p : Premises) (s : Info) (i : Nat) :
    (scan s (p i)).blocked = 0 ↔ live p s i = true := by
  simp only [free,live,List.all_eq_true,bne_iff_ne]

def Adds (s t : Info) := ∀ k b, s k = some b → t k = some b
def covers (t : Info) (gaps : List Lit) :=
  gaps.all fun q => t q.1 == some q.2

theorem readyAfter (p : Premises) (s t : Info) (i : Nat) (add : Adds s t) :
    ready p t i = true ↔
      live p s i = true ∧ covers t (scan s (p i)).gaps = true := by
  simp only [ready,live,covers,gapList,List.all_eq_true,beq_iff_eq,bne_iff_ne,
    List.mem_filter,Option.isNone_iff_eq_none]
  constructor
  · intro h
    refine ⟨?_,fun q m => h q m.1⟩
    intro q m bad
    have eq := (add _ _ bad).symm.trans (h q m)
    exact (Bool.not_eq_self _).mp (Option.some.inj eq)
  · rintro ⟨a,b⟩ q m
    cases e : s q.1 with
    | none => exact b q ⟨m,e⟩
    | some u =>
      apply add
      have h := a q m
      cases u <;> cases v : q.2 <;> simp [e,v] at h ⊢

theorem readyNow (p : Premises) (s : Info) (i : Nat) :
    ready p s i = true ↔ (scan s (p i)).blocked = 0 ∧ (scan s (p i)).gaps = [] := by
  rw [readyAfter p s s i (fun _ _ h => h),liveIff]
  apply and_congr_right
  intro _
  cases e : (scan s (p i)).gaps with
  | nil => simp [covers]
  | cons q qs =>
    have m : q ∈ (scan s (p i)).gaps := by simp [e]
    rw [gapList] at m
    have h := Option.isNone_iff_eq_none.mp (List.mem_filter.mp m).2
    simp [covers,h]

theorem refinement (g : Graph) (p : Premises) (s t : Info) (add : Adds s t)
    (n : Nat) :
    (∀ i, ready p s i = true → ready p t i = true) ∧
    (∀ i, live p t i = true → live p s i = true) ∧
    (∀ i, secure g p s n i = true → secure g p t n i = true) := by
  have lo : ∀ i, ready p s i = true → ready p t i = true := by
    simp only [ready,List.all_eq_true,beq_iff_eq]
    exact fun i h q m => add _ _ (h q m)
  have hi : ∀ i, live p t i = true → live p s i = true := by
    simp only [live,List.all_eq_true,bne_iff_ne]
    exact fun i h q m f => h q m (add _ _ f)
  exact ⟨lo,hi,fun i => Frontier17.refine g _ _ _ _ lo hi n i⟩

abbrev Path := Nat × List Lit

-- All paths for ONE target, with their actual rule identifiers. Each
-- row is a conjunction. The rows are alternatives, not obligations.
def alternatives (p : Premises) (s : Info) (ids : List Nat) :=
  (batch p s ids).filterMap fun a =>
    if a.2.blocked = 0 then some (a.1,a.2.gaps) else none

theorem paths (p : Premises) (s : Info) (ids : List Nat) (z : Path) :
    z ∈ alternatives p s ids ↔ z.1 ∈ ids ∧ live p s z.1 = true ∧
      z.2 = (scan s (p z.1)).gaps := by
  constructor
  · intro h
    obtain ⟨a,m,ok⟩ := List.mem_filterMap.mp h
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp m
    clear h
    split at ok
    · rename_i h
      cases ok
      exact ⟨mi,(liveIff p s i).mp h,rfl⟩
    · contradiction
  · rintro ⟨m,h,e⟩
    refine List.mem_filterMap.mpr ⟨(z.1,scan s (p z.1)),List.mem_map.mpr ⟨_,m,rfl⟩,?_⟩
    simp [(liveIff _ _ _).mpr h,← e]

def gained (p : Premises) (s t : Info) (i : Nat) :=
  !ready p s i && ready p t i

theorem marginal (p : Premises) (s t : Info) (add : Adds s t) (i : Nat) :
    gained p s t i = true ↔ live p s i = true ∧ (scan s (p i)).gaps ≠ [] ∧
      covers t (scan s (p i)).gaps = true := by
  rw [gained,Bool.and_eq_true_iff,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    readyAfter p s t i add,readyNow p s i,liveIff]
  grind

def unlock (ps : List Path) (t : Info) :=
  (ps.filter fun z => !z.2.isEmpty && covers t z.2).map Prod.fst

-- Equality of ordered lists, retaining alternate derivations and
-- multiplicities even if two rules have identical missing literals.
theorem exactDelta (p : Premises) (s t : Info) (add : Adds s t) (ids : List Nat) :
    unlock (alternatives p s ids) t = ids.filter (gained p s t) := by
  induction ids with
  | nil => rfl
  | cons i is ih =>
    have step : alternatives p s (i::is) =
        if (scan s (p i)).blocked = 0 then
          (i,(scan s (p i)).gaps)::alternatives p s is
        else alternatives p s is := by
      by_cases b : (scan s (p i)).blocked = 0 <;> simp [alternatives,batch,b]
    rw [step,List.filter_cons]
    split
    · rename_i b
      have e : (! (scan s (p i)).gaps.isEmpty && covers t (scan s (p i)).gaps) = gained p s t i := by
        apply Bool.eq_iff_iff.mpr
        simp [marginal p s t add i,(liveIff p s i).mp b]
      unfold unlock at ih ⊢
      rw [List.filter_cons]
      simp only [e]
      split <;> simp [ih]
    · rename_i b
      have h : gained p s t i ≠ true := by
        rw [ne_eq,marginal p s t add i,← liveIff]
        simp [b]
      rw [if_neg h,ih]

theorem someWay (p : Premises) (s t : Info) (add : Adds s t) (ids : List Nat) :
    (alternatives p s ids).any (fun z => covers t z.2) = true ↔
      ∃ i ∈ ids, ready p t i = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨z,m,h⟩
    obtain ⟨mem,yes,e⟩ := (paths _ _ _ _).mp m
    rw [e] at h
    exact ⟨z.1,mem,(readyAfter p s t z.1 add).mpr ⟨yes,h⟩⟩
  · rintro ⟨i,m,h⟩
    obtain ⟨l,c⟩ := (readyAfter p s t i add).mp h
    exact ⟨(i,(scan s (p i)).gaps),(paths _ _ _ _).mpr ⟨m,l,rfl⟩,c⟩

-- A count bound can enforce a hard acquisition cap on this snapshot.
-- One item can fill many fields, so this is a bound on field changes,
-- not on distinct pieces of paper or interactions.
theorem necessaryFill (p : Premises) (s t : Info) (add : Adds s t) (i : Nat)
    (ok : ready p t i = true) :
    ((p i).filter (fun q => (s q.1).isNone && (t q.1).isSome)).length =
      (scan s (p i)).gaps.length := by
  rw [gapList]
  have h := (readyAfter p s t i add).mp ok
  rw [covers,gapList,List.all_eq_true] at h
  have eq : (p i).filter (fun q => (s q.1).isNone && (t q.1).isSome) =
      (p i).filter (fun q => (s q.1).isNone) := by
    apply List.filter_congr
    intro q m
    cases e : s q.1 with
    | some b => simp
    | none =>
      have y := beq_iff_eq.mp (h.2 q (List.mem_filter.mpr ⟨m,by simp [e]⟩))
      simp [y]
  exact congrArg List.length eq

private def blank : Info := fun _ => none
private def allTrue : Info := fun _ => some true
private def long (k : Nat) : Premises := fun _ => (List.range (k+1)).map (fun i => (i,true))
private def separate : Graph := fun _ => []

def cap (k : Nat) (xs : List Path) := xs.filter (fun z => decide (z.2.length ≤ k))

theorem thresholdFails (k : Nat) :
    let p := long k
    Adds blank allTrue ∧ (p 0).Nodup ∧ (scan blank (p 0)).gaps.length = k+1 ∧
    live p blank 0 = true ∧ cap k (alternatives p blank [0]) = [] ∧
    gained p blank allTrue 0 = true ∧ secure separate p allTrue 1 0 = true := by
  dsimp only
  have add : Adds blank allTrue := by simp [Adds,blank]
  have nd : (long k 0).Nodup := by
    exact List.Pairwise.map (fun i : Nat => (i,true))
      (fun _ _ ne h => ne (congrArg Prod.fst h)) List.nodup_range
  have gaps : (scan blank (long k 0)).gaps.length = k+1 := by
    simp [gapList,long,blank]
    rw [List.filter_eq_self.mpr (fun _ _ => rfl)]
    simp
  have ok : live (long k) blank 0 = true := by simp [live,blank,List.all_eq_true]
  have full : ready (long k) allTrue 0 = true := by simp [ready,allTrue,long,List.all_eq_true]
  have old : ready (long k) blank 0 ≠ true := by
    intro h
    rw [((readyNow _ _ _).mp h).2] at gaps
    simp at gaps
  refine ⟨add,nd,gaps,ok,?_,?_,?_⟩
  · simp [cap,alternatives,batch,(liveIff _ _ _).mpr ok,gaps]
  · simp [gained,old,full]
  · simp [secure,separate,stages,full]

private def options : Premises := fun i =>
  if i = 0 then [] else if i = 2 then [(2,true),(3,false)] else [(1,true)]
private def one : Info := fun k => if k = 1 then some true else none
private def other : Info := fun k => if k = 2 then some true else if k = 3 then some false else none

theorem disjunction :
    let ds := alternatives options blank [0,1,2,3]
    ds = [(0,[]),(1,[(1,true)]),(2,[(2,true),(3,false)]),(3,[(1,true)])] ∧
    unlock ds one = [1,3] ∧ unlock ds other = [2] ∧
    covers one (ds.flatMap Prod.snd) = false ∧ covers other (ds.flatMap Prod.snd) = false ∧
    live options one 0 = true ∧ gained options blank one 0 = false ∧
    live options one 2 = true ∧ ready options one 2 = false ∧
    gained options one one 1 = false := by
  decide +kernel

theorem clash :
    let p : Premises := fun _ => [(0,true),(0,false)]
    live p blank 0 = true ∧ (∀ t, ready p t 0 = false) ∧
    alternatives p blank [0] = [(0,[(0,true),(0,false)])] ∧
    alternatives p allTrue [0] = [] := by
  intro p
  refine ⟨rfl,?_,rfl,rfl⟩
  intro t
  cases h : t 0 with
  | none => simp [ready,p,h]
  | some b => cases b <;> simp [ready,p,h]

theorem withdrawal :
    let ds := alternatives options one [1]
    ¬Adds one blank ∧ covers blank (ds.flatMap Prod.snd) = true ∧
    ready options blank 1 = false ∧ live options blank 1 = true ∧
    let t : Info := fun _ => some false
    ¬Adds one t ∧ live options t 1 = false ∧ covers t (ds.flatMap Prod.snd) = true := by
  exact ⟨fun h => by have := h 1 true rfl; contradiction,rfl,rfl,rfl,
    fun h => by have := h 1 true rfl; contradiction,rfl,rfl⟩

theorem defenseGain :
    let g : Graph := fun i => if i = 0 then [1] else []
    let t : Info := fun _ => some false
    Adds blank t ∧ ready options blank 0 = true ∧ gained options blank t 0 = false ∧
    secure g options blank 1 0 = false ∧ secure g options t 1 0 = true ∧
    secure g options one 1 0 = false := by
  exact ⟨by simp [Adds,blank],rfl,rfl,rfl,rfl,rfl⟩

end Increment18
