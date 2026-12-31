import Core20

namespace CoreRepair
open Core20

-- Exclusions are hypothetical. The admitted source list is immutable.
def remain (ids discarded : Keys) := ids.filter fun j => decide (j ∉ discarded)

def Hits (q : Solver) (ids discarded : Keys) :=
  ∀ core : Keys, core ⊆ ids → Minimal q core → ∃ j ∈ core, j ∈ discarded

theorem transversal (q : Solver) (down : Down q) (ids discarded : Keys) (nd : ids.Nodup) :
    q (remain ids discarded) = true ↔ Hits q ids discarded := by
  constructor
  · intro ok core sub bad
    apply Classical.byContradiction; intro missing
    have c : core ⊆ remain ids discarded := by
      intro j hj
      exact List.mem_filter.mpr ⟨sub hj,decide_eq_true fun m => missing ⟨j,hj,m⟩⟩
    exact Bool.false_ne_true (bad.1.symm.trans (down _ _ c ok))
  · intro all
    cases h : q (remain ids discarded) with
    | true => rfl
    | false =>
      have sub : (remain ids discarded).Sublist ids := List.filter_sublist
      obtain ⟨s,_,bad,_⟩ := deletion q down (remain ids discarded) (sub.nodup nd) h
      obtain ⟨j,m,jm⟩ := all _ ((s.trans sub).subset) bad
      exact (of_decide_eq_true (List.mem_filter.mp (s.subset m)).2 jm).elim

structure Problem where
  t : Table
  ids : Keys
  lock : Nat → Bool
  fee : Nat → Nat

def legal (p : Problem) (d : Keys) :=
  d.Sublist p.ids ∧ ∀ j ∈ d, p.lock j = false

def works (p : Problem) (d : Keys) :=
  legal p d ∧ sat p.t (remain p.ids d) = true

def mandatory (p : Problem) := p.ids.filter p.lock

theorem possible (p : Problem) :
    (∃ d, works p d) ↔ sat p.t (mandatory p) = true := by
  constructor
  · rintro ⟨d,⟨_,safe⟩,ok⟩
    apply downward _ _ _ _ ok
    intro i m
    obtain ⟨inIds,yes⟩ := List.mem_filter.mp m
    exact List.mem_filter.mpr ⟨inIds,decide_eq_true fun hit =>
      Bool.false_ne_true ((safe i hit).symm.trans yes)⟩
  · intro ok
    let d := p.ids.filter fun j => !p.lock j
    refine ⟨d,⟨List.filter_sublist,?_⟩,downward _ _ _ ?_ ok⟩
    · intro i m
      simpa using (List.mem_filter.mp m).2
    · intro i m
      obtain ⟨m0,u⟩ := List.mem_filter.mp m
      refine List.mem_filter.mpr ⟨m0,?_⟩
      cases e : p.lock i with
      | true => rfl
      | false => exact (of_decide_eq_true u (List.mem_filter.mpr ⟨m0,by simp [e]⟩)).elim

def obstruction (p : Problem) :=
  peel (sat p.t) (mandatory p) (mandatory p)

theorem impossible (p : Problem) (nd : p.ids.Nodup) :
    (¬ ∃ d, works p d) ↔
      ∃ c : Keys, c ⊆ mandatory p ∧ Minimal (sat p.t) c := by
  rw [possible]
  constructor
  · intro bad
    have h : (mandatory p).Nodup := List.filter_sublist.nodup nd
    have result := deletion _ (downward p.t) _ h (Bool.eq_false_iff.mpr bad)
    exact ⟨_,result.1.subset,result.2.2.1⟩
  · rintro ⟨c,h,bad⟩ ok
    exact Bool.false_ne_true (bad.1.symm.trans (downward p.t c _ h ok))

-- Each row is scanned once, retaining all local test bits. These
-- include the failed tests, even on a row excluded by the lock.
abbrev Cells := List (Nat × Bool)
def tests (p : Problem) (w : Nat) : Cells := p.ids.map fun j => (j,p.t.fits w j)
def gaps (cs : Cells) : Keys := (cs.filter fun x => !x.2).map Prod.fst
def price (p : Problem) (d : Keys) := (d.map p.fee).sum

structure Bid where
  row : Nat
  checks : Cells
  discarded : Keys
  cost : Nat
  size : Nat
  deriving DecidableEq

def quote (p : Problem) (w : Nat) : Bid :=
  let cs := tests p w
  let d := gaps cs
  ⟨w,cs,d,price p d,d.length⟩

def trace (p : Problem) := p.t.rows.map (quote p)
def options (p : Problem) := (trace p).filter fun x => x.discarded.all fun j => !p.lock j

theorem volume (p : Problem) :
    (trace p).map Bid.row = p.t.rows ∧
    ((trace p).map fun b => b.checks.length).sum = p.t.rows.length * p.ids.length ∧
    (options p).length ≤ p.t.rows.length := by
  have count (ws : List Nat) :
      ((ws.map (quote p)).map fun b => b.checks.length).sum = ws.length * p.ids.length := by
    induction ws with
    | nil => simp
    | cons w ws ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,ih,List.length_cons,Nat.succ_mul]
      simp [quote,tests,Nat.add_comm]
  refine ⟨by simp [trace,Function.comp_def,quote],count _,?_⟩
  have h : (options p).Sublist (trace p) := List.filter_sublist
  simpa [trace] using h.length_le

theorem rejectedKeys (p : Problem) (w : Nat) :
    (quote p w).discarded = p.ids.filter fun j => !p.t.fits w j := by
  have e (l : Keys) :
      gaps (l.map fun j => (j,p.t.fits w j)) = l.filter fun j => !p.t.fits w j := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      cases h : p.t.fits w j <;> simp [gaps,h] at ih ⊢ <;> exact ih
  exact e _

private theorem offered (p : Problem) (b : Bid) :
    b ∈ options p ↔ ∃ w ∈ p.t.rows, quote p w = b ∧
      ∀ j ∈ b.discarded, p.lock j = false := by
  simp [options,trace,List.mem_map,List.all_eq_true]
  grind

theorem sound (p : Problem) (b : Bid) (got : b ∈ options p) :
    b.row ∈ p.t.rows ∧ b = quote p b.row ∧ works p b.discarded ∧
    ∀ j ∈ remain p.ids b.discarded, p.t.fits b.row j = true := by
  obtain ⟨w,m,rfl,h⟩ := (offered _ _).mp got
  have sub : (quote p w).discarded.Sublist p.ids := by
    rw [rejectedKeys]; exact List.filter_sublist
  have cert : ∀ j ∈ remain p.ids (quote p w).discarded, p.t.fits w j = true := by
    intro j mem
    rw [rejectedKeys] at mem
    simp [remain] at mem
    exact mem.2.resolve_left (fun h => h mem.1)
  exact ⟨m,rfl,⟨⟨sub,h⟩,(exactTest _ _).mpr ⟨w,m,cert⟩⟩,cert⟩

-- A filter extracting only entries in a given ordered sublist is
-- itself a sublist of it when there are no duplicate source keys.
private theorem ordered (f : Nat → Bool) {a b : Keys} (s : a.Sublist b)
    (nd : b.Nodup) (cov : ∀ i ∈ b, f i = true → i ∈ a) :
    (b.filter f).Sublist a := by
  induction s with
  | slnil => exact .slnil
  | @cons a b j ab ih =>
    obtain ⟨absent,less⟩ := List.nodup_cons.mp nd
    have skip : f j = false := Bool.eq_false_iff.mpr fun h =>
      absent (ab.subset (cov j List.mem_cons_self h))
    rw [List.filter_cons,if_neg (Bool.false_ne_true ∘ skip.symm.trans)]
    exact ih less (fun i m e => cov i (List.mem_cons_of_mem _ m) e)
  | @cons_cons a b j ab ih =>
    obtain ⟨absent,less⟩ := List.nodup_cons.mp nd
    have small := ih less (fun i m e =>
      (List.mem_cons.mp (cov i (List.mem_cons_of_mem _ m) e)).resolve_left
        (fun h => absent (h ▸ m)))
    rw [List.filter_cons]
    split
    · exact small.cons_cons _
    · exact small.cons _

private theorem cheaper (p : Problem) {a b : Keys} (s : a.Sublist b) :
    price p a ≤ price p b := by
  induction s with
  | slnil => exact Nat.le_refl _
  | cons j ab ih =>
    simp only [price,List.map_cons,List.sum_cons] at *
    omega
  | cons_cons j ab ih =>
    simp only [price,List.map_cons,List.sum_cons] at *
    omega

-- At most one proposal per row suffices. Every feasible exclusion
-- contains the mismatch set of a witness row.
theorem dominance (p : Problem) (nd : p.ids.Nodup) (d : Keys) (ok : works p d) :
    ∃ b ∈ options p, b.discarded.Sublist d ∧ b.cost ≤ price p d ∧ b.size ≤ d.length := by
  obtain ⟨⟨sub,safe⟩,yes⟩ := ok
  obtain ⟨w,m,h⟩ := (exactTest _ _).mp yes
  have take : (quote p w).discarded.Sublist d := by
    rw [rejectedKeys]
    apply ordered _ sub nd
    intro i hi no
    apply Classical.byContradiction
    intro missing
    have pass := h i (List.mem_filter.mpr ⟨hi,decide_eq_true missing⟩)
    simp [pass] at no
  have entry : quote p w ∈ options p := (offered _ _).mpr
    ⟨w,m,rfl,fun i hi => safe i (take.subset hi)⟩
  exact ⟨_,entry,take,cheaper p take,take.length_le⟩

abbrev Ahead (a b : Bid) :=
  a.cost < b.cost ∨ (a.cost = b.cost ∧ a.size ≤ b.size)

def best (a : Bid) : List Bid → Bid
  | [] => a
  | b::bs => best (if Ahead a b then a else b) bs

private theorem lead (a : Bid) (bs : List Bid) :
    best a bs ∈ a::bs ∧ ∀ c ∈ a::bs, Ahead (best a bs) c := by
  induction bs generalizing a with
  | nil => simp [best,Ahead]
  | cons b bs ih =>
    rw [best]
    split
    · rename_i h
      obtain ⟨m,k⟩ := ih a
      refine ⟨by simp only [List.mem_cons] at *; grind,?_⟩
      have x := k a List.mem_cons_self
      intro c mc
      rcases List.mem_cons.mp mc with rfl|rest
      · exact x
      rcases List.mem_cons.mp rest with rfl|tail
      · unfold Ahead at *; omega
      · exact k c (List.mem_cons_of_mem _ tail)
    · rename_i h
      obtain ⟨m,k⟩ := ih b
      refine ⟨List.mem_cons_of_mem _ m,?_⟩
      have x := k b List.mem_cons_self
      intro c mc
      rcases List.mem_cons.mp mc with rfl|rest
      · unfold Ahead at *; omega
      · exact k c rest

def leaders : List Bid → List Bid
  | [] => []
  | a::bs =>
    let winner := best a bs
    (a::bs).filter fun b => decide (Ahead b winner)

theorem ties (xs : List Bid) (b : Bid) :
    b ∈ leaders xs ↔ b ∈ xs ∧ ∀ c ∈ xs, Ahead b c := by
  cases xs with
  | nil => simp [leaders]
  | cons a bs =>
    obtain ⟨m,h⟩ := lead a bs
    simp only [leaders,List.mem_filter,decide_eq_true_eq]
    apply and_congr_right
    intro _
    constructor
    · intro good c mc
      have k := h c mc
      unfold Ahead at *
      omega
    · exact fun g => g _ m

private theorem noBid (xs : List Bid) : leaders xs = [] ↔ xs = [] := by
  cases xs with
  | nil => simp [leaders]
  | cons a bs =>
    have m := (ties _ _).mpr (lead a bs)
    simp [List.ne_nil_of_mem m]


def Optimal (p : Problem) (d : Keys) :=
  works p d ∧ ∀ z, works p z →
    price p d < price p z ∨ (price p d = price p z ∧ d.length ≤ z.length)

private theorem priced (p : Problem) (b : Bid) (m : b ∈ options p) :
    b.cost = price p b.discarded ∧ b.size = b.discarded.length := by
  obtain ⟨w,_,rfl,_⟩ := (offered _ _).mp m
  exact ⟨rfl,rfl⟩

theorem optimality (p : Problem) (nd : p.ids.Nodup) (b : Bid) :
    b ∈ leaders (options p) ↔ b ∈ options p ∧ Optimal p b.discarded := by
  rw [ties]
  apply and_congr_right
  intro m
  obtain ⟨eb,lb⟩ := priced p b m
  constructor
  · intro leadAll
    refine ⟨(sound _ _ m).2.2.1,?_⟩
    intro z hz
    obtain ⟨c,mc,_,cost,size⟩ := dominance p nd z hz
    have cmp := leadAll c mc
    unfold Ahead at cmp
    omega
  · intro opt c mc
    obtain ⟨ec,lc⟩ := priced p c mc
    have goal := opt.2 _ (sound _ _ mc).2.2.1
    unfold Ahead
    omega

theorem allPlans (p : Problem) (nd : p.ids.Nodup) (d : Keys) :
    d ∈ (leaders (options p)).map Bid.discarded ↔ Optimal p d := by
  rw [List.mem_map]
  constructor
  · rintro ⟨b,mb,rfl⟩
    exact ((optimality p nd b).mp mb).2
  · intro opt
    obtain ⟨b,m,s,cost,_⟩ := dominance p nd d opt.1
    have eb := (priced _ _ m).1
    have cmp := opt.2 _ (sound _ _ m).2.2.1
    have e := s.eq_of_length_le (by omega)
    exact ⟨b,(optimality p nd b).mpr ⟨m,e.symm ▸ opt⟩,e⟩

-- For a fixed snapshot and fixed row semantics this also optimizes
-- over all allowed hitting sets without generating the core family.
theorem minimumCover (p : Problem) (nd : p.ids.Nodup) (d : Keys) :
    d ∈ (leaders (options p)).map Bid.discarded ↔
      (legal p d ∧ Hits (sat p.t) p.ids d) ∧
      ∀ z, legal p z ∧ Hits (sat p.t) p.ids z →
        price p d < price p z ∨ (price p d = price p z ∧ d.length ≤ z.length) := by
  rw [allPlans p nd]
  simp only [Optimal,works,transversal _ (downward p.t) _ _ nd]

theorem countObjective (p : Problem) (nd : p.ids.Nodup) (d : Keys) :
    let unit := {p with fee := fun _ => 1}
    d ∈ (leaders (options unit)).map Bid.discarded ↔
      works p d ∧ ∀ z, works p z → d.length ≤ z.length := by
  dsimp only
  rw [allPlans {p with fee := fun _ => 1} nd]
  have e (xs : Keys) : price {p with fee := fun _ => 1} xs = xs.length := by
    induction xs with
    | nil => rfl
    | cons j js ih => simp only [price,List.map_cons,List.sum_cons,List.length_cons] at *; omega
  simp only [Optimal,e,works,legal]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro z
  apply imp_congr_right
  intro _
  omega

-- For the fixed inclusion order, the fee-and-size winner cannot
-- contain a smaller successful proposal, even with zero-cost entries.
theorem irredundant (p : Problem) (d : Keys) (opt : Optimal p d) (z : Keys)
    (sub : z.Sublist d) (ok : works p z) : z = d := by
  have le := cheaper p sub
  have cmp := opt.2 z ok
  exact sub.eq_of_length_le (by omega)

inductive Outcome where
  | malformed
  | impossible (witness : Result)
  | solutions (rows : List Bid)

def solve (p : Problem) : Outcome :=
  if p.ids.Nodup then
    match leaders (options p) with
    | [] => .impossible (obstruction p)
    | b::bs => .solutions (b::bs)
  else .malformed

private theorem emptyIff (p : Problem) (nd : p.ids.Nodup) :
    leaders (options p) = [] ↔ ¬ ∃ d, works p d := by
  rw [noBid,List.eq_nil_iff_forall_not_mem]
  constructor
  · rintro no ⟨d,h⟩
    obtain ⟨b,m,_⟩ := dominance p nd d h
    exact no b m
  · exact fun no b m => no ⟨_,(sound _ _ m).2.2.1⟩

theorem disposition (p : Problem) :
    (solve p = .malformed ↔ ¬ p.ids.Nodup) ∧
    ((∃ r, solve p = .impossible r) ↔ p.ids.Nodup ∧ sat p.t (mandatory p) = false) ∧
    ((∃ bs, solve p = .solutions bs) ↔ p.ids.Nodup ∧ sat p.t (mandatory p) = true) := by
  by_cases nd : p.ids.Nodup
  · have equiv := (emptyIff p nd).trans (not_congr (possible p))
    cases h : leaders (options p) with
    | nil =>
      have no := equiv.mp h
      simp [solve,nd,h,no]
    | cons b bs =>
      have yes : sat p.t (mandatory p) = true := by
        apply Classical.byContradiction
        intro no
        have bad := equiv.mpr no
        simp [h] at bad
      simp [solve,nd,h,yes]
  · simp [solve,nd]

theorem solutions (p : Problem) (bs : List Bid) (h : solve p = .solutions bs) :
    p.ids.Nodup ∧ bs ≠ [] ∧
      (∀ d, d ∈ bs.map Bid.discarded ↔ Optimal p d) ∧
      ∀ b ∈ bs, b = quote p b.row ∧ b.row ∈ p.t.rows ∧
        ∀ j ∈ remain p.ids b.discarded, p.t.fits b.row j = true := by
  have nd := ((disposition p).2.2.mp ⟨_,h⟩).1
  have both : bs = leaders (options p) ∧ bs ≠ [] := by
    cases e : leaders (options p) <;> simp [solve,nd,e] at h ⊢ <;> grind
  refine ⟨nd,both.2,by rw [both.1]; exact allPlans p nd,?_⟩
  intro b mb
  rw [both.1] at mb
  obtain ⟨mem,eq,_,ok⟩ := sound p b ((ties _ _).mp mb).1
  exact ⟨eq,mem,ok⟩

theorem refusal (p : Problem) (r : Result) (h : solve p = .impossible r) :
    r = obstruction p ∧ (¬ ∃ d, works p d) ∧
    r.kept.Sublist (mandatory p) ∧ Minimal (sat p.t) r.kept ∧
    r.log.length = (mandatory p).length ∧
    Core20.volume r.log ≤ (mandatory p).length * ((mandatory p).length - 1) := by
  obtain ⟨nd,no⟩ := (disposition p).2.1.mp ⟨_,h⟩
  have fail : ¬ ∃ d, works p d := fun ok =>
    Bool.false_ne_true (no.symm.trans ((possible p).mp ok))
  have e := (emptyIff p nd).mpr fail
  have matchR : r = obstruction p := by simpa [solve,nd,e,eq_comm] using h
  rw [matchR]
  have distinct : (mandatory p).Nodup := List.filter_sublist.nodup nd
  obtain ⟨s,_,bad,_⟩ := deletion _ (downward p.t) _ distinct no
  exact ⟨rfl,fail,s,bad,(trials _ _ _).2.1,volumeBound _ _ _ distinct (fun _ x => x)⟩


-- Cost in the declared unit of a row/key test. Failure also materializes
-- one Boolean matrix per mandatory-key trial to certify the obstruction.
def matrixWork (p : Problem) (r : Result) :=
  ((trace p).map fun b => b.checks.length).sum +
    (r.log.map fun c => slots p.t c.checked).sum

theorem failureCost (p : Problem) (r : Result) (h : solve p = .impossible r) :
    let k := (mandatory p).length
    matrixWork p r = p.t.rows.length * (p.ids.length + Core20.volume r.log) ∧
    matrixWork p r ≤ p.t.rows.length * (p.ids.length + k * (k - 1)) := by
  have same := total p.t [] r
  simp only [footprint,shape,List.length_nil,Nat.mul_zero,Nat.zero_add] at same
  have e : matrixWork p r = p.t.rows.length * (p.ids.length + Core20.volume r.log) := by
    unfold matrixWork
    simp only [shape,(volume p).2.1,same,Nat.mul_add]
  exact ⟨e, by
    rw [e]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_refl _) (refusal _ _ h).2.2.2.2.2)⟩

-- Synthetic constraints: row 0 accepts 2 and 3 but not 1; row 1
-- accepts 1 but not 2 or 3. The two cores share key 1.
private def demo : Problem :=
  ⟨⟨[0,1],fun w j => if w = 0 then j != 1 else j == 1⟩,
   [1,2,3],fun _ => false,fun _ => 1⟩
private def pricedDemo : Problem :=
  {demo with fee := fun j => if j = 1 then 5 else 1}

-- Keep malformed input, obstruction and a successful empty exclusion distinct.
private def summary (p : Problem) : Option (Keys × List Keys) :=
  match solve p with
  | .malformed => none
  | .impossible r => some (r.kept,[])
  | .solutions bs => some ([],bs.map Bid.discarded)

theorem firstCoreFails :
    let q := sat demo.t
    let d := demo.ids
    (peel q d d).kept = [1,3] ∧
    q [1] = true ∧ q (remain d [3]) = false ∧
    q (remain d [1]) = true ∧ q (remain d [2,3]) = true ∧
    summary demo = some ([],[[1]]) ∧ summary pricedDemo = some ([],[[2,3]]) := by
  decide +kernel

theorem minimalNotMinimum :
    works demo [2,3] ∧
    (∀ z : Keys, z.Sublist [2,3] → works demo z → z = [2,3]) ∧
    works demo [1] ∧ ([1] : Keys).length < ([2,3] : Keys).length ∧
    ¬ Optimal demo [2,3] := by
  have a := (allPlans pricedDemo (by decide) [2,3]).mp (by decide +kernel)
  have b := (allPlans demo (by decide) [1]).mp (by decide +kernel)
  refine ⟨a.1,irredundant pricedDemo _ a,b.1,by decide,?_⟩
  intro bad
  have e := bad.2 _ b.1
  exact (by decide +kernel :
    ¬ (price demo [2,3] < price demo [1] ∨
      (price demo [2,3] = price demo [1] ∧
        ([2,3] : Keys).length ≤ ([1] : Keys).length))) e

theorem locks :
    summary {demo with lock := fun i => i == 1} = some ([],[[2,3]]) ∧
    summary {demo with lock := fun i => i != 3} = some ([1,2],[]) ∧
    summary {demo with t := {demo.t with rows := []}} = some ([],[]) ∧
    summary {demo with ids := [1,1,2]} = none ∧
    summary {demo with ids := [2,3]} = some ([],[[]]) := by decide +kernel

theorem even :
    let b : Problem := {demo with ids := [1,2]}
    let c : Problem := {b with t := {demo.t with rows := [0,1,0]}}
    summary b = some ([],[[1],[2]]) ∧ summary c = some ([],[[1],[2],[1]]) ∧
    summary {demo with fee := fun _ => 0} = some ([],[[1]]) := by decide +kernel

-- A non-hereditary solver can accept a set that still contains a core.
theorem necessity :
    let q : Solver := fun ids => !ids.isEmpty
    q (remain [1] []) = true ∧ ¬ Hits q [1] [] := by
  intro q
  refine ⟨rfl,?_⟩
  intro h
  have bad : Minimal q [] := by
    refine ⟨rfl,?_⟩
    rintro _ _ ⟨j,m,_⟩
    contradiction
  obtain ⟨j,_,hj⟩ := h [] (by simp) bad
  contradiction

end CoreRepair
