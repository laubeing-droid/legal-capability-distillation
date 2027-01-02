import EpochSix
import RuleDelta
namespace EventReplay
open EpochSix HornTickets RuleDelta

structure Item where
  info : Event
  claim : Nat
  positive : Bool

def earlier (u v : Item) :=
  u.info.occ.1 ≤ v.info.occ.1 ∧ u.info.occ.2 ≤ v.info.occ.2 ∧ u.info.occ ≠ v.info.occ

def ordered (xs : List Item) := xs.Pairwise (fun u v => ¬ earlier v u)
def score (u : Item) := u.info.occ.1 + u.info.occ.2
def beforeEq (u v : Item) := decide (score u ≤ score v)
def sort (xs : List Item) := xs.mergeSort beforeEq

theorem respects (xs : List Item) : (sort xs).Perm xs ∧ ordered (sort xs) := by
  have trans : ∀ a b c, beforeEq a b → beforeEq b c → beforeEq a c := by simp [beforeEq]; omega
  have total : ∀ a b, (beforeEq a b || beforeEq b a) = true := by simp [beforeEq]; omega
  refine ⟨List.mergeSort_perm _ _,(List.pairwise_mergeSort trans total xs).imp ?_⟩
  intro u v h l
  have w := of_decide_eq_true h
  unfold score at w
  obtain ⟨a,b,c⟩ := l
  exact c (Prod.ext (by omega) (by omega))

variable {S : Type} (step : S → Item → S)

def independent (xs : List Item) :=
  ∀ x ∈ xs, ∀ y ∈ xs, ¬earlier x y → ¬earlier y x →
    ∀ s, step (step s x) y = step (step s y) x

theorem slide (x : Item) (us : List Item) (s : S)
    (ok : ∀ y ∈ us, ∀ v, step (step v x) y = step (step v y) x) :
    us.foldl step (step s x) = step (us.foldl step s) x := by
  induction us generalizing s with
  | nil => rfl
  | cons a us ih =>
    rw [List.foldl_cons,List.foldl_cons,ok a List.mem_cons_self]
    exact ih _ (fun y m => ok y (List.mem_cons_of_mem _ m))

theorem confluence (xs ys : List Item) (s : S) (perm : xs.Perm ys)
    (xok : ordered xs) (yok : ordered ys) (c : independent step xs) :
    xs.foldl step s = ys.foldl step s := by
  induction xs generalizing ys s with
  | nil => cases perm.symm.eq_nil; rfl
  | cons x xs ih =>
    obtain ⟨us,vs,rfl⟩ := List.append_of_mem (perm.mem_iff.mp List.mem_cons_self)
    have tail : xs.Perm (us ++ vs) := (perm.trans List.perm_middle).cons_inv
    obtain ⟨left,right,pairs⟩ := List.pairwise_append.mp yok
    obtain ⟨_,vv⟩ := List.pairwise_cons.mp right
    obtain ⟨head,xx⟩ := List.pairwise_cons.mp xok
    have after : ordered (us ++ vs) := List.pairwise_append.mpr
      ⟨left,vv,fun y m z k => pairs y m z (List.mem_cons_of_mem _ k)⟩
    have comm (y : Item) (m : y ∈ us) :
        ∀ v, step (step v x) y = step (step v y) x := by
      have k := tail.mem_iff.mpr (List.mem_append_left vs m)
      exact c x List.mem_cons_self y (List.mem_cons_of_mem _ k)
        (pairs y m x List.mem_cons_self) (head y k)
    have rest : independent step xs := fun y m z k =>
      c y (List.mem_cons_of_mem _ m) z (List.mem_cons_of_mem _ k)
    rw [List.foldl_cons,ih _ _ tail xx after rest,List.foldl_append,
      List.foldl_append,List.foldl_cons,slide step _ _ _ comm]

-- A legal act takes effect in the factual reconstruction. The evidence
-- branch additionally respects the recipient's knowledge cut.
def filed (q : Query) (u : Item) :=
  let r := u.info
  decide (r.matter = q.matter ∧ r.occ.1 ≤ q.occ.1 ∧ r.occ.2 ≤ q.occ.2 ∧ r.entered ≤ q.asOf) &&
    match r.withdrawn with
    | none => true
    | some t => decide (q.asOf < t)

def seen (q : Query) (u : Item) := filed q u && decide (u.info.learned ≤ q.acq u.info.actor)
abbrev Evidence := Nat → Bool → Bool

def support (q : Query) (xs : List Item) : Evidence := fun i sign =>
  xs.any fun u => seen q u && decide (u.claim = i ∧ u.positive = sign)

theorem supportOrder (q : Query) (xs ys : List Item) (p : xs.Perm ys) :
    support q xs = support q ys := by
  funext i sign
  apply Bool.eq_iff_iff.mpr
  simp only [support,List.any_eq_true,p.mem_iff]

theorem delay (q : Query) (xs ys : List Item)
    (late : ∀ u ∈ ys, q.acq u.info.actor < u.info.learned ∨ q.asOf < u.info.entered) :
    support q (xs ++ ys) = support q xs := by
  funext i sign
  have unseen (u : Item) (m : u ∈ ys) : seen q u = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    simp only [seen,filed,Bool.and_eq_true,decide_eq_true_eq] at h
    have := late u m
    omega
  simp [support,List.any_append]
  grind

variable {n : Nat}

abbrev Build (S : Type) (n : Nat) := Query → S → Evidence → Book n

structure Docket (S : Type) (n : Nat) where
  initial : S
  acts : List Item
  evidence : List Item
  law : Build S n

def compile (d : Docket S n) (q : Query) : Book n :=
  d.law q ((sort (d.acts.filter (filed q))).foldl step d.initial) (support q d.evidence)

theorem history (d : Docket S n) (q : Query) (events docs : List Item)
    (p : events.Perm (d.acts.filter (filed q))) (r : docs.Perm d.evidence)
    (seq : ordered events) (comm : independent step events) :
    compile step d q = d.law q (events.foldl step d.initial) (support q docs) := by
  obtain ⟨a,b⟩ := respects (d.acts.filter (filed q))
  rw [compile,confluence step _ _ _ (p.trans a.symm) seq b comm,supportOrder q docs _ r]

def refresh (old new : Docket S n) (q₀ q : Query) :=
  let a := compile step old q₀
  let b := compile step new q
  run (residual a b (run a.rules))

theorem rebuild (old new : Docket S n) (q₀ q : Query) (events docs : List Item)
    (p : events.Perm (new.acts.filter (filed q))) (r : docs.Perm new.evidence)
    (seq : ordered events) (comm : independent step events) :
    refresh step old new q₀ q =
      run (new.law q (events.foldl step new.initial) (support q docs)).rules := by
  unfold refresh
  rw [fromOld,history step new q events docs p r seq comm]

theorem noBackfill (d : Docket S n) (q : Query) (xs : List Item)
    (late : ∀ u ∈ xs, q.acq u.info.actor < u.info.learned ∨ q.asOf < u.info.entered) :
    refresh step d {d with evidence := d.evidence ++ xs} q q =
      run (compile step d q).rules := by
  unfold refresh
  rw [fromOld]
  simp only [compile,delay q _ _ late]

def lawChange (d : Docket S n) (eff : Time) (authorized : Query → Bool)
    (new : Build S n) : Docket S n :=
  {d with law := fun q => if authorized q && decide (eff.1 ≤ q.occ.1 ∧ eff.2 ≤ q.occ.2)
    then new q else d.law q}

theorem excluded (d : Docket S n) (eff : Time) (authorized : Query → Bool)
    (new : Build S n) (q : Query)
    (off : authorized q = false ∨ q.occ.1 < eff.1 ∨ q.occ.2 < eff.2) :
    compile step (lawChange d eff authorized new) q = compile step d q := by
  have h : ¬ (authorized q = true ∧ eff.1 ≤ q.occ.1 ∧ eff.2 ≤ q.occ.2) := by grind
  simp [compile,lawChange,h]

-- Unordered writes need not define a unique amount.
def left : Item := ⟨⟨0,0,(1,0),0,0,none,[]⟩,3,true⟩
def right : Item := ⟨⟨0,0,(0,1),0,0,none,[]⟩,5,true⟩
def write (_ : Nat) (u : Item) := u.claim

theorem fork :
    ordered [left,right] ∧ ordered [right,left] ∧
      [left,right].foldl write 0 ≠ [right,left].foldl write 0 := by
  simp [ordered,earlier,left,right,write]

variable (vault : Vault) (readout : Query → (Fin n → Bool) → Bytes)

def page (d : Docket S n) : Snapshot :=
  ⟨vault,fun q => readout q (run (compile step d q).rules)⟩

def update (old new : Docket S n) : Snapshot :=
  ⟨vault,fun q => readout q (refresh step old new q q)⟩

theorem edition (old new : Docket S n) :
    update step vault readout old new = page step vault readout new := by
  simp [update,page,refresh,fromOld]

theorem finalRoute (old new : Docket S n) (q : Query) (out : Bytes)
    (locked : vault q.matter q.proc q.route = some out) :
    EpochSix.eval (update step vault readout old new) q = out := by
  simp [EpochSix.eval,lock,update,locked]

theorem identify (old new : Docket S n) (q : Query)
    (diff : EpochSix.eval (update step vault readout old new) q ≠
      EpochSix.eval (page step vault readout old) q) :
    let a := compile step old q
    let b := compile step new q
    vault q.matter q.proc q.route = none ∧
      ∃ i ∈ queue a b, run a.rules i ≠ run b.rules i := by
  rw [edition] at diff
  cases e : vault q.matter q.proc q.route with
  | some x => simp [EpochSix.eval,page,lock,e] at diff
  | none =>
    refine ⟨rfl,?_⟩
    apply Classical.byContradiction
    intro missed
    have eq : run (compile step old q).rules = run (compile step new q).rules := by
      funext i
      exact Classical.byContradiction fun h => missed ⟨i,lostOrGained _ _ _ h,h⟩
    simp [EpochSix.eval,lock,page,e,eq] at diff

end EventReplay
