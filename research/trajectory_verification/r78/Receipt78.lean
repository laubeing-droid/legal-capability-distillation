import Init

namespace Receipt78

-- One frozen ledger snapshot. Different references can name the same event.
structure Key where
  issuer : Nat
  account : Nat
  space : Nat
  serial : Nat
  deriving DecidableEq

structure Flow where
  payer : Nat
  payee : Nat
  day : Nat
  unitCode : Nat
  amount : Nat
  deriving DecidableEq

structure Scope where
  target : Nat
  unitCode : Nat

structure Ledger where
  scope : Scope
  refs : List (Key × Nat)
  entries : List Flow
  required : List Nat

inductive Doc where
  | promise (v : Nat)
  | claim (v : Nat)
  | transfer (k : Key) (p : Flow)
  | receipt (k : Key) (p : Flow)
  | disputed
  deriving DecidableEq

abbrev Fact := Nat × Flow
abbrev Band := Int × Int

def value (s : Scope) (p : Flow) : Int :=
  if p.payee = s.target then (p.amount : Int) else -(p.amount : Int)

def applicable (s : Scope) (p : Flow) : Bool :=
  decide (p.amount > 0 ∧ p.unitCode = s.unitCode ∧ p.payer ≠ p.payee ∧
    (p.payee = s.target ∨ p.payer = s.target))

-- Ambiguous keys are rejected rather than resolved by an arbitrary first hit.
def point (a : Ledger) (k : Key) : Option Nat :=
  match a.refs.filter (fun r => decide (r.1 = k)) with
  | [(_,i)] => some i
  | _ => none

theorem uniqueKey {a : Ledger} {k : Key} {i : Nat} (h : point a k = some i) :
    ∀ j, (k,j) ∈ a.refs ↔ j = i := by
  unfold point at h
  split at h
  · rename_i t u e
    cases h
    intro j
    have mem : (k,j) ∈ a.refs ↔
        (k,j) ∈ a.refs.filter (fun r => decide (r.1 = k)) := by simp
    rw [mem,e]
    have key := (List.mem_filter.mp (show (t,i) ∈ a.refs.filter
      (fun r => decide (r.1 = k)) by rw [e]; simp)).2
    simp at key
    simp [key]
  · contradiction

def matchRef (a : Ledger) (k : Key) (p : Flow) : Option Fact :=
  match point a k with
  | none => none
  | some i =>
    if a.entries[i]? = some p ∧ applicable a.scope p then some (i,p) else none

def emit (a : Ledger) : Doc → Option Fact
  | .transfer k p => matchRef a k p
  | _ => none

def collapse : List Fact → List Fact
  | [] => []
  | x::xs => if x ∈ xs then collapse xs else x :: collapse xs

private theorem collapseExact (xs : List Fact) :
    (collapse xs).Nodup ∧ ∀ x, x ∈ collapse xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [collapse]
  | cons x xs ih =>
    simp only [collapse]
    split
    · rename_i hx
      refine ⟨ih.1,fun y => ?_⟩
      rw [ih.2,List.mem_cons]
      exact ⟨Or.inr,fun r => r.elim (fun e => e.symm ▸ hx) id⟩
    · rename_i hx
      simp [ih.1,ih.2,hx]

def paid (a : Ledger) (ds : List Doc) := collapse (ds.filterMap (emit a))

theorem supported (a : Ledger) (ds : List Doc) (i : Nat) (p : Flow) :
    (i,p) ∈ paid a ds ↔
    (∃ k, Doc.transfer k p ∈ ds ∧ point a k = some i) ∧
      a.entries[i]? = some p ∧ applicable a.scope p = true := by
  rw [paid,(collapseExact _).2,List.mem_filterMap]
  constructor
  · rintro ⟨d,hd,he⟩
    cases d with
    | transfer k f =>
      simp only [emit,matchRef] at he
      cases hp : point a k with
      | none => simp [hp] at he
      | some j =>
        simp only [hp] at he
        split at he
        · rename_i ok
          cases he
          exact ⟨⟨k,hd,hp⟩,ok⟩
        · contradiction
    | _ => contradiction
  · rintro ⟨⟨k,hd,hp⟩,ok⟩
    exact ⟨.transfer k p,hd,by simp [emit,matchRef,hp,ok]⟩

theorem onePerEvent (a : Ledger) (ds : List Doc) :
    ((paid a ds).map Prod.fst).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  have nd := List.nodup_iff_pairwise_ne.mp (collapseExact (ds.filterMap (emit a))).1
  apply List.Pairwise.imp_of_mem _ nd
  rintro ⟨i,p⟩ ⟨j,q⟩ h g ne eq
  change i = j at eq
  subst j
  have hp := ((supported a ds i p).mp h).2.1
  have hq := ((supported a ds i q).mp g).2.1
  exact ne (congrArg (Prod.mk i) (Option.some.inj (hp.symm.trans hq)))

def accepts (a : Ledger) (xs : List Fact) : Doc → Bool
  | .promise _ | .claim _ => true
  | .disputed => false
  | .transfer k p => (matchRef a k p).isSome
  | .receipt k p =>
    match matchRef a k p with
    | none => false
    | some f => decide (f ∈ xs)

def total (s : Scope) (xs : List Fact) := (xs.map (fun x => value s x.2)).sum

def audit (a : Ledger) (ds : List Doc) : Bool :=
  let xs := paid a ds
  let ids := xs.map Prod.fst
  !ids.isEmpty && ds.all (accepts a xs) &&
    a.required.all (fun i => decide (i ∈ ids)) && ids.all (fun i => decide (i ∈ a.required))

def known (a : Ledger) (ds : List Doc) : Option Band :=
  if audit a ds then
    let z := total a.scope (paid a ds)
    some (z,z)
  else none

theorem exactSupport {a : Ledger} {ds : List Doc} {b : Band}
    (h : known a ds = some b) :
    (∀ d ∈ ds, accepts a (paid a ds) d = true) ∧
    (∀ i, i ∈ (paid a ds).map Prod.fst ↔ i ∈ a.required) ∧
    b = (total a.scope (paid a ds),total a.scope (paid a ds)) := by
  unfold known at h
  split at h
  · rename_i t
    simp only [audit,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at t
    exact ⟨t.1.1.2,fun i => ⟨t.2 i,t.1.2 i⟩,(Option.some.inj h).symm⟩
  · contradiction

theorem receiptBacked {a : Ledger} {ds : List Doc} {b : Band}
    (h : known a ds = some b) {k : Key} {p : Flow} (hd : Doc.receipt k p ∈ ds) :
    ∃ i j, point a k = some i ∧ Doc.transfer j p ∈ ds ∧ point a j = some i := by
  have check := (exactSupport h).1 _ hd
  cases hpt : point a k with
  | none => simp [accepts,matchRef,hpt] at check
  | some i =>
    simp only [accepts,matchRef,hpt] at check
    by_cases ok : a.entries[i]? = some p ∧ applicable a.scope p = true
    · have m : (i,p) ∈ paid a ds := by simpa [ok] using check
      obtain ⟨j,hj,hji⟩ := ((supported _ _ _ _).mp m).1
      exact ⟨i,j,rfl,hj,hji⟩
    · simp [ok] at check

private theorem totalBySet (s : Scope) (xs ys : List Fact) (hx : xs.Nodup)
    (hy : ys.Nodup) (same : ∀ x, x ∈ xs ↔ x ∈ ys) :
    total s xs = total s ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact False.elim (List.not_mem_nil ((same y).mpr (by simp)))
  | cons x xs ih =>
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp ((same x).mp (by simp))
    simp only [List.nodup_cons,List.nodup_append,List.mem_cons] at hx hy
    have fresh : x ∉ l := fun e => hy.2.2 x e x (Or.inl rfl) rfl
    have rest : (l ++ r).Nodup := List.nodup_append.mpr
      ⟨hy.1,hy.2.1.2,fun a ha b hb => hy.2.2 a ha b (Or.inr hb)⟩
    have eq : ∀ z, z ∈ xs ↔ z ∈ l ++ r := by
      intro z
      by_cases e : z = x
      · subst z
        simp [hx.1,fresh,hy.2.1.1]
      · simpa [e] using same z
    have step := ih (l++r) hx.2 rest eq
    simp only [total,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at step ⊢
    omega

private theorem uniqueFields (a : Ledger) (xs ys : List Doc)
    (b c : Band) (h : known a xs = some b) (g : known a ys = some c)
    (x : Fact) (hx : x ∈ paid a xs) : x ∈ paid a ys := by
  obtain ⟨i,p⟩ := x
  have hi := ((exactSupport h).2.1 i).mp (List.mem_map.mpr ⟨_,hx,rfl⟩)
  obtain ⟨⟨j,q⟩,hq,eq⟩ := List.mem_map.mp (((exactSupport g).2.1 i).mpr hi)
  change j = i at eq
  subst j
  have hp := ((supported _ _ _ _).mp hx).2.1
  have hq' := ((supported _ _ _ _).mp hq).2.1
  rw [Option.some.inj (hp.symm.trans hq')]
  exact hq

-- Reordering, copying or changing references cannot alter an accepted net
-- within the same snapshot, provided both sides pass the evidence checks.
theorem conserved {a : Ledger} {xs ys : List Doc} {b c : Band}
    (h : known a xs = some b) (g : known a ys = some c) : b = c := by
  have t := totalBySet a.scope (paid a xs) (paid a ys) (collapseExact _).1
    (collapseExact _).1 (fun x => ⟨uniqueFields _ _ _ _ _ h g x,uniqueFields _ _ _ _ _ g h x⟩)
  rw [(exactSupport h).2.2,(exactSupport g).2.2,t]

-- Two verified transfer mentions, without bank references. Their span IDs
-- name evidence locations, not events. No other flows in this closed scope.
abbrev Span := Nat × Flow

def pairBand (s : Scope) (observed verified : List Span) : Option Band :=
  match observed with
  | [(i,p),(j,q)] =>
    if i ≠ j ∧ p = q ∧ applicable s p ∧ p.payee = s.target ∧
        (verified = [(i,p),(j,q)] ∨ verified = [(j,q),(i,p)]) then
      some ((p.amount : Int), 2 * (p.amount : Int))
    else none
  | _ => none

inductive Input where
  | documented (a : Ledger) (ds : List Doc)
  | unnumbered (s : Scope) (observed verified : List Span)

def conservNetFlow : Input → Option Band
  | .documented a ds => known a ds
  | .unnumbered s observed verified => pairBand s observed verified

-- Each verified mention points to one event, with no other events in scope.
-- Event names can coincide. Both mentions have the same positive value.
def possible (v z : Int) : Prop :=
  ∃ (i j : Nat) (events : List Nat), events.Nodup ∧
    (∀ x, x ∈ events ↔ x = i ∨ x = j) ∧ (events.map (fun _ => v)).sum = z

theorem pairWorlds (v z : Int) : possible v z ↔ z = v ∨ z = 2*v := by
  constructor
  · rintro ⟨i,j,ids,nd,sup,rfl⟩
    match ids with
    | [] => exact False.elim (List.not_mem_nil ((sup i).mpr (Or.inl rfl)))
    | [_] => left; simp
    | [_,_] => right; simp [Int.two_mul]
    | a::b::c::_ =>
      have ha := (sup a).mp (by simp)
      have hb := (sup b).mp (by simp)
      have hc := (sup c).mp (by simp)
      simp at nd
      grind
  · rintro (rfl|rfl)
    · exact ⟨0,0,[0],by simp⟩
    · exact ⟨0,1,[0,1],by simp [Int.two_mul]⟩

theorem pairHull {s : Scope} {observed verified : List Span} {b : Band}
    (ok : pairBand s observed verified = some b) :
    ∃ (i j : Nat) (p : Flow), observed = [(i,p),(j,p)] ∧ i ≠ j ∧
      ((i,p) ∈ verified ∧ (j,p) ∈ verified) ∧ applicable s p = true ∧ p.payee = s.target ∧
      possible p.amount b.1 ∧ possible p.amount b.2 ∧
      ∀ z, possible p.amount z → b.1 ≤ z ∧ z ≤ b.2 := by
  unfold pairBand at ok
  split at ok
  · rename_i i p j q
    split at ok
    · rename_i good
      obtain ⟨diff,rfl,app,incoming,ve⟩ := good
      cases ok
      refine ⟨i,j,p,?_,diff,?_,app,incoming,(pairWorlds _ _).mpr (Or.inl rfl),
        (pairWorlds _ _).mpr (Or.inr rfl),?_⟩
      · rfl
      · rcases ve with rfl|rfl <;> simp
      · intro z h
        have hz := (pairWorlds _ _).mp h
        dsimp
        omega
    · contradiction
  · contradiction

def checkThreshold (b : Band) (τ : Int) : Option Bool :=
  if b.1 > b.2 then none else
  if b.2 ≤ τ then some true else if τ < b.1 then some false else none

theorem crossing (l u τ : Int) (valid : l ≤ u) :
    (checkThreshold (l,u) τ = none ↔ l ≤ τ ∧ τ < u) ∧
    (checkThreshold (l,u) τ = none ↔ decide (l ≤ τ) ≠ decide (u ≤ τ)) ∧
    (∀ v, checkThreshold (l,u) τ = some v →
      ∀ z, l ≤ z → z ≤ u → decide (z ≤ τ) = v) := by
  simp only [checkThreshold,show ¬l > u by omega,if_false]
  by_cases h : u ≤ τ
  · simp [h,show l ≤ τ by omega,show ¬τ < u by omega]
    intros
    omega
  · by_cases g : τ < l
    · simp [h,g,show ¬l ≤ τ by omega]
      intros
      omega
    · simp [h,g,show l ≤ τ by omega,show τ < u by omega]

theorem exactSplit {s : Scope} {xs vs : List Span} {b : Band}
    (ok : pairBand s xs vs = some b) (τ : Int) :
    ∃ (i j : Nat) (p : Flow), xs = [(i,p),(j,p)] ∧
      (checkThreshold b τ = none ↔
        ∃ x y, possible p.amount x ∧ possible p.amount y ∧
          decide (x ≤ τ) ≠ decide (y ≤ τ)) := by
  obtain ⟨i,j,p,obs,_,_,_,_,lo,hi,all⟩ := pairHull ok
  refine ⟨i,j,p,obs,?_⟩
  have hc := crossing b.1 b.2 τ (all _ lo).2
  constructor
  · exact fun h => ⟨_,_,lo,hi,hc.2.1.mp h⟩
  · rintro ⟨x,y,hx,hy,ne⟩
    cases e : checkThreshold b τ with
    | none => rfl
    | some v =>
      have correct := hc.2.2 v e
      exact False.elim (ne ((correct x (all x hx).1 (all x hx).2).trans
        (correct y (all y hy).1 (all y hy).2).symm))

section Synthetic
private def s : Scope := ⟨7,1⟩
private def cash : Flow := ⟨8,7,1,1,100⟩
private def back : Flow := ⟨7,8,2,1,100⟩
private def k : Key := ⟨1,5,1,1⟩
private def k2 : Key := ⟨1,5,1,2⟩
private def alt : Key := ⟨1,5,1,3⟩
private def undo : Key := ⟨1,5,1,4⟩
private def other : Key := ⟨2,5,1,1⟩

private def book (req : List Nat) : Ledger :=
  ⟨s,[(k,0),(k2,1),(alt,0),(undo,2),(other,1)],[cash,cash,back],req⟩

private def slips : List Span := [(10,cash),(11,cash)]

theorem threeCases :
    conservNetFlow (.documented (book [0])
      [.promise 100,.transfer k cash,.receipt k cash]) = some (100,100) ∧
    conservNetFlow (.documented (book [0,1])
      [.transfer k cash,.transfer k2 cash]) = some (200,200) ∧
    conservNetFlow (.unnumbered s slips slips) = some (100,200) ∧
    checkThreshold (100,200) 100 = none ∧ checkThreshold (100,200) 150 = none ∧
    checkThreshold (100,200) 200 = some true ∧ checkThreshold (100,200) 250 = some true := by
  decide +kernel

theorem namespaceAndAliases :
    k.serial = other.serial ∧
    known (book [0,1]) [.transfer k cash,.transfer other cash] = some (200,200) ∧
    k.serial ≠ alt.serial ∧
    known (book [0]) [.transfer k cash,.transfer alt cash] = some (100,100) ∧
    known (book [0,2]) [.transfer k cash,.transfer undo back] = some (0,0) ∧
    known (book [0]) [.transfer k cash,.transfer k cash,.claim 300] = some (100,100) := by
  decide +kernel

theorem holds :
    known (book [0]) [.receipt k cash] = none ∧
    known (book []) [.promise 100,.claim 100] = none ∧
    known (book [0,1]) [.transfer k cash] = none ∧
    known (book [0]) [.transfer k cash,.receipt k2 cash] = none ∧
    known (book [0]) [.transfer k cash,.disputed] = none ∧
    known (book [0]) [.transfer k cash,.transfer k {cash with amount := 90}] = none ∧
    known {(book [0]) with refs := [(k,0),(k,1)]} [.transfer k cash] = none ∧
    pairBand s slips [] = none ∧ pairBand s [(10,cash),(10,cash)] slips = none := by
  decide +kernel
end Synthetic

end Receipt78
