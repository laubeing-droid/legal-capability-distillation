import FieldGate

namespace FrozenOrders
open SeriesWatch RiskValue PolicyDiary FieldGate

-- These are identifiers supplied by the registry, not evidence of origin.
structure Stamp where
  origin : Nat
  sourceVersion : Nat
  catalogueVersion : Nat
  permitVersion : Nat
  deriving DecidableEq

-- Keep order, duplicates, prices and complete command payloads. No functions
-- occur in the manifest. Its equality is structural, not a digest comparison.
structure Manifest where
  stamp : Stamp
  ids : List Nat
  grant : List Nat
  up : List Nat
  prices : List (Nat × Nat × Nat)
  orders : List Label
  destination : Nat
  writable : List Nat
  last : Nat
  deriving DecidableEq

def freeze (v : Stamp) (c : Case) (a : Permit) : Manifest :=
  ⟨v, c.terms.ids, c.terms.grant, c.terms.up,
   (c.terms.grant ++ c.terms.up).map (fun k => (k,c.terms.fee k,c.terms.delay k)),
   c.terms.ids.map (fun i => .request i (c.command i)),
   a.destination, a.writable, a.last⟩

def pinned (m : Manifest) (v : Stamp) (c : Case) (a : Permit) : Bool :=
  decide (freeze v c a = m)

def replay (m : Manifest) (v : Stamp) (c : Case) (a : Permit) (fs : List Input) :=
  if pinned m v c a then fs.mapM (decode c a) else none

-- Prices outside the two rosters and commands outside ids are not compared.
def agreement (v : Stamp) (c : Case) (a : Permit) (w : Stamp) (b : Case) (g : Permit) :=
  v = w ∧ a = g ∧ c.terms.ids = b.terms.ids ∧ c.terms.grant = b.terms.grant ∧
  c.terms.up = b.terms.up ∧
  (∀ k ∈ c.terms.grant ++ c.terms.up,
    c.terms.fee k = b.terms.fee k ∧ c.terms.delay k = b.terms.delay k) ∧
  ∀ i ∈ c.terms.ids, c.command i = b.command i

theorem exactPin (v : Stamp) (c : Case) (a : Permit) (w : Stamp) (b : Case) (g : Permit) :
    pinned (freeze v c a) w b g = true ↔ agreement v c a w b g := by
  rw [pinned,decide_eq_true_eq,eq_comm (a := freeze w b g)]
  simp only [freeze,Manifest.mk.injEq]
  constructor
  · rintro ⟨ver,ids,grant,up,price,orders,dest,keys,time⟩
    have same : a = g := by cases a; cases g; simp_all
    rw [← grant,← up] at price
    rw [← ids] at orders
    refine ⟨ver,same,ids,grant,up,?_,?_⟩
    · intro k h
      exact Prod.mk.inj (Prod.mk.inj (List.map_inj_left.mp price k h)).2
    · intro i h
      exact (Label.request.inj (List.map_inj_left.mp orders i h)).2
  · rintro ⟨rfl,rfl,ids,grant,up,price,orders⟩
    refine ⟨rfl,ids,grant,up,?_,?_,rfl,rfl,rfl⟩
    · rw [← grant,← up]
      exact List.map_congr_left fun k h =>
        congrArg (Prod.mk k) (Prod.ext (price k h).1 (price k h).2)
    · rw [← ids]
      exact List.map_congr_left fun i h => congrArg (Label.request i) (orders i h)

variable {m : Manifest} {v w : Stamp} {c b : Case} {a g : Permit}

theorem bound (left : pinned m v c a = true) (right : pinned m w b g = true) :
    agreement v c a w b g := by
  rw [← of_decide_eq_true left] at right
  exact (exactPin v c a w b g).mp right

theorem sameDecoder (left : pinned m v c a = true) (right : pinned m w b g = true)
    (f : Input) : decode c a f = decode b g f := by
  obtain ⟨_,rfl,ids,grant,up,_,cmd⟩ := bound left right
  unfold decode
  rw [← ids,← grant,← up]
  split
  · split
    · split
      · split
        · rename_i h
          rw [cmd _ h]
        · rfl
      · rfl
    · rfl
  · rfl

theorem sameLog (left : pinned m v c a = true) (right : pinned m w b g = true)
    (fs : List Input) : fs.mapM (decode c a) = fs.mapM (decode b g) := by
  rw [funext (sameDecoder left right)]

theorem replayed (left : pinned m v c a = true) (w : Stamp) (b : Case) (g : Permit)
    (fs : List Input) (ls : List Label) :
    replay m w b g fs = some ls ↔
      agreement v c a w b g ∧ fs.mapM (decode c a) = some ls := by
  have eq : freeze v c a = m := of_decide_eq_true left
  by_cases h : pinned m w b g = true
  · simp only [replay,h,if_true,bound left h,true_and,sameLog left h]
  · have no := mt (exactPin v c a w b g).mpr (by rwa [eq])
    simp [replay,h,no]

-- A finite separating family for all inputs, not just traces in one sample.
-- Only two observation values are admissible. Time has one upper cut per
-- decoder. Probe both cuts rather than enumerating the interval.
def support (c : Case) (a : Permit) : List (Nat × Nat) :=
  c.terms.ids.map (fun i => (a.destination,i)) ++
    (a.writable.map (fun k => (k,0)) ++ a.writable.map (fun k => (k,1)))

def probe (t : Nat) (z : Nat × Nat) : Input := ⟨t,[(z.1,some z.2)],by simp,.stay⟩

def tests (c : Case) (a : Permit) := (support c a).map (probe a.last)

def conflict (c : Case) (a : Permit) (b : Case) (g : Permit) :=
  (tests c a ++ tests b g).find? fun f => decide (decode c a f ≠ decode b g f)

theorem count (c : Case) (a : Permit) :
    (tests c a).length = c.terms.ids.length + 2 * a.writable.length := by
  simp [tests,support,Nat.two_mul]

theorem covering (f : Input) (l : Label) (h : decode c a f = some l) :
    ∃ z ∈ support c a, f = probe f.time z := by
  unfold decode at h
  split at h
  · rename_i k u stay facts
    have eq : f = probe f.time (k,u) := by
      cases f
      simp only at stay facts
      simp [probe,stay,facts]
    refine ⟨(k,u),?_,eq⟩
    split at h
    · rename_i ok
      split at h
      · rename_i dest
        split at h
        · rename_i mem
          exact List.mem_append_left _ (List.mem_map.mpr ⟨u,mem,by simp [dest]⟩)
        · contradiction
      · split at h
        · rename_i bounds
          have two : u = 0 ∨ u = 1 := by omega
          apply List.mem_append_right
          rcases two with rfl|rfl
          · exact List.mem_append_left _ (List.mem_map.mpr ⟨k,ok.1,rfl⟩)
          · exact List.mem_append_right _ (List.mem_map.mpr ⟨k,ok.1,rfl⟩)
        · contradiction
    · contradiction
  · contradiction

theorem cutoff (c : Case) (a : Permit) (t : Nat) (z : Nat × Nat) :
    decode c a (probe t z) =
      if t ≤ a.last then decode c a (probe a.last z) else none := by
  by_cases h : t ≤ a.last <;> simp [probe,decode,h]

private theorem extend (sub : ∀ t ∈ tests c a, decode c a t = decode b g t)
    (f : Input) (l : Label) (ok : decode c a f = some l) : decode b g f = some l := by
  obtain ⟨z,mem,p⟩ := covering f l ok
  have early := (exactFrame c a f l ok).2.2.2.2
  have tip : decode c a (probe a.last z) = some l := by
    rw [p,cutoff,if_pos early] at ok
    exact ok
  rw [sub _ (List.mem_map.mpr ⟨z,mem,rfl⟩)] at tip
  have last : a.last ≤ g.last := (exactFrame b g _ _ tip).2.2.2.2
  rw [p,cutoff,if_pos (Nat.le_trans early last)]
  rw [cutoff,if_pos last] at tip
  exact tip

theorem complete (c : Case) (a : Permit) (b : Case) (g : Permit) :
    conflict c a b g = none ↔ ∀ f, decode c a f = decode b g f := by
  simp only [conflict,List.find?_eq_none,decide_eq_true_eq,ne_eq,Decidable.not_not]
  constructor
  · intro agree f
    have ca := extend (c := c) (a := a) (b := b) (g := g)
      (fun t m => agree t (List.mem_append_left _ m))
    have bg := extend (c := b) (a := g) (b := c) (g := a)
      (fun t m => (agree t (List.mem_append_right _ m)).symm)
    cases h : decode c a f with
    | some l => exact (ca f l h).symm
    | none =>
      cases k : decode b g f with
      | none => rfl
      | some l => exact h.symm.trans (bg f l k)
  · exact fun same f _ => same f

theorem differing (f : Input) (found : conflict c a b g = some f) :
    f ∈ tests c a ++ tests b g ∧ decode c a f ≠ decode b g f := by
  unfold conflict at found
  have test := List.find?_some found
  exact ⟨List.mem_of_find?_eq_some found,of_decide_eq_true test⟩

-- A pinned reader inherits neither an offer nor the ranking of routes.
-- On a safe query tree the allowed port operations and their posted
-- prices do transfer, since all actually charged keys belong to grant.
private theorem transfer {s t : LawfulTree.Terms}
    (ids : s.ids = t.ids) (grant : s.grant = t.grant) (up : s.up = t.up)
    {p : LawfulTree.Plan} {n : Nat} (ok : LawfulTree.Safe s n p) : LawfulTree.Safe t n p := by
  induction p generalizing n with
  | finish => cases n <;> simpa only [LawfulTree.Safe,ids] using ok
  | ask k y z iy iz =>
    cases n with
    | zero => contradiction
    | succ n =>
      have h : k ∈ s.grant ∧ k ∈ s.up ∧ LawfulTree.Safe s n y ∧ LawfulTree.Safe s n z := ok
      exact ⟨grant ▸ h.1,up ▸ h.2.1,iy h.2.2.1,iz h.2.2.2⟩

private theorem toll (f g : Nat → Nat) (xs : LawfulTree.Log)
    (same : ∀ z ∈ xs, f z.1 = g z.1) : LawfulTree.bill f xs = LawfulTree.bill g xs := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    rcases z with ⟨k,q⟩
    have kEq : f k = g k := same _ List.mem_cons_self
    simp only [LawfulTree.bill,kEq,ih (fun y h => same y (List.mem_cons_of_mem _ h))]

theorem samePath (left : pinned m v c a = true) (right : pinned m w b g = true)
    {n : Nat} {p : LawfulTree.Plan} (ok : LawfulTree.Safe c.terms n p)
    (e : Encoder) (x : Frontier17.World) :
    let r := LawfulTree.run x p
    LawfulTree.Safe b.terms n p ∧ LawfulTree.execute b.terms x p = some r ∧
    c.command r.1 = b.command r.1 ∧
    LawfulTree.bill c.terms.fee r.2 = LawfulTree.bill b.terms.fee r.2 ∧
    LawfulTree.bill c.terms.delay r.2 = LawfulTree.bill b.terms.delay r.2 ∧
    labels c r = labels b r ∧ entries c e r = entries b e r := by
  obtain ⟨_,_,ids,grant,up,price,cmd⟩ := bound left right
  have safe := transfer (t := b.terms) ids grant up ok
  obtain ⟨_,valid,_,access⟩ := LawfulTree.replay c.terms n p ok x
  have pay := fun z h => price _ (List.mem_append_left _ (access z h).1)
  exact ⟨safe,(LawfulTree.replay _ _ _ safe x).1,cmd _ valid,
    toll _ _ _ (fun z h => (pay z h).1),toll _ _ _ (fun z h => (pay z h).2),
    by simp only [labels,cmd _ valid],by simp only [entries,cmd _ valid]⟩

open ObserveValue

private def edition : Stamp := ⟨3,4,5,6⟩
private def config : Permit := ⟨9,[0,9],8⟩
private def amended : Case := {exampleCase with command := fun i =>
  if i = 1 then ([1],[(4,2,(7,[1]),[(8,[3])],none)]) else exampleCase.command i}

theorem collision :
    let c := exampleCase
    let m := freeze edition c config
    let f := probe 8 (9,1)
    (c.command 1).1 = (amended.command 1).1 ∧
    decode c config f ≠ decode amended config f ∧
    replay m edition c config [f] = some [.request 1 (c.command 1)] ∧
    replay m edition amended config [f] = none ∧
    (conflict c config amended config).map Input.facts = some [(9,some 1)] := by
  decide +kernel

theorem separate :
    let c := exampleCase
    let a := config
    let m := freeze edition c a
    let dear := {c with terms := {c.terms with fee := fun _ => 50}}
    let tight := {c with budget := 0}
    let closed := {a with writable := [0]}
    pinned m {edition with sourceVersion := 7} c a = false ∧
    pinned m edition dear a = false ∧ (conflict c a dear a).isSome = false ∧
    pinned (freeze edition c closed) edition amended closed = false ∧
    (conflict c closed amended closed).isSome = false ∧
    pinned m edition tight a = true ∧ informed ∈ offer c 1 ∧ informed ∉ offer tight 1 := by
  decide +kernel

theorem asymmetric :
    let a := config
    let g := {a with last := 9}
    let c := exampleCase
    (tests c a).all (fun f => decide (decode c a f = decode c g f)) = true ∧
    (conflict c a c g).map Input.time = some 9 := by
  decide +kernel

end FrozenOrders
