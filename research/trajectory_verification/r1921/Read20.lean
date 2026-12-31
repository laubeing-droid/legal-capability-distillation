import Dock20

namespace Read20

-- Controlled document grammar over typed tokens. Evidence keys point
-- into the actual attached directory, not directly into the manifest.
structure Claim where
  key : Nat
  port : Dock20.Port
  amount : Nat
  alternativeGroup : Nat
  day : Nat
  deriving DecidableEq

structure Anchor where
  source : Nat
  fact : Nat
  polarity : Bool
  deriving DecidableEq

structure Reason where
  owner : Nat
  cites : List Nat
  evidence : List (Nat × Anchor)
  holding : Nat
  deriving DecidableEq

inductive Token where
  | ask (c : Claim)
  | because (r : Reason)
  | stop
  deriving DecidableEq

abbrev Line := Claim × Reason
def printLines : List Line → List Token
  | [] => [.stop]
  | (c,r)::xs => .ask c :: .because r :: printLines xs

def blind : List Token → Option (List Line)
  | [.stop] => some []
  | .ask c :: .because r :: xs => (blind xs).map ((c,r) :: ·)
  | _ => none

theorem parse (xs : List Line) : blind (printLines xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a; simp [printLines,blind,ih]

theorem faithful (ts : List Token) (xs : List Line) :
    blind ts = some xs ↔ ts = printLines xs := by
  refine ⟨?_,fun h => h.symm ▸ parse xs⟩
  induction ts using blind.induct generalizing xs with
  | case1 => simp [blind]; rintro rfl; rfl
  | case2 c r ys ih =>
    simp only [blind,Option.map_eq_some_iff]
    rintro ⟨zs,h,rfl⟩
    rw [printLines,ih _ h]
  | case3 => simp [blind]

structure Target where
  claims : List Claim
  required : Nat → List (Nat × Bool)
  admitted : Nat → List Anchor
  law : Nat → List Nat
  discussion : Nat → List Nat

structure Draft where
  body : List Token
  directory : List Anchor

def grounded (t : Target) (d : Draft) (c : Claim) (r : Reason) :=
  r.owner == c.key && decide (r.holding ∈ t.law c.key) &&
  r.cites.all (fun a => decide (a ∈ t.discussion c.key)) &&
  r.evidence.all (fun z => decide (d.directory[z.1]? = some z.2 ∧ z.2 ∈ t.admitted c.key)) &&
  (t.required c.key).all fun f => r.evidence.any fun z => (z.2.fact,z.2.polarity) == f

def audit (t : Target) (d : Draft) :=
  match blind d.body with
  | none => false
  | some xs =>
    decide ((t.claims.map Claim.key).Nodup) && decide (xs.map Prod.fst = t.claims) &&
    xs.all fun z => grounded t d z.1 z.2

theorem exact (t : Target) (d : Draft) :
    audit t d = true ↔
    (t.claims.map Claim.key).Nodup ∧ ∃ xs, d.body = printLines xs ∧
      xs.map Prod.fst = t.claims ∧ ∀ z ∈ xs, grounded t d z.1 z.2 = true := by
  simp only [← faithful]
  cases e : blind d.body <;> simp [audit,e,List.all_eq_true,and_assoc]

theorem support (t : Target) (d : Draft) (ok : audit t d = true)
    (c : Claim) (m : c ∈ t.claims) :
    ∃ xs r, d.body = printLines xs ∧ (c,r) ∈ xs ∧ r.owner = c.key ∧
      r.holding ∈ t.law c.key ∧ (∀ a ∈ r.cites, a ∈ t.discussion c.key) ∧
      (∀ z ∈ r.evidence, d.directory[z.1]? = some z.2 ∧ z.2 ∈ t.admitted c.key) ∧
      ∀ f ∈ t.required c.key, ∃ i a, (i,a) ∈ r.evidence ∧
        (a.fact,a.polarity) = f ∧ d.directory[i]? = some a ∧ a ∈ t.admitted c.key := by
  obtain ⟨_,xs,p,e,w⟩ := (exact t d).mp ok
  rw [← e,List.mem_map] at m
  obtain ⟨⟨q,r⟩,h,rfl⟩ := m
  have g := w (q,r) h
  simp only [grounded,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq,
    List.any_eq_true] at g
  obtain ⟨⟨⟨⟨u,v⟩,a⟩,z⟩,b⟩ := g
  refine ⟨_,r,p,h,u,v,a,z,?_⟩
  intro f mf
  obtain ⟨⟨i,j⟩,hij,eq⟩ := b f mf
  exact ⟨i,j,hij,eq,z _ hij⟩

-- Every attempt uses its own directory. There is no reuse by paragraph ID.
def first (t : Target) (ds : List Draft) := ds.find? (audit t)

theorem finite (t : Target) (ds : List Draft) :
    (first t ds = none ↔ ∀ d ∈ ds, audit t d = false) ∧
    ∀ d, first t ds = some d → d ∈ ds ∧ audit t d = true := by
  constructor
  · simp [first,List.find?_eq_none]
  · exact fun _ h => ⟨List.mem_of_find?_eq_some h,List.find?_some h⟩

private def a : Anchor := ⟨40,1,true⟩
private def b : Anchor := ⟨41,2,true⟩
private def c : Claim := ⟨3,⟨0,1,(1,2),(3,4),.principal,.cny,9⟩,100,1,8⟩
private def r : Reason := ⟨3,[12],[(0,a),(1,b)],11⟩
private def spec : Target := ⟨[c],fun _ => [(1,true),(2,true)],fun _ => [a,b],
  fun _ => [11],fun _ => [12]⟩
private def paper (q : Claim) (s : Reason) (dir : List Anchor) : Draft :=
  ⟨printLines [(q,s)],dir⟩

theorem stale :
    let good := paper c r [a,b]
    let edit := paper c r [b,a]
    good.body = edit.body ∧ audit spec good = true ∧ audit spec edit = false ∧
    audit spec (paper c {r with evidence := [(1,a),(0,b)]} [b,a]) = true ∧
    audit spec (paper c {r with evidence := [(0,a)]} [a,b]) = false ∧
    audit spec (paper c {r with holding := 12} [a,b]) = false ∧
    audit spec (paper {c with alternativeGroup := 0} r [a,b]) = false ∧
    audit spec (paper c {r with evidence := [(0,a),(1,{b with polarity := false})]}
      [a,{b with polarity := false}]) = false := by decide +kernel

-- Both a writer and a second, deterministic decoder can reverse the
-- same flag. Agreement of the pair cannot certify the printed meaning.
private def flip (n : Nat) := if n = 1 then 0 else 1

theorem blindSpot :
    let w := {c with alternativeGroup := flip c.alternativeGroup}
    let wrong := paper w r [a,b]
    ((blind wrong.body).map fun xs =>
      xs.map fun z => {z.1 with alternativeGroup := flip z.1.alternativeGroup}) =
        some spec.claims ∧ audit spec wrong = false := by decide +kernel

end Read20
