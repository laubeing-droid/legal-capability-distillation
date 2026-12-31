import Read20

namespace Review20
open Dock20

theorem source (b : Book) (p : Port) (i n : Nat) (h : bindValue b p i = some n) :
    ∃ v, b.store i = some v ∧ qualifies b p i v ∧ v.value = n := by
  cases e : read b p i with
  | none => simp [bindValue,e] at h
  | some v =>
    simp only [bindValue,e,Option.bind_eq_bind,Option.bind_some] at h
    obtain ⟨s,q⟩ := (address b p i v).mp e
    split at h
    · exact ⟨v,s,q,Option.some.inj h⟩
    · contradiction

-- Fixed port, same permissions and same deterministic reader.
theorem exhausted (b : Book) (p : Port) (i target : Nat) (ids : List Nat)
    (complete : b.authorized ⊆ ids) :
    credit target (ids.map (bindValue b p)) (bindValue b p i) = 0 := by
  cases h : bindValue b p i with
  | none => simp [credit]
  | some n =>
    obtain ⟨v,_,q,_⟩ := source _ _ _ _ h
    have m := complete q.1
    have z : (ids.map (bindValue b p)).all Option.isNone ≠ true := by
      intro yes
      have no := List.all_eq_true.mp yes (some n) (List.mem_map.mpr ⟨i,m,h⟩)
      contradiction
    simp [credit,z]

open Read20

-- The schedule of simultaneously applicable branches and the complete
-- attachments are kept outside the drafting/reading functions.
structure Policy where
  goal : Target
  directory : List Anchor
  cases : List (List Nat)

def links (xs : List Line) (group : List Nat) :=
  (xs.filter fun z => decide (z.1.key ∈ group)).flatMap fun z => z.2.evidence.map Prod.snd

def coherent (ys : List Anchor) :=
  ys.all fun a => ys.all fun b =>
    decide (a.fact = b.fact → a.polarity = b.polarity)

def validate (s : Policy) (d : Draft) :=
  audit s.goal d && decide (d.directory = s.directory) &&
    s.goal.claims.all (fun c => s.cases.any fun g => decide (c.key ∈ g)) &&
    (match blind d.body with
      | none => false
      | some xs => s.cases.all fun g => coherent (links xs g))

theorem joint (s : Policy) (d : Draft) (ok : validate s d = true) :
    audit s.goal d = true ∧ d.directory = s.directory ∧
    (∀ c ∈ s.goal.claims, ∃ g ∈ s.cases, c.key ∈ g) ∧
    ∃ xs, d.body = printLines xs ∧ xs.map Prod.fst = s.goal.claims ∧
    ∀ g ∈ s.cases, ∀ a ∈ links xs g, ∀ b ∈ links xs g,
      a.fact = b.fact → a.polarity = b.polarity := by
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.any_eq_true] at ok
  obtain ⟨⟨⟨a,b⟩,c⟩,h⟩ := ok
  obtain ⟨_,xs,e,m,_⟩ := (Read20.exact _ _).mp a
  refine ⟨a,b,c,xs,e,m,?_⟩
  rw [e,parse] at h
  simpa only [coherent,List.all_eq_true,decide_eq_true_eq] using h

theorem active (s : Policy) (d : Draft) (ok : validate s d = true)
    (g : List Nat) (c : Claim) (mc : c ∈ s.goal.claims) (on : c.key ∈ g)
    (f : Nat × Bool) (need : f ∈ s.goal.required c.key) :
    ∃ xs a, ∃ i : Nat, blind d.body = some xs ∧ a ∈ links xs g ∧
      s.directory[i]? = some a ∧ a ∈ s.goal.admitted c.key ∧
      a.fact = f.1 ∧ a.polarity = f.2 := by
  obtain ⟨q,same,_⟩ := joint s d ok
  obtain ⟨xs,r,e,m,_,_,_,_,w⟩ := support _ _ q c mc
  obtain ⟨i,a,z,u,ref,p⟩ := w f need
  rw [same] at ref
  refine ⟨xs,a,i,(faithful _ _).mpr e,?_,ref,p,?_,?_⟩
  · exact List.mem_flatMap.mpr ⟨(c,r),List.mem_filter.mpr ⟨m,decide_eq_true on⟩,
      List.mem_map.mpr ⟨(i,a),z,rfl⟩⟩
  · rw [← u]
  · rw [← u]

theorem agreement (s : Policy) (d : Draft) (ok : validate s d = true)
    (g : List Nat) (mg : g ∈ s.cases)
    (c e : Claim) (mc : c ∈ s.goal.claims) (me : e ∈ s.goal.claims)
    (hc : c.key ∈ g) (he : e.key ∈ g) (k : Nat) (p q : Bool)
    (a : (k,p) ∈ s.goal.required c.key) (b : (k,q) ∈ s.goal.required e.key) :
    p = q := by
  obtain ⟨xs,x,_,r,u,_,_,i,j⟩ := active _ _ ok g c mc hc _ a
  obtain ⟨ys,y,_,t,v,_,_,m,n⟩ := active _ _ ok g e me he _ b
  obtain ⟨_,_,_,ws,h,_,w⟩ := joint _ _ ok
  have s1 : xs = ws := Option.some.inj (r.symm.trans ((faithful _ _).mpr h))
  have s2 : ys = ws := Option.some.inj (t.symm.trans ((faithful _ _).mpr h))
  subst xs ys
  exact j.symm.trans ((w _ mg x u y v (i.trans m.symm)).trans n)

theorem fork :
    let x : Anchor := ⟨10,7,true⟩
    let y : Anchor := ⟨11,7,false⟩
    let a : Claim := ⟨1,⟨1,2,(3,4),(5,6),.principal,.cny,7⟩,90,0,8⟩
    let b := {a with key := 2, amount := 10}
    let r : Reason := ⟨1,[],[(0,x)],4⟩
    let t : Target := ⟨[a,b],fun i => [(7,i == 1)],
      fun i => if i = 1 then [x] else [y],fun _ => [4],fun _ => [5]⟩
    let body := printLines [(a,r),(b,⟨2,[],[(1,y)],4⟩)]
    let d : Draft := ⟨body,[x,y]⟩
    audit t d = true ∧ validate ⟨t,[x,y],[[1,2]]⟩ d = false ∧
    validate ⟨t,[x,y],[[1],[2]]⟩ d = true ∧
    validate ⟨t,[x,y],[[1]]⟩ d = false ∧
    validate ⟨t,[x,y],[[1],[2]]⟩ {d with directory := [x,y,x]} = false := by decide +kernel

end Review20
