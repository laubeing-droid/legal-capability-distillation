import LinkedRedactionCheck

namespace AliasFence36
open LinkedRedactionCheck

-- Supplied independently. A position is local to a document, not to a language.
structure Source where
  people : List Entity
  marks : List Occ

def site (xs : List Occ) (d i : Nat) : Option Occ :=
  xs.find? fun o => decide (o.doc = d ∧ o.pos = i)

def anchored (s : Source) (w : World) : Bool :=
  decide (w.entities = s.people ∧ w.occs = s.marks) &&
  (allB (fun e => decide (findEntity s.people e.id = some e)) s.people &&
   allB (fun o => decide (site s.marks o.doc o.pos = some o)) s.marks)

theorem anchored_iff (s : Source) (w : World) :
    anchored s w = true ↔
      (w.entities = s.people ∧ w.occs = s.marks) ∧
      (∀ e ∈ s.people, findEntity s.people e.id = some e) ∧
      ∀ o ∈ s.marks, site s.marks o.doc o.pos = some o := by
  simp only [anchored, bool_and_true_iff, allB_true_iff, decide_eq_true_eq]

theorem one_site {s : Source} {w : World} (h : anchored s w = true)
    {a b : Occ} (ha : a ∈ s.marks) (hb : b ∈ s.marks)
    (d : a.doc = b.doc) (i : a.pos = b.pos) : a = b := by
  have k := ((anchored_iff s w).mp h).2.2
  have j := k a ha
  rw [d,i,k b hb] at j
  exact (Option.some.inj j).symm

-- Aliases and public numbers share a code space. The reverse lookup sees no
-- language or subject hint. Require an actual round trip on every chosen row.
def symbols (c : Cand) : List Nat := [c.fake, c.zhFake, c.enFake]

def undo (p : Plan) (n : Nat) : Option Cand :=
  p.choices.find? fun c => decide (n ∈ symbols c)

def rowOK (w : World) (p : Plan) (c : Cand) : Bool :=
  decide (c.ent ∈ w.entities.map Entity.id ∧ findCand p.choices c.ent = some c) &&
  allB (fun n => decide (n ∉ originalCodes w.entities ∧ undo p n = some c)) (symbols c)

def fault (w : World) (p : Plan) : Option Cand :=
  p.choices.find? fun c => !(rowOK w p c)

theorem fault_witness {w : World} {p : Plan} {c : Cand} (h : fault w p = some c) :
    c ∈ p.choices ∧ rowOK w p c = false := by
  unfold fault at h
  have k : (!rowOK w p c) = true := List.find?_some (p := fun x : Cand => !(rowOK w p x)) h
  exact ⟨List.mem_of_find?_eq_some h, bool_not_true k⟩

theorem fault_none (w : World) (p : Plan) :
    fault w p = none ↔ ∀ c ∈ p.choices, rowOK w p c = true := by
  unfold fault
  rw [List.find?_eq_none]
  constructor
  · intro h c hc
    cases e : rowOK w p c with
    | false => exact (h c hc (by simp [e])).elim
    | true => rfl
  · intro h c hc
    simp [h c hc]

def screen (s : Source) (w : World) (plans : List Plan) : List Plan :=
  (filterPlans w plans).filter fun p => anchored s w && decide (fault w p = none)

theorem old_complete {w : World} {p : Plan} {ps : List Plan}
    (m : p ∈ ps) (h : checkPlan w p = true) : p ∈ filterPlans w ps := by
  induction ps with
  | nil => cases m
  | cons q qs ih =>
    rcases List.mem_cons.mp m with eq | mt
    · subst q
      simp [filterPlans,h]
    · have k := ih mt
      cases e : checkPlan w q <;> simp [filterPlans,e,k]

theorem selected_iff (s : Source) (w : World) (ps : List Plan) (p : Plan) :
    p ∈ screen s w ps ↔
      (p ∈ ps ∧ checkPlan w p = true) ∧ anchored s w = true ∧ fault w p = none := by
  simp only [screen,List.mem_filter,bool_and_true_iff,decide_eq_true_eq]
  constructor
  · exact fun h => ⟨filterPlans_sound h.1,h.2⟩
  · exact fun h => ⟨old_complete h.1.1 h.1.2,h.2⟩

variable {s : Source} {w : World} {ps : List Plan} {p : Plan}

theorem row_cert (h : p ∈ screen s w ps) {c : Cand} (hc : c ∈ p.choices) :
    (c.ent ∈ w.entities.map Entity.id ∧ findCand p.choices c.ent = some c) ∧
    ∀ n ∈ symbols c, n ∉ originalCodes w.entities ∧ undo p n = some c := by
  have k := (fault_none w p).mp ((selected_iff s w ps p).mp h).2.2 c hc
  simpa only [rowOK,bool_and_true_iff,allB_true_iff,decide_eq_true_eq] using k

theorem one_choice (h : p ∈ screen s w ps) {a b : Cand}
    (ha : a ∈ p.choices) (hb : b ∈ p.choices) (eq : a.ent = b.ent) : a = b := by
  have k := (row_cert h ha).1.2
  rw [eq,(row_cert h hb).1.2] at k
  exact (Option.some.inj k).symm

theorem one_owner (h : p ∈ screen s w ps) {a b : Cand}
    (ha : a ∈ p.choices) (hb : b ∈ p.choices) {n : Nat}
    (xa : n ∈ symbols a) (xb : n ∈ symbols b) : a = b :=
  Option.some.inj (((row_cert h ha).2 n xa).2.symm.trans ((row_cert h hb).2 n xb).2)

theorem lookup_id {xs : List Cand} {i : Nat} {c : Cand}
    (h : findCand xs i = some c) : c.ent = i := by
  induction xs with
  | nil => simp [findCand] at h
  | cons a rest ih =>
    by_cases e : a.ent = i
    · have k : some a = some c := by simpa only [findCand,if_pos e] using h
      rw [← Option.some.inj k]
      exact e
    · exact ih (by simpa only [findCand,if_neg e] using h)

theorem surface_symbol (c : Cand) (l : Lang) : candSurface c l ∈ symbols c := by
  cases l <;> simp [symbols,candSurface]

def render (p : Plan) (o : Occ) : Option Nat :=
  (findCand p.choices o.ent).map fun c => candSurface c o.lang

theorem marked (h : p ∈ screen s w ps) {o : Occ} (ho : o ∈ s.marks) :
    ∃ e c, findEntity s.people o.ent = some e ∧ o.surface = entitySurface e o.lang ∧
      c ∈ w.cands ∧ c.ent = o.ent ∧ findCand p.choices o.ent = some c ∧
      render p o = some (candSurface c o.lang) ∧
      candSurface c o.lang ∉ originalCodes s.people ∧
      undo p (candSurface c o.lang) = some c := by
  obtain ⟨⟨_,old⟩,src,_⟩ := (selected_iff s w ps p).mp h
  obtain ⟨⟨pe,oc⟩,_,_⟩ := (anchored_iff s w).mp src
  have m : o ∈ w.occs := by rw [oc]; exact ho
  obtain ⟨e,c,fe,fc,surf,fresh⟩ := qualified_occ old m
  have mc := findCand_some_mem fc
  rw [pe] at fe fresh
  exact ⟨e,c,fe,surf,qualified_choice_from_table old mc,lookup_id fc,fc,
    by simp [render,fc],fresh,((row_cert h mc).2 _ (surface_symbol c o.lang)).2⟩

theorem restore_id (h : p ∈ screen s w ps) {o : Occ} (ho : o ∈ s.marks) :
    ((render p o).bind (undo p)).map Cand.ent = some o.ent := by
  obtain ⟨_,c,_,_,_,key,_,out,_,back⟩ := marked h ho
  rw [out]
  change (undo p (candSurface c o.lang)).map Cand.ent = some o.ent
  rw [back]
  exact congrArg some key

theorem marked_separate (h : p ∈ screen s w ps) {a b : Occ}
    (ha : a ∈ s.marks) (hb : b ∈ s.marks) (ne : a.ent ≠ b.ent) :
    render p a ≠ render p b := by
  intro eq
  have k := restore_id h ha
  rw [eq,restore_id h hb] at k
  exact ne (Option.some.inj k).symm

theorem marked_same (h : p ∈ screen s w ps) {a b : Occ}
    (ha : a ∈ s.marks) (hb : b ∈ s.marks) (eq : a.ent = b.ent) :
    ∃ c ∈ w.cands, render p a = some (candSurface c a.lang) ∧
      render p b = some (candSurface c b.lang) := by
  obtain ⟨_,c,_,_,mc,_,fc,ra,_,_⟩ := marked h ha
  obtain ⟨_,d,_,_,_,_,fd,rb,_,_⟩ := marked h hb
  rw [eq,fd] at fc
  have k := Option.some.inj fc
  subst d
  exact ⟨c,mc,ra,rb⟩

-- One fixed case, four marked positions, two documents, one payment link.
def az : Occ := ⟨1,1,1,.zh,10⟩
def ae : Occ := ⟨2,1,1,.en,11⟩
def bz : Occ := ⟨1,2,2,.zh,20⟩
def be : Occ := ⟨2,2,2,.en,21⟩
def dossier : Source :=
  ⟨[exEntity, ⟨2,20,21,birthB⟩], [az,ae,bz,be]⟩

def good : Cand := ⟨2,101,210,211⟩
def twin : Cand := ⟨2,101,200,201⟩
def mixed : Cand := ⟨2,101,210,200⟩
def otherA : Cand := ⟨1,102,220,221⟩
def file : World where
  entities := dossier.people
  occs := dossier.marks
  edges := [⟨7,1,2,1,2,3,500⟩]
  mustDistinct := [(1,2)]
  cands := [exCand,good,twin,mixed,otherA]
  allowedFakes := [100,101,102]
  workdays := []
  tests := []
  gapPairs := []

def usePair (b : Cand) : Plan := ⟨0,[exCand,b]⟩

theorem both_languages_collide :
    checkPlan file (usePair twin) = true ∧
    occFake (usePair twin) az ≠ occFake (usePair twin) bz ∧
    render (usePair twin) az = render (usePair twin) bz ∧
    render (usePair twin) ae = render (usePair twin) be ∧
    fault file (usePair twin) = some twin := by decide

theorem only_cross_language_collides :
    checkPlan file (usePair mixed) = true ∧
    render (usePair mixed) az ≠ render (usePair mixed) bz ∧
    render (usePair mixed) ae ≠ render (usePair mixed) be ∧
    render (usePair mixed) az = render (usePair mixed) be ∧
    fault file (usePair mixed) = some mixed := by decide

def leftFirst : Plan := ⟨0,[exCand,otherA,good]⟩
def rightFirst : Plan := ⟨0,[otherA,exCand,good]⟩

theorem order_used_to_choose :
    checkPlan file leftFirst = true ∧ checkPlan file rightFirst = true ∧
    render leftFirst az ≠ render rightFirst az ∧
    fault file leftFirst = some otherA ∧ fault file rightFirst = some exCand := by decide

def doubtful : Source := { dossier with marks := [az,{bz with pos := 1},ae,be] }
def overlap : World := { file with occs := doubtful.marks }
def omitted : World := { file with occs := [az,ae,bz] }

theorem bad_annotation :
    checkPlan overlap (usePair good) = true ∧ anchored doubtful overlap = false ∧
    checkPlan omitted (usePair good) = true ∧ anchored dossier omitted = false := by decide

theorem keep_only_unambiguous :
    screen dossier file [usePair twin,usePair good,usePair mixed,leftFirst,rightFirst] =
      [usePair good] ∧
    redactedEdges file (usePair good) = [⟨7,1,2,100,101,3,500⟩] ∧
    render (usePair good) az = some 200 ∧ render (usePair good) be = some 211 := by
  decide

end AliasFence36
