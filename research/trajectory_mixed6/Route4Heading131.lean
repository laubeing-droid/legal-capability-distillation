import Std
import SiblingScan

namespace Route4Heading131

structure DocKey where
  doc : Nat
  version : Nat
  deriving DecidableEq, Repr

structure Heading where
  doc : DocKey
  depth : Nat
  number : Nat
  path : List Nat
  position : Nat
  serial : Nat
  deriving DecidableEq, Repr

inductive RefKind where
  | thisArticle | previousArticle | previousParagraph | previousItem | summary
  deriving DecidableEq, Repr

def grouping (crossChapter : Bool) (h : Heading) : SiblingScan.Key :=
  (h.doc.doc,h.doc.version,if crossChapter then [] else h.path.dropLast,h.depth)

def projected (crossChapter : Bool) (rows : List Heading) : SiblingScan.Table :=
  rows.map (fun h => (grouping crossChapter h,h.serial))

def candidates (crossChapter : Bool) (k : SiblingScan.Key) (rows : List Heading) : List Heading :=
  rows.filter (fun h => grouping crossChapter h == k)

theorem grouping_docs (c : Bool) (a b : Heading) (h : grouping c a = grouping c b) :
    a.doc = b.doc ∧ a.depth = b.depth := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun k : SiblingScan.Key => k.2.1) h
  have h3 := congrArg (fun k : SiblingScan.Key => k.2.2.2) h
  cases ha : a.doc
  cases hb : b.doc
  simp [grouping,ha,hb] at h1 h2 h3 ⊢
  exact ⟨⟨h1,h2⟩,h3⟩

theorem grouping_parent (a b : Heading) (h : grouping false a = grouping false b) :
    a.path.dropLast = b.path.dropLast := by
  exact congrArg (fun k : SiblingScan.Key => k.2.2.1) h

theorem projected_labels (c : Bool) (k : SiblingScan.Key) (rows : List Heading) :
    SiblingScan.labelsOf k (projected c rows) = (candidates c k rows).map Heading.serial := by
  induction rows with
  | nil => rfl
  | cons a as ih =>
    unfold projected candidates at ih
    by_cases h : grouping c a = k <;>
      simp [projected,candidates,SiblingScan.labelsOf,h,ih]

def previous (c : Bool) (current : Heading) (rows : List Heading) : Option Heading := do
  let ip ← SiblingScan.query (some (grouping c current)) current.serial (projected c rows)
  let r ← (candidates c (grouping c current) rows)[ip.1]?
  if r.serial = ip.2 then some r else none

-- A semantic predecessor: the current marker occurs uniquely, immediately
-- after the target in the appropriately scoped projection of the original stream.
def PriorSpec (c : Bool) (current : Heading) (rows : List Heading) (target : Heading) : Prop :=
  ∃ a b : List Nat,
    (candidates c (grouping c current) rows).map Heading.serial =
      a ++ [target.serial,current.serial] ++ b ∧
    current.serial ∉ a ∧ current.serial ∉ b ∧ target.serial ≠ current.serial ∧
    (candidates c (grouping c current) rows)[a.length]? = some target

theorem previous_exact (c : Bool) (current : Heading) (rows : List Heading) (target : Heading) :
    previous c current rows = some target ↔ PriorSpec c current rows target := by
  unfold previous PriorSpec
  cases hq : SiblingScan.query (some (grouping c current)) current.serial (projected c rows) with
  | none =>
    constructor
    · simp
    · rintro ⟨a,b,hs,h1,h2,h3,idx⟩
      have h := (SiblingScan.query_some_iff (grouping c current) current.serial (projected c rows)
        a.length target.serial).mpr ⟨a,b,by rw [projected_labels]; exact hs,rfl,h1,h2,h3⟩
      simp [hq] at h
  | some ip =>
    rcases ip with ⟨i,p⟩
    have old := (SiblingScan.query_some_iff (grouping c current) current.serial (projected c rows) i p).mp hq
    obtain ⟨a,b,hs,hi,h1,h2,h3⟩ := old
    rw [projected_labels] at hs
    constructor
    · intro h
      change (do let r ← (candidates c (grouping c current) rows)[i]?; if r.serial = p then some r else none) = some target at h
      cases he : (candidates c (grouping c current) rows)[i]? with
      | none => simp [he] at h
      | some e =>
        rw [he] at h
        change (if e.serial = p then some e else none) = some target at h
        split at h
        · rename_i eq
          cases h
          exact ⟨a,b,by simpa [eq] using hs,h1,h2,by simpa [eq] using h3,by simpa [hi] using he⟩
        · contradiction
    · rintro ⟨aa,bb,hs',h1',h2',h3',idx⟩
      have q' := (SiblingScan.query_some_iff (grouping c current) current.serial (projected c rows)
        aa.length target.serial).mpr ⟨aa,bb,by rw [projected_labels]; exact hs',rfl,h1',h2',h3'⟩
      rw [hq] at q'
      cases q'
      simp [idx]

theorem previous_scope (c : Bool) (current : Heading) (rows : List Heading) (target : Heading)
    (h : previous c current rows = some target) :
    target ∈ rows ∧ target.doc = current.doc ∧ target.depth = current.depth ∧
    (c = false → target.path.dropLast = current.path.dropLast) := by
  obtain ⟨a,b,_,_,_,_,idx⟩ := (previous_exact c current rows target).mp h
  have mem := List.mem_of_getElem? idx
  have m : target ∈ rows ∧ grouping c target = grouping c current := by simpa [candidates] using mem
  obtain ⟨d,dep⟩ := grouping_docs c target current m.2
  exact ⟨m.1,d,dep,fun f => grouping_parent target current (f ▸ m.2)⟩

def activeAt (stack : List Heading) (depth : Nat) : Option Heading :=
  match stack.filter (fun h => h.depth == depth) with
  | [h] => some h
  | _ => none

theorem active_exact (stack : List Heading) (d : Nat) (h : Heading) :
    activeAt stack d = some h ↔ stack.filter (fun x => x.depth == d) = [h] := by
  unfold activeAt
  split <;> simp_all

def resolve (rows stack : List Heading) : RefKind → Option Heading
  | .thisArticle => activeAt stack 2
  | .previousArticle => (activeAt stack 2).bind (fun h => previous true h rows)
  | .previousParagraph => (activeAt stack 3).bind (fun h => previous false h rows)
  | .previousItem => (activeAt stack 4).bind (fun h => previous false h rows)
  | .summary => none

theorem reference_binding (rows stack : List Heading) (k : RefKind) (target : Heading) :
    resolve rows stack k = some target ↔
    match k with
    | .thisArticle => stack.filter (fun x => x.depth == 2) = [target]
    | .previousArticle => ∃ current, stack.filter (fun x => x.depth == 2) = [current] ∧ PriorSpec true current rows target
    | .previousParagraph => ∃ current, stack.filter (fun x => x.depth == 3) = [current] ∧ PriorSpec false current rows target
    | .previousItem => ∃ current, stack.filter (fun x => x.depth == 4) = [current] ∧ PriorSpec false current rows target
    | .summary => False := by
  cases k <;> simp [resolve,active_exact,previous_exact,Option.bind_eq_some_iff]

theorem summary_always_review (rows stack : List Heading) : resolve rows stack .summary = none := rfl

theorem previous_article_scope (rows stack : List Heading) (t : Heading)
    (h : resolve rows stack .previousArticle = some t) :
    ∃ current ∈ stack, current.depth = 2 ∧ t.doc = current.doc ∧ t.depth = 2 ∧ t ∈ rows := by
  obtain ⟨current,hc,ht⟩ := (reference_binding rows stack .previousArticle t).mp h
  have m : current ∈ stack ∧ current.depth = 2 := by
    have a : current ∈ stack.filter (fun x => x.depth == 2) := by rw [hc]; simp
    simpa using a
  have a := previous_scope true current rows t ((previous_exact true current rows t).mpr ht)
  exact ⟨current,m.1,m.2,a.2.1,a.2.2.1.trans m.2,a.1⟩

theorem paragraph_parent_scope (rows stack : List Heading) (t : Heading)
    (h : resolve rows stack .previousParagraph = some t) :
    ∃ current ∈ stack, current.depth = 3 ∧ t.doc = current.doc ∧
      t.depth = 3 ∧ t.path.dropLast = current.path.dropLast ∧ t ∈ rows := by
  obtain ⟨current,hc,ht⟩ := (reference_binding rows stack .previousParagraph t).mp h
  have m : current ∈ stack ∧ current.depth = 3 := by
    have a : current ∈ stack.filter (fun x => x.depth == 3) := by rw [hc]; simp
    simpa using a
  have a := previous_scope false current rows t ((previous_exact false current rows t).mpr ht)
  exact ⟨current,m.1,m.2,a.2.1,a.2.2.1.trans m.2,a.2.2.2 rfl,a.1⟩

theorem item_parent_scope (rows stack : List Heading) (t : Heading)
    (h : resolve rows stack .previousItem = some t) :
    ∃ current ∈ stack, current.depth = 4 ∧ t.doc = current.doc ∧
      t.depth = 4 ∧ t.path.dropLast = current.path.dropLast ∧ t ∈ rows := by
  obtain ⟨current,hc,ht⟩ := (reference_binding rows stack .previousItem t).mp h
  have m : current ∈ stack ∧ current.depth = 4 := by
    have a : current ∈ stack.filter (fun x => x.depth == 4) := by rw [hc]; simp
    simpa using a
  have a := previous_scope false current rows t ((previous_exact false current rows t).mpr ht)
  exact ⟨current,m.1,m.2,a.2.1,a.2.2.1.trans m.2,a.2.2.2 rfl,a.1⟩

structure Context where
  doc : DocKey
  extent : Nat
  last : Option Nat
  stack : List Heading
  history : List Heading -- newest first, only current document
  deriving DecidableEq, Repr

structure Body where
  heading : Heading
  stop : Nat
  extent : Nat
  deriving DecidableEq, Repr

structure RefRecord where
  doc : DocKey
  position : Nat
  kind : RefKind
  context : List Heading
  target : Option Heading
  deriving DecidableEq, Repr

structure State where
  active : Option Context
  opened : List DocKey
  rows : List Heading -- oldest first
  bodies : List Body
  references : List RefRecord
  deriving DecidableEq, Repr

def initial : State := ⟨none,[],[],[],[]⟩

inductive Token where
  | openDoc (doc : DocKey) (extent : Nat)
  | heading (depth number position : Nat)
  | reference (kind : RefKind) (position : Nat)
  | endDoc
  deriving DecidableEq, Repr

-- Independent semantic openness: for a heading in the reverse source order,
-- every newer heading must be deeper; a same/higher title closes it.
def Live (h : Heading) : List Heading → Prop
  | [] => False
  | n::ns => h = n ∨ (h.depth < n.depth ∧ Live h ns)

def liveInvariant (c : Context) : Prop :=
  ∀ h, h ∈ c.stack ↔ Live h c.history

def orderedStack (c : Context) : Prop :=
  c.stack.Pairwise (fun a b => a.depth < b.depth)

def positional (c : Context) : Prop :=
  ∀ h ∈ c.stack, h.doc = c.doc ∧ h.position < c.extent ∧
    ∃ l, c.last = some l ∧ h.position ≤ l

def ctxInv (c : Context) : Prop := liveInvariant c ∧ orderedStack c ∧ positional c

def goodPosition (c : Context) (p : Nat) : Prop :=
  p < c.extent ∧ (match c.last with | none => True | some prev => prev < p)
instance (c : Context) (p : Nat) : Decidable (goodPosition c p) := by unfold goodPosition; cases c.last <;> infer_instance

def parents (c : Context) (depth : Nat) : List Heading :=
  c.stack.filter (fun h => decide (h.depth < depth))

def newHeading (s : State) (c : Context) (depth number pos : Nat) : Heading :=
  ⟨c.doc,depth,number,(parents c depth).map Heading.number ++ [number],pos,s.rows.length⟩

def canHead (s : State) (c : Context) (depth number pos : Nat) : Prop :=
  1 ≤ depth ∧ depth ≤ 4 ∧ 0 < number ∧
  (parents c depth).length + 1 = depth ∧ goodPosition c pos ∧
  ¬ ∃ h ∈ s.rows, h.doc = c.doc ∧ h.path = (newHeading s c depth number pos).path
instance (s : State) (c : Context) (depth number pos : Nat) : Decidable (canHead s c depth number pos) := by
  unfold canHead; infer_instance

def closedAt (c : Context) (depth pos : Nat) : List Body :=
  (c.stack.filter (fun h => decide (depth ≤ h.depth))).map (fun h => ⟨h,pos,c.extent⟩)

def nextContext (c : Context) (h : Heading) : Context :=
  {c with last := some h.position, stack := parents c h.depth ++ [h], history := h::c.history}

def openState (s : State) (doc : DocKey) (extent : Nat) : State :=
  {s with active := some ⟨doc,extent,none,[],[]⟩, opened := doc::s.opened}

def headState (s : State) (c : Context) (depth number pos : Nat) : State :=
  let h := newHeading s c depth number pos
  { s with
    active := some (nextContext c h)
    rows := s.rows ++ [h]
    bodies := s.bodies ++ closedAt c depth pos }

def refState (s : State) (c : Context) (kind : RefKind) (p : Nat) : State :=
  { s with
    active := some {c with last := some p}
    references := s.references ++ [⟨c.doc,p,kind,c.stack,resolve s.rows c.stack kind⟩] }

def endState (s : State) (c : Context) : State :=
  {s with active := none,bodies := s.bodies ++ (c.stack.map (fun h => ⟨h,c.extent,c.extent⟩))}

def step (s : State) : Token → Option State
  | .openDoc doc extent =>
      if s.active = none ∧ doc ∉ s.opened ∧ 0 < extent then some (openState s doc extent) else none
  | .heading d n p =>
      match s.active with
      | none => none
      | some c => if canHead s c d n p then some (headState s c d n p) else none
  | .reference k p =>
      match s.active with
      | none => none
      | some c => if goodPosition c p then some (refState s c k p) else none
  | .endDoc =>
      match s.active with
      | none => none
      | some c => some (endState s c)

-- Grammar independent of the parser: each legal constructor has explicit
-- admissibility premises and specified state transitions.
inductive LegalStep : State → Token → State → Prop
  | openDoc (s : State) (doc : DocKey) (extent : Nat)
      (idle : s.active = none) (fresh : doc ∉ s.opened) (pos : 0 < extent) :
      LegalStep s (.openDoc doc extent) (openState s doc extent)
  | heading (s : State) (c : Context) (d n p : Nat)
      (act : s.active = some c) (allowed : canHead s c d n p) :
      LegalStep s (.heading d n p) (headState s c d n p)
  | reference (s : State) (c : Context) (k : RefKind) (p : Nat)
      (act : s.active = some c) (allowed : goodPosition c p) :
      LegalStep s (.reference k p) (refState s c k p)
  | endDoc (s : State) (c : Context) (act : s.active = some c) :
      LegalStep s .endDoc (endState s c)

theorem legal_step_exact (s t : State) (tok : Token) :
    step s tok = some t ↔ LegalStep s tok t := by
  constructor
  · intro h
    cases tok with
    | openDoc doc extent =>
      simp only [step] at h; split at h
      · rename_i ok
        cases h
        exact .openDoc s doc extent ok.1 ok.2.1 ok.2.2
      · contradiction
    | heading d n p =>
      cases hc : s.active with
      | none => simp [step,hc] at h
      | some c =>
        simp only [step,hc] at h; split at h
        · rename_i ok
          cases h; exact .heading s c d n p hc ok
        · contradiction
    | reference k p =>
      cases hc : s.active with
      | none => simp [step,hc] at h
      | some c =>
        simp only [step,hc] at h; split at h
        · rename_i ok
          cases h; exact .reference s c k p hc ok
        · contradiction
    | endDoc =>
      cases hc : s.active with
      | none => simp [step,hc] at h
      | some c => simp [step,hc] at h; cases h; exact .endDoc s c hc
  · intro h
    cases h with
    | openDoc d e a b c => simp [step,a,b,c]
    | heading c d n p a b => simp [step,a,b]
    | reference c k p a b => simp [step,a,b]
    | endDoc c a => simp [step,a]

def run (s : State) : List Token → Option State
  | [] => some s
  | tok::ts => (step s tok).bind (fun t => run t ts)

inductive LegalRun : State → List Token → State → Prop
  | nil (s : State) : LegalRun s [] s
  | cons {s m t : State} {tok : Token} {ts : List Token} :
      LegalStep s tok m → LegalRun m ts t → LegalRun s (tok::ts) t

theorem legal_run_exact (s t : State) (ts : List Token) :
    run s ts = some t ↔ LegalRun s ts t := by
  induction ts generalizing s with
  | nil =>
    constructor
    · intro h; cases h; exact .nil _
    · intro h; cases h; rfl
  | cons tok ts ih =>
    constructor
    · intro h
      obtain ⟨m,hm,hr⟩ := Option.bind_eq_some_iff.mp h
      exact .cons ((legal_step_exact s m tok).mp hm) ((ih m).mp hr)
    · intro h
      cases h with
      | cons hs hr =>
        exact Option.bind_eq_some_iff.mpr ⟨_,(legal_step_exact _ _ _).mpr hs,(ih _).mpr hr⟩

def build (ts : List Token) : Option State := do
  let s ← run initial ts
  if s.active = none then some s else none

theorem build_exact (ts : List Token) (s : State) :
    build ts = some s ↔ LegalRun initial ts s ∧ s.active = none := by
  unfold build
  cases h : run initial ts with
  | none => simp [h,← legal_run_exact]
  | some t =>
    change (if t.active = none then some t else none) = some s ↔ _
    rw [← legal_run_exact,h]
    split <;> simp_all
    all_goals intro eq; subst s; assumption

theorem nearest_preserved (c : Context) (h : Heading) (old : liveInvariant c) :
    liveInvariant (nextContext c h) := by
  intro x
  simp only [nextContext,parents,List.mem_append,List.mem_filter,decide_eq_true_eq,
    List.mem_singleton,Live]
  rw [old x]
  exact ⟨fun o => o.elim (fun p => Or.inr ⟨p.2,p.1⟩) Or.inl,
    fun o => o.elim Or.inr (fun p => Or.inl ⟨p.2,p.1⟩)⟩

theorem ordered_preserved (c : Context) (h : Heading) (old : orderedStack c) :
    orderedStack (nextContext c h) := by
  unfold orderedStack nextContext
  apply List.pairwise_append.mpr
  refine ⟨old.filter _,by simp,?_⟩
  intro a ha b hb
  have hlt := (List.mem_filter.mp ha).2
  simp at hb hlt
  exact hb ▸ hlt

theorem goodPosition_previous (c : Context) (p : Nat) (h : Heading)
    (inv : positional c) (mem : h ∈ c.stack) (good : goodPosition c p) : h.position < p := by
  obtain ⟨_,_,l,hl,hle⟩ := inv h mem
  have ht := good.2
  rw [hl] at ht
  omega

theorem positional_after_heading (s : State) (c : Context) (d n p : Nat)
    (old : positional c) (ok : canHead s c d n p) :
    positional (nextContext c (newHeading s c d n p)) := by
  intro h hm
  have gp := ok.2.2.2.2.1
  simp only [nextContext,List.mem_append,List.mem_singleton] at hm
  rcases hm with pa | eq
  · have mem := (List.mem_filter.mp pa).1
    obtain ⟨doc,inside,l,hl,hle⟩ := old h mem
    exact ⟨doc,inside,p,rfl,Nat.le_of_lt (goodPosition_previous c p h old mem gp)⟩
  · subst h
    exact ⟨rfl,gp.1,p,rfl,Nat.le_refl p⟩

theorem ref_keeps_context (_s : State) (c : Context) (_k : RefKind) (p : Nat)
    (old : ctxInv c) (good : goodPosition c p) :
    ctxInv {c with last := some p} := by
  refine ⟨old.1,old.2.1,?_⟩
  intro h hm
  obtain ⟨doc,inside,_,_,_⟩ := old.2.2 h hm
  exact ⟨doc,inside,p,rfl,Nat.le_of_lt (goodPosition_previous c p h old.2.2 hm good)⟩

def validBody (b : Body) : Prop := b.heading.position < b.stop ∧ b.stop ≤ b.extent

theorem closed_range (c : Context) (d p : Nat) (old : positional c) (good : goodPosition c p)
    (b : Body) (mem : b ∈ closedAt c d p) : validBody b := by
  obtain ⟨h,hm,eq⟩ := List.mem_map.mp mem
  subst b
  exact ⟨goodPosition_previous c p h old (List.mem_filter.mp hm).1 good,Nat.le_of_lt good.1⟩

theorem end_range (c : Context) (old : positional c) (b : Body)
    (mem : b ∈ c.stack.map (fun h => ⟨h,c.extent,c.extent⟩)) : validBody b := by
  obtain ⟨h,hm,eq⟩ := List.mem_map.mp mem
  subst b
  exact ⟨(old h hm).2.1,Nat.le_refl _⟩

def invariant (s : State) : Prop :=
  (∀ c, s.active = some c → ctxInv c) ∧ (∀ b ∈ s.bodies, validBody b)

theorem initial_inv : invariant initial := by simp [invariant,initial]

theorem step_invariant (s t : State) (tok : Token) (old : invariant s)
    (leg : LegalStep s tok t) : invariant t := by
  cases leg with
  | openDoc d e idle fresh pos =>
    refine ⟨?_,old.2⟩
    intro c hc
    simp [openState] at hc; subst c
    exact ⟨by simp [liveInvariant,Live],by simp [orderedStack],by simp [positional]⟩
  | heading c d n p act ok =>
    have a := old.1 c act
    refine ⟨?_,?_⟩
    · intro next hnext
      simp [headState] at hnext; subst next
      exact ⟨nearest_preserved c _ a.1,ordered_preserved c _ a.2.1,positional_after_heading s c d n p a.2.2 ok⟩
    · intro b bm
      simp only [headState,List.mem_append] at bm
      exact bm.elim (old.2 b) (closed_range c d p a.2.2 ok.2.2.2.2.1 b)
  | reference c k p act ok =>
    refine ⟨?_,old.2⟩
    intro next hnext
    simp [refState] at hnext; subst next
    exact ref_keeps_context s c k p (old.1 c act) ok
  | endDoc c act =>
    refine ⟨by simp [endState],?_⟩
    intro b bm
    simp only [endState,List.mem_append] at bm
    exact bm.elim (old.2 b) (end_range c (old.1 c act).2.2 b)

theorem run_invariant (s t : State) (ts : List Token) (old : invariant s)
    (h : LegalRun s ts t) : invariant t := by
  induction h with
  | nil => exact old
  | cons hs hr ih => exact ih (step_invariant _ _ _ old hs)

theorem heading_preserves_coordinates (s : State) (c : Context) (d n p : Nat)
    (ok : canHead s c d n p) :
    let h := newHeading s c d n p
    h.doc = c.doc ∧ h.depth = d ∧ h.position = p ∧ h.number = n ∧ h.path.length = d ∧
    h ∈ (headState s c d n p).rows := by
  simp [newHeading,headState,ok.2.2.2.1]

theorem jump_rejected (s : State) (c : Context) (d n p : Nat) (act : s.active = some c)
    (h : (parents c d).length+1 ≠ d) :
    step s (.heading d n p) = none := by simp [step,act,canHead,h]

theorem repeated_doc_rejected (s : State) (d : DocKey) (e : Nat) (h : d ∈ s.opened) :
    step s (.openDoc d e) = none := by simp [step,h]

theorem outside_ref_rejected (s : State) (k : RefKind) (p : Nat) (h : s.active = none) :
    step s (.reference k p) = none := by simp [step,h]

theorem out_of_bounds_rejected (s : State) (c : Context) (d n p : Nat) (act : s.active = some c)
    (h : c.extent ≤ p) : step s (.heading d n p) = none := by
  simp [step,act,canHead,goodPosition,show ¬p < c.extent by omega]

theorem duplicate_path_rejected (s : State) (c : Context) (d n p : Nat) (act : s.active = some c)
    (h : ∃ r ∈ s.rows, r.doc = c.doc ∧ r.path = (newHeading s c d n p).path) :
    step s (.heading d n p) = none := by simp [step,act,canHead,h]


-- The most recent unclosed title at every depth is exactly the stack
-- prefix, not an arbitrary witness with a compatible path.
def Chain (start : Nat) : List Heading → Prop
  | [] => True
  | h::hs => h.depth = start ∧ Chain (start+1) hs

theorem chain_lower (start : Nat) (hs : List Heading) (h : Heading)
    (chain : Chain start hs) (mem : h ∈ hs) : start ≤ h.depth := by
  induction hs generalizing start with
  | nil => simp at mem
  | cons a hs ih =>
    rcases List.mem_cons.mp mem with eq | hm
    · subst h; exact Nat.le_of_eq chain.1.symm
    · have hh := ih (start+1) chain.2 hm
      omega

theorem filter_below_empty (start d : Nat) (hs : List Heading)
    (chain : Chain start hs) (bound : d ≤ start) :
    hs.filter (fun h => decide (h.depth < d)) = [] := by
  induction hs generalizing start with
  | nil => rfl
  | cons a hs ih =>
    have n : ¬a.depth < d := by have h := chain.1; omega
    simp [n,ih (start+1) chain.2 (by omega)]

theorem chain_filtered (start d : Nat) (hs : List Heading) (chain : Chain start hs) :
    Chain start (hs.filter (fun h => decide (h.depth < d))) := by
  by_cases h : start < d
  · induction hs generalizing start with
    | nil => simp [Chain]
    | cons a hs ih =>
      have ad : a.depth < d := by have e := chain.1; omega
      simp only [List.filter_cons,decide_eq_true_eq,ad,if_true,Chain]
      refine ⟨chain.1,?_⟩
      by_cases nxt : start+1 < d
      · exact ih (start+1) chain.2 nxt
      · rw [filter_below_empty (start+1) d hs chain.2 (by omega)]
        trivial
  · rw [filter_below_empty start d hs chain (by omega)]
    trivial

theorem chain_append (start : Nat) (hs : List Heading) (h : Heading)
    (chain : Chain start hs) (hd : h.depth = start+hs.length) :
    Chain start (hs++[h]) := by
  induction hs generalizing start with
  | nil => simpa [Chain] using hd
  | cons a hs ih =>
    refine ⟨chain.1,ih (start+1) chain.2 ?_⟩
    simp at hd
    omega

theorem chain_next (s : State) (c : Context) (d n p : Nat)
    (ch : Chain 1 c.stack) (allowed : canHead s c d n p) :
    Chain 1 (nextContext c (newHeading s c d n p)).stack := by
  apply chain_append
  · exact chain_filtered 1 d c.stack ch
  · have h := allowed.2.2.2.1
    change d = 1 + (parents c d).length
    omega

theorem current_parent_live (c : Context) (d : Nat) (h : Heading)
    (old : liveInvariant c) :
    h ∈ parents c d ↔ Live h c.history ∧ h.depth < d := by
  simp [parents,old h]

theorem ancestor_path_exact (s : State) (c : Context) (d n p : Nat)
    (old : liveInvariant c) (ok : canHead s c d n p) :
    (newHeading s c d n p).path = (parents c d).map Heading.number ++ [n] ∧
    (∀ h, h ∈ parents c d ↔ Live h c.history ∧ h.depth < d) ∧
    (newHeading s c d n p).path.length = d := by
  refine ⟨rfl,fun h => current_parent_live c d h old,?_⟩
  simp [newHeading,ok.2.2.2.1]

theorem closed_exact (c : Context) (depth pos : Nat) (b : Body) :
    b ∈ closedAt c depth pos ↔
      ∃ h ∈ c.stack, depth ≤ h.depth ∧ b = ⟨h,pos,c.extent⟩ := by
  simp only [closedAt,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨h,⟨hm,hd⟩,eq⟩; exact ⟨h,hm,hd,eq.symm⟩
  · rintro ⟨h,hm,hd,eq⟩; exact ⟨h,⟨hm,hd⟩,eq.symm⟩

def structuralInvariant (s : State) : Prop :=
  (∀ c, s.active = some c → Chain 1 c.stack) ∧
  s.rows.map Heading.serial = List.range s.rows.length

theorem initial_structural : structuralInvariant initial := by simp [structuralInvariant,initial]

theorem structural_step (s t : State) (tok : Token) (old : structuralInvariant s)
    (leg : LegalStep s tok t) : structuralInvariant t := by
  cases leg with
  | openDoc d e idle fresh pos =>
    refine ⟨?_,old.2⟩
    intro c hc; simp [openState] at hc; subst c; trivial
  | heading c d n p act ok =>
    refine ⟨?_,?_⟩
    · intro nxt hn; simp [headState] at hn; subst nxt
      exact chain_next s c d n p (old.1 c act) ok
    · simp [headState,newHeading,old.2,List.range_succ]
  | reference c k p act ok =>
    refine ⟨?_,old.2⟩
    intro nxt hn; simp [refState] at hn; subst nxt
    exact old.1 c act
  | endDoc c act => exact ⟨by simp [endState],old.2⟩

theorem structural_run (s t : State) (ts : List Token) (old : structuralInvariant s)
    (leg : LegalRun s ts t) : structuralInvariant t := by
  induction leg with
  | nil => exact old
  | cons h r ih => exact ih (structural_step _ _ _ old h)

theorem build_rows_unique_and_ranges (ts : List Token) (s : State)
    (h : build ts = some s) :
    (s.rows.map Heading.serial).Nodup ∧ (∀ b ∈ s.bodies,validBody b) := by
  have leg := ((build_exact ts s).mp h).1
  have hs := (structural_run initial s ts initial_structural leg).2
  rw [hs]
  exact ⟨List.nodup_range,(run_invariant initial s ts initial_inv leg).2⟩

theorem reference_event_retained (s : State) (c : Context) (k : RefKind) (p : Nat)
    (act : s.active = some c) (ok : goodPosition c p) :
    ∃ t, step s (.reference k p) = some t ∧
      t.references = s.references ++ [⟨c.doc,p,k,c.stack,resolve s.rows c.stack k⟩] := by
  refine ⟨refState s c k p,?_,rfl⟩
  simp [step,act,ok]


theorem chain_single_level (start : Nat) (hs : List Heading) (h : Heading)
    (ch : Chain start hs) (mem : h ∈ hs) :
    hs.filter (fun x => x.depth == h.depth) = [h] := by
  induction hs generalizing start with
  | nil => simp at mem
  | cons a hs ih =>
    rcases List.mem_cons.mp mem with eq | hm
    · subst a
      have empty : hs.filter (fun x => x.depth == h.depth) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x xm hx
        have lower := chain_lower (start+1) hs x ch.2 xm
        have head := ch.1
        simp at hx
        omega
      simp [empty]
    · have lower := chain_lower (start+1) hs h ch.2 hm
      have head := ch.1
      have neq : a.depth ≠ h.depth := by omega
      simp [neq,ih (start+1) ch.2 hm]

theorem chain_active_unique (c : Context) (h : Heading)
    (ch : Chain 1 c.stack) (mem : h ∈ c.stack) :
    activeAt c.stack h.depth = some h :=
  (active_exact c.stack h.depth h).mpr (chain_single_level 1 c.stack h ch mem)

theorem skipped_level_rejected (s : State) (c : Context) (d n p : Nat)
    (act : s.active = some c) (h : c.stack.length+1 < d) :
    step s (.heading d n p) = none := by
  have hp : (parents c d).length ≤ c.stack.length := List.length_filter_le _ _
  exact jump_rejected s c d n p act (by omega)

theorem out_of_bounds_reference (s : State) (c : Context) (k : RefKind) (p : Nat)
    (act : s.active = some c) (h : c.extent ≤ p) :
    step s (.reference k p) = none := by
  simp [step,act,goodPosition,show ¬ p < c.extent by omega]

theorem successful_header_bounds (s : State) (c : Context) (d n p : Nat)
    (ok : canHead s c d n p) : 1 ≤ d ∧ d ≤ 4 ∧ 0 < n ∧ p < c.extent :=
  ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.2.1.1⟩

def doc1 : DocKey := ⟨1,1⟩
def doc2 : DocKey := ⟨1,2⟩
def demoTokens : List Token :=
  [.openDoc doc1 100,.heading 1 1 1,.heading 2 10 2,.heading 1 2 4,.heading 2 30 5,
   .reference .previousArticle 6,.reference .previousParagraph 7,.reference .summary 8,.endDoc,
   .openDoc doc2 100,.heading 1 1 1,.heading 2 10 2,.reference .previousArticle 3,.endDoc]

def boundNumbers (s : State) : List (Option Nat) := s.references.map (fun r => r.target.map Heading.number)

theorem cross_chapter_gap_and_version_example :
    (build demoTokens).map boundNumbers = some [some 10,none,none,none] := by decide

theorem missing_level_example :
    build [.openDoc doc1 20,.heading 1 1 1,.heading 3 1 2,.endDoc] = none := by decide

end Route4Heading131
