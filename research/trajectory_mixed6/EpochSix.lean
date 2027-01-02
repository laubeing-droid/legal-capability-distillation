import Init

namespace EpochSix

abbrev Bytes := List UInt8
abbrev Time := Nat × Nat

-- A product clock is a concrete event partial order. Incomparable dates
-- are never silently reclassified as being after the effective event.
structure Query where
  matter : Nat
  occ : Time
  acq : Nat → Nat
  asOf : Nat
  proc : Nat
  route : Nat

abbrev Vault := Nat → Nat → Nat → Option Bytes
structure Snapshot where
  vault : Vault
  rule : Query → Bytes

def lock (s : Snapshot) (q : Query) := s.vault q.matter q.proc q.route
def eval (s : Snapshot) (q : Query) := (lock s q).getD (s.rule q)
def replay (h : List Snapshot) (u : Nat) (q : Query) :=
  h[u]?.map fun s => eval s q

theorem original (h tail : List Snapshot) (u : Nat) (q : Query) (bound : u < h.length) :
    replay (h ++ tail) u q = replay h u q := by
  rw [replay,replay,List.getElem?_append_left bound]

def patch (s : Snapshot) (area : Query → Bool) (next : Query → Bytes) : Snapshot :=
  {s with rule := fun q => if area q then next q else s.rule q}

def scope (s : Snapshot) (area : Query → Bool) (q : Query) :=
  area q && (lock s q).isNone

theorem branch (s : Snapshot) (area : Query → Bool) (next : Query → Bytes) (q : Query) :
    eval (patch s area next) q = if scope s area q then next q else eval s q := by
  unfold eval scope
  rw [show lock (patch s area next) q = lock s q by rfl]
  cases e : lock s q <;> simp [patch]

theorem finality (s : Snapshot) (area : Query → Bool) (next : Query → Bytes)
    (q : Query) (b : Bytes) (sealed : lock s q = some b) :
    lock (patch s area next) q = some b ∧ eval (patch s area next) q = b :=
  ⟨sealed,by rw [branch]; simp [scope,eval,sealed]⟩

-- A pinned test and a current-version expectation are different objects.
structure Case where
  query : Query
  anchor : Option Nat
  expected : Bytes

def pass (history : List Snapshot) (current : Snapshot) (r : Case) : Prop :=
  match r.anchor with
  | some u => replay history u r.query = some r.expected
  | none => eval current r.query = r.expected

structure Authority where
  issue : Case → Option Bytes
  verify : Case → Bytes → Bool

def authorized (cert : Authority) (r : Case) :=
  match cert.issue r with
  | none => false
  | some b => !b.isEmpty && cert.verify r b

def selected (s : Snapshot) (area : Query → Bool) (r : Case) :=
  r.anchor.isNone && scope s area r.query

def move (s : Snapshot) (area : Query → Bool) (next : Query → Bytes)
    (cert : Authority) (r : Case) :=
  if selected s area r && authorized cert r then
    {r with expected := next r.query}
  else r

def permitted (s : Snapshot) (area : Query → Bool) (cert : Authority) (rs : List Case) :=
  rs.all fun r => !selected s area r || authorized cert r

theorem migrate (s : Snapshot) (area : Query → Bool) (next : Query → Bytes)
    (cert : Authority) (r : Case) (changed : move s area next cert r ≠ r) :
    r.anchor = none ∧ area r.query = true ∧ lock s r.query = none ∧
      ∃ b, cert.issue r = some b ∧ b ≠ [] ∧ cert.verify r b = true := by
  unfold move at changed
  split at changed
  · next h =>
    obtain ⟨sel,ok⟩ := Bool.and_eq_true_iff.mp h
    simp [selected,scope] at sel
    refine ⟨sel.1,sel.2.1,sel.2.2,?_⟩
    cases e : cert.issue r with
    | none => simp [authorized,e] at ok
    | some b =>
      refine ⟨b,rfl,?_⟩
      simpa [authorized,e] using ok
  · contradiction

-- No item is removed: each one is kept pointwise or receives the
-- independently supplied new expectation on the authorized open region.
theorem regression (s : Snapshot) (area : Query → Bool) (next : Query → Bytes)
    (cert : Authority) (rs : List Case) (history : List Snapshot)
    (ok : permitted s area cert rs = true)
    (previous : ∀ r ∈ rs, pass history s r) :
    let fresh := patch s area next
    let migrated := rs.map (move s area next cert)
    migrated.length = rs.length ∧
      (∀ r ∈ rs, selected s area r = false → move s area next cert r = r ∧
        pass (history ++ [fresh]) fresh r) ∧
      ∀ r ∈ migrated, pass (history ++ [fresh]) fresh r := by
  have each : ∀ r ∈ rs, pass (history ++ [patch s area next]) (patch s area next)
      (move s area next cert r) := by
    intro r hr
    have old := previous r hr
    have allowed := List.all_eq_true.mp ok r hr
    cases a : r.anchor with
    | some u =>
      have steady : move s area next cert r = r := by simp [move,selected,a]
      rw [steady]
      simp only [pass,a] at old ⊢
      have bound : u < history.length := by
        by_cases h : u < history.length
        · exact h
        · simp [replay,List.getElem?_eq_none (by omega : history.length ≤ u)] at old
      rw [original _ _ _ _ bound]
      exact old
    | none =>
      simp only [pass,a] at old
      cases active : scope s area r.query with
      | false => simp [pass,move,selected,a,branch,active,old]
      | true =>
        have ticket : authorized cert r = true := by simpa [selected,a,active] using allowed
        simp [pass,move,selected,a,branch,active,ticket]
  refine ⟨List.length_map _,?_,?_⟩
  · intro r hr off
    have keep : move s area next cert r = r := by simp [move,off]
    exact ⟨keep,by rw [← keep]; exact each r hr⟩
  · intro r h
    obtain ⟨u,m,rfl⟩ := List.mem_map.mp h
    exact each u m

-- The goal is supplied independently; assigning a new expected value to
-- an anchor is impossible. Only semantic repair needs an old failing point.
theorem repair (s : Snapshot) (area : Query → Bool) (goal : Query → Bytes)
    (free : ∀ q, area q = true → lock s q = none)
    (w : Query) (hit : area w = true) (wrong : eval s w ≠ goal w) :
    let next := patch s area goal
    (∀ q, area q = true → eval next q = goal q) ∧
    (∀ q, area q = false → eval next q = eval s q) ∧
    (∃ q, area q = true ∧ eval s q ≠ eval next q) := by
  exact ⟨fun q h => by simp [branch,scope,h,free q h],
    fun q h => by simp [branch,scope,h],w,hit,by simpa [branch,scope,hit,free w hit] using wrong⟩

def starts (effective : Time) (covered exception : Query → Bool) (q : Query) :=
  covered q && (exception q || decide (effective.1 ≤ q.occ.1 ∧ effective.2 ≤ q.occ.2))

theorem enact (s : Snapshot) (law : Query → Bytes) (date : Time)
    (covered exception : Query → Bool) (q : Query) :
    let area := starts date covered exception
    let next := patch s area law
    (exception q = false → (q.occ.1 < date.1 ∨ q.occ.2 < date.2) → eval next q = eval s q) ∧
    (covered q = true → date.1 ≤ q.occ.1 → date.2 ≤ q.occ.2 →
      lock s q = none → eval next q = law q) ∧
    (covered q = false → eval next q = eval s q) := by
  refine ⟨?_,?_,?_⟩
  · intro ex early
    have old : ¬ (date.1 ≤ q.occ.1 ∧ date.2 ≤ q.occ.2) := by omega
    simp [branch,scope,starts,ex,old]
  · intro hit a b openQ
    simp [branch,scope,starts,hit,a,b,openQ]
  · intro h; simp [branch,scope,starts,h]

structure Event where
  matter : Nat
  actor : Nat
  occ : Time
  learned : Nat
  entered : Nat
  withdrawn : Option Nat
  evidence : Bytes

def visible (q : Query) (r : Event) :=
  decide (r.matter = q.matter ∧ r.occ = q.occ ∧ r.learned ≤ q.acq r.actor ∧ r.entered ≤ q.asOf) &&
    match r.withdrawn with
    | none => true
    | some t => decide (q.asOf < t)

def facts (events : List Event) (q : Query) :=
  (events.filter (visible q)).map Event.evidence

def intake (vault : Vault) (decideCase : Query → List Bytes → Bytes) (events : List Event) :
    Snapshot := ⟨vault,fun q => decideCase q (facts events q)⟩

def affected (extra : List Event) (q : Query) := extra.any (visible q)

theorem appendView (old extra : List Event) (q : Query) :
    facts (old ++ extra) q = facts old q ++ facts extra q ∧
    (affected extra q = false ↔ facts (old ++ extra) q = facts old q) := by
  simp only [facts,List.filter_append,List.map_append]
  simp [affected,List.filter_eq_nil_iff]

-- Late arrival time belongs to the receiving actor. Even the latest
-- snapshot preserves every query on the old locked interval.
theorem locked (old extra : List Event) (v : Vault) (decideCase : Query → List Bytes → Bytes)
    (cutoff : Nat → Nat) (later : ∀ e ∈ extra, cutoff e.actor < e.learned)
    (q : Query) (early : ∀ a, q.acq a ≤ cutoff a) :
    facts (old ++ extra) q = facts old q ∧
    eval (intake v decideCase (old ++ extra)) q = eval (intake v decideCase old) q := by
  have stay : affected extra q = false := by
    apply Bool.eq_false_iff.mpr
    intro present
    obtain ⟨e,he,h⟩ := List.any_eq_true.mp present
    have before := (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).2.2.1
    have after := later e he
    have b := early e.actor
    omega
  have eq := (appendView old extra q).2.mp stay
  exact ⟨eq,by simp [eval,intake,lock,eq]⟩

theorem late (old : List Event) (e : Event) (q : Query) (seen : visible q e = true) :
    facts (old ++ [e]) q = facts old q ++ [e.evidence] ∧ facts (old ++ [e]) q ≠ facts old q := by
  rw [(appendView _ _ _).1]
  simp [facts,seen]

-- The same regression theorem applies to this typed append. It cannot
-- silently discard a retained assertion which intersects the new material.
theorem intakePatch (old extra : List Event) (v : Vault) (decideCase : Query → List Bytes → Bytes) :
    let next := intake v decideCase (old ++ extra)
    patch (intake v decideCase old) (affected extra) next.rule = next := by
  have terms : (fun q => if affected extra q then decideCase q (facts (old ++ extra) q)
      else decideCase q (facts old q)) = fun q => decideCase q (facts (old ++ extra) q) := by
    funext q
    split
    · rfl
    · next off => rw [(appendView old extra q).2.mp (Bool.eq_false_iff.mpr off)]
  exact congrArg (Snapshot.mk v) terms

abbrev Price := Fin 4 → Rat
structure Gain where
  before : Price
  after : Price
  setup : Price
  recurring : Price
  margin : Price
  batches : Nat
  trusted : List Nat
  reduced : List Nat

def delta (g : Gain) (i : Fin 4) :=
  g.after i - g.before i + g.setup i / (g.batches:Rat) + g.recurring i

def improves (g : Gain) :=
  (g.reduced.all fun i => decide (i ∈ g.trusted)) &&
  (g.trusted.any fun i => decide (i ∉ g.reduced)) ||
  (decide (0 < g.batches) &&
    (List.finRange 4).all (fun i => decide (0 ≤ g.margin i ∧ delta g i ≤ 0)) &&
    (List.finRange 4).any (fun i => decide (delta g i < -g.margin i)))

def physical (g : Gain) :=
  (List.finRange 4).all fun i =>
    decide (0 ≤ g.before i ∧ 0 ≤ g.after i ∧ 0 ≤ g.setup i ∧ 0 ≤ g.recurring i)

def allow {n : Nat} (g : Gain) (base fast : Fin n → Bytes) :=
  physical g && improves g && (List.finRange n).all (fun i => decide (base i = fast i))

theorem refineAll {n : Nat} (v : Vault) (project : Query → Fin n)
    (base fast : Fin n → Bytes) (g : Gain) (ok : allow g base fast = true) :
    (∀ q, eval ⟨v,fun t => base (project t)⟩ q = eval ⟨v,fun t => fast (project t)⟩ q) ∧
    (((∀ i ∈ g.reduced, i ∈ g.trusted) ∧ (∃ i ∈ g.trusted, i ∉ g.reduced)) ∨
      (0 < g.batches ∧ (∀ i, 0 ≤ g.margin i ∧ delta g i ≤ 0) ∧
        (∃ i, delta g i < -g.margin i))) := by
  obtain ⟨hp,h⟩ := Bool.and_eq_true_iff.mp ok
  have gain := (Bool.and_eq_true_iff.mp hp).2
  have all : base = fast := funext fun i =>
    of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))
  subst fast
  refine ⟨fun _ => rfl,?_⟩
  simp [improves,List.all_eq_true,List.any_eq_true] at gain
  exact gain.imp_right (fun a => ⟨a.1.1,a.1.2,a.2⟩)

def sample : Query := ⟨0,(0,0),fun _ => 1,1,0,0⟩
def blank : Vault := fun _ _ _ => none
def arrival : Event := ⟨0,1,(0,0),2,2,some 3,[7]⟩
def testGain : Gain := ⟨fun _ => 1,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,1,[],[]⟩

theorem separation :
    let q := {sample with acq:=fun _ => 2,asOf:=2}
    let s := intake blank (fun _ => List.flatten) [arrival]
    let old : Fin 2 → Bytes := fun i => List.replicate (i.val+1) 7
    let fast : Fin 2 → Bytes := fun i => if i.val=0 then [7] else [7,7]
    eval s sample = [] ∧ eval s q = [7] ∧
    eval s {q with asOf:=3} = [] ∧ allow testGain old fast = true ∧
    ¬ ∃ x, old x ≠ fast x := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  rintro ⟨i,h⟩
  have f : i=0 ∨ i=1 := by omega
  rcases f with rfl|rfl <;> exact h rfl

-- An arbitrary nonempty ticket cannot migrate an old anchor, a closed
-- remedy route or a current expectation rejected by the verifier.
theorem blocked :
    let s : Snapshot := ⟨fun _ _ route => if route=0 then some [4] else none,fun _ => [0]⟩
    let r : Case := ⟨{sample with route:=1},none,[0]⟩
    let bad : Authority := ⟨fun _ => some [9],fun _ _ => false⟩
    let good : Authority := ⟨fun _ => some [9],fun _ _ => true⟩
    let area := fun _ : Query => true
    permitted s area bad [r] = false ∧ permitted s area good [r] = true ∧
    selected s area {r with anchor:=some 0} = false ∧
    selected s area {r with query:=sample} = false ∧
    eval (patch s area (fun _ => [9])) sample = [4] ∧
    eval (patch s area (fun _ => [9])) r.query = [9] := by
  decide +kernel

end EpochSix
