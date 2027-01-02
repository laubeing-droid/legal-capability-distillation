import Init

namespace RightsSlices

-- issuer is the originating principal. Each subsequent signer is recorded separately.
structure Scope where
  issuer : Nat
  work : Nat
  rights : List Nat
  territories : List Nat
  purposes : List Nat
  first : Nat
  stop : Nat
  raw : Bool
  deriving DecidableEq

structure Use where
  issuer : Nat
  work : Nat
  right : Nat
  territory : Nat
  purpose : Nat
  tick : Nat
  raw : Bool
  deriving DecidableEq

def covers (s : Scope) (u : Use) : Prop :=
  u.issuer = s.issuer ∧ u.work = s.work ∧ u.right ∈ s.rights ∧
  u.territory ∈ s.territories ∧ u.purpose ∈ s.purposes ∧
  s.first ≤ u.tick ∧ u.tick < s.stop ∧ (u.raw = true → s.raw = true)

instance (s : Scope) (u : Use) : Decidable (covers s u) := by unfold covers; infer_instance

def includes (p c : Scope) : Prop :=
  c.issuer = p.issuer ∧ c.work = p.work ∧
  (∀ v ∈ c.rights, v ∈ p.rights) ∧
  (∀ v ∈ c.territories, v ∈ p.territories) ∧
  (∀ v ∈ c.purposes, v ∈ p.purposes) ∧
  p.first ≤ c.first ∧ c.stop ≤ p.stop ∧ (c.raw = true → p.raw = true)

instance (p c : Scope) : Decidable (includes p c) := by unfold includes; infer_instance

theorem descend {p c : Scope} {u : Use} (h : includes p c) (v : covers c u) :
    covers p u := by
  obtain ⟨a,b,d,e,f,g,i,j⟩ := h
  obtain ⟨k,l,m,n,o,r,s,t⟩ := v
  exact ⟨k.trans a,l.trans b,d _ m,e _ n,f _ o,Nat.le_trans g r,
    Nat.lt_of_lt_of_le s i,fun z => j (t z)⟩

theorem exactScope {p c : Scope} {u : Use} (hu : covers c u) :
    includes p c ↔ ∀ x, covers c x → covers p x := by
  refine ⟨fun h _ => descend h, fun all => ?_⟩
  have hp := all u hu
  obtain ⟨a,b,d,e,f,g,i,j⟩ := hu
  obtain ⟨k,l,_,_,_,_,_,_⟩ := hp
  refine ⟨a.symm.trans k,b.symm.trans l,?_,?_,?_,?_,?_,?_⟩
  · intro v hv
    exact (all {u with right := v} ⟨a,b,hv,e,f,g,i,j⟩).2.2.1
  · intro v hv
    exact (all {u with territory := v} ⟨a,b,d,hv,f,g,i,j⟩).2.2.2.1
  · intro v hv
    exact (all {u with purpose := v} ⟨a,b,d,e,hv,g,i,j⟩).2.2.2.2.1
  · exact (all {u with tick := c.first} ⟨a,b,d,e,f,Nat.le_refl _,by change c.first < c.stop; omega,j⟩).2.2.2.2.2.1
  · have last := (all {u with tick := c.stop - 1}
      ⟨a,b,d,e,f,by change c.first ≤ c.stop - 1; omega,by change c.stop - 1 < c.stop; omega,j⟩).2.2.2.2.2.2.1
    change c.stop - 1 < p.stop at last
    omega
  · intro hc
    exact (all {u with raw := true} ⟨a,b,d,e,f,g,i,fun _ => hc⟩).2.2.2.2.2.2.2 rfl

def common (a b : List Nat) : Prop := ∃ x ∈ a, x ∈ b
instance (a b : List Nat) : Decidable (common a b) := by unfold common; infer_instance

def overlap (a b : Scope) : Bool :=
  decide (a.issuer = b.issuer ∧ a.work = b.work ∧
    common a.rights b.rights ∧ common a.territories b.territories ∧
    common a.purposes b.purposes ∧ max a.first b.first < min a.stop b.stop)

theorem collision (a b : Scope) :
    overlap a b = true ↔ ∃ u, covers a u ∧ covers b u := by
  rw [overlap, decide_eq_true_iff]
  constructor
  · rintro ⟨i,w,⟨r,ra,rb⟩,⟨t,ta,tb⟩,⟨p,pa,pb⟩,lt⟩
    let d := max a.first b.first
    have h₁ : a.first ≤ d := by unfold d; omega
    have h₂ : b.first ≤ d := by unfold d; omega
    have h₃ : d < a.stop := by unfold d; omega
    have h₄ : d < b.stop := by unfold d; omega
    exact ⟨⟨a.issuer,a.work,r,t,p,d,false⟩,
      ⟨rfl,rfl,ra,ta,pa,h₁,h₃,by simp⟩,⟨i,w,rb,tb,pb,h₂,h₄,by simp⟩⟩
  · rintro ⟨u,⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,_⟩,⟨b₁,b₂,b₃,b₄,b₅,b₆,b₇,_⟩⟩
    exact ⟨a₁.symm.trans b₁,a₂.symm.trans b₂,⟨_,a₃,b₃⟩,⟨_,a₄,b₄⟩,⟨_,a₅,b₅⟩,by omega⟩

structure Grant where
  serial : Nat
  parent : Option Nat
  signer : Nat
  holder : Nat
  scope : Scope
  mayDelegate : Bool
  deriving DecidableEq

-- One externally authenticated and effective snapshot at the requested tick.
abbrev Book := List Grant
def present (b : Book) (p : Grant) : Prop :=
  b.filter (fun g => decide (g.serial = p.serial)) = [p]
instance (b : Book) (p : Grant) : Decidable (present b p) := by unfold present; infer_instance

def linked (p c : Grant) : Prop := c.parent = some p.serial ∧ c.signer = p.holder
instance (p c : Grant) : Decidable (linked p c) := by unfold linked; infer_instance

inductive Entitled (b : Book) (u : Use) (who : Nat) : Grant → List Grant → Prop where
  | done {p} : present b p → p.holder = who → covers p.scope u → Entitled b u who p []
  | more {p c tail} : present b p → linked p c → p.mayDelegate = true →
      (∀ x, covers c.scope x → covers p.scope x) →
      Entitled b u who c tail → Entitled b u who p (c :: tail)

theorem ancestor {b u who p xs} (h : Entitled b u who p xs) :
    covers p.scope u ∧ present b p := by
  induction h with
  | done hp _ hu => exact ⟨hu,hp⟩
  | more hp _ _ f _ ih => exact ⟨f u ih.1,hp⟩

def scan (b : Book) (u : Use) (who : Nat) (p : Grant) : List Grant → Bool
  | [] => decide (present b p ∧ p.holder = who ∧ covers p.scope u)
  | c :: tail => decide (present b p ∧ linked p c ∧ p.mayDelegate = true ∧
      includes p.scope c.scope) && scan b u who c tail

theorem scanExact (b u who p xs) : scan b u who p xs = true ↔ Entitled b u who p xs := by
  induction xs generalizing p with
  | nil =>
    rw [scan, decide_eq_true_iff]
    constructor
    · rintro ⟨a,d,f⟩
      exact .done a d f
    · intro h
      cases h with | done a d f => exact ⟨a,d,f⟩
  | cons c tail ih =>
    rw [scan, Bool.and_eq_true, decide_eq_true_iff, ih]
    constructor
    · rintro ⟨⟨a,d,f,g⟩,h⟩
      exact .more a d f (fun _ => descend g) h
    · intro h
      cases h with
      | more a d f g e => exact ⟨⟨a,d,f,(exactScope (ancestor e).1).mpr g⟩,e⟩

def authorize (b : Book) (u : Use) (who : Nat) (p : Grant) (xs : List Grant) : Bool :=
  decide (p.parent = none ∧ p.signer = p.scope.issuer) && scan b u who p xs

theorem rootExact (b u who p xs) :
    authorize b u who p xs = true ↔ p.parent = none ∧ p.signer = p.scope.issuer ∧
      Entitled b u who p xs := by
  simp [authorize, scanExact, and_assoc]


theorem everyLink {b u who p xs} (h : Entitled b u who p xs) :
    (∀ g ∈ p :: xs, covers g.scope u ∧ present b g) ∧
    (∀ (before after : List Grant) (a d : Grant),
      p :: xs = before ++ a :: d :: after →
      linked a d ∧ a.mayDelegate = true ∧ includes a.scope d.scope) := by
  induction h with
  | done hp _ hu =>
    constructor
    · simpa using And.intro hu hp
    · intro before after a d eq
      have z := congrArg List.length eq
      simp at z
      omega
  | @more p c tail hp hl hm hf he ih =>
    constructor
    · intro g hg
      rcases List.mem_cons.mp hg with rfl|ht
      · exact ⟨hf _ (ancestor he).1,hp⟩
      · exact ih.1 _ ht
    · intro before after a d eq
      cases before with
      | nil =>
        simp at eq
        obtain ⟨rfl,rfl,_⟩ := eq
        exact ⟨hl,hm,(exactScope (ancestor he).1).mpr hf⟩
      | cons x rest => exact ih.2 rest after a d (List.cons.inj eq).2

theorem missingAncestor {b u who p xs g} (hg : g ∈ p :: xs) (ha : ¬ present b g) :
    authorize b u who p xs = false := by
  cases e : authorize b u who p xs with
  | false => rfl
  | true => exact False.elim (ha ((everyLink ((rootExact _ _ _ _ _).mp e).2.2).1 g hg).2)

inductive Status where
  | first | second | competing | unresolved
  deriving DecidableEq

abbrev Evidence := List (Nat × Nat)
def settle (e : Evidence) (a d : Nat) : Status :=
  if (a,d) ∈ e then
    if (d,a) ∈ e then .competing else .first
  else if (d,a) ∈ e then .second else .unresolved

def winners (rivals : List Nat) (e : Evidence) : List Nat :=
  rivals.filter (fun a => rivals.all (fun d => decide (d = a ∨ settle e a d = .first)))

theorem directEvidence (rivals : List Nat) (e : Evidence) (a : Nat) :
    a ∈ winners rivals e ↔ a ∈ rivals ∧
      ∀ d ∈ rivals, d ≠ a → (a,d) ∈ e ∧ (d,a) ∉ e := by
  simp only [winners,List.mem_filter,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨ha,f⟩
    refine ⟨ha,fun d hd hn => ?_⟩
    have h := (f d hd).resolve_left hn
    unfold settle at h
    split at h
    · split at h
      · contradiction
      · exact ⟨by assumption,by assumption⟩
    · split at h <;> contradiction
  · rintro ⟨ha,f⟩
    refine ⟨ha,fun d hd => ?_⟩
    by_cases h : d = a
    · exact .inl h
    · exact .inr (by simp [settle,(f d hd h).1,(f d hd h).2])

theorem competingHold {rivals : List Nat} {a d : Nat} {e : Evidence}
    (ha : a ∈ rivals) (hd : d ∈ rivals) (hne : d ≠ a) (had : (a,d) ∈ e) (hda : (d,a) ∈ e) :
    settle e a d = .competing ∧ a ∉ winners rivals e ∧ d ∉ winners rivals e := by
  exact ⟨by simp [settle,had,hda],
    fun h => (((directEvidence _ _ _).mp h).2 d hd hne).2 hda,
    fun h => (((directEvidence _ _ _).mp h).2 a ha (Ne.symm hne)).2 had⟩

-- The conflict list is supplied after checking the applicable exclusivity clauses.
def release (b : Book) (u : Use) (who : Nat) (p : Grant) (xs : List Grant)
    (rivals : List Nat) (e : Evidence) : Bool :=
  authorize b u who p xs && decide (who ∈ winners rivals e)

theorem combined (b u who p xs rivals e) :
    release b u who p xs rivals e = true ↔
      (p.parent = none ∧ p.signer = p.scope.issuer ∧ Entitled b u who p xs) ∧
      who ∈ rivals ∧ ∀ d ∈ rivals, d ≠ who → (who,d) ∈ e ∧ (d,who) ∉ e := by
  simp only [release,Bool.and_eq_true,rootExact,decide_eq_true_eq,directEvidence]

theorem noJump :
    settle [(1,2),(2,3)] 1 3 = .unresolved ∧
    winners [1,2,3] [(1,2),(2,3)] = [] ∧
    winners [1,2,3] [(1,2),(2,3),(3,1)] = [] := by decide

def localOnly : Scope := ⟨8,10,[3],[1],[6],2,7,false⟩
def here : Use := ⟨8,10,3,1,6,3,false⟩
def root : Grant := ⟨100,none,8,21,localOnly,true⟩
def grant : Grant := ⟨101,some 100,21,22,localOnly,false⟩
def locked : Grant := {root with mayDelegate := false}
def broad : Grant := {grant with scope := {localOnly with territories := [1,2]}}

theorem pathAlone :
    linked locked grant ∧ covers locked.scope here ∧ covers grant.scope here ∧
    authorize [locked,grant] here 22 locked [grant] = false ∧
    authorize [root,grant] here 22 root [grant] = true := by decide

theorem excess :
    linked root broad ∧ covers root.scope here ∧ covers broad.scope here ∧
    authorize [root,broad] here 22 root [broad] = false ∧
    authorize [root,broad] {here with territory := 2} 22 root [broad] = false := by decide

theorem boundary :
    authorize [root,grant] {here with tick := 2} 22 root [grant] = true ∧
    authorize [root,grant] {here with tick := 7} 22 root [grant] = false ∧
    authorize [root,grant] {here with raw := true} 22 root [grant] = false ∧
    authorize [root,locked,grant] here 22 root [grant] = false ∧
    release [root,grant] here 22 root [grant] [22,23] [(22,23),(23,22)] = false ∧
    release [root,grant] here 22 root [grant] [22,23] [(22,23)] = true := by decide

theorem commonQuestion {b u p q xs ys a d}
    (h : authorize b u a p xs = true) (k : authorize b u d q ys = true) :
    ∀ x ∈ p :: xs, ∀ y ∈ q :: ys, overlap x.scope y.scope = true := by
  intro x hx y hy
  have vx := (everyLink ((rootExact _ _ _ _ _).mp h).2.2).1 x hx
  have vy := (everyLink ((rootExact _ _ _ _ _).mp k).2.2).1 y hy
  exact (collision _ _).mpr ⟨u,vx.1,vy.1⟩

theorem uniqueParty {b u p q xs ys a d rivals e}
    (h : release b u a p xs rivals e = true)
    (k : release b u d q ys rivals e = true) : a = d := by
  have va := ((combined _ _ _ _ _ _ _).mp h).2
  have vd := ((combined _ _ _ _ _ _ _).mp k).2
  by_cases he : a = d
  · exact he
  · exact False.elim ((vd.2 a va.1 he).2 (va.2 d vd.1 (Ne.symm he)).1)

end RightsSlices
