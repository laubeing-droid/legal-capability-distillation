import LinkedRedactionCheck

namespace AgeAnchorAudit

abbrev Date := LinkedRedactionCheck.Date

def leap (y : Nat) : Bool :=
  decide (y % 400 = 0 ∨ (y % 4 = 0 ∧ y % 100 ≠ 0))

def monthDays (y m : Nat) : Nat :=
  if m = 2 then if leap y then 29 else 28
  else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30
  else if 1 ≤ m ∧ m ≤ 12 then 31 else 0

def valid (d : Date) : Bool :=
  decide (0 < d.y ∧ 0 < d.d ∧ d.d ≤ monthDays d.y d.m)

def code (d : Date) : Nat := 32*d.m+d.d

def chronological (birth ref : Date) : Bool :=
  decide (birth.y < ref.y ∨ (birth.y = ref.y ∧ code birth ≤ code ref))

-- The applicable age rule selects both boundary options explicitly.
-- This mathematical layer does not decide which jurisdiction/date rule applies.
inductive LeapAnniversary where
  | feb28 | mar1
  deriving DecidableEq,Repr

inductive AgeBoundary where
  | onAnniversary | afterAnniversary
  deriving DecidableEq,Repr

structure Policy where
  feb : LeapAnniversary
  day : AgeBoundary
  deriving DecidableEq,Repr

def anniversary (p : Policy) (birth : Date) (y : Nat) : Nat :=
  if birth.m = 2 ∧ birth.d = 29 ∧ leap y = false then
    match p.feb with
    | .feb28 => 32*2+28
    | .mar1 => 32*3+1
  else code birth

def attained (p : Policy) (birth ref : Date) : Bool :=
  match p.day with
  | .onAnniversary => decide (anniversary p birth ref.y ≤ code ref)
  | .afterAnniversary => decide (anniversary p birth ref.y < code ref)

def age (p : Policy) (birth ref : Date) : Nat :=
  if attained p birth ref then ref.y - birth.y else ref.y - birth.y - 1

theorem threshold_iff (p : Policy) (birth ref : Date) (k : Nat) (positive : 0 < k) :
    k ≤ age p birth ref ↔
    birth.y + k < ref.y ∨ (birth.y + k = ref.y ∧ attained p birth ref = true) := by
  cases h : attained p birth ref <;> simp [age,h] <;> omega

structure FactDate where
  id : Nat
  date : Date
  deriving DecidableEq,Repr

structure PrivateSource where
  birth : Date
  anchors : List FactDate
  deriving DecidableEq,Repr

structure PublicAge where
  fact : FactDate
  years : Nat
  deriving DecidableEq,Repr

def admissible (s : PrivateSource) : Bool :=
  valid s.birth && decide ((s.anchors.map FactDate.id).Nodup) &&
    s.anchors.all (fun e => valid e.date && chronological s.birth e.date)

def generated (p : Policy) (s : PrivateSource) : List PublicAge :=
  s.anchors.map (fun e => ⟨e,age p s.birth e.date⟩)

def publicize (p : Policy) (s : PrivateSource) : Option (List PublicAge) :=
  if admissible s then some (generated p s) else none

-- The candidate never supplies its own reference anchor or birth for checking.
def accepts (p : Policy) (s : PrivateSource) (candidate : List PublicAge) : Bool :=
  decide (publicize p s = some candidate)

theorem accepts_iff (p : Policy) (s : PrivateSource) (candidate : List PublicAge) :
    accepts p s candidate = true ↔ admissible s = true ∧ candidate = generated p s := by
  unfold accepts publicize
  cases h : admissible s <;> simp [eq_comm]

theorem exact_anchor (p : Policy) (s : PrivateSource) (candidate : List PublicAge)
    (h : accepts p s candidate = true) :
    candidate.map PublicAge.fact = s.anchors := by
  rw [((accepts_iff p s candidate).mp h).2]
  simp [generated,List.map_map,Function.comp_def]

theorem same_age (p : Policy) (s : PrivateSource) (candidate : List PublicAge)
    (h : accepts p s candidate = true) (e : PublicAge) (he : e ∈ candidate) :
    e.fact ∈ s.anchors ∧ e.years = age p s.birth e.fact.date := by
  rw [((accepts_iff p s candidate).mp h).2] at he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  exact ⟨hr,rfl⟩

theorem threshold_preserved (p : Policy) (s : PrivateSource) (candidate : List PublicAge)
    (h : accepts p s candidate = true) (e : PublicAge) (he : e ∈ candidate)
    (k : Nat) (positive : 0 < k) :
    k ≤ e.years ↔
    s.birth.y + k < e.fact.date.y ∨
      (s.birth.y + k = e.fact.date.y ∧ attained p s.birth e.fact.date = true) := by
  rw [(same_age p s candidate h e he).2]
  exact threshold_iff p s.birth e.fact.date k positive

theorem shifted_fact_reject (p : Policy) (s : PrivateSource) (candidate : List PublicAge)
    (shifted : candidate.map PublicAge.fact ≠ s.anchors) :
    accepts p s candidate = false := by
  cases h : accepts p s candidate
  · rfl
  · exact False.elim (shifted (exact_anchor p s candidate h))

def p0 : Policy := ⟨.feb28,.onAnniversary⟩
def original : PrivateSource := ⟨⟨2000,1,1⟩,[⟨9,⟨2018,1,1⟩⟩]⟩
def shifted : PrivateSource := ⟨⟨2001,1,1⟩,[⟨9,⟨2019,1,1⟩⟩]⟩

theorem joint_shift_invisible_age :
    (generated p0 original).map PublicAge.years = (generated p0 shifted).map PublicAge.years ∧
    accepts p0 original (generated p0 original) = true ∧
    accepts p0 original (generated p0 shifted) = false := by decide

theorem leap_boundary_changes :
    age ⟨.feb28,.onAnniversary⟩ ⟨2000,2,29⟩ ⟨2018,2,28⟩ = 18 ∧
    age ⟨.mar1,.onAnniversary⟩ ⟨2000,2,29⟩ ⟨2018,2,28⟩ = 17 ∧
    age ⟨.feb28,.afterAnniversary⟩ ⟨2000,2,29⟩ ⟨2018,2,28⟩ = 17 := by decide

theorem invalid_not_public :
    publicize p0 ⟨⟨2001,2,29⟩,[⟨9,⟨2018,1,1⟩⟩]⟩ = none := by decide

end AgeAnchorAudit
