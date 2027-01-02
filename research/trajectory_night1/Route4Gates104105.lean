import Std

namespace Route4Gates104105

namespace Permission104

abbrev Mask := BitVec 8

def decode (raw : Nat) : Option Mask :=
  if raw < 256 then some (BitVec.ofNat 8 raw) else none

theorem decode_exact (raw : Nat) (m : Mask) :
    decode raw = some m ↔ raw < 256 ∧ m.toNat = raw := by
  unfold decode
  split
  · rename_i h
    have hc : raw % 2^8 = raw := Nat.mod_eq_of_lt h
    constructor
    · intro e
      have he : BitVec.ofNat 8 raw = m := Option.some.inj e
      rw [← he]
      simp [BitVec.toNat_ofNat, hc, h]
    · rintro ⟨_, hm⟩
      apply congrArg some
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ofNat, hc, hm]
  · rename_i h
    simp [h]

theorem decode_invalid (raw : Nat) (h : 256 ≤ raw) : decode raw = none := by
  simp [decode, Nat.not_lt.mpr h]

def covers (granted required : Mask) : Bool := decide (granted &&& required = required)

theorem covers_iff (granted required : Mask) :
    covers granted required = true ↔
      ∀ i : Nat, i < 8 → required.getLsbD i = true → granted.getLsbD i = true := by
  simp only [covers, decide_eq_true_eq, BitVec.eq_of_getLsbD_eq_iff, BitVec.getLsbD_and]
  constructor
  · intro h i hi hr
    simpa [hr] using h i hi
  · intro h i hi
    cases hr : required.getLsbD i with
    | false => simp
    | true => simp [h i hi hr]

theorem missing_denied (granted required : Mask) (i : Nat) (hi : i < 8)
    (req : required.getLsbD i = true) (miss : granted.getLsbD i = false) :
    covers granted required = false := by
  cases he : covers granted required with
  | false => rfl
  | true =>
    have h := (covers_iff _ _).mp he i hi req
    simp [miss] at h

structure Boundary where
  matter : Nat
  subject : Nat
  scope : Nat
  usePurpose : Nat
  issuer : Nat
  generation : Nat
  deriving DecidableEq, Repr

structure Grant where
  rawMask : Nat
  boundary : Boundary
  fromTime : Nat
  untilExclusive : Nat
  independentlyVerified : Bool
  revoked : Bool
  deriving Repr

structure Request where
  rawRequired : Nat
  expected : Boundary
  now : Nat
  deriving Repr

def boundaryOK (g : Grant) (r : Request) : Bool :=
  decide (g.boundary = r.expected ∧ g.fromTime ≤ r.now ∧
    r.now < g.untilExclusive ∧ g.independentlyVerified = true ∧ g.revoked = false)

def authorize (g : Grant) (r : Request) : Bool :=
  match decode g.rawMask, decode r.rawRequired with
  | some gm, some rm => boundaryOK g r && covers gm rm
  | _, _ => false

theorem authorize_iff (g : Grant) (r : Request) :
    authorize g r = true ↔
      ∃ gm rm : Mask, decode g.rawMask = some gm ∧ decode r.rawRequired = some rm ∧
        g.boundary = r.expected ∧ g.fromTime ≤ r.now ∧ r.now < g.untilExclusive ∧
        g.independentlyVerified = true ∧ g.revoked = false ∧
        (∀ i : Nat, i < 8 → rm.getLsbD i = true → gm.getLsbD i = true) := by
  cases hg : decode g.rawMask <;> cases hr : decode r.rawRequired <;>
    simp [authorize, hg, hr, boundaryOK, covers_iff, and_assoc]

theorem invalid_grant_denied (g : Grant) (r : Request) (h : 256 ≤ g.rawMask) :
    authorize g r = false := by
  simp [authorize, decode_invalid _ h]

theorem invalid_request_denied (g : Grant) (r : Request) (h : 256 ≤ r.rawRequired) :
    authorize g r = false := by
  cases hg : decode g.rawMask <;> simp [authorize, hg, decode_invalid _ h]

theorem revoked_denied (g : Grant) (r : Request) (h : g.revoked = true) :
    authorize g r = false := by
  cases hg : decode g.rawMask <;> cases hr : decode r.rawRequired <;>
    simp [authorize, hg, hr, boundaryOK, h]

theorem expired_denied (g : Grant) (r : Request) (h : g.untilExclusive ≤ r.now) :
    authorize g r = false := by
  cases hg : decode g.rawMask <;> cases hr : decode r.rawRequired <;>
    simp [authorize, hg, hr, boundaryOK, Nat.not_lt.mpr h]

theorem wrong_boundary_denied (g : Grant) (r : Request) (h : g.boundary ≠ r.expected) :
    authorize g r = false := by
  cases hg : decode g.rawMask <;> cases hr : decode r.rawRequired <;>
    simp [authorize, hg, hr, boundaryOK, h]

def demoBoundary : Boundary := ⟨1,2,3,4,5,6⟩
def demoGrant : Grant := ⟨255,demoBoundary,10,20,true,false⟩
def demoRequest : Request := ⟨5,demoBoundary,11⟩

theorem boundary_examples :
    authorize demoGrant demoRequest = true ∧
    authorize {demoGrant with revoked := true} demoRequest = false ∧
    authorize demoGrant {demoRequest with now := 20} = false ∧
    authorize {demoGrant with rawMask := 256} demoRequest = false ∧
    authorize {demoGrant with rawMask := 1} demoRequest = false ∧
    authorize demoGrant {demoRequest with expected := {demoBoundary with generation := 7}} = false := by
  decide

end Permission104

namespace Deadline105

structure PartyClock where
  party : Nat
  served : Option Nat
  deadline : Option Nat
  validAppeal : Option Bool
  deriving Repr, DecidableEq

def slot (p : PartyClock) : Option Nat :=
  match p.served, p.deadline, p.validAppeal with
  | some s, some d, some false => if s ≤ d then some d else none
  | _, _, _ => none

theorem slot_iff (p : PartyClock) (d : Nat) :
    slot p = some d ↔
      ∃ s, p.served = some s ∧ p.deadline = some d ∧ p.validAppeal = some false ∧ s ≤ d := by
  rcases p with ⟨_,s,t,a⟩
  cases s <;> cases t <;> cases a <;> try simp [slot]
  rename_i s t v
  cases v <;> simp [and_comm] <;> omega

def collect : List PartyClock → Option (List Nat)
  | [] => some []
  | p::ps =>
    match slot p, collect ps with
    | some d, some ds => some (d::ds)
    | _, _ => none

theorem collect_len (ps : List PartyClock) (ds : List Nat) (h : collect ps = some ds) :
    ds.length = ps.length := by
  induction ps generalizing ds with
  | nil => simp [collect] at h; simp [← h]
  | cons p ps ih =>
    cases hp : slot p <;> cases hs : collect ps <;> simp [collect,hp,hs] at h
    subst ds
    simp [ih _ hs]

theorem collect_before_iff (ps : List PartyClock) (now : Nat) :
    (∃ ds, collect ps = some ds ∧ ∀ d ∈ ds, d < now) ↔
      ∀ p ∈ ps, ∃ d, slot p = some d ∧ d < now := by
  induction ps with
  | nil => simp [collect]
  | cons p ps ih =>
    cases hp : slot p with
    | none => simp [collect,hp]
    | some d =>
      cases hs : collect ps with
      | none =>
        constructor
        · rintro ⟨out,hout,_⟩
          simp [collect,hp,hs] at hout
        · intro h
          have tail : ∀ q ∈ ps, ∃ e, slot q = some e ∧ e < now :=
            fun q hq => h q (List.mem_cons_of_mem _ hq)
          obtain ⟨out,hout,_⟩ := ih.mpr tail
          rw [hs] at hout
          contradiction
      | some ds =>
        constructor
        · rintro ⟨out,hout,hall⟩
          have he : d::ds = out := by simpa [collect,hp,hs] using hout
          subst out
          intro q hq
          rcases List.mem_cons.mp hq with eq | rest
          · subst q
            exact ⟨d,hp,hall d List.mem_cons_self⟩
          · have tail := ih.mp ⟨ds,hs,fun x hx => hall x (List.mem_cons_of_mem _ hx)⟩
            exact tail q rest
        · intro h
          have head := h p List.mem_cons_self
          obtain ⟨e,he,helt⟩ := head
          have eq : d = e := Option.some.inj (hp.symm.trans he)
          have tail : ∀ q ∈ ps, ∃ e, slot q = some e ∧ e < now :=
            fun q hq => h q (List.mem_cons_of_mem _ hq)
          obtain ⟨out,hout,hall⟩ := ih.mpr tail
          have hout' : ds = out := Option.some.inj (hs.symm.trans hout)
          subst out
          refine ⟨d::ds,by simp [collect,hp,hs],?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with hh | ht
          · omega
          · exact hall x ht

def lock (ps : List PartyClock) (now : Nat) : Bool :=
  match collect ps with
  | none => false
  | some ds =>
    if h : ds ≠ [] then decide (id (ds.maxOn id h) < now) else false

theorem lock_iff (ps : List PartyClock) (now : Nat) :
    lock ps now = true ↔
      ps ≠ [] ∧ ∀ p ∈ ps, ∃ s d, p.served = some s ∧ p.deadline = some d ∧
        p.validAppeal = some false ∧ s ≤ d ∧ d < now := by
  have convert :
      (∀ p ∈ ps, ∃ d, slot p = some d ∧ d < now) ↔
      (∀ p ∈ ps, ∃ s d, p.served = some s ∧ p.deadline = some d ∧
        p.validAppeal = some false ∧ s ≤ d ∧ d < now) := by
    constructor
    · intro h p hmem
      obtain ⟨d,hd,hlt⟩ := h p hmem
      obtain ⟨s,a,b,c,e⟩ := (slot_iff p d).mp hd
      exact ⟨s,d,a,b,c,e,hlt⟩
    · intro h p hmem
      obtain ⟨s,d,a,b,c,e,hlt⟩ := h p hmem
      exact ⟨d,(slot_iff p d).mpr ⟨s,a,b,c,e⟩,hlt⟩
  rw [← convert, ← collect_before_iff]
  cases hc : collect ps with
  | none => simp [lock,hc]
  | some ds =>
    have he := collect_len ps ds hc
    have nonempty : ds ≠ [] ↔ ps ≠ [] := by
      constructor
      · intro h hp
        exact h (List.length_eq_zero_iff.mp (by simpa [hp] using he))
      · intro h hd
        exact h (List.length_eq_zero_iff.mp (by simpa [hd] using he.symm))
    by_cases h : ds ≠ []
    · have hp := nonempty.mp h
      simp only [lock,hc,dif_pos h,decide_eq_true_eq,Option.some.injEq]
      rw [List.apply_maxOn_lt_iff]
      simp [hp]
    · have hp : ps = [] := by
        exact Classical.byContradiction (fun hn => h (nonempty.mpr hn))
      simp [lock,collect,hp]

theorem empty_denied (now : Nat) : lock [] now = false := by
  simp [lock,collect]

theorem missing_service_denied (ps : List PartyClock) (now : Nat) (p : PartyClock)
    (hmem : p ∈ ps) (h : p.served = none) : lock ps now = false := by
  cases hlock : lock ps now with
  | false => rfl
  | true =>
    obtain ⟨s,d,hs,_⟩ := (lock_iff ps now).mp hlock |>.2 p hmem
    simp [h] at hs

theorem missing_deadline_denied (ps : List PartyClock) (now : Nat) (p : PartyClock)
    (hmem : p ∈ ps) (h : p.deadline = none) : lock ps now = false := by
  cases hlock : lock ps now with
  | false => rfl
  | true =>
    obtain ⟨s,d,hs,hd,_⟩ := (lock_iff ps now).mp hlock |>.2 p hmem
    simp [h] at hd

theorem appeal_not_cleared_denied (ps : List PartyClock) (now : Nat) (p : PartyClock)
    (hmem : p ∈ ps) (h : p.validAppeal ≠ some false) : lock ps now = false := by
  cases hlock : lock ps now with
  | false => rfl
  | true =>
    obtain ⟨s,d,hs,hd,ha,_⟩ := (lock_iff ps now).mp hlock |>.2 p hmem
    exact False.elim (h ha)

theorem unelapsed_denied (ps : List PartyClock) (now : Nat) (p : PartyClock)
    (hmem : p ∈ ps) (d : Nat) (h : p.deadline = some d) (notPast : now ≤ d) :
    lock ps now = false := by
  cases hlock : lock ps now with
  | false => rfl
  | true =>
    obtain ⟨s,t,hs,ht,ha,hst,hlt⟩ := (lock_iff ps now).mp hlock |>.2 p hmem
    have e : d = t := Option.some.inj (h.symm.trans ht)
    omega

def a : PartyClock := ⟨1, some 1,some 16,some false⟩
def b : PartyClock := ⟨2, some 30,some 45,some false⟩

theorem clock_examples :
    lock [a] 17 = true ∧ lock [a,b] 17 = false ∧
    lock [a,b] 45 = false ∧ lock [a,b] 46 = true ∧
    lock [a,{b with deadline := none}] 46 = false ∧
    lock [a,{b with validAppeal := none}] 46 = false ∧
    lock [a,{b with validAppeal := some true}] 46 = false := by decide

end Deadline105
end Route4Gates104105
