import VersionAtUse579
import VestingPortfolio
namespace AccruedRights579
open VersionAtUse579

structure Key where
  holder : Nat
  period : Nat
  kind : Nat
  rightId : Nat
deriving DecidableEq

structure Right where
  key : Key
  amount : Nat
deriving DecidableEq

def aggregate (k : Key) (xs : List Right) : Nat :=
  ((xs.filter fun r => decide (r.key = k)).map Right.amount).sum

def preserves (old next : List Right) : Bool :=
  old.all fun r => decide (aggregate r.key old ≤ aggregate r.key next)

def changeAllowed (a : Adoption) (es : List VersionNotice.Entry) (old next : List Right) : Bool :=
  gate a es && preserves old next

theorem preserves_iff (old next : List Right) :
    preserves old next = true ↔ ∀ r ∈ old, aggregate r.key old ≤ aggregate r.key next := by
  simp [preserves,List.all_eq_true]

theorem change_iff (a : Adoption) (es : List VersionNotice.Entry) (old next : List Right) :
    changeAllowed a es old next = true ↔ gate a es = true ∧
      ∀ r ∈ old, aggregate r.key old ≤ aggregate r.key next := by
  simp [changeAllowed,Bool.and_eq_true,preserves_iff]

theorem protected_key_must_remain (old next : List Right) (r : Right)
    (hr : r ∈ old) (hp : 0 < aggregate r.key old)
    (h : preserves old next = true) : 0 < aggregate r.key next := by
  have le := (preserves_iff old next).mp h r hr
  omega

theorem distinct_holder_period_kind_not_spent (k1 k2 : Key) (n : Nat) (h : k1 ≠ k2) :
    aggregate k1 [⟨k2,n⟩] = 0 := by
  have h' := Ne.symm h
  simp [aggregate,h']

-- The existing old ledger interface is retained, plus quantitative
-- multiplicity in the frozen detailed book.
def jointLawful (a : Adoption) (es : List VersionNotice.Entry) (old next : List Right)
    (e : VestingPortfolio.Entry) (credit : Nat) : Prop :=
  changeAllowed a es old next = true ∧ VestingPortfolio.protectedAt e credit

theorem joint_preserves_each (a : Adoption) (es : List VersionNotice.Entry) (old next : List Right)
    (e : VestingPortfolio.Entry) (credit : Nat) (h : jointLawful a es old next e credit) :
    gate a es = true ∧
    (∀ r ∈ old, aggregate r.key old ≤ aggregate r.key next) ∧
    Bridges3.above e.observation.floor
      ⟨e.observation.held.amount + credit,e.observation.held.rights⟩ := by
  obtain ⟨g,all⟩ := (change_iff a es old next).mp h.1
  exact ⟨g,all,h.2⟩

def leave : Key := ⟨7,1,0,3⟩
def performance : Key := ⟨7,1,1,4⟩
def oldBook : List Right := [⟨leave,1⟩,⟨leave,1⟩,⟨performance,8⟩]

theorem set_dedup_cannot_cut_rights :
    preserves oldBook [⟨leave,1⟩,⟨performance,8⟩] = false ∧
    preserves oldBook [⟨leave,2⟩,⟨performance,8⟩] = true ∧
    preserves oldBook [⟨⟨7,2,0,3⟩,2⟩,⟨performance,8⟩] = false := by decide

theorem notice_ok_not_erase_old_book :
    let es := demoEs.take 3 ++ [⟨.notice 1 2 7,.pos,4⟩]
    gate demo es = true ∧ changeAllowed demo es oldBook [] = false ∧
    changeAllowed demo es oldBook [⟨leave,2⟩,⟨performance,8⟩] = true := by decide
end AccruedRights579
