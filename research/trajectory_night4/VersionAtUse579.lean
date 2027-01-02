import VersionNotice
namespace VersionAtUse579
open VersionNotice

structure Window where
  lo : Nat
  hi : Nat

structure Adoption where
  obj : Nat
  ver : Nat
  recipient : Nat
  useDate : Nat
  effective : Window
  deliberation : Window
  negotiation : Window
  lawfulContent : Window
  notice : Window
  ruleConfirmed : Bool

def windowFor (a : Adoption) : Item → Window
  | .cond _ _ 0 => a.deliberation
  | .cond _ _ 1 => a.negotiation
  | .cond _ _ _ => a.lawfulContent
  | .notice _ _ _ => a.notice

def upperAt (w : Window) (t : Nat) := min w.hi (t+1)

def scanOne (a : Adoption) (es : List Entry) (it : Item) : Bool :=
  let w := windowFor a it
  hasPosIn w.lo (upperAt w a.useDate) es it &&
    !(hasNegIn w.lo (upperAt w a.useDate) es it)

def gate (a : Adoption) (es : List Entry) : Bool :=
  a.ruleConfirmed && decide (a.effective.lo ≤ a.useDate ∧ a.useDate < a.effective.hi) &&
  (requiredItems a.obj a.ver a.recipient).all (scanOne a es)

theorem scanOne_iff (a : Adoption) (es : List Entry) (it : Item) :
    scanOne a es it = true ↔
    HasPosIn (windowFor a it).lo (upperAt (windowFor a it) a.useDate) es it ∧
    ¬ HasNegIn (windowFor a it).lo (upperAt (windowFor a it) a.useDate) es it := by
  simp only [scanOne,Bool.and_eq_true,Bool.not_eq_true']
  rw [hasPosIn_true_iff]
  cases eq : hasNegIn (windowFor a it).lo (upperAt (windowFor a it) a.useDate) es it
  · simp only [Bool.false_eq_true,false_iff,not_false_eq_true,and_true]
    have hn : ¬ HasNegIn (windowFor a it).lo (upperAt (windowFor a it) a.useDate) es it := by
      intro h; have t := (hasNegIn_true_iff _ _ _ _).mpr h; rw [eq] at t; contradiction
    simp [hn]
  · have hn := (hasNegIn_true_iff _ _ _ _).mp eq
    simp [hn]

theorem gate_iff (a : Adoption) (es : List Entry) :
    gate a es = true ↔ a.ruleConfirmed = true ∧ a.effective.lo ≤ a.useDate ∧
      a.useDate < a.effective.hi ∧ ∀ it ∈ requiredItems a.obj a.ver a.recipient,
        HasPosIn (windowFor a it).lo (upperAt (windowFor a it) a.useDate) es it ∧
        ¬ HasNegIn (windowFor a it).lo (upperAt (windowFor a it) a.useDate) es it := by
  simp [gate,Bool.and_eq_true,List.all_eq_true,scanOne_iff,and_assoc]

theorem required_nonempty_four (a : Adoption) :
    (requiredItems a.obj a.ver a.recipient).length = 4 := rfl

theorem notice_positive_by_use (a : Adoption) (es : List Entry) (h : gate a es = true) :
    ∃ e ∈ es, e.item = .notice a.obj a.ver a.recipient ∧ e.sign = .pos ∧
      a.notice.lo ≤ e.time ∧ e.time < a.notice.hi ∧ e.time ≤ a.useDate := by
  obtain ⟨_,_,_,all⟩ := (gate_iff a es).mp h
  have p := (all (.notice a.obj a.ver a.recipient) (by simp [requiredItems])).1
  obtain ⟨e,he,hk,hs,hw⟩ := p
  change a.notice.lo ≤ e.time ∧ e.time < min a.notice.hi (a.useDate+1) at hw
  exact ⟨e,he,hk,hs,hw.1,by omega,by omega⟩

theorem no_post_use_notice (a : Adoption) (es : List Entry)
    (h : ∀ e ∈ es, e.item = .notice a.obj a.ver a.recipient → e.sign = .pos → a.useDate < e.time) :
    gate a es = false := by
  cases g : gate a es
  · rfl
  · obtain ⟨e,he,hk,hs,_,_,ht⟩ := notice_positive_by_use a es g
    have bad := h e he hk hs
    omega

theorem old_version_notice_not_enough (a : Adoption) (es : List Entry) (oldVer : Nat)
    (v : oldVer ≠ a.ver)
    (hn : ∀ e ∈ es, e.sign = .pos → e.item = .cond a.obj a.ver 0 ∨
      e.item = .cond a.obj a.ver 1 ∨ e.item = .cond a.obj a.ver 2 ∨
      e.item = .notice a.obj oldVer a.recipient) : gate a es = false := by
  cases g : gate a es
  · rfl
  · obtain ⟨e,he,hk,hs,_,_,_⟩ := notice_positive_by_use a es g
    have z := hn e he hs
    rw [hk] at z
    simp [v,Ne.symm v] at z

def demo : Adoption := ⟨1,2,7,5,⟨4,10⟩,⟨0,4⟩,⟨0,4⟩,⟨0,6⟩,⟨0,10⟩,true⟩
def demoEs : List Entry :=
  [⟨.cond 1 2 0,.pos,2⟩,⟨.cond 1 2 1,.pos,2⟩,
    ⟨.cond 1 2 2,.pos,3⟩,⟨.notice 1 2 7,.pos,9⟩]

theorem adoption_date_actual_counterexample :
    gate demo demoEs = false ∧ gate {demo with useDate := 9} demoEs = true ∧
    gate demo (demoEs.take 3 ++ [⟨.notice 1 1 7,.pos,4⟩]) = false ∧
    gate demo (demoEs.take 3 ++ [⟨.notice 1 2 7,.pos,4⟩]) = true ∧
    gate demo [] = false := by decide

theorem pre_effective_procedure_valid_example :
    gate demo (demoEs.take 3 ++ [⟨.notice 1 2 7,.pos,4⟩]) = true ∧
    demo.deliberation.lo < demo.effective.lo := by decide
end VersionAtUse579
