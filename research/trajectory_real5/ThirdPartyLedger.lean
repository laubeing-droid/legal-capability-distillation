import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace ThirdPartyLedger
variable {G : Type} [Fintype G] [DecidableEq G]

/-- One legally identified primary loss; G indexes different guarantors.
Recourse is to the guarantor, not an extra payment to the original creditor. -/
structure Ledger (G : Type) where
  primary : ℚ
  direct : ℚ
  waived : ℚ
  guaranteed : G→ℚ
  subrogated : G→ℚ
  reimbursed : G→ℚ

def total (a : G→ℚ) : ℚ := ∑ g,a g

def single (g : G) (v : ℚ) : G→ℚ := fun i=>if i=g then v else 0

theorem total_single (g : G) (v : ℚ) : total (single g v)=v := by
  classical
  simp [total,single]

theorem total_update (a : G→ℚ) (g : G) (v : ℚ) :
    total (fun i=>a i+single g v i)=total a+v := by
  rw [total,Finset.sum_add_distrib,←total,←total,total_single]

theorem total_sub_update (a : G→ℚ) (g : G) (v : ℚ) :
    total (fun i=>a i-single g v i)=total a-v := by
  rw [total,Finset.sum_sub_distrib,←total,←total,total_single]

def originalPaid (s : Ledger G) : ℚ := s.direct+total s.guaranteed
def debtorRemaining (s : Ledger G) : ℚ := s.primary+total s.subrogated

def valid (nominal : ℚ) (cap : G→ℚ) (s : Ledger G) : Prop :=
  0≤s.primary ∧ 0≤s.direct ∧ 0≤s.waived ∧
  s.primary+originalPaid s+s.waived=nominal ∧
  ∀ g,0≤s.guaranteed g ∧ s.guaranteed g≤cap g ∧
      0≤s.subrogated g ∧ 0≤s.reimbursed g ∧
      s.subrogated g+s.reimbursed g≤s.guaranteed g

def start (nominal : ℚ) : Ledger G := ⟨nominal,0,0,fun _=>0,fun _=>0,fun _=>0⟩

theorem start_valid (nominal : ℚ) (cap : G→ℚ) (hn : 0≤nominal) (hc : ∀ g,0≤cap g) :
    valid nominal cap (start nominal) := by
  simp [valid,start,originalPaid,total,hn,hc]

def directAmount (s : Ledger G) (funds : ℚ) := min funds s.primary

def payDirect (s : Ledger G) (funds : ℚ) : Ledger G :=
  let p := directAmount s funds
  {s with primary:=s.primary-p,direct:=s.direct+p}

def releaseAmount (s : Ledger G) (lawfulWaiver : ℚ) := min lawfulWaiver s.primary

def release (s : Ledger G) (lawfulWaiver : ℚ) : Ledger G :=
  let p:=releaseAmount s lawfulWaiver
  {s with primary:=s.primary-p,waived:=s.waived+p}

/-- The cap belongs to this guarantor and the same original loss. Payout is
bounded by current primary outstanding, guarantor legal cap and actual funds.
Only an independently authorised recourse amount (possibly zero) is created. -/
def guaranteedAmount (s : Ledger G) (cap : G→ℚ) (g : G) (funds : ℚ) :=
  min funds (min s.primary (cap g-s.guaranteed g))

def recourseAmount (s : Ledger G) (cap : G→ℚ) (g : G) (funds authorisation : ℚ) :=
  min (guaranteedAmount s cap g funds) authorisation

def payGuarantee (s : Ledger G) (cap : G→ℚ) (g : G) (funds authorisation : ℚ) : Ledger G :=
  let p := guaranteedAmount s cap g funds
  let q := recourseAmount s cap g funds authorisation
  {s with
    primary := s.primary-p
    guaranteed := fun i=>s.guaranteed i+single g p i
    subrogated := fun i=>s.subrogated i+single g q i}

def reimburseAmount (s : Ledger G) (g : G) (funds : ℚ) := min funds (s.subrogated g)

def reimburse (s : Ledger G) (g : G) (funds : ℚ) : Ledger G :=
  let p := reimburseAmount s g funds
  {s with
    subrogated := fun i=>s.subrogated i-single g p i
    reimbursed := fun i=>s.reimbursed i+single g p i}

theorem payDirect_valid (s : Ledger G) (nominal : ℚ) (cap : G→ℚ) (funds : ℚ)
    (h : valid nominal cap s) (hf : 0≤funds) : valid nominal cap (payDirect s funds) := by
  obtain ⟨hp,hd,hw,he,hg⟩ := h
  have h1 : 0≤directAmount s funds := le_min hf hp
  have h2 : directAmount s funds≤s.primary := min_le_right _ _
  refine ⟨sub_nonneg.mpr h2,add_nonneg hd h1,hw,?_,hg⟩
  simp only [payDirect,originalPaid] at *
  linarith

theorem release_valid (s : Ledger G) (nominal : ℚ) (cap : G→ℚ) (amount : ℚ)
    (h : valid nominal cap s) (ha : 0≤amount) : valid nominal cap (release s amount) := by
  obtain ⟨hp,hd,hw,he,hg⟩ := h
  have h1 : 0≤releaseAmount s amount := le_min ha hp
  have h2 : releaseAmount s amount≤s.primary := min_le_right _ _
  refine ⟨sub_nonneg.mpr h2,hd,add_nonneg hw h1,?_,hg⟩
  simp only [release,originalPaid] at *
  linarith

theorem guarantee_bounds (s : Ledger G) (nominal : ℚ) (cap : G→ℚ)
    (g : G) (funds authorisation : ℚ) (h : valid nominal cap s)
    (hf : 0≤funds) (ha : 0≤authorisation) :
    0≤guaranteedAmount s cap g funds ∧ guaranteedAmount s cap g funds≤funds ∧
    guaranteedAmount s cap g funds≤s.primary ∧
    guaranteedAmount s cap g funds≤cap g-s.guaranteed g ∧
    0≤recourseAmount s cap g funds authorisation ∧
    recourseAmount s cap g funds authorisation≤guaranteedAmount s cap g funds ∧
    recourseAmount s cap g funds authorisation≤authorisation := by
  have hp : 0≤guaranteedAmount s cap g funds :=
    le_min hf (le_min h.1 (sub_nonneg.mpr (h.2.2.2.2 g).2.1))
  exact ⟨hp,min_le_left _ _,le_trans (min_le_right _ _) (min_le_left _ _),
    le_trans (min_le_right _ _) (min_le_right _ _),le_min hp ha,min_le_left _ _,min_le_right _ _⟩

theorem payGuarantee_valid (s : Ledger G) (nominal : ℚ) (cap : G→ℚ)
    (g : G) (funds authorisation : ℚ) (h : valid nominal cap s)
    (hf : 0≤funds) (ha : 0≤authorisation) :
    valid nominal cap (payGuarantee s cap g funds authorisation) := by
  obtain ⟨hp,_,hpr,hcap,hq,hqp,_⟩ := guarantee_bounds s nominal cap g funds authorisation h hf ha
  obtain ⟨hprimary,hd,hw,he,hg⟩ := h
  refine ⟨sub_nonneg.mpr hpr,hd,hw,?_,?_⟩
  · simp only [payGuarantee,originalPaid,total_update] at *
    linarith
  · intro i
    obtain ⟨h1,h2,h3,h4,h5⟩ := hg i
    by_cases hi : i=g
    · subst i
      simp [payGuarantee,single]
      exact ⟨add_nonneg h1 hp,by linarith,add_nonneg h3 hq,h4,by linarith⟩
    · simpa [payGuarantee,single,hi] using hg i

theorem reimbursement_valid (s : Ledger G) (nominal : ℚ) (cap : G→ℚ)
    (g : G) (funds : ℚ) (h : valid nominal cap s) (hf : 0≤funds) :
    valid nominal cap (reimburse s g funds) := by
  obtain ⟨hp,hd,hw,he,hg⟩ := h
  have h1 : 0≤reimburseAmount s g funds := le_min hf (hg g).2.2.1
  have h2 : reimburseAmount s g funds≤s.subrogated g := min_le_right _ _
  refine ⟨hp,hd,hw,he,?_⟩
  intro i
  obtain ⟨ha,hb,hc,hh,heq⟩ := hg i
  by_cases hi : i=g
  · subst i
    simp [reimburse,single]
    exact ⟨ha,hb,h2,add_nonneg hh h1,by linarith⟩
  · simpa [reimburse,single,hi] using hg i

theorem original_paid_bound (s : Ledger G) (nominal : ℚ) (cap : G→ℚ)
    (h : valid nominal cap s) : 0≤originalPaid s ∧ originalPaid s≤nominal := by
  obtain ⟨hp,hd,hw,he,hg⟩ := h
  have ht : 0≤total s.guaranteed := Finset.sum_nonneg (fun g _ => (hg g).1)
  exact ⟨add_nonneg hd ht,by linarith⟩

theorem debtor_joint_balance (s : Ledger G) (nominal : ℚ) (cap : G→ℚ)
    (h : valid nominal cap s) :
    0≤debtorRemaining s ∧
    debtorRemaining s+s.direct+total s.reimbursed+s.waived≤nominal := by
  obtain ⟨hp,hd,hw,he,hg⟩ := h
  have hs : 0≤total s.subrogated := Finset.sum_nonneg (fun g _ => (hg g).2.2.1)
  have hb : (∑ g, (s.subrogated g+s.reimbursed g))≤(∑ g,s.guaranteed g) :=
    Finset.sum_le_sum (fun g _ => (hg g).2.2.2.2)
  rw [Finset.sum_add_distrib] at hb
  unfold debtorRemaining originalPaid at *
  exact ⟨add_nonneg hp hs,by unfold total at *; linarith⟩

/-- Actual reimbursement is not a second discharge or receipt for creditor. -/
theorem recourse_not_second_receipt (s : Ledger G) (g : G) (funds : ℚ) :
    originalPaid (reimburse s g funds)=originalPaid s ∧
    (reimburse s g funds).primary=s.primary := ⟨rfl,rfl⟩

theorem guarantee_receipt_exact (s : Ledger G) (cap : G→ℚ) (g : G) (funds auth : ℚ) :
    originalPaid (payGuarantee s cap g funds auth)=originalPaid s+guaranteedAmount s cap g funds := by
  simp only [payGuarantee,originalPaid,total_update]
  ring

theorem loss_release_not_payment (s : Ledger G) (a : ℚ) :
    originalPaid (release s a)=originalPaid s := rfl

inductive Event (G : Type)
  | direct (funds : ℚ)
  | guarantee (g : G) (funds authorisation : ℚ)
  | reimburse (g : G) (funds : ℚ)
  | release (authorised : ℚ)

def nonnegative : Event G → Prop
  | .direct f=>0≤f
  | .guarantee _ f a=>0≤f∧0≤a
  | .reimburse _ f=>0≤f
  | .release a=>0≤a

def applyEvent (cap : G→ℚ) (s : Ledger G) : Event G → Ledger G
  | .direct f=>payDirect s f
  | .guarantee g f a=>payGuarantee s cap g f a
  | .reimburse g f=>reimburse s g f
  | .release a=>release s a

def run (cap : G→ℚ) (s : Ledger G) : List (Event G)→Ledger G
  | []=>s
  | e::es=>run cap (applyEvent cap s e) es

theorem event_invariant (cap : G→ℚ) (nominal : ℚ) (s : Ledger G) (e : Event G)
    (h : valid nominal cap s) (he : nonnegative e) :
    valid nominal cap (applyEvent cap s e) := by
  cases e with
  | direct funds => exact payDirect_valid s nominal cap funds h he
  | guarantee g f a => exact payGuarantee_valid s nominal cap g f a h he.1 he.2
  | reimburse g funds => exact reimbursement_valid s nominal cap g funds h he
  | release a => exact release_valid s nominal cap a h he

theorem run_invariant (cap : G→ℚ) (nominal : ℚ) (s : Ledger G) (es : List (Event G))
    (h : valid nominal cap s) (he : ∀ e∈es,nonnegative e) :
    valid nominal cap (run cap s es) := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih =>
    exact ih _ (event_invariant cap nominal s e h (he e (by simp)))
      (fun a ha=>he a (by simp [ha]))

theorem zero_source_trace (cap : G→ℚ) (nominal : ℚ) (s : Ledger G) (es : List (Event G))
    (h : valid nominal cap s) (he : ∀ e∈es,nonnegative e)
    (hz : ∀ e∈es,match e with | .direct f=>f=0 | .guarantee _ f _=>f=0 | _=>True) :
    originalPaid (run cap s es)=originalPaid s := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    have hv := event_invariant cap nominal s e h (he e (by simp))
    have hr := ih _ hv (fun a ha=>he a (by simp [ha])) (fun a ha=>hz a (by simp [ha]))
    rw [run,hr]
    have hzero := hz e (by simp)
    cases e with
    | direct f =>
      change f=0 at hzero
      subst f
      simp [applyEvent,payDirect,directAmount,originalPaid,h.1]
    | guarantee g f a =>
      change f=0 at hzero
      subst f
      simp only [applyEvent,guarantee_receipt_exact]
      have hb : 0≤min s.primary (cap g-s.guaranteed g) := le_min h.1 (sub_nonneg.mpr (h.2.2.2.2 g).2.1)
      simp [guaranteedAmount,hb]
    | reimburse g f => exact (recourse_not_second_receipt s g f).1
    | release a => exact loss_release_not_payment s a

theorem no_sources_strict_separation (nominal : ℚ) (cap : G→ℚ) (h : 0<nominal)
    (es : List (Event G)) (he : ∀ e∈es,nonnegative e)
    (hz : ∀ e∈es,match e with | .direct f=>f=0 | .guarantee _ f _=>f=0 | _=>True)
    (hc : ∀ g,0≤cap g) :
    originalPaid (run cap (start nominal) es)=0 ∧
    originalPaid (run cap (start nominal) es)<nominal := by
  rw [zero_source_trace cap nominal (start nominal) es (start_valid nominal cap h.le hc) he hz]
  simp [originalPaid,total,start,h]

end ThirdPartyLedger
