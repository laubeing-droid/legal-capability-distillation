import Balance12
import Std
namespace CapacityLegal221

inductive Role where
  | subrogation | revocation | constructionDirect | capitalAdditional | capitalSupplement
deriving DecidableEq

inductive Destination where
  | creditor | estate | executionProcedure
deriving DecidableEq

-- Return-to-estate is independent of later collection authority.
def destination : Role → Destination
  | .subrogation => .creditor
  | .revocation => .estate
  | .constructionDirect => .creditor
  | .capitalAdditional => .executionProcedure
  | .capitalSupplement => .executionProcedure

def subrogationCap (mainDebt subDebt : Nat) : Nat := (Balance12.portions mainDebt subDebt).1

theorem subrogation_cap_iff (m s x : Nat) :
    x ≤ subrogationCap m s ↔ x ≤ m ∧ x ≤ s := by
  simp [subrogationCap,Balance12.portions,Nat.le_min]

theorem revocation_no_direct_priority :
    destination .revocation = .estate ∧ destination .revocation ≠ .creditor := by decide

structure DebtEdge where
  assetPool : Nat
  edgeId : Nat
  capacity : Nat
  verifiedLegal : Bool
deriving DecidableEq

def allAllowed (pool : Nat) (edges : List DebtEdge) : Bool :=
  edges.all (fun e => e.verifiedLegal && decide (e.assetPool = pool))

def flowCap (pool : Nat) (limit : Nat) (edges : List DebtEdge) : Nat :=
  if allAllowed pool edges then edges.foldl (fun s e => min s e.capacity) limit else 0

theorem foldCap_iff (edges : List DebtEdge) (limit x : Nat) :
    x ≤ edges.foldl (fun s e => min s e.capacity) limit ↔
      x ≤ limit ∧ ∀ e ∈ edges, x ≤ e.capacity := by
  induction edges generalizing limit with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons,ih,Nat.le_min,List.mem_cons]
    constructor
    · rintro ⟨⟨hl,he⟩,ht⟩
      exact ⟨hl,fun a ha => by rcases ha with rfl | h; exact he; exact ht a h⟩
    · rintro ⟨hl,ha⟩
      exact ⟨⟨hl,ha e (Or.inl rfl)⟩,fun a h => ha a (Or.inr h)⟩

theorem path_capacity_exact (pool limit x : Nat) (edges : List DebtEdge)
    (h : allAllowed pool edges = true) :
    x ≤ flowCap pool limit edges ↔ x ≤ limit ∧ ∀ e ∈ edges, x ≤ e.capacity := by
  simpa [flowCap,h] using foldCap_iff edges limit x

theorem unsupported_edge_block (pool limit : Nat) (edges : List DebtEdge)
    (h : allAllowed pool edges = false) : flowCap pool limit edges = 0 := by
  simp [flowCap,h]

structure Draw where
  pool : Nat
  claim : Nat
  receipt : Nat
  authorized : Bool
  amount : Nat
deriving DecidableEq

-- Same upstream receivable or unpaid capital is one account, irrespective of beneficiary.
structure Account where
  pool : Nat
  left : Nat
  receipts : List Nat
deriving DecidableEq

def allowed (a : Account) (d : Draw) : Bool :=
  d.authorized && decide (d.pool = a.pool ∧ d.receipt ∉ a.receipts ∧ d.amount ≤ a.left)

def step (a : Account) (d : Draw) : Account :=
  if allowed a d then ⟨a.pool,a.left-d.amount,d.receipt::a.receipts⟩ else a

def applied (a : Account) (d : Draw) : Nat :=
  if allowed a d then d.amount else 0

def run : Account → List Draw → Account
  | a,[] => a
  | a,d::ds => run (step a d) ds

def total : Account → List Draw → Nat
  | _,[] => 0
  | a,d::ds => applied a d + total (step a d) ds

theorem step_balance (a : Account) (d : Draw) :
    (step a d).left + applied a d = a.left := by
  unfold step applied
  cases h : allowed a d
  · simp
  · have cap : d.amount ≤ a.left := by
      simp [allowed,Bool.and_eq_true] at h
      exact h.2.2.2
    simp
    omega

theorem upstream_no_duplicate (a : Account) (ds : List Draw) :
    (run a ds).left + total a ds = a.left := by
  induction ds generalizing a with
  | nil => simp [run,total]
  | cons d ds ih =>
    have h := ih (step a d)
    have b := step_balance a d
    simp only [run,total]; omega

theorem receipt_cannot_apply_twice_immediately (a : Account) (d : Draw) :
    applied (step a d) d = 0 := by
  cases h : allowed a d
  · simp [applied,step,h]
  · rw [step,if_pos h]
    simp [applied,allowed]

theorem receipts_preserved_step (a : Account) (d : Draw) (r : Nat)
    (hr : r ∈ a.receipts) : r ∈ (step a d).receipts := by
  unfold step
  split <;> simp [hr]

theorem receipts_preserved_run (a : Account) (ds : List Draw) (r : Nat)
    (hr : r ∈ a.receipts) : r ∈ (run a ds).receipts := by
  induction ds generalizing a with
  | nil => exact hr
  | cons d ds ih => exact ih (step a d) (receipts_preserved_step a d r hr)

theorem receipt_cannot_apply_again (a : Account) (d : Draw) (ds : List Draw)
    (h : allowed a d = true) : applied (run (step a d) ds) d = 0 := by
  have hm : d.receipt ∈ (step a d).receipts := by simp [step,h]
  have hr := receipts_preserved_run (step a d) ds d.receipt hm
  simp [applied,allowed,hr]

theorem shared_two_paths_not_two_caps :
    let a : Account := ⟨1,100,[]⟩
    let ds : List Draw := [⟨1,10,1,true,70⟩,⟨1,11,2,true,70⟩,⟨1,11,3,true,30⟩]
    total a ds = 100 ∧ (run a ds).left = 0 ∧
    total a [⟨1,10,1,true,70⟩,⟨2,11,2,true,30⟩] = 70 := by decide

theorem chain_bottleneck_example :
    flowCap 1 90 [⟨1,1,60,true⟩,⟨1,2,80,true⟩,⟨1,3,45,true⟩] = 45 ∧
    flowCap 1 90 [⟨1,1,0,true⟩,⟨1,2,80,true⟩] = 0 := by decide

inductive ItemKind where | constructionPrice | interest | penalty | damage | nonpriceDeposit
deriving DecidableEq

def lienBase (items : List (ItemKind × Nat)) : Nat :=
  ((items.filter fun x => decide (x.1 = .constructionPrice)).map Prod.snd).sum

theorem excluded_not_lien (items : List (ItemKind × Nat)) (k : ItemKind) (n : Nat)
    (h : k ≠ .constructionPrice) : lienBase ((k,n)::items) = lienBase items := by
  simp [lienBase,h]

theorem construction_price_only_example :
    lienBase [(.constructionPrice,100),(.interest,12),(.penalty,8),(.damage,20),(.nonpriceDeposit,7)] = 100 := by decide
end CapacityLegal221
