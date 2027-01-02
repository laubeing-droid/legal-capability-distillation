import WireGraph28
import DepthWires29
import TypedSharedGraph
import Std

namespace BridgeClamps138
open PortMeet26 WireGraph28

-- Names are the source roles in S058; numeric old role identifiers must be
-- supplied by a frozen catalog, not guessed by this checker.
inductive Role where
  | earnestValidCap | restitutionPrincipal | accruedGenInterest
  | penaltyBase | execDoubleIntBase | repayment | creditorExpense | other (name : String)
  deriving DecidableEq, Repr

inductive Dim where
  | scalar | money (currency : String) | duration (unit : String) | rate (basis : String)
  deriving DecidableEq, Repr

-- No implicit retyping of returned principal or accrued interest as a punishment base.
def separated (a b : Role) : Bool :=
  !((a == .restitutionPrincipal || a == .accruedGenInterest) &&
    (b == .penaltyBase || b == .execDoubleIntBase)) &&
  !(a == .creditorExpense && b == .repayment)

structure Accounts where
  debit : Nat
  credit : Nat
  deriving DecidableEq, Repr

structure ReceiptBinding where
  area : Nat
  rev : Nat
  epoch : Nat
  origin : Nat
  stage : Nat
  deriving DecidableEq

structure Catalog (n : Nat) where
  scope : Scope
  dimensions : Nat → Option Dim
  roles : Nat → Option Role
  accountOwner : Nat → Option Nat
  actualAccounts : Fin n → Option Accounts
  inputAccounts : Nat → Fin n → Option Accounts
  outputAccounts : Nat → Fin n → Option Accounts
  actualReceipt : Fin n → Option ReceiptBinding
  formalInput : Nat → Fin n → Bool
  signedInput : Nat → Fin n → Option Port
  signedOutput : Nat → Fin n → Option Port
  initialFunds : Nat → Nat

def owned (c : Catalog n) (p : Port) (a : Accounts) : Bool :=
  decide (c.accountOwner a.debit=some p.payer ∧ c.accountOwner a.credit=some p.payee)

def accounted (c : Catalog n) (p : Port) (actual expected : Option Accounts) : Bool :=
  match actual,expected with
  | some a,some e => decide (a=e) && owned c p a
  | _,_ => false

def receiptOK (c : Catalog n) (i : Fin n) (t : Token) : Bool :=
  match c.actualReceipt i with
  | none => false
  | some r => decide (r.area=t.tag.area ∧ r.rev=t.tag.rev ∧ r.epoch=t.tag.epoch ∧
      r.origin=t.origin ∧ r.stage=t.tag.receipt)

def semanticFits (c : Catalog n) (a b : Port) : Bool :=
  match c.dimensions a.unitId,c.dimensions b.unitId,c.roles a.role,c.roles b.role with
  | some d,some e,some ra,some rb => decide (d=e) && separated ra rb
  | _,_,_,_ => false

def inputCheck (c : Catalog n) (b : Book n) (v : Node n) (p : Fin n×Port) : Bool :=
  let t:=b p.1
  decide (c.signedInput v.key p.1=some p.2) &&
  fits c.scope t.tag p.2 && semanticFits c t.tag p.2 &&
  accounted c t.tag (c.actualAccounts p.1) (c.inputAccounts v.key p.1) &&
  receiptOK c p.1 t && (!c.formalInput v.key p.1 || decide (3≤p.2.grade))

def outputCheck (c : Catalog n) (b : Book n) (v : Node n) (i : Fin n) : Bool :=
  let t:=b i
  decide (c.signedOutput v.key i=some t.tag) &&
  (c.dimensions t.tag.unitId).isSome && (c.roles t.tag.role).isSome &&
  accounted c t.tag (c.actualAccounts i) (c.outputAccounts v.key i) &&
  receiptOK c i t

theorem input_all_clamps (c : Catalog n) (b : Book n) (v : Node n) (p : Fin n×Port)
    (h : inputCheck c b v p=true) :
    let t:=b p.1
    c.signedInput v.key p.1=some p.2 ∧
    t.tag.area=c.scope.area ∧ p.2.area=c.scope.area ∧
    t.tag.rev=c.scope.rev ∧ p.2.rev=c.scope.rev ∧
    (∃ d, c.dimensions t.tag.unitId=some d ∧ c.dimensions p.2.unitId=some d) ∧
    (∃ ra rb, c.roles t.tag.role=some ra ∧ c.roles p.2.role=some rb ∧
        (t.tag.role,p.2.role)∈c.scope.roles ∧ separated ra rb=true) ∧
    t.tag.payer=p.2.payer ∧ t.tag.payee=p.2.payee ∧
    (∃ a, c.actualAccounts p.1=some a ∧ c.inputAccounts v.key p.1=some a ∧
      c.accountOwner a.debit=some t.tag.payer ∧ c.accountOwner a.credit=some t.tag.payee) ∧
    p.2.grade≤t.tag.grade ∧ (c.formalInput v.key p.1=true→3≤t.tag.grade) ∧
    t.tag.epoch=p.2.epoch ∧ p.2.receipt≤t.tag.receipt ∧
    (∃ r,c.actualReceipt p.1=some r ∧ r.area=t.tag.area ∧ r.rev=t.tag.rev ∧
      r.epoch=t.tag.epoch ∧ r.origin=t.origin ∧ r.stage=t.tag.receipt) := by
  simp only [inputCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hs,hf⟩,hd⟩,ha⟩,hr⟩,hg⟩:=h
  simp only [fits,decide_eq_true_eq] at hf
  rcases hf with ⟨h1,h2,h3,h4,_,hrole,hpy,hpe,hgrade,he,hm⟩
  refine ⟨hs,h1,h2,h3,h4,?_,?_,hpy,hpe,?_,hgrade,?_,he,hm,?_⟩
  · unfold semanticFits at hd
    cases hda : c.dimensions (b p.1).tag.unitId <;>
      cases hdb : c.dimensions p.2.unitId <;>
      cases hra : c.roles (b p.1).tag.role <;> cases hrb : c.roles p.2.role <;>
      simp_all [decide_eq_true_eq]
  · unfold semanticFits at hd
    cases hda : c.dimensions (b p.1).tag.unitId <;>
      cases hdb : c.dimensions p.2.unitId <;>
      cases hra : c.roles (b p.1).tag.role <;> cases hrb : c.roles p.2.role <;>
      simp_all [decide_eq_true_eq]
  · unfold accounted at ha
    cases ha1 : c.actualAccounts p.1 <;> cases ha2 : c.inputAccounts v.key p.1 <;>
      simp_all [owned,Bool.and_eq_true,decide_eq_true_eq] <;> grind
  · intro ht
    simp [ht] at hg
    omega
  · unfold receiptOK at hr
    cases hrr : c.actualReceipt p.1 <;> simp_all [decide_eq_true_eq]

theorem output_bound_identities (c : Catalog n) (b : Book n) (v : Node n) (i : Fin n)
    (h : outputCheck c b v i=true) :
    c.signedOutput v.key i=some (b i).tag ∧
    (∃ d,c.dimensions (b i).tag.unitId=some d) ∧
    (∃ r,c.roles (b i).tag.role=some r) ∧
    (∃ a,c.actualAccounts i=some a ∧ c.outputAccounts v.key i=some a ∧
      c.accountOwner a.debit=some (b i).tag.payer ∧ c.accountOwner a.credit=some (b i).tag.payee) := by
  simp only [outputCheck,Bool.and_eq_true,decide_eq_true_eq,Option.isSome_iff_exists] at h
  rcases h with ⟨⟨⟨⟨hs,hd⟩,hr⟩,ha⟩,_⟩
  refine ⟨hs,hd,hr,?_⟩
  unfold accounted at ha
  cases ha1 : c.actualAccounts i <;> cases ha2 : c.outputAccounts v.key i <;>
    simp_all [owned,Bool.and_eq_true,decide_eq_true_eq] <;> grind

def fundsOK (c : Catalog n) (b : Book n) (s : Stock n) : Bool :=
  decide ((s.map fun i=>(b i).origin).Nodup) &&
  s.all (fun i=>decide (c.initialFunds (b i).origin=(b i).units))

def strictGraph (c : Catalog n) (b : Book n) (s : Stock n) (g : Graph n) : Bool :=
  guardGraph c.scope b s g && fundsOK c b s &&
  g.all (fun v=>v.ports.all (inputCheck c b v) && v.give.all (outputCheck c b v))

def schedulesChecked (c : Catalog n) (b : Book n) (s : Stock n) (g : Graph n) : List (Graph n) :=
  if strictGraph c b s g then schedules c.scope b s g else []

theorem same_budget_coverage (c : Catalog n) (b : Book n) (s : Stock n) (g w : Graph n) :
    w∈schedulesChecked c b s g ↔ strictGraph c b s g=true ∧ w.Perm g ∧ Top s w := by
  by_cases h : strictGraph c b s g=true
  · have hg : guardGraph c.scope b s g=true := by
      simp only [strictGraph,Bool.and_eq_true] at h
      exact h.1.1
    simp [schedulesChecked,h,exactSchedules,hg]
  · simp [schedulesChecked,h]

theorem all_source_funds_conserved (c : Catalog n) (b : Book n) (s : Stock n) (g w : Graph n)
    (h : w∈schedulesChecked c b s g) (k : Nat) :
    amount k (s.map b) = amount k ((remain s w).map b) := by
  have H: w∈schedules c.scope b s g:=by
    obtain ⟨hg,hp,ht⟩:=(same_budget_coverage _ _ _ _ _).mp h
    simp only [strictGraph,Bool.and_eq_true] at hg
    exact (exactSchedules _ _ _ _ _).mpr ⟨hg.1.1,hp,ht⟩
  exact conservedThrough _ _ _ _ (graphTrace _ _ _ _ _ H).1 k

theorem source_ledger_exact (c : Catalog n) (b : Book n) (s : Stock n)
    (h : fundsOK c b s=true) (i : Fin n) (hi : i∈s) :
    amount (b i).origin (s.map b)=c.initialFunds (b i).origin := by
  simp only [fundsOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  have main : ∀ (xs:Stock n), (xs.map fun j=>(b j).origin).Nodup →
      i∈xs → amount (b i).origin (xs.map b)=(b i).units := by
    intro xs
    induction xs with
    | nil=>simp
    | cons j xs ih=>
      intro hn hm
      simp only [List.map_cons,List.nodup_cons,List.mem_cons] at hn hm
      rcases hm with e|e
      · subst j
        have hz : amount (b i).origin (xs.map b)=0 := by
          apply absent
          simpa [List.map_map,Function.comp_def] using hn.1
        simp [amount,hz]
      · have ne : (b j).origin≠(b i).origin := by
          intro q
          apply hn.1
          exact List.mem_map.mpr ⟨i,e,q.symm⟩
        simp [amount,ne,ih hn.2 e]
  exact (main s h.1 hi).trans (h.2 i hi).symm

def shares (k : Nat) (b : Book n) (xs : Stock n) : List Nat :=
  xs.map fun i=>if (b i).origin=k then (b i).units else 0

theorem shares_sum (k : Nat) (b : Book n) (xs : Stock n) :
    (shares k b xs).sum = amount k (xs.map b) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [shares,List.map_cons,List.sum_cons,amount] at *; rw [ih]

-- Exact rational normalized shares have common denominator of actual incoming
-- source balance. No rounded or signed fictitious money fractions.
theorem actual_fanout_weight_one (c : Catalog n) (b : Book n) (v : Node n) (k : Nat)
    (h : checked c.scope b v=true)
    (positive : 0<amount k ((takeIds v).map b)) :
    let den:=amount k ((takeIds v).map b)
    0<den ∧ (shares k b v.give).sum=den ∧
    ∀ i∈v.give,(if (b i).origin=k then (b i).units else 0)≤den := by
  have hl : legal c.scope (call b v [])=true := by
    simp only [checked,Bool.and_eq_true] at h
    exact h.1
  have balance := PortMeet26.balance c.scope (call b v []) hl k
  have eq : amount k ((takeIds v).map b)=amount k (v.give.map b) := by
    simpa [src,dst,used,call,takeIds,List.map_map,Function.comp_def] using balance
  refine ⟨positive,(shares_sum k b v.give).trans eq.symm,?_⟩
  intro i hi
  rw [eq,←shares_sum]
  have hm : (if (b i).origin=k then (b i).units else 0) ∈ shares k b v.give := List.mem_map.mpr ⟨i,hi,rfl⟩
  have aux : ∀ (a : Nat) (xs : List Nat), a∈xs→a≤xs.sum := by
    intro a xs
    induction xs with
    | nil=>simp
    | cons x xs ih=>
      intro ha
      simp only [List.mem_cons] at ha
      simp only [List.sum_cons]
      rcases ha with e|e
      · omega
      · have hh:=ih e
        omega
  exact aux _ _ hm

-- Two original error archetypes really reject, irrespective of principal amount.
theorem restitution_and_interest_not_penalty :
    separated .restitutionPrincipal .penaltyBase=false ∧
    separated .accruedGenInterest .execDoubleIntBase=false := by decide
theorem creditor_expense_not_debtor_repayment :
    separated .creditorExpense .repayment=false := by decide

-- Actual JC ULM13 arithmetic fragment: lit/add/sub/scale ONLY. In the
-- admitted homogeneous subset, intermediate dimensional declarations agree
-- with actual keys. Semantic quantities and funding tokens are not the same.
structure Q where
  dim : Dim
  val : Rat
  deriving DecidableEq, Repr

inductive Expr where
  | lit (q : Q)
  | add (a b : Expr)
  | sub (a b : Expr)
  | scale (k : Rat) (a : Expr)
  deriving Repr

def combine (subtract : Bool) (a b : Q) : Option Q :=
  if a.dim=b.dim then some ⟨a.dim,if subtract then a.val-b.val else a.val+b.val⟩ else none
def scaleQ (k : Rat) (a : Q) : Q := ⟨a.dim,a.val*k⟩

def eval : Expr → Option Q
  | .lit q=>some q
  | .add a b=>do let x←eval a; let y←eval b; combine false x y
  | .sub a b=>do let x←eval a; let y←eval b; combine true x y
  | .scale k a=>(eval a).map (scaleQ k)

inductive RawOp (n : Nat) where
  | lit (q : Q)
  | add (a b : Fin n)
  | sub (a b : Fin n)
  | scale (k : Rat) (a : Fin n)
  deriving Repr

def RawOp.inputs : RawOp n→Stock n
  | .lit _=>[]
  | .add a b | .sub a b=>[a,b]
  | .scale _ a=>[a]

abbrev Table (n : Nat) (α : Type) := Fin n→Option α

def setTable (t : Table n α) (i : Fin n) (v : Option α) : Table n α :=
  fun j=> if j=i then v else t j

def interpret (t : Table n Q) : RawOp n→Option Q
  | .lit q=>some q
  | .add a b=>do let x←t a; let y←t b; combine false x y
  | .sub a b=>do let x←t a; let y←t b; combine true x y
  | .scale k a=>(t a).map (scaleQ k)

def lower (t : Table n Expr) : RawOp n→Option Expr
  | .lit q=>some (.lit q)
  | .add a b=>do let x←t a; let y←t b; some (.add x y)
  | .sub a b=>do let x←t a; let y←t b; some (.sub x y)
  | .scale k a=>(t a).map (.scale k)

def evalTable (t : Table n Expr) : Table n Q := fun i=>(t i).bind eval

theorem lower_step_exact (t : Table n Expr) (o : RawOp n) :
    (lower t o).bind eval=interpret (evalTable t) o := by
  cases o with
  | lit=>rfl
  | add a b=>cases h : t a <;> cases g : t b <;> simp [lower,evalTable,interpret,h,g,eval]
  | sub a b=>cases h : t a <;> cases g : t b <;> simp [lower,evalTable,interpret,h,g,eval]
  | scale k a=>cases h : t a <;> simp [lower,evalTable,interpret,h,eval]

theorem eval_set (t : Table n Expr) (i : Fin n) (x : Option Expr) :
    evalTable (setTable t i x)=setTable (evalTable t) i (x.bind eval) := by
  funext j
  by_cases h:j=i <;> simp [evalTable,setTable,h]

abbrev Rows (n : Nat) := List (Fin n×RawOp n)

def run : Table n Q→Rows n→Table n Q
  | t,[]=>t
  | t,(i,o)::rs=>run (setTable t i (interpret t o)) rs

def compile : Table n Expr→Rows n→Table n Expr
  | t,[]=>t
  | t,(i,o)::rs=>compile (setTable t i (lower t o)) rs

theorem exact_expression_lowering (t : Table n Expr) (rs : Rows n) :
    evalTable (compile t rs)=run (evalTable t) rs := by
  induction rs generalizing t with
  | nil=>rfl
  | cons r rs ih=>rcases r with ⟨i,o⟩; simp only [compile,run]; rw [ih,eval_set,lower_step_exact]

def safeInteger (q : Q) : Bool :=
  decide (-9007199254740991≤q.val.num ∧ q.val.num≤9007199254740991 ∧ q.val.den≤9007199254740991)
def rounding (q : Q) : Bool :=
  match q.dim with
  | .money _=>decide (q.val.den≠1)
  | _=>false

def finalCheck (q : Option Q) : Option (Q×Bool) := do
  let x←q
  if safeInteger x then some (x,rounding x) else none

theorem exact_final_result (t : Table n Expr) (rs : Rows n) (i : Fin n) :
    finalCheck ((compile t rs i).bind eval) = finalCheck (run (evalTable t) rs i) := by
  exact congrArg finalCheck (congrFun (exact_expression_lowering t rs) i)

-- Payable funds are nonnegative integer tokens only. The real signed
-- arithmetic catalog is supplied by ID: no newly invented operator is admitted.
def quantity (c : Catalog n) (b : Book n) (i : Fin n) : Option Q :=
  (c.dimensions (b i).tag.unitId).map fun d=>⟨d,(b i).units⟩

def boundaryTerms (c : Catalog n) (b : Book n) (s : Stock n) : Table n Expr :=
  fun i=>if i∈s then (quantity c b i).map Expr.lit else none

structure ArithmeticCatalog (n : Nat) where
  row : Nat→Fin n→Option (RawOp n)

def frozenRows (a : ArithmeticCatalog n) (v : Node n) : Option (Rows n) :=
  v.give.mapM fun i=>do
    let o←a.row v.key i
    if o.inputs.all (fun j=>decide (j∈takeIds v)) then pure (i,o) else none

def frozenProgram (a : ArithmeticCatalog n) (w : Graph n) : Option (Rows n) :=
  (w.mapM (frozenRows a)).map List.flatten

def checkedProgram (c : Catalog n) (a : ArithmeticCatalog n) (b : Book n) (s : Stock n)
    (g w : Graph n) : Bool :=
  decide (w∈schedulesChecked c b s g) &&
  match frozenProgram a w with
  | none=>false
  | some rs=>
    let result:=run (evalTable (boundaryTerms c b s)) rs
    (s++w.flatMap Node.give).all fun i=>
      match quantity c b i with
      | none=>false
      | some q=>decide (result i=some q) && safeInteger q

theorem accepted_program_refines (c : Catalog n) (a : ArithmeticCatalog n) (b : Book n) (s : Stock n)
    (g w : Graph n) (h : checkedProgram c a b s g w=true) :
    w∈schedulesChecked c b s g ∧
    ∃ rs,frozenProgram a w=some rs ∧
      ∀ i∈s++w.flatMap Node.give, ∃ q,quantity c b i=some q ∧
        finalCheck ((compile (boundaryTerms c b s) rs i).bind eval)=some (q,rounding q) := by
  simp only [checkedProgram,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1,?_⟩
  cases e:frozenProgram a w with
  | none=>simp [e] at h
  | some rs=>
    refine ⟨rs,rfl,?_⟩
    intro i hi
    have p := h.2
    simp only [e,List.all_eq_true] at p
    have pp:=p i hi
    cases qh:quantity c b i with
    | none=>simp [qh] at pp
    | some q=>
      simp only [qh,Bool.and_eq_true,decide_eq_true_eq] at pp
      exact ⟨q,rfl,by rw [exact_final_result,pp.1]; simp [finalCheck,pp.2]⟩

-- Two legal interpretations can differ even at the same currency and amount.
theorem actual_currency_mismatch (x y : Rat) :
    combine false ⟨.money "CNY",x⟩ ⟨.money "USD",y⟩=none := by
  simp [combine]
theorem exact_money_rounding_example :
    finalCheck (eval (.scale (1/3) (.lit ⟨.money "CNY",2⟩))) =
      some (⟨.money "CNY",2/3⟩,true) := by decide +kernel

end BridgeClamps138
