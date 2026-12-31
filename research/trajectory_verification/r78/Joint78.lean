import Ledger78
import Score78
import Repair78

namespace Joint78
open Bill78 Score78

-- Separate the input to the decision from the independent reference
-- and any subsequent callback. Unit weights here agree with Score78.
structure Review where
  receipts : Receipt78.Input
  threshold : Int
  reference : Option Int
  direct : Ledger78.Ledger
  initial : Ledger78.Ledger
  rescue : Option (Ledger78.Ledger × Option Bool)

def view (docs : Receipt78.Input) (t : Int) : Score78.Input :=
  match Receipt78.conservNetFlow docs with
  | none => ⟨true,0,0,t⟩
  | some b => ⟨false,b.1,b.2,t⟩

def trial (r : Review) : Ledger78.Trial :=
  ⟨1,r.direct,r.initial,r.rescue.map Prod.fst⟩

def record (r : Review) : Audit :=
  let c := Ledger78.charge (trial r)
  ⟨view r.receipts r.threshold,r.reference,r.rescue.map Prod.snd,c.direct,c.main,c.extra⟩

-- A different independently validated pack on the same required event
-- universe, or a verified choice of actual events for the two mentions.
def conforms : Receipt78.Input → Int → Prop
  | .documented a _,z => ∃ other, Receipt78.known a other = some (z,z)
  | .unnumbered _ xs _,z =>
    ∃ i j p, xs = [(i,p),(j,p)] ∧ Receipt78.possible p.amount z

theorem enclosure (docs : Receipt78.Input) (b : Receipt78.Band) (z : Int)
    (ok : Receipt78.conservNetFlow docs = some b) (ref : conforms docs z) :
    b.1 ≤ z ∧ z ≤ b.2 := by
  cases docs with
  | documented a ds =>
    obtain ⟨other,h⟩ := ref
    have eq := Receipt78.conserved (a:=a) (xs:=ds) ok h
    rw [eq]
    exact ⟨Int.le_refl _,Int.le_refl _⟩
  | unnumbered s xs vs =>
    obtain ⟨i,j,p,obs,h⟩ := ref
    obtain ⟨u,v,q,e,_,_,_,_,_,_,bound⟩ := Receipt78.pairHull (s:=s)
      (observed:=xs) (verified:=vs) ok
    rw [obs] at e
    simp only [List.cons.injEq,Prod.mk.injEq] at e
    exact bound z (e.1.2 ▸ h)

-- The auditor may not provide a missing reference for an accepted pack.
-- Neither labels nor reference results are available to view.
def origin (r : Review) : Prop :=
  match r.reference with
  | none => Receipt78.conservNetFlow r.receipts = none
  | some z => conforms r.receipts z

theorem sound (r : Review) (evidence : origin r) (v : Bool)
    (give : primary (record r).input = some v) : verdict (record r) = some v := by
  simp only [record,view,primary] at give
  have same : (record r).input.threshold = r.threshold := by
    simp only [record,view]
    split <;> rfl
  unfold verdict
  rw [same]
  change r.reference.map (fun x => decide (x ≤ r.threshold)) = some v
  cases ok : Receipt78.conservNetFlow r.receipts with
  | none => simp [ok] at give
  | some b =>
    simp only [ok,Bool.false_eq_true,if_false] at give
    unfold origin at evidence
    cases ref : r.reference with
    | none => simp [ref,ok] at evidence
    | some z =>
      simp only [ref] at evidence
      have ⟨l,u⟩ := enclosure _ _ z ok evidence
      have h := (Receipt78.crossing b.1 b.2 _ (Int.le_trans l u)).2.2 v give z l u
      exact congrArg some h

theorem aligned (rs : List Review) :
    (rs.map record).map book = (rs.map trial).map Ledger78.charge := by
  induction rs with
  | nil => rfl
  | cons r rs h =>
    rw [List.map_cons,List.map_cons,List.map_cons,List.map_cons,h]
    rcases r with ⟨_,_,_,_,_,o⟩
    cases o <;> rfl

-- Combine the independent truth check, exposure bound and conditional
-- resource criterion for this same set of records, even on failed calls.
theorem reviewed (rs : List Review) (w : Nat) (evidence : ∀ r ∈ rs, origin r) :
    (∀ r ∈ rs, ∀ v, primary (record r).input = some v → verdict (record r) = some v) ∧
    count solved (rs.map record) ≤ count correct (rs.map record) + limit (rs.map record) w ∧
    (∀ fixed, (∃ N, ∀ n, N ≤ n → amortized ((rs.map record).map book) fixed n) ↔
      ∀ d, ((rs.map trial).map (fun t => t.mass * Ledger78.actual t d)).sum <
        ((rs.map trial).map (fun t => t.mass * Ledger78.bill t.teacher d)).sum) := by
  refine ⟨fun r h => sound r (evidence r h),(exposure _ _).1,fun fixed => ?_⟩
  rw [aligned,finiteBatches,Ledger78.comparison]

-- A cheaper system can still fabricate every missing answer.
def bad : Audit :=
  ⟨⟨false,100,100,200⟩,none,none,fun _ => 10,fun _ => 1,fun _ => 0⟩

theorem costsAlone :
    limit [bad] 0 = 0 ∧ rate fabricated absent [bad] = some (1,1) ∧
    cheaper ([bad].map book) := by
  exact ⟨rfl,rfl,fun _ => (show 1 < 10 by decide)⟩

-- The lower-level resumption function does not authenticate its argument.
-- A stale or fabricated cache is outside the scope of resumeExact.
theorem injectedCache :
    let s : Repair78.Chain Nat Nat := .step ⟨1,fun i => some (i+1),3⟩ .done
    let old : Repair78.Token Nat := ⟨10,[1]⟩
    let forged : Repair78.Record Nat := ⟨some ⟨99,[1,1]⟩,3,[[1,1]]⟩
    (Repair78.resume s old old forged).1 ≠ Repair78.replay s old := by
  decide

-- Exact integer reconstruction under a single combined prefill, serial
-- calls and one small window per five primary cases. No hardware claim.
theorem arithmetic :
    let teacher : Ledger78.Call := ⟨⟨20000000000,4*60*4096,1,100000⟩,0,16500,400⟩
    let main : Ledger78.Call := ⟨⟨8000000000,300000,1,60000⟩,0,16000,50⟩
    let window : Ledger78.Call := ⟨main.model,0,128,10⟩
    Ledger78.fullFlops teacher = 816391333888000 ∧
    Ledger78.fullHbmBytes teacher = 8689670000000 ∧
    5 * Ledger78.fullFlops main + Ledger78.fullFlops window = 5*295884957960000 ∧
    5 * Ledger78.fullHbmBytes main + Ledger78.fullHbmBytes window = 5*474654056000 ∧
    138 + 10*128 + Ledger78.prev 10 = 1463 ∧ 1463 - 1418 = 45 := by
  decide +kernel

end Joint78
