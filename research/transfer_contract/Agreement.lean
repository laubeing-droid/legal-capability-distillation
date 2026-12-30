import Bandwidth
import Fitting
import Kernel17
import Regression

namespace Agreement
open Clocked Bridge Flow Journeys EndToEnd LegalAnonymizer.Spec.DistillationBound
variable {f : Origin.Image} {Y J K : Type} [DecidableEq J]
variable (d : Rig f J) (a : Slice f) (chart : Window.Chart f)
variable (book : Meaning.Book f) (row : Kernel17.Row f) (limit : Kernel17.Limit) (F : Int)

-- The same independently held value, responder score, readout and address.
structure Claim (z : Input f) : Prop where
  source : Meaning.Guarantee d a chart book z
  parsed : Meaning.recover chart book (Meaning.key chart book z) =
    some (Meaning.state chart book z,front z)
  kernel : Kernel17.Cert d row F limit z
  compare : ∃ v, book.audit (Meaning.state chart book z) row.target = some v ∧
    iabs (Kernel17.out row (Bridge.score d z) - v) ≤ limit.error + book.bias ∧
    iabs (Cut.score a (Panel.coordinate a chart.k z) row.target - v) ≤ a.c.noise + book.bias ∧
    iabs (Kernel17.out row (Bridge.score d z) -
      Cut.score a (Panel.coordinate a chart.k z) row.target) ≤ limit.error + a.c.noise

theorem joined (b : Meaning.check d a chart book = true)
    (kernel : Kernel17.check d chart row F limit = true)
    {g : Panel.Registry f Y} {x : State f Y} {E : Int}
    (atRow : Panel.Hit d a chart g F E x)
    (same : ∀ i j, Cut.score a j i = Panel.value a j i) :
    Claim d a chart book row limit F x.1 := by
  have parsed := Meaning.transfer d a chart book atRow b
  have run := Kernel17.verify d chart row F limit kernel atRow
  obtain ⟨v,mem,base,est⟩ := parsed.errors row.target
  refine ⟨parsed,Meaning.restored d a chart book parsed,run,v,mem,
    Kernel17.point d row F limit run base,?_,?_⟩
  · rw [same]; exact est
  · rw [same]
    apply Kernel17.point d row F limit run
    rw [iabs_sub_comm]
    exact (atRow.result row.target).2

variable (q : Clocked.Task f Y K)

-- This includes every unchosen but lawful action and its possible receipts.
def chain : (State f Y → Prop) → State f Y → Walk.Log f Y → Prop
  | s, x, [] => Reach q s ∧ s x ∧ Claim d a chart book row limit F x.1
  | s, x, (i,o,y)::l => Reach q s ∧ s x ∧ Claim d a chart book row limit F x.1 ∧
      q.rights x i ∧ q.transfer x i o y ∧ chain (next q s i o) y l

omit [DecidableEq J] in
theorem along (ok : ∀ s, Reach q s → ∀ x, s x → Claim d a chart book row limit F x.1)
    {n s x t u z} (path : Done q n s x t u z) (rs : Reach q s) (hx : s x) :
    chain d a chart book row limit F q s x t ∧ rerun q s (publicLog t) = u := by
  induction path with
  | stop => exact ⟨⟨rs,hx,ok _ rs _ hx⟩,rfl⟩
  | @step n s x i o y t u z _ legal mv _ ih =>
    have hy : next q s i o y := ⟨x,hx,mv⟩
    have r : Reach q (next q s i o) := .advance rs legal ⟨y,hy⟩
    have tail := ih r hy
    exact ⟨⟨rs,hx,ok _ rs _ hx,(legal x hx).1.1,mv,tail.1⟩,tail.2⟩

end Agreement
