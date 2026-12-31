import RelayGate

namespace Horizon
open TaskBridge ActionBank BookClosure
open EndWitness (Seal)
open IndexedGate (Plan)
open Frontier17 (World)
open RelayGate (Rule execute)

-- A specification of what a caller with a closed snapshot supplies.
-- One may take this projection upstream. Physical delivery of a complete
-- snapshot at the promised boundary is a separate obligation.
def restrict (t : Task) (n : Nat) : Task :=
  {t with
    inputs := fun w => (t.inputs w).filter fun z => decide (z.1 ≤ n)
    dispatchClock := fun i => t.dispatchClock (min i n)
    currentPermit := fun i => t.currentPermit (min i n)
    currentOrders := fun i => t.currentOrders (min i n)}

theorem cut (t : Task) (n i : Nat) (h : i ≤ n) :
    atCut (restrict t n) i = atCut t i := by
  have f : (fun w => (((t.inputs w).filter fun z => decide (z.1 ≤ n)).filter
        fun z => decide (z.1 ≤ i)).map Prod.snd) =
      (fun w => ((t.inputs w).filter fun z => decide (z.1 ≤ i)).map Prod.snd) := by
    funext w
    rw [List.filter_filter]
    congr 2
    funext z
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    omega
  simp only [atCut,restrict,f]

theorem point (t : Task) (w : World) (n i : Nat) (h : i ≤ n) :
    tested (restrict t n) w i = tested t w i ∧
      live (restrict t n) w i = live t w i := by
  have a : tested (restrict t n) w i = tested t w i := by
    simp only [tested,cut t n i h]
    rfl
  refine ⟨a,?_⟩
  simp only [live,a,aged,cut t n i h]
  simp only [currentPulse,target,restrict,Nat.min_eq_left h,
    Nat.min_eq_left (show i-1 ≤ n by omega)]
  rfl

private theorem audit (t : Task) (w : World) (d : Packet) (ok : FrontGate.within d = true) :
    checkpoint (restrict t d.last) w d = checkpoint t w d := by
  simp only [checkpoint,(point t w d.last d.last (Nat.le_refl _)).1]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,Bool.and_eq_true]
  apply forall_congr'
  intro l
  apply forall_congr'
  intro hit
  have u : l.serial < d.last := of_decide_eq_true (List.all_eq_true.mp ok l hit)
  apply and_congr Iff.rfl
  simp only [chain,List.all_eq_true]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro v
  have z := List.mem_range.mp v
  rw [(point t w d.last j (by omega)).2]

private theorem issue (t : Task) (w : World) (d : Packet) (ps : List RawReply.Proof)
    (c : CheckCost.Tariff) :
    FrontGate.issue (restrict t d.last) w d ps c = FrontGate.issue t w d ps c := by
  cases e : FrontGate.within d with
  | false =>
    cases u : closed d <;> simp [FrontGate.issue,e,u]
  | true =>
    rw [FrontGate.same,FrontGate.same]
    simp only [release,audit t w d e,cost,filing,cut t d.last d.last (Nat.le_refl _)]
    rfl

theorem snapshot (r : Rule) (p : Plan) (s : Seal) (t : Task) (g i : Nat)
    (d : Packet) (ps : List RawReply.Proof) (c : CheckCost.Tariff) :
    execute r p s (restrict t d.last) g i d ps c = execute r p s t g i d ps c := by
  simp only [RelayGate.replacement,IndexedGate.replacement,FrontGate.execute,issue]
  rfl

theorem insensitive (r : Rule) (p : Plan) (s : Seal) (t u : Task) (g i : Nat)
    (d : Packet) (ps : List RawReply.Proof) (c : CheckCost.Tariff)
    (same : restrict t d.last = restrict u d.last) :
    execute r p s t g i d ps c = execute r p s u g i d ps c := by
  rw [← snapshot r p s t,← snapshot r p s u,same]

end Horizon
