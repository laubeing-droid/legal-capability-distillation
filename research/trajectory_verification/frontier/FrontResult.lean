import ScanCost

namespace FrontResult
open ActionBank TaskBridge BookClosure FrontGate CutScan CutBill ScanCost
open EndWitness (Seal tag pinned)
open DispatchBook (Line)
open RawReply (Proof)
open CheckCost (Tariff)

-- Each demand really reaches its endpoint on a successful scan.
theorem reached {α : Type} (q : Query α) (xs : List α) (ok : baseline q xs = true) :
    demands q xs = xs.map fun x => (x,q.width x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have a : q.key x = true ∧ (List.range (q.width x)).all q.read = true ∧
        baseline q xs = true := by
      simpa only [baseline,List.all_cons,Bool.and_eq_true,and_assoc] using ok
    have b : (probe q.read 0 (q.width x)).1 = true := by
      rw [(span _ _ _).1,← List.range_eq_range',a.2.1]
    have m := (span _ _ _).2.2.2.1 b
    simp only [demands,step,a.1,if_true,Nat.sub_zero,b,m,Nat.zero_add,ih a.2.2,List.map_cons]

theorem included {α : Type} (q : Query α) (xs : List α) (ok : baseline q xs = true)
    (x : α) (m : x ∈ xs) (j : Nat) (lt : j < q.width x) :
    j ∈ hits (log q true 0 xs) := by
  rw [(coverage q xs).2.1,reached q xs ok,List.mem_range]
  clear ok
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.map_cons,high]
    rcases List.mem_cons.mp m with rfl | mem
    · omega
    · have := ih mem
      omega

-- The same admitted row, its ordered messages and the two actual
-- demand schedules. Settlement and execution quotes remain separate.
theorem joint (p : Quotes) (s : Seal) (t : Task) (g i : Nat)
    (d : Packet) (ps : List Proof) (c : Tariff) (xs : List Event)
    (ok : FrontGate.execute s t g i d ps c = some xs) :
    s = tag t g i d ∧ EventOrder.Covers s.limit d.left d.right ∧
    (∀ fast, (meter fast p s t g i d ps c).1 = some xs) ∧
    ((meter true p s t g i d ps c).2 < (meter false p s t g i d ps c).2 ↔
      win p s t g i d ps) ∧
    ∃ ws ∈ RiskValue.groups t.original.task.job.c, ∃ w ∈ ws,
      let k := target t w
      let q := query t w
      let reads := hits (log q true 0 d.statement)
      release t w d ps c = some xs ∧ ValidAt t w d.last ∧
      Certified k xs ∧ Accurate [k] d xs ∧ cost t w d xs ps c ≤ t.budget ∧
      reads = List.range (high (demands q d.statement)) ∧
      reads.length ≤ s.limit ∧
      (∀ j, j ∈ hits (log q false 0 d.statement) ↔ j ∈ reads) ∧
      (∀ l ∈ d.statement, l.key = k ∧ Finality.HasReply xs ps l ∧
        ∀ j ≤ l.serial, j ∈ reads ∧ LiveAt t w j) := by
  have a := (EndWitness.binding _ _ _ _ _ _ _ _).mp
    ((replacement s t g i d ps c).symm.trans ok)
  refine ⟨a.1,a.2.2.1,fun f => (replay f _ _ _ _ _ _ _ _).trans ok,
    cheaper _ _ _ _ _ _ _ _,?_⟩
  obtain ⟨ws,reg,w,m,issued,v,y,_⟩ := registered _ _ _ _ _ _ _ a.2.1
  obtain ⟨_,_,_,_,_,_,accounts,_,_,each,_,_,price,_⟩ :=
    TaskBridge.joint t w ws reg m d ps c xs issued
  have b := bounded t w d (necessary _ _ _ _ _ _ issued)
  have pass := ((TaskBridge.criterion _ _ _ _ _ _).mp issued).1
  rw [← equivalent,identical _ _ _ (by intro j e; omega)] at pass
  have sc := (Bool.and_eq_true_iff.mp pass).2
  refine ⟨ws,reg,w,m,issued,v,y,accounts,price,b.2.2.1,?_,b.2.2.2.2.2,?_⟩
  · rw [a.1]
    exact b.2.2.2.1
  · intro l line
    obtain ⟨key,liveAt,receipt⟩ := each l line
    exact ⟨key,receipt,fun j h => ⟨included _ _ sc l line j (Nat.lt_succ_of_le h),liveAt j h⟩⟩

open BatchCases (packet business proofs tariff events)
open EndWitness (d7 d8)

def prices (extra : Nat) : Quotes :=
  let rate : Price Line := ⟨fun _ => 1,fun l i => l.paid + i⟩
  ⟨115,4,6,rate,rate,fun _ => 1,24,22,25,extra⟩

-- Same independent watermark for the full row and both damaged packets.
theorem trial :
    let s := tag business 0 3 packet
    let a := fun t d => FrontGate.execute s t 0 3 d proofs tariff
    let low := {business with budget := 271}
    a business packet = some events ∧ a low packet = none ∧
    a business d7 = none ∧ a business d8 = none := by
  simp only [replacement,pinned]
  have z : tag business 0 3 packet ≠ tag business 0 3 d7 := by decide +kernel
  have h : tag business 0 3 packet = tag business 0 3 d8 := rfl
  have y : tag business 0 3 packet = tag {business with budget := 271} 0 3 packet := rfl
  exact ⟨by rw [if_true]; exact BatchCases.combined.1,
    by rw [if_pos y]; exact BatchCases.combined.2.1,
    by rw [if_neg z],by rw [if_pos h]; exact EndWitness.lostTail.2⟩

theorem pricesFlip :
    let s := tag business 0 3 packet
    let r := fun f t extra => meter f (prices extra) s t 0 3 packet proofs tariff
    let q := query business (fun _ => true)
    let low := {business with budget := 271}
    hits (log q false 0 packet.statement) = [0,1,2,3,4,5,0] ∧
    hits (log q true 0 packet.statement) = [0,1,2,3,4,5] ∧
    r false business 3 = (some events,357) ∧ r true business 3 = (some events,339) ∧
    r true business 22 = (some events,358) ∧
    r false low 3 = (none,357) ∧ r true low 3 = (none,339) := by
  have h : closed packet = some events := BatchCases.trace.1
  simp only [meter,ScanCost.locate,h]
  decide +kernel

end FrontResult
