import RelayPrice

namespace RelayJoint
open RelayGate RelayPrice TaskBridge ActionBank
open BookClosure (Packet Certified Accurate closed roster)
open IndexedGate (Plan merge)
open Frontier17 (World)
open EndWitness (Seal tag)
open CallPlan (resolve calls)

-- Registration and merge select exactly the same world and ordered events
-- for authority checking, receipt checking and the cost replay.
theorem joint (x : Rate) (r : Rule) (p : Plan) (s : Seal) (t : Task) (g i : Nat)
    (d : Packet) (ps : List RawReply.Proof) (c : CheckCost.Tariff)
    (xs : List Event) (ok : execute r p s t g i d ps c = some xs) :
    s = tag t g i d ∧ EventOrder.Covers s.limit d.left d.right ∧
    merge p d = some xs ∧ xs.map Event.serial = List.range s.limit ∧
    (xs.map Event.serial).Nodup ∧ (∀ e, e ∈ xs ↔ e ∈ d.left ∨ e ∈ d.right) ∧
    execute r p s (Horizon.restrict t d.last) g i d ps c = some xs ∧
    ∃ ws w, (RiskValue.groups t.original.task.job.c)[g]? = some ws ∧
      ws[i]? = some w ∧ resolve s t g i d = some w ∧
      original p t w d = true ∧ roster [target t w] xs = true ∧
      ReceiptGate.inspect [] xs = true ∧ RawReply.attest xs ps = true ∧
      ValidAt t w d.last ∧ Certified (target t w) xs ∧ Accurate [target t w] d xs ∧
      cost t w d xs ps c ≤ t.budget ∧ (calls t w d).length ≤ s.limit+1 ∧
      (total x r p s t g i d true < total x r p s t g i d false ↔
        cheaper x (charge x r p t w d xs)) ∧
      (∀ l ∈ d.statement, l.key = target t w ∧ Finality.HasReply xs ps l ∧
        ∀ j ≤ l.serial, (j,true) ∈ calls t w d ∧ LiveAt t w j) := by
  have old := (replacement _ _ _ _ _ _ _ _ _).symm.trans ok
  obtain ⟨a,b,h,y,z,e,_,ws,w,u,v,f,V,C,A,B,L,_,all⟩ :=
    SlotJoint.joint (retained x) _ _ _ _ _ _ _ _ _ old
  have rel : release t w d ps c = some xs := by
    obtain ⟨_,w',_,_,f',q⟩ := CallPlan.locate _ _ _ _ _ _ _ _ _ old
    rw [f] at f'
    exact Option.some.inj f' ▸ q
  obtain ⟨_,verified,proofs,_⟩ := (criterion _ _ _ _ _ _).mp rel
  have good := ((BookClosure.gate _ _ _).mp verified).2
  simp only [BookClosure.check,Bool.and_eq_true] at good
  have prior : original p t w d = true := by
    cases k : original p t w d
    · simp [execute,accept,f,h,authorized,k] at ok
    · rfl
  refine ⟨a,b,h,y,z,e,(Horizon.snapshot _ _ _ _ _ _ _ _ _).trans ok,
    ws,w,u,v,f,prior,good.1.1.1,good.1.1.2,proofs,V,C,A,B,L,?_,all⟩
  rw [comparison,audit,f,h]

def units : GroupBill.Price := ⟨1,1,1,1,1,1,1⟩

-- Upstream prices already include merging the replicas, the inventory
-- and the selected checks. The 4 covers one scan plus its own filter.
def quote (copy extra : Nat) : Rate :=
  ⟨{SlotJoint.quote 7 with per := fun _ => ⟨0,4,2,2⟩},units,
    {EchoBill.unit with copy := copy},1,1,0,extra⟩

def width (t : Task) := (GroupBill.members t).length
def stamps (t : Task) := WorkUnion.bill (fun w => (t.inputs w).length) (GroupBill.members t)
def cuts (t : Task) (w : World) (d : Packet) := (calls t w d).length - 1

-- Count neither prefix copies nor receipt replay as mandatory savings.
-- With at least four cuts and four rows the group saving alone can pay
-- for the two selectors, the probe, room for extra work and 2N more units.
private theorem margin (m k n : Nat) (rows : 4 ≤ m) (visits : 4 ≤ k) (size : n ≤ 2*k) :
    m + (1+m+3*m) + k + 3*n + 2 < k*(3*m)+n := by
  have b := Nat.mul_le_mul_left (k-4) rows
  have h : k*m = (k-4)*m+4*m := by
    rw [← Nat.add_mul,Nat.sub_add_cancel visits]
  have f : k*(3*m) = 3*(k*m) := by rw [Nat.mul_left_comm]
  rw [Nat.mul_comm (k-4) 4] at b
  omega

theorem strictRange (r : Rule) (p : Plan) (s : Seal) (t : Task) (g i : Nat)
    (d : Packet) (ps : List RawReply.Proof) (c : CheckCost.Tariff)
    (xs : List Event) (ok : execute r p s t g i d ps c = some xs)
    (w : World) (row : resolve s t g i d = some w)
    (plan : share r p d = true) (index : fold r d = true)
    (stable : GroupReuse.guard t d.last = true)
    (rows : 4 ≤ width t) (visits : 4 ≤ cuts t w d)
    (volume : stamps t ≤ 3*width t) (size : d.last ≤ 2*cuts t w d)
    (copy extra : Nat) (over : extra ≤ width t) :
    total (quote copy extra) r p s t g i d true <
      total (quote copy extra) r p s t g i d false := by
  obtain ⟨a,_,h,y,_,_,_,_,u,_,_,hu,yes,reg,inspect,_,_,_,_,_,_,net,_⟩ :=
    joint (quote copy extra) _ _ _ _ _ _ _ _ _ _ ok
  rw [row] at hu
  have eq := Option.some.inj hu
  subst u
  have len : xs.length = d.last := by
    rw [a] at y
    simpa [tag] using congrArg List.length y
  have attempt : GroupReuse.attempted p t w d = true := by
    have ap := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp yes).1)
    have use := (Bool.and_eq_true_iff.mp plan).1
    rw [IndexedGate.ordered] at h
    simp [GroupReuse.attempted,h,ap.1,ap.2,use]
  have hit : GroupReuse.hit p t w d = true := by simp [GroupReuse.hit,attempt,stable]
  have q := GroupBill.account units p t w d
  simp only [hit,if_true] at q
  have budget : GroupBill.inspect units p t w d ≤ 1+width t+3*width t := by
    have b := GroupBill.preflight t d.last
    have hi := Nat.le_trans b.2.2.1 volume
    simp only [GroupBill.inspect,attempt,if_true,units,Nat.one_mul]
    exact Nat.add_le_add (Nat.add_le_add_left b.2.1 1) hi
  let rate := {EchoBill.unit with copy := copy}
  have low : d.last ≤ EchoBill.old rate (target t w) xs := by
    have b := EchoBill.lower rate [] xs inspect
    simp only [EchoBill.old,reg,if_true,rate,EchoBill.unit,len,Nat.one_mul] at b ⊢
    omega
  have high : EchoBill.fresh rate (target t w) xs ≤ 3*d.last := by
    have b := (EchoBill.changed rate (target t w) {} xs).2
    simp only [EchoBill.fresh,reg,if_true]
    rw [len] at b
    exact b
  have full : GroupBill.full units t = 3*width t := by
    simp only [GroupBill.full,units,width]
    omega
  apply net.mpr
  have gap := margin _ _ _ rows visits size
  change cheaper (quote copy extra) (charge (quote copy extra) r p t w d xs)
  simp only [charge,yes,if_true,group,history,plan,index,cheaper,quote,
    q.2.1,q.2.2,full]
  change extra + (GroupBill.inspect units p t w d + (3*width t + cuts t w d*1)) +
      EchoBill.fresh rate (target t w) xs + (1+1) <
    0 + (3*width t + cuts t w d*(3*width t)) + EchoBill.old rate (target t w) xs
  omega

end RelayJoint
