import GroupReuse

namespace GroupBill
open Frontier17 (World)
open PulseRun (Pulse)
open BookClosure (Packet)
open IndexedGate (Plan)
open TaskBridge (Task atCut)
open GroupReuse (hit attempted)
open CallPlan (calls Call)
open WorkUnion (bill)

-- Per-visit tariffs for the group component only. Each applicable
-- tariff includes the work inside that visit, not just its dispatch.
structure Price where
  feed : Nat
  integrity : Nat
  affordable : Nat
  setup : Nat
  row : Nat
  stamp : Nat
  lookup : Nat

-- Audit of the two nested short circuits. Include the first mismatch.
private def tags (last : Nat) : List (Nat × Pulse) → Bool × Nat
  | [] => (true,0)
  | z::zs =>
    if GroupReuse.clear last z then
      let q := tags last zs
      (q.1,q.2+1)
    else (false,1)

private def rows (t : Task) (last : Nat) : List World → Bool × Nat × Nat
  | [] => (true,0,0)
  | w::ws =>
    let k := tags last (t.inputs w)
    if k.1 then
      let q := rows t last ws
      (q.1,q.2.1+1,k.2+q.2.2)
    else (false,1,k.2)

def members (t : Task) := (RiskValue.groups t.original.task.job.c).flatten
def meter (t : Task) (last : Nat) := rows t last (members t)

private theorem tagCount (last : Nat) (xs : List (Nat × Pulse)) :
    let q := tags last xs
    q.1 = xs.all (GroupReuse.clear last) ∧ q.2 ≤ xs.length ∧
    (q.1 = true → q.2 = xs.length) := by
  induction xs with
  | nil => simp [tags]
  | cons z xs ih =>
    cases h : GroupReuse.clear last z <;> simp [tags,h] at * <;> grind

theorem preflight (t : Task) (last : Nat) :
    let m := meter t last
    let ws := members t
    let total := bill (fun w => (t.inputs w).length) ws
    m.1 = GroupReuse.guard t last ∧ m.2.1 ≤ ws.length ∧ m.2.2 ≤ total ∧
    (m.1 = true → m.2 = (ws.length,total)) := by
  have z : GroupReuse.guard t last =
      (members t).all (fun w => (t.inputs w).all (GroupReuse.clear last)) := by
    simp [GroupReuse.guard,members]
  dsimp only [meter]
  rw [z]
  generalize members t = ws
  induction ws with
  | nil => simp [rows,bill]
  | cons w ws ih =>
    have a := tagCount last (t.inputs w)
    cases h : (tags last (t.inputs w)).1 <;>
      simp only [rows,h,bill,if_true,if_false,Bool.false_eq_true,List.map_cons,
        List.length_cons,List.sum_cons,List.all_cons] at * <;> grind

def inspect (x : Price) (p : Plan) (t : Task) (w : World) (d : Packet) :=
  if attempted p t w d then
    let r := (meter t d.last).2
    x.setup + x.row*r.1 + x.stamp*r.2
  else 0

-- seen includes the first integrity failure. Only intact rows enter
-- affordability. The older unshared evaluator acquires their feed twice.
def each (x : Price) (p : Plan) (t : Task) (j : Call) :=
  let g := (LivePrice.tally t j.1).2
  (x.feed + x.integrity)*g.1 +
    (x.affordable + (if p.shareLive then 0 else x.feed))*g.2

def before (x : Price) (p : Plan) (t : Task) (w : World) (d : Packet) :=
  bill (each x p t) (calls t w d)

def after (x : Price) (p : Plan) (t : Task) (w : World) (d : Packet) :=
  inspect x p t w d +
    (if hit p t w d then
       bill (fun j : Call => if j.2 then x.lookup else each x p t j) (calls t w d)
     else before x p t w d)

def full (x : Price) (t : Task) :=
  (x.feed+x.integrity)*(members t).length + x.affordable*(members t).length

private theorem allRows (x : Price) (p : Plan) (t : Task) (w : World) (d : Packet)
    (h : hit p t w d = true) (j : Call) (le : j.1 ≤ d.last) :
    each x p t j = full x t := by
  unfold hit attempted at h
  rw [(IndexedGate.sameControls p t w d).2] at h
  simp only [FrontGate.prior,Bool.and_eq_true_iff] at h
  have ok := h.1.1.1.2.2
  have a := GroupReuse.inherited t d.last j.1 h.2
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1 le
  have u := LivePrice.groupCount t j.1
  have b := u.1.trans ((LiveOnce.groups _ _ _).symm.trans a)
  have c : (LivePrice.tally t j.1).2.2 = (members t).length :=
    (LivePrice.population t.original (atCut t j.1) t.plan (members t)).2.2.2.2 b
  simp only [each,u.2.2.2 b,c,h.1.2,if_true,Nat.add_zero,full]

-- No successful issue premise. A rejection at an attempted send is
-- included in the list, including a revoked ticket at the first cut.
theorem account (x : Price) (p : Plan) (t : Task) (w : World) (d : Packet) :
    let k := (calls t w d).length - 1
    let fee := inspect x p t w d
    if hit p t w d then
      k ≤ d.last ∧ before x p t w d = full x t + k*full x t ∧
      after x p t w d = fee + (full x t + k*x.lookup)
    else after x p t w d = fee + before x p t w d := by
  dsimp only
  split
  · next yes =>
    have h := yes
    unfold hit attempted at h
    rw [(IndexedGate.sameControls p t w d).2] at h
    simp only [FrontGate.prior,Bool.and_eq_true_iff] at h
    let q := FrontGate.query t w
    let ns := CutBill.hits (CutScan.log q true 0 d.statement)
    have z : calls t w d = (d.last,false)::ns.map (fun i => (i,true)) := by
      simp only [calls,h.1.1.1.1,if_true,CallPlan.requests,h.1.1.1.2.1,h.1.1.1.2.2,
        h.1.1.2,Bool.true_and]
      rfl
    have c := FrontGate.bounded t w d h.1.1.2
    have b : ns.length ≤ d.last := c.2.2.2.1
    have f : ∀ n ∈ ns, n ≤ d.last := by
      intro n m
      change n ∈ CutBill.hits (CutScan.log q true 0 d.statement) at m
      rw [c.2.2.1] at m
      unfold ns at b
      rw [c.2.2.1,List.length_range] at b
      exact Nat.le_trans (Nat.le_of_lt (List.mem_range.mp m)) b
    have sum : ∀ ks : List Nat, (∀ n ∈ ks, n ≤ d.last) →
        bill (each x p t) (ks.map (fun i => (i,true))) = ks.length * full x t ∧
        bill (fun j : Call => if j.2 then x.lookup else each x p t j)
          (ks.map (fun i => (i,true))) = ks.length * x.lookup := by
      intro ks m
      induction ks with
      | nil => simp [bill]
      | cons n ks ih =>
        obtain ⟨l,r⟩ := ih (fun i a => m i (List.mem_cons_of_mem _ a))
        have a := allRows x p t w d yes (n,true) (m n List.mem_cons_self)
        simp only [bill,List.map_cons,List.sum_cons,a,if_true,List.length_cons,Nat.succ_mul]
          at l r ⊢
        omega
    obtain ⟨l,r⟩ := sum ns f
    have y := allRows x p t w d yes (d.last,false) (Nat.le_refl _)
    simp only [after,yes,if_true,before,z,List.length_cons,List.length_map,
      Nat.add_sub_cancel,bill,List.map_cons,List.sum_cons,Bool.false_eq_true,if_false,y]
      at l r ⊢
    exact ⟨b,by rw [l],by rw [r]⟩
  · next no => simp [after,no]

open BatchCases (business)

-- Only the first input of the third, non-selected member arrives at 1.
def late : Task :=
  {business with
    inputs := fun g => if g 0 || !(g 1) then business.inputs g
      else (business.inputs g).modify 0 (fun a => (1,a.2))}

def revoked : Task := {business with currentPermit := fun n =>
  if n = 2 then {(business.currentPermit n) with slots := []} else business.currentPermit n}

theorem counterchecks :
    let w : World := fun _ => true
    meter business 8 = (true,4,12) ∧
    (members late).map (fun g => (late.inputs g).map Prod.fst) =
      [[0,0,0],[0,0,0],[1,0,0],[0,0,0]] ∧
    meter late 8 = (false,3,7) ∧
    LiveOnce.tested late w 8 = true ∧ LiveOnce.live late w 0 = false ∧
    LiveOnce.live late w 1 = true ∧ LivePrice.tally late 0 = (false,3,2) ∧
    meter revoked 8 = (true,4,12) ∧ LiveOnce.tested revoked w 8 = true ∧
    (LivePrice.after revoked w 2 true) = .tickets false ∧
    LiveOnce.live revoked w 2 = false := by
  decide +kernel

end GroupBill
