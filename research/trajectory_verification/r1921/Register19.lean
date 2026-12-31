import Settlement18
import Balance12
import Group17

namespace Register19
open Pragmatic18

structure Id where
  offer : Nat
  maker : Nat
  other : Nat
  deriving DecidableEq

-- Each book is frozen for one tenant. No eviction or key reuse.
structure Deal where
  id : Id
  tenant : Nat
  epoch : Nat
  start : Nat
  stop : Nat
  deriving DecidableEq

structure Packet where
  ref : Id
  actor : Nat
  recipient : Nat
  agent : Nat
  time : Nat
  parent : Nat
  amount : Nat
  code : Fin 55
  signed : Bool
  cap : Capability

inductive Control where
  | start | waiting | assent | joinRequest | hold
  deriving DecidableEq

structure Cell where
  q : Control := .start
  makerTurn : Bool := true
  basis : Fin 55 := 0
  revision : Nat := 0
  price : Nat := 0
  next : Nat := 0
  deriving DecidableEq

def owner (d : Deal) (x : Packet) : Binding :=
  ⟨d.id.offer,x.actor,x.agent,⟨d.tenant,x.code.val,x.recipient,x.parent,x.amount⟩,d.epoch⟩

def guard (d : Deal) (r : Cell) (x : Packet) : Bool :=
  decide (x.ref = d.id ∧ d.id.maker ≠ d.id.other ∧
    x.actor = (if r.makerTurn then d.id.maker else d.id.other) ∧
    x.recipient = (if r.makerTurn then d.id.other else d.id.maker) ∧
    x.parent = r.revision ∧ r.next ≤ x.time ∧ d.start ≤ x.time ∧ x.time < d.stop ∧
    x.signed = true ∧ x.cap.authentic = true ∧ x.cap.owner = owner d x ∧
    currentAt x.cap x.time = true)

theorem credential (d : Deal) (r : Cell) (x : Packet) (g : guard d r x = true) :
    x.ref = d.id ∧ d.id.maker ≠ d.id.other ∧
    x.actor = (if r.makerTurn then d.id.maker else d.id.other) ∧
    x.recipient = (if r.makerTurn then d.id.other else d.id.maker) ∧
    x.parent = r.revision ∧ r.next ≤ x.time ∧ d.start ≤ x.time ∧ x.time < d.stop ∧
    x.signed = true ∧ x.cap.authentic = true ∧ x.cap.owner = owner d x ∧
    during x.cap x.time := by
  have clock : currentAt x.cap x.time = true ↔ during x.cap x.time := by
    cases h : x.cap.revoked <;> simp [currentAt,during,h,and_assoc]
  rw [← clock]
  exact of_decide_eq_true g

def pause (r : Cell) := {r with q := .hold}
def offer (r : Cell) (x : Packet) : Cell :=
  ⟨.waiting,!r.makerTurn,x.code,r.revision+1,x.amount,x.time+1⟩

-- Scope: an opening offer, an explicit amendment of its price,
-- unqualified assent or silence. Unhandled inputs always stop.
def change (r : Cell) (x : Packet) : Cell :=
  match r.q with
  | .start =>
    if x.code = 16 then {r with q := .joinRequest, next := x.time+1}
    else if x.code.val ∈ [10,11,12,13,14,17] then offer r x
    else pause r
  | .waiting =>
    if x.code = 20 ∧ x.amount = r.price then {r with q := .assent, next := x.time+1}
    else if x.code = 21 ∧ x.amount ≠ r.price then offer r x
    else if x.code = 24 then {r with next := x.time+1}
    else pause r
  | _ => pause r

def step (d : Deal) (r : Cell) (x : Packet) :=
  if guard d r x then change r x else pause r

theorem assentIff (d : Deal) (r : Cell) (x : Packet) :
    (step d r x).q = .assent ↔
      guard d r x = true ∧ r.q = .waiting ∧ x.code = 20 ∧ x.amount = r.price := by
  cases h : r.q <;> simp [step,change,pause,offer,h] <;> grind

theorem counter (d : Deal) (r : Cell) (x : Packet) (g : guard d r x = true)
    (w : r.q = .waiting) (c : x.code = 21) (p : x.amount ≠ r.price) :
    step d r x = ⟨.waiting,!r.makerTurn,21,r.revision+1,x.amount,x.time+1⟩ := by
  simp [step,change,g,w,c,p,offer]

theorem silence (d : Deal) (r : Cell) (x : Packet) (g : guard d r x = true)
    (w : r.q = .waiting) (c : x.code = 24) :
    step d r x = {r with next := x.time+1} := by
  simp [step,change,g,w,c]

theorem ambiguous (d : Deal) (r : Cell) (x : Packet) (u : x.code = 0) :
    step d r x = pause r := by
  cases h : r.q <;> simp [step,change,h,u]

def localRun (d : Deal) (xs : List Packet) := xs.foldl (step d) {}

theorem held (d : Deal) (r : Cell) (xs : List Packet) (h : r.q = .hold) :
    xs.foldl (step d) r = r := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have f : step d r x = r := by cases r; simp_all [step,change,pause]
    rw [List.foldl_cons, f, ih]


private theorem tick (d : Deal) (r : Cell) (x : Packet)
    (ok : (step d r x).q ≠ .hold) :
    guard d r x = true ∧ (step d r x).next = x.time+1 := by
  cases g : guard d r x with
  | false => simp [step,g,pause] at ok
  | true =>
    cases h : r.q <;> simp [step,g,change,h,pause,offer] at ok ⊢ <;> grind

def earlier (x y : Packet) := x.time < y.time

private theorem timeline (d : Deal) (xs : List Packet) (r : Cell)
    (ok : (xs.foldl (step d) r).q ≠ .hold) :
    xs.Pairwise earlier ∧ ∀ x ∈ xs, r.next ≤ x.time := by
  induction xs generalizing r with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons] at ok
    have h : (step d r x).q ≠ .hold := fun bad => ok (by rw [held _ _ _ bad]; exact bad)
    obtain ⟨g,k⟩ := tick d r x h
    have lo := (credential d r x g).2.2.2.2.2.1
    obtain ⟨order,later⟩ := ih _ ok
    refine ⟨List.pairwise_cons.mpr ⟨?_,order⟩,?_⟩
    · intro y m
      have a := later y m
      unfold earlier
      omega
    · intro y m
      rcases List.mem_cons.mp m with e|e
      · rw [e]; exact lo
      · have a := later y e
        omega

theorem chronological (d : Deal) (xs : List Packet) (ok : (localRun d xs).q ≠ .hold) :
    xs.Pairwise earlier ∧ ∀ pre x post, xs = pre ++ x :: post →
      guard d (localRun d pre) x = true := by
  refine ⟨(timeline d xs {} ok).1,?_⟩
  rintro pre x post rfl
  unfold localRun at ok
  rw [List.foldl_append,List.foldl_cons] at ok
  apply (tick d _ x ?_).1
  exact fun bad => ok (by unfold localRun at bad; rw [held _ _ _ bad]; exact bad)

private theorem byAppend (d : Deal) (P : List Packet → Cell → Prop)
    (init : P [] {}) (cons : ∀ xs r x, P xs r → P (xs ++ [x]) (step d r x))
    (xs : List Packet) : P xs (localRun d xs) := by
  have f : ∀ ys pre r, P pre r → P (pre ++ ys) (ys.foldl (step d) r) := by
    intro ys
    induction ys with
    | nil => simp
    | cons y ys ih =>
      intro pre r v
      simpa using ih (pre ++ [y]) (step d r y) (cons pre r y v)
  exact f xs [] {} init

def proposed (xs : List Packet) (r : Cell) :=
  ∃ p ∈ xs, p.code = r.basis ∧ p.amount = r.price ∧ p.parent+1 = r.revision ∧
    (p.code = 17 → r.makerTurn = false)

private def staged (xs : List Packet) (r : Cell) :=
  (r.q = .start → r.makerTurn = true) ∧ (r.q = .waiting → proposed xs r)

private theorem opening (xs : List Packet) (r : Cell) (x : Packet)
    (who : x.code = 17 → r.makerTurn = true) (parent : x.parent = r.revision) :
    staged (xs ++ [x]) (offer r x) := by
  refine ⟨by simp [offer], fun _ => ⟨x,by simp,rfl,rfl,by simp [offer,parent],?_⟩⟩
  intro a; simp [offer,who a]

private theorem pending (d : Deal) (xs : List Packet) :
    staged xs (localRun d xs) := by
  apply byAppend d staged (by simp [staged])
  intro pre r x prev
  have stop : staged (pre ++ [x]) (pause r) := by simp [staged,pause]
  unfold step
  split
  · rename_i ok
    have par := (credential _ _ _ ok).2.2.2.2.1
    cases q : r.q with
    | start =>
      simp only [change,q]
      split
      · simp [staged]
      · split
        · exact opening pre r x (fun _ => prev.1 q) par
        · exact stop
    | waiting =>
      simp only [change,q]
      split
      · simp [staged]
      · split
        · rename_i c
          exact opening pre r x (by grind) par
        · split
          · obtain ⟨p,m,v⟩ := prev.2 q
            exact ⟨by simp,fun _ => ⟨p,List.mem_append_left _ m,v⟩⟩
          · exact stop
    | _ => simp [change,q,staged,pause]
  · exact stop

private theorem lastStep (d : Deal) (xs : List Packet)
    (ok : (localRun d xs).q = .assent) :
    ∃ pre x, xs = pre ++ [x] := by
  let P := fun (ys : List Packet) (r : Cell) => r.q = .assent → ∃ pre x, ys = pre ++ [x]
  exact byAppend d P (by simp [P]) (fun pre r x _ _ => ⟨pre,x,rfl⟩) xs ok

theorem endorsed (d : Deal) (xs : List Packet) (ok : (localRun d xs).q = .assent) :
    ∃ pre x p, xs = pre ++ [x] ∧ p ∈ pre ∧ p.code = (localRun d xs).basis ∧
      p.amount = x.amount ∧ p.parent+1 = x.parent ∧ x.code = 20 ∧
      guard d (localRun d pre) x = true ∧
      (p.code = 17 → x.actor = d.id.other ∧ x.recipient = d.id.maker) := by
  obtain ⟨pre,x,rfl⟩ := lastStep d xs ok
  have eq : localRun d (pre ++ [x]) = step d (localRun d pre) x := by simp [localRun]
  rw [eq] at ok ⊢
  obtain ⟨g,w,c,a⟩ := (assentIff _ _ _).mp ok
  obtain ⟨p,m,b,v,u,t⟩ := (pending d pre).2 w
  obtain ⟨_,_,fromWho,toWhom,parent,_⟩ := credential _ _ _ g
  refine ⟨pre,x,p,rfl,m,?_,v.trans a.symm,u.trans parent.symm,c,g,?_⟩
  · simp only [step,g,if_true,change,w,c,a,and_self]; exact b
  · intro tag
    simp [t tag] at fromWho toWhom
    exact ⟨fromWho,toWhom⟩


abbrev Row := Deal × Cell
abbrev Book := List Row

def touches (d : Deal) (x : Packet) := decide (x.ref = d.id)
def addressed (d : Deal) (xs : List Packet) := xs.filter (touches d)

def update (bs : Book) (x : Packet) : Book :=
  bs.map fun b => if touches b.1 x then (b.1, step b.1 b.2 x) else b

def startBook (ds : List Deal) : Book := ds.map fun d => (d,{})

def replay (ds : List Deal) (xs : List Packet) :=
  xs.foldl update (startBook ds)

private theorem replayAux (bs : Book) (xs : List Packet) :
    xs.foldl update bs =
      bs.map fun b => (b.1, (addressed b.1 xs).foldl (step b.1) b.2) := by
  induction xs generalizing bs with
  | nil => simp [addressed]
  | cons x xs ih =>
    rw [List.foldl_cons,ih,update,List.map_map]
    apply List.map_congr_left
    rintro ⟨d,r⟩ _
    cases e : touches d x <;> simp [addressed,e]

-- A global stream updates only one matching register. Its projections
-- equal independent in-order evaluation of all locally addressed inputs.
theorem projection (ds : List Deal) (xs : List Packet) :
    replay ds xs = ds.map (fun d => (d, localRun d (addressed d xs))) := by
  unfold replay; rw [replayAux,startBook,List.map_map]; rfl

theorem commute (bs : Book) (x y : Packet) (apart : x.ref ≠ y.ref) :
    update (update bs x) y = update (update bs y) x := by
  simp only [update,List.map_map]
  apply List.map_congr_left
  rintro ⟨d,r⟩ _
  by_cases h : x.ref = d.id
  · have z : y.ref ≠ d.id := fun e => apart (h.trans e.symm)
    simp [touches,h,z]
  · by_cases z : y.ref = d.id <;> simp [touches,h,z]

def visible (now : Nat) (xs : List Packet) := xs.filter fun x => decide (x.time ≤ now)

def book (capacity now : Nat) (ds : List Deal) (xs : List Packet) : Option Book :=
  let ys := visible now xs
  let keys := ds.map Deal.id
  if ds.length ≤ capacity ∧ keys.Nodup ∧ ys.all (fun x => decide (x.ref ∈ keys)) then
    some (replay ds ys)
  else none

theorem registers (capacity now : Nat) (ds : List Deal) (xs : List Packet) (bs : Book)
    (ok : book capacity now ds xs = some bs) :
    bs.length ≤ capacity ∧ (bs.map fun b => b.1.id).Nodup ∧
    (∀ x ∈ xs, x.time ≤ now → ∃ d ∈ ds, x.ref = d.id) ∧
    (∀ b ∈ bs, b.1 ∈ ds ∧ b.2 = localRun b.1 (addressed b.1 (visible now xs))) := by
  simp only [book] at ok
  split at ok
  · rename_i valid
    obtain ⟨size,keys,known⟩ := valid
    rw [← Option.some.inj ok, projection]
    refine ⟨by simpa using size,by simpa [List.map_map,Function.comp_def] using keys,?_,?_⟩
    · intro x m byNow
      have k := of_decide_eq_true (List.all_eq_true.mp known x (by simp [visible,m,byNow]))
      obtain ⟨d,mem,h⟩ := List.mem_map.mp k
      exact ⟨d,mem,h.symm⟩
    · intro b m
      obtain ⟨d,mem,rfl⟩ := List.mem_map.mp m
      exact ⟨mem,rfl⟩
  · contradiction

theorem futureAppend (capacity now : Nat) (ds : List Deal) (xs ys : List Packet)
    (after : ∀ x ∈ ys, now < x.time) :
    book capacity now ds (xs ++ ys) = book capacity now ds xs := by
  have empty : visible now ys = [] := by
    simpa [visible,List.filter_eq_nil_iff] using after
  have vis : visible now (xs ++ ys) = visible now xs := by
    unfold visible at *
    rw [List.filter_append,empty,List.append_nil]
  simp only [book,vis]

theorem guardedRow (capacity now : Nat) (ds : List Deal) (xs : List Packet) (bs : Book)
    (ok : book capacity now ds xs = some bs) (d : Deal) (r : Cell) (member : (d,r) ∈ bs)
    (approved : r.q = .assent) :
    let ys := addressed d (visible now xs)
    ys.Pairwise earlier ∧ (∀ pre x post, ys = pre ++ x :: post →
      guard d (localRun d pre) x = true) ∧
    ∃ pre x p, ys = pre ++ [x] ∧ p ∈ pre ∧ p.code = r.basis ∧
      p.amount = x.amount ∧ p.parent+1 = x.parent ∧ x.code = 20 ∧
      (p.code = 17 → x.actor = d.id.other ∧ x.recipient = d.id.maker) := by
  have eq : r = localRun d (addressed d (visible now xs)) :=
    ((registers _ _ _ _ _ ok).2.2.2 _ member).2
  subst r
  obtain ⟨order,guards⟩ := chronological d _ (by rw [approved]; decide)
  obtain ⟨pre,x,p,h,m,c,v,t,w,_,z⟩ := endorsed d _ approved
  exact ⟨order,guards,pre,x,p,h,m,c,v,t,w,z⟩

theorem unresolved (d : Deal) (pre post : List Packet) (x : Packet) (zero : x.code = 0)
    (matchId : x.ref = d.id) :
    localRun d (addressed d (pre ++ x :: post)) =
      pause (localRun d (addressed d pre)) := by
  have a : addressed d (pre ++ x :: post) = addressed d pre ++ x :: addressed d post := by
    simp [addressed,touches,matchId]
  rw [a]
  unfold localRun
  rw [List.foldl_append,List.foldl_cons,ambiguous _ _ _ zero,held _ _ _ rfl]

-- No splitting a joint reading into independent per-row choices.
-- The empty family means we cannot even enumerate the possible readings.
structure Review where
  before : Option Book
  possible : List (List Packet × Option Book)
  commit : Option Book

def fork (capacity now : Nat) (ds : List Deal) (pre : List Packet)
    (alts : List (List Packet)) : Review :=
  ⟨book capacity now ds pre,
   alts.map (fun ys => (ys,book capacity now ds (pre ++ ys))), none⟩

theorem correlated (capacity now : Nat) (ds : List Deal) (pre : List Packet)
    (alts : List (List Packet)) :
    let z := fork capacity now ds pre alts
    z.commit = none ∧ z.before = book capacity now ds pre ∧
    z.possible.map Prod.fst = alts ∧
    ∀ b, b ∈ z.possible.map Prod.snd ↔
      ∃ ys ∈ alts, book capacity now ds (pre ++ ys) = b := by
  simp [fork,List.map_map,Function.comp_def]


-- Synthetic admissible packets for the separation proof and counterchecks.
def sample (i : Nat) : Deal := ⟨⟨i,41,52⟩,6,1,1,30⟩
def specimen (d : Deal) (t version a : Nat) (first : Bool) (c : Fin 55) : Packet :=
  let h := if first then d.id.maker else d.id.other
  let k := if first then d.id.other else d.id.maker
  let b : Binding := ⟨d.id.offer,h,h,⟨d.tenant,c.val,k,version,a⟩,d.epoch⟩
  ⟨d.id,h,k,h,t,version,a,c,true,⟨b,1,30,none,true⟩⟩

def claim (a : Nat) := specimen (sample 0) 1 0 a true 13
def answer (a : Nat) := specimen (sample 0) 2 1 a false 20

theorem distinguish (a b : Nat) :
    (localRun (sample 0) [claim a,answer b]).q = .assent ↔ a = b := by
  have op : step (sample 0) {} (claim a) = ⟨.waiting,false,13,1,a,2⟩ := by
    have h13 : (13 : Fin 55).val = 13 := rfl
    simp [h13,step,guard,change,offer,sample,claim,specimen,owner,currentAt]
  simp only [localRun,List.foldl_cons,List.foldl_nil,op]
  rw [assentIff]
  have yes : guard (sample 0) ⟨.waiting,false,13,1,a,2⟩ (answer b) = true := by
    simp [guard,sample,answer,specimen,owner,currentAt]
  rw [yes]; exact ⟨fun h => h.2.2.2.symm, fun e => ⟨rfl,rfl,rfl,e.symm⟩⟩

-- No state abstraction with fewer than n distinct states can answer
-- correctly for n prices, even with only one register and two turns.
theorem capacity (n : Nat) (encode : Cell → Nat) (states : List Nat)
    (test : Nat → Packet → Bool)
    (fits : ∀ i < n, encode (localRun (sample 0) [claim i]) ∈ states)
    (faithful : ∀ i < n, ∀ j < n,
      test (encode (localRun (sample 0) [claim i])) (answer j) = true ↔
      (localRun (sample 0) [claim i,answer j]).q = .assent) :
    n ≤ states.length := by
  let code := fun i => encode (localRun (sample 0) [claim i])
  have separate : ∀ i < n, ∀ j < n, code i = code j → i = j := by
    intro i hi j hj eq
    have t : test (code j) (answer j) = true :=
      (faithful j hj j hj).mpr ((distinguish j j).mpr rfl)
    rw [← eq] at t
    exact (distinguish i j).mp ((faithful i hi j hj).mp t)
  have nd : ((List.range n).map code).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    apply List.pairwise_of_forall_sublist
    intro i j sub eq
    have hi : i ∈ List.range n := sub.subset (by simp)
    have hj : j ∈ List.range n := sub.subset (by simp)
    have ne : i ≠ j := by simpa using List.nodup_range.sublist sub
    exact ne (separate _ (List.mem_range.mp hi) _ (List.mem_range.mp hj) eq)
  apply Nat.le_of_not_lt
  intro few
  have absent := Group17.scarce _ states nd (by simpa using few)
  have all : ((List.range n).map code).all (fun i => decide (i ∈ states)) = true := by
    apply List.all_eq_true.mpr
    intro i h
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp h
    exact decide_eq_true (fits j (List.mem_range.mp m))
  simp [all] at absent


-- Illustrative conditional discount. One externally certified, exhaustive
-- payment before an exclusive cutoff, same fixed unit and one principal.
structure Credit where
  ref : Id
  revision : Nat
  time : Nat
  paid : Nat
  status : Protocol11.Phase
  complete : Bool
  deriving DecidableEq

def applyCredit (base limit paid : Nat) :=
  Balance12.pay .principalFirst paid ⟨if limit ≤ paid then limit else base,0,0,0,0⟩

def close (d : Deal) (xs : List Packet) (base now : Nat) (p : Credit) :=
  let r := localRun d (addressed d (visible now xs))
  if r.q = .assent ∧ r.basis = 14 ∧ 0 < r.price ∧ r.price ≤ base ∧
     p.ref = d.id ∧ p.revision = r.revision ∧ p.complete ∧
     Protocol11.reached .effect p.status ∧
     r.next ≤ p.time ∧ p.time < d.stop ∧ d.stop ≤ now then
    some (applyCredit base r.price p.paid)
  else none

theorem creditCheck (d : Deal) (xs : List Packet) (base now : Nat) (p : Credit)
    (out : Balance12.Account) (pass : close d xs base now p = some out) :
    let r := localRun d (addressed d (visible now xs))
    r.q = .assent ∧ r.basis = 14 ∧ p.status = .effective ∧
    r.next ≤ p.time ∧ p.time < d.stop ∧ d.stop ≤ now ∧
    (p.paid < r.price → Balance12.debt out = base-p.paid ∧ out.excess = 0) ∧
    (r.price ≤ p.paid → Balance12.debt out = 0 ∧ out.excess = p.paid-r.price) := by
  simp only [close] at pass
  split at pass
  · rename_i check
    obtain ⟨yes,code,_,le,_,_,_,paid,lo,hi,stop⟩ := check
    refine ⟨yes,code,by cases h : p.status <;> simp [h,Protocol11.reached] at paid ⊢,
      lo,hi,stop,?_⟩
    rw [← Option.some.inj pass]
    unfold applyCredit
    rw [(Balance12.waterfall _ _ _).1,(Balance12.waterfall _ _ _).2.1]
    simp only [Balance12.debt,Nat.add_zero,Nat.zero_add]
    split <;> omega
  · contradiction

theorem insufficient :
    let d := sample 0
    let xs := [specimen d 1 0 80 true 14, answer 80]
    let p : Credit := ⟨d.id,1,28,50,.effective,true⟩
    close d xs 100 30 p = some ⟨50,0,0,0,0⟩ ∧
    close d xs 100 30 {p with paid := 80} = some ⟨0,0,0,0,0⟩ ∧
    close d xs 100 30 {p with status := .issued} = none ∧
    close d xs 100 30 {p with time := 30} = none ∧
    close d xs 100 30 {p with complete := false} = none := by
  decide +kernel

theorem sameTags :
    let d := sample 0
    let a := claim 9
    let b := answer 9
    let wrong := answer 10
    let bad := {b with cap := {b.cap with revoked := some 2}}
    (localRun d [a,b]).q = .assent ∧
    ([a,b].map Packet.code = [a,wrong].map Packet.code) ∧
    (localRun d [a,wrong]).q = .hold ∧
    (localRun d [a,bad]).q = .hold ∧
    (localRun d [a,{b with time := 1}]).q = .hold ∧
    (localRun d [a,{b with cap := wrong.cap}]).q = .hold ∧
    (localRun d [a,{b with agent := 101}]).q = .hold := by
  decide +kernel

theorem roles :
    let d := sample 0
    let start := fun c => specimen d 1 0 9 true c
    let exchange := specimen d 2 1 10 false 21
    let now := [start 13,exchange]
    (localRun d now).q = .waiting ∧
    (localRun d (now ++ [specimen d 3 2 10 true 20])).q = .assent ∧
    (localRun d (now ++ [specimen d 3 2 10 false 20])).q = .hold ∧
    (localRun d (now ++ [specimen d 3 1 10 true 20])).q = .hold ∧
    (localRun d [start 16]).q = .joinRequest ∧
    (localRun d [start 17,specimen d 2 1 0 false 24]).q = .waiting ∧
    (localRun d [start 17,answer 9]).q = .assent ∧
    (localRun d [start 17,specimen d 2 1 0 false 0,answer 9]).q = .hold := by
  decide +kernel

def stages (bs : Option Book) := bs.map (List.map fun b => b.2.q)

theorem exclusiveReadings :
    let d := sample 0
    let f := sample 1
    let pre := [claim 9,specimen f 1 0 9 true 13]
    let a := [answer 9]
    let b := [specimen f 2 1 9 false 20]
    let z := fork 2 2 [d,f] pre [a,b]
    stages z.before = some [.waiting,.waiting] ∧ z.commit = none ∧
    z.possible.map (fun y => stages y.2) =
      [some [.assent,.waiting],some [.waiting,.assent]] ∧
    stages (book 2 2 [d,f] (pre ++ a ++ b)) = some [.assent,.assent] ∧
    stages (book 1 2 [d,f] pre) = none ∧
    stages (book 2 2 [d,d] [claim 9]) = none ∧
    stages (book 2 2 [f] pre) = none := by
  decide +kernel


-- Finite frequencies. An input is the complete bound packet, not its tag.
private theorem cover {W : Type} (worlds : List W) (f g h : W → Bool)
    (imp : ∀ w, f w = true → g w = true ∨ h w = true) :
    worlds.countP f ≤ worlds.countP g + worlds.countP h := by
  induction worlds with
  | nil => simp
  | cons w ws ih =>
    simp only [List.countP_cons]
    have t := imp w
    split <;> split <;> split <;> first | omega | grind

theorem packetError {W A B : Type} [DecidableEq A] [DecidableEq B]
    (worlds : List W) (ticks : List Nat) (gold guess : W → Nat → A)
    (compile : List A → B) (k : Nat)
    (bound : ∀ t ∈ ticks, worlds.countP (fun w => decide (gold w t ≠ guess w t)) ≤ k) :
    worlds.countP (fun w => decide (compile (ticks.map (gold w)) ≠
      compile (ticks.map (guess w)))) ≤ ticks.length * k := by
  have aux : worlds.countP (fun w => decide (ticks.map (gold w) ≠ ticks.map (guess w))) ≤
      ticks.length * k := by
    induction ticks with
    | nil => simp
    | cons i is ih =>
      have e := cover worlds (fun w => decide ((i::is).map (gold w) ≠ (i::is).map (guess w)))
        (fun w => decide (gold w i ≠ guess w i)) (fun w => decide (is.map (gold w) ≠ is.map (guess w)))
        (by intro w; simp)
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.le_trans e (Nat.add_le_add (bound i (by simp))
        (ih (fun t m => bound t (List.mem_cons_of_mem i m))))
  have b := cover worlds (fun w => decide (compile (ticks.map (gold w)) ≠ compile (ticks.map (guess w))))
      (fun w => decide (ticks.map (gold w) ≠ ticks.map (guess w))) (fun _ => false)
      (by intro w h; exact Or.inl (decide_eq_true (fun eq => of_decide_eq_true h (congrArg compile eq))))
  exact Nat.le_trans (by simpa using b) aux

end Register19
