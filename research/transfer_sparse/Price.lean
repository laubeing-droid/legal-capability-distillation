import Requests

namespace Price
open Clocked Bridge

-- Size of the evidence supplied to the finite checker. Packet histories
-- are retained; using a short score index never deletes a receipt.
variable {f : Origin.Image} {J : Type} (d : Rig f J) (a : Slice f)
variable (reps : List (Input f)) (queries : List (Nat × Input f))
variable (outputs : List Int) (k fuel : Nat)

def packet (z : Input f) :=
  Tariff.listBits Tariff.sint z.val.raw + Tariff.listBits Tariff.sint z.val.seen

def queriesSize := Tariff.listBits (fun q : Nat × Input f =>
  Tariff.natBits q.1 + packet q.2) queries

def eventBits (f : Origin.Image) :=
  Tariff.listBits (fun o => Tariff.natBits f.code.length + Tariff.sint o) outputs

def static :=
  Tariff.source f ⟨[],[]⟩ + Tariff.evidence d.evidence +
  Tariff.listBits (fun i : Reg f =>
    Tariff.natBits i.val + Tariff.tables (d.book i) +
    Tariff.plan d.net f.code.length (d.net.plans i)) a.c.heads +
  Tariff.listBits Tariff.natBits
    [k,fuel,d.net.w,d.width,d.format.span,d.format.fraction,
     d.ceiling.work,d.ceiling.space,a.coordinate,a.c.n,a.c.width,
     a.c.depth,a.c.fuel,a.c.marker.val,a.auditWork,a.c.probeFee] +
  Requests.precision d + Tariff.sint a.c.noise + Tariff.sint a.c.peak +
  Tariff.listBits packet reps + queriesSize queries +
  eventBits outputs f + Requests.bits a

-- A dense head list is required by the caller. Include actual plan and
-- cache visits, including table scans, rather than an opaque size tag.
def graph :=
  f.code.length + (a.c.heads.map (fun i =>
    Engine.cap d.net (d.book i) [] (d.net.plans i))).sum + 1

def word :=
  let bits := static d a reps queries outputs k fuel
  let addr := Tariff.natBits (bits + Surface.cap a.c + graph d a + fuel + k + 1)
  128 * (graph d a + 1) * (bits + addr + d.width + f.width +
    a.c.width + (k+bits+1)*(a.coordinate+1) + 1)

-- Reserve space for every endpoint, audit entry and index, even if the
-- checker subsequently rejects the file, plus all attempted history slots.
def archive :=
  let w := word d a reps queries outputs k fuel
  let cert := reps.length * (1 + outputs.length + a.c.heads.length)
  let trace := 2*(fuel+1) + Surface.cap a.c + a.c.heads.length*(a.c.fuel+1)
  static d a reps queries outputs k fuel + 8*(cert + trace + 1)*w

def touch :=
  let w := word d a reps queries outputs k fuel
  64*(archive d a reps queries outputs k fuel + Binary.fee w + 1)

-- A checked numeric replay includes two old lanes and a fresh fine
-- replay with validation. Payload of external checkers is in Files.
def replay :=
  d.ceiling.work + d.ceiling.work +
  1024*(graph d a + 1)*(graph d a + d.format.span + 2)*
    touch d a reps queries outputs k fuel + a.auditWork

def probes := Surface.cap a.c + reps.length*a.c.heads.length

def overhead :=
  let h := reps.length
  let m := queries.length
  let p := a.c.heads.length
  let r := outputs.length
  let l := a.readings.length
  let q := Surface.cap a.c
  let v := touch d a reps queries outputs k fuel
  let build := 2*(h+1)*(r+1)*(h+1)
  let connect := 2*(l+m+q+h+p+r+1)*(l+m+q+h+p+r+1)
  let evals := (h+m+1)*(p+1)
  (build + connect + 8*(q+1)*(p+1) + 4*evals*(a.c.fuel+2))*v +
  2*evals*replay d a reps queries outputs k fuel +
  3*archive d a reps queries outputs k fuel + d.evidence.checks.sum + a.auditWork +
  2*(h*p*p + l*l + q*l + p*h*(p+l+m+q+1))*(v+a.auditWork)

def offline :=
  Surface.budget a.c + reps.length*a.c.heads.length*a.c.probeFee +
  overhead d a reps queries outputs k fuel

def step :=
  let p := a.c.heads.length
  p*(d.ceiling.work+d.ceiling.work) +
  8*(reps.length + outputs.length + k + fuel + (p+1)*(p+a.c.fuel+2) + 1)*
    touch d a reps queries outputs k fuel +
  (p+1)*replay d a reps queries outputs k fuel

def work :=
  offline d a reps queries outputs k fuel + (fuel+1)*step d a reps queries outputs k fuel

def space :=
  archive d a reps queries outputs k fuel + d.ceiling.space +
    (graph d a + d.format.span + 1)*touch d a reps queries outputs k fuel

theorem breakdown :
    work d a reps queries outputs k fuel =
      offline d a reps queries outputs k fuel + (fuel+1)*step d a reps queries outputs k fuel :=
  rfl

theorem held :
    a.c.heads.length * (d.ceiling.work + d.ceiling.work) ≤ step d a reps queries outputs k fuel := by
  unfold step
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

theorem frontPaid :
    Surface.budget a.c + reps.length*a.c.heads.length*a.c.probeFee ≤
      offline d a reps queries outputs k fuel :=
  Nat.le_add_right _ _

theorem permit (n : Nat) (h : n ≤ fuel) :
    offline d a reps queries outputs k fuel + (n+1)*step d a reps queries outputs k fuel ≤
      work d a reps queries outputs k fuel :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ h)) _

theorem footprint :
    static d a reps queries outputs k fuel ≤ archive d a reps queries outputs k fuel ∧
    archive d a reps queries outputs k fuel ≤ space d a reps queries outputs k fuel := by
  exact ⟨Nat.le_add_right _ _, Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)⟩

-- The bound holds for any reader, including a failed search. It is
-- invoked with the ledger-only reader by the certificate checker.
theorem requests (reader : Nat → Reg f → Int) :
    Surface.calls (Surface.replaceSample a.c reader) + reps.length*a.c.heads.length ≤
      probes a reps := by
  exact Nat.add_le_add_right (Surface.metered (Surface.replaceSample a.c reader)).1 _

-- One pass through a finite checklist. Failures pay for the failing item.
def pass {α : Type} (test : α → Bool) : List α → Bool × Nat
  | [] => (true,0)
  | x::xs => if test x then
      let u := pass test xs
      (u.1,1+u.2)
    else (false,1)

theorem counted {α : Type} (test : α → Bool) (l : List α) :
    (pass test l).1 = l.all test ∧ (pass test l).2 ≤ l.length ∧
    ((pass test l).1 = true → (pass test l).2 = l.length) := by
  induction l with
  | nil => simp [pass]
  | cons x xs ih =>
    cases e : test x with
    | false => simp [pass,e]
    | true =>
      simp only [pass,e,if_true,List.length_cons,List.all_cons,Bool.true_and]
      exact ⟨ih.1, by omega, fun h => by rw [ih.2.2 h,Nat.add_comm]⟩

theorem edges {α β : Type} (states : List α) (outputs : List β) (test : α × β → Bool) :
    let jobs := states.flatMap (fun z => outputs.map (fun o => (z,o)))
    (pass test jobs).2 ≤ states.length*outputs.length ∧
      ((pass test jobs).1 = true → (pass test jobs).2 = states.length*outputs.length) := by
  let f := fun z : α => outputs.map (fun o => (z,o))
  have size : (states.flatMap f).length = states.length*outputs.length := by
    induction states with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul]
      simp [f,Nat.add_comm]
  have h := counted test (states.flatMap f)
  rw [size] at h
  exact h.2

-- No bound on a procedure's result is required to check its size.
structure Sizes (s : Nat) : Prop where
  base : 1024 ≤ s
  header : static d a reps queries outputs k fuel ≤ s
  address : Tariff.natBits
    (static d a reps queries outputs k fuel + Surface.cap a.c + graph d a + fuel + k + 1) ≤ s
  window : k ≤ s
  steps : fuel ≤ s
  cells : graph d a ≤ s
  coarse : d.width ≤ s
  front : f.width ≤ s
  fine : d.format.span ≤ s
  coord : a.coordinate ≤ s
  width : a.c.width ≤ s
  segments : a.c.fuel ≤ s
  depth : a.c.depth ≤ s
  rows : reps.length ≤ s
  points : queries.length ≤ s
  heads : a.c.heads.length ≤ s
  ledger : a.readings.length ≤ s
  events : outputs.length ≤ s
  meter : d.ceiling.work ≤ s
  memory : d.ceiling.space ≤ s
  probe : a.c.probeFee ≤ s
  audit : a.auditWork ≤ s
  checks : d.evidence.checks.sum ≤ s

private theorem atom {s x : Nat} (h : x ≤ s) : x ≤ s^1 := by simpa using h

private theorem plus {s x y i j : Nat} (two : 2 ≤ s)
    (a : x ≤ s^i) (b : y ≤ s^j) : x+y ≤ s^(max i j + 1) := by
  have h : 0 < s := by omega
  have l := Nat.le_trans a (Nat.pow_le_pow_right h (Nat.le_max_left i j))
  have r := Nat.le_trans b (Nat.pow_le_pow_right h (Nat.le_max_right i j))
  rw [Nat.pow_succ]
  have u := Nat.mul_le_mul_left (s^(max i j)) two
  omega

private theorem times {s x y i j : Nat} (a : x ≤ s^i) (b : y ≤ s^j) :
    x*y ≤ s^(i+j) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul a b

private theorem feeCap {s i w : Nat} (big : 1024 ≤ s) (h : w ≤ s^i) :
    Binary.fee w ≤ s^(max (max (max i 1 + 1) (max i 1 + 1) + 1) 1 + 1 +
                       (1 + (max (1+i) 1 + 1))) := by
  have a := atom (Nat.le_trans (show 1 ≤ 1024 by decide) big)
  have b := atom (Nat.le_trans (show 2 ≤ 1024 by decide) big)
  have c := atom (Nat.le_trans (show 6 ≤ 1024 by decide) big)
  have e := atom (Nat.le_trans (show 128 ≤ 1024 by decide) big)
  have two : 2 ≤ s := by omega
  exact times (plus two (plus two (plus two h b) (plus two h a)) b)
    (times e (plus two (times b h) c))

set_option maxHeartbeats 800000 in
theorem polynomial (s : Nat) (h : Sizes d a reps queries outputs k fuel s) :
    work d a reps queries outputs k fuel ≤ s^60 ∧
    space d a reps queries outputs k fuel ≤ s^33 := by
  have big := h.base
  have two : 2 ≤ s := by omega
  have bheader := atom h.header
  have baddress := atom h.address
  have bwindow := atom h.window
  have bsteps := atom h.steps
  have bcells := atom h.cells
  have bcoarse := atom h.coarse
  have bfront := atom h.front
  have bfine := atom h.fine
  have bcoord := atom h.coord
  have bwidth := atom h.width
  have bsegments := atom h.segments
  have bdepth := atom h.depth
  have brows := atom h.rows
  have bpoints := atom h.points
  have bheads := atom h.heads
  have bledger := atom h.ledger
  have bevents := atom h.events
  have bmeter := atom h.meter
  have bmemory := atom h.memory
  have bprobe := atom h.probe
  have baudit := atom h.audit
  have bchecks := atom h.checks
  have c1 := atom (Nat.le_trans (show 1 ≤ 1024 by decide) big)
  have c2 := atom (Nat.le_trans (show 2 ≤ 1024 by decide) big)
  have c3 := atom (Nat.le_trans (show 3 ≤ 1024 by decide) big)
  have c4 := atom (Nat.le_trans (show 4 ≤ 1024 by decide) big)
  have c8 := atom (Nat.le_trans (show 8 ≤ 1024 by decide) big)
  have c16 := atom (Nat.le_trans (show 16 ≤ 1024 by decide) big)
  have c64 := atom (Nat.le_trans (show 64 ≤ 1024 by decide) big)
  have c128 := atom (Nat.le_trans (show 128 ≤ 1024 by decide) big)
  have c1024 := atom (Nat.le_trans (show 1024 ≤ 1024 by decide) big)
  have bQ := (plus two (times c2 (times bsegments (plus two bdepth c1))) (times bheads (plus two bsegments c1)))
  have bW := (times (times c128 (plus two bcells c1)) (plus two (plus two (plus two (plus two (plus two (plus two bheader baddress) bcoarse) bfront) bwidth) (times (plus two (plus two bwindow bheader) c1) (plus two bcoord c1))) c1))
  have bcert := (times brows (plus two (plus two c1 bevents) bheads))
  have btrace := (plus two (plus two (times c2 (plus two bsteps c1)) bQ) (times bheads (plus two bsegments c1)))
  have barc := (plus two bheader (times (times c8 (plus two (plus two bcert btrace) c1)) bW))
  have btouch := (times c64 (plus two (plus two barc (feeCap big bW)) c1))
  have breplay := (plus two (plus two (plus two bmeter bmeter) (times (times (times c1024 (plus two bcells c1)) (plus two (plus two bcells bfine) c2)) btouch)) baudit)
  have bbuild := (times (times (times c2 (plus two brows c1)) (plus two bevents c1)) (plus two brows c1))
  have bspan := (plus two (plus two (plus two (plus two (plus two (plus two bledger bpoints) bQ) brows) bheads) bevents) c1)
  have bconnect := (times (times c2 bspan) bspan)
  have bevals := (times (plus two (plus two brows bpoints) c1) (plus two bheads c1))
  have bcheck := (times (times c2 (plus two (plus two (plus two (times (times brows bheads) bheads) (times bledger bledger)) (times bQ bledger)) (times (times bheads brows) (plus two (plus two (plus two (plus two bheads bledger) bpoints) bQ) c1)))) (plus two btouch baudit))
  have bover := (plus two (plus two (plus two (plus two (plus two (times (plus two (plus two (plus two bbuild bconnect) (times (times c8 (plus two bQ c1)) (plus two bheads c1))) (times (times c4 bevals) (plus two bsegments c2))) btouch) (times (times c2 bevals) breplay)) (times c3 barc)) bchecks) baudit) bcheck)
  have bbudget := (times bQ (plus two (plus two bprobe (times c16 (feeCap big bwidth))) c1))
  have boffline := (plus two (plus two bbudget (times (times brows bheads) bprobe)) bover)
  have bstep := (plus two (plus two (times bheads (plus two bmeter bmeter)) (times (times c8 (plus two (plus two (plus two (plus two (plus two brows bevents) bwindow) bsteps) (times (plus two bheads c1) (plus two (plus two bheads bsegments) c2))) c1)) btouch)) (times (plus two bheads c1) breplay))
  have bwork := (plus two boffline (times (plus two bsteps c1) bstep))
  have bspace := (plus two (plus two barc bmemory) (times (plus two (plus two bcells bfine) c1) btouch))
  exact ⟨bwork,bspace⟩

-- Independent check of finite interpreter work. Branching counts the
-- actual list, including duplicates and hidden worlds with equal receipts.
variable {X M I O : Type} [DecidableEq I]
variable (b : Interpreter.Machine M I O) (env : Interpreter.Env X I O)

def nodes (fan : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => 1 + fan*nodes fan n

def visits : Nat → M → X → Nat
  | 0, _, _ => 1
  | n+1, s, x =>
    match Interpreter.action b s with
    | none => 1
    | some i =>
      1 + ((env x i).map (fun p => visits n (b.update s i p.1) p.2)).sum

private theorem flatBound {α β : Type} (l : List α) (g : α → List β) (m : Nat)
    (h : ∀ u, (g u).length ≤ m) : (l.flatMap g).length ≤ l.length*m := by
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm (l.length*m)]
    exact Nat.add_le_add (h u) ih

private theorem upper {α : Type} (l : List α) (g : α → Nat) (m : Nat)
    (h : ∀ u, g u ≤ m) : (l.map g).sum ≤ l.length*m := by
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (l.length*m)]
    exact Nat.add_le_add (h u) ih

private theorem nonzero (fan n : Nat) : 1 ≤ (max fan 1)^n := by
  have z : 0 < max fan 1 := by omega
  exact Nat.pow_pos z

theorem forest (fan : Nat) (bound : ∀ x i, (env x i).length ≤ fan)
    (n : Nat) (s : M) (x : X) :
    (Interpreter.walk b env n s x).length ≤ (max fan 1)^n ∧
      visits b env n s x ≤ nodes fan n := by
  induction n generalizing s x with
  | zero => simp [Interpreter.walk,visits,nodes]
  | succ n ih =>
    cases ha : Interpreter.action b s with
    | none =>
      simp only [Interpreter.walk,visits,ha,List.length_cons,List.length_nil,nodes]
      exact ⟨nonzero fan (n+1),Nat.le_add_right _ _⟩
    | some i =>
      simp only [Interpreter.walk,visits,ha,nodes]
      constructor
      · rw [Nat.pow_succ,Nat.mul_comm ((max fan 1)^n)]
        apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.le_trans (bound x i)
          (Nat.le_max_left fan 1)))
        apply flatBound
        intro p
        rw [List.length_map]
        exact (ih _ _).1
      · apply Nat.add_le_add_left
        apply Nat.le_trans _ (Nat.mul_le_mul_right _ (bound x i))
        apply upper
        exact fun p => (ih _ _).2

-- Pay anew for a restarted attempt. The serial peak excludes persistent
-- files; their sum must be added back when the whole log is kept.
theorem attempts (xs : List Tariff.Bill) (lim : Tariff.Bill)
    (ok : ∀ v ∈ xs, Tariff.below v lim) (saved : List Nat)
    (count : saved.length = xs.length) (maxBits : Nat) (h : ∀ v, v ∈ saved → v ≤ maxBits) :
    (Tariff.series xs).work ≤ xs.length * lim.work ∧
    saved.sum + (Tariff.series xs).space ≤ xs.length * maxBits + lim.space := by
  obtain ⟨time,peak⟩ := Tariff.sequential xs lim ok
  have s : saved.sum ≤ saved.length * maxBits := by
    clear count
    induction saved with
    | nil => simp
    | cons x l ih =>
      rw [List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (l.length*maxBits)]
      exact Nat.add_le_add (h x (by simp)) (ih (fun v hv => h v (by simp [hv])))
  rw [count] at s
  exact ⟨time,Nat.add_le_add s peak⟩

end Price
