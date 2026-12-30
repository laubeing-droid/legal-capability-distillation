import Panel

namespace Kernel17
open Clocked Bridge LegalAnonymizer.Spec.DistillationBound

variable {f : Origin.Image} {J Y : Type}

-- One output coordinate. A column specifies a mask bit, the addresses
-- of a Q/K dot product and the V address in the same frozen snapshot.
structure Column (f : Origin.Image) where
  visible : Bool
  keys : List (Reg f × Reg f)
  bias : Int
  value : Reg f

structure Row (f : Origin.Image) where
  target : Reg f
  residual : Reg f
  divisor : Int
  table : List (Int × Int)
  cols : List (Column f)
  floorVal : Int
  width : Nat

structure Limit where
  error : Int
  ops : Nat
  io : Nat
  fast : Nat
  peak : Nat
  bitOps : Nat

abbrev Ports (f : Origin.Image) := Reg f → Int

def dot (x : Ports f) : List (Reg f × Reg f) → Int
  | [] => 0
  | (q,k)::l => x q * x k + dot x l

def address (r : Row f) (x : Ports f) (c : Column f) :=
  Delta.nearest r.divisor (dot x c.keys) + c.bias

def lookup (t : Int) : List (Int × Int) → Option Int
  | [] => none
  | (i,v)::l => if t = i then some v else lookup t l

def mass (r : Row f) (x : Ports f) (c : Column f) :=
  (lookup (address r x c) r.table).getD 0

def seen (l : List (Column f)) := l.filter Column.visible

def num (r : Row f) (x : Ports f) : List (Column f) → Int
  | [] => 0
  | c::l => mass r x c * x c.value + num r x l

def den (r : Row f) (x : Ports f) : List (Column f) → Int
  | [] => 0
  | c::l => mass r x c + den r x l

def out (r : Row f) (x : Ports f) :=
  x r.residual + Delta.nearest (den r x (seen r.cols)) (num r x (seen r.cols))

-- Each visible pair reads both ports. A scalar value is read once.
def pull : List (Column f) → Nat
  | [] => 0
  | c::l => (2*c.keys.length+1) + pull l

-- A measured streaming schedule. It skips invisible columns before
-- either lookup or dot product. No dense attention matrix need be saved.
def run (r : Row f) (x : Ports f) : List (Column f) → Int → Int → Nat → Int × Int × Nat
  | [], u, z, n => (u,z,n)
  | c::l, u, z, n =>
    if c.visible then
      let a := mass r x c
      run r x l (u+a*x c.value) (z+a) (n+(2*c.keys.length+1))
    else run r x l u z n

theorem streamed (r : Row f) (x : Ports f) (l : List (Column f)) (u z : Int) (n : Nat) :
    run r x l u z n = (u+num r x (seen l),z+den r x (seen l),n+pull (seen l)) := by
  induction l generalizing u z n with
  | nil => simp [seen,run,num,den,pull]
  | cons c l ih =>
    cases hc : c.visible <;>
      simp [run,seen,hc,ih,num,den,pull,Int.add_assoc,Nat.add_assoc]

-- Prefix fields for the layout are charged even for masked columns.
def assets (r : Row f) :=
  2*Tariff.natBits f.code.length + Tariff.sint r.divisor +
  Tariff.natBits r.width + Tariff.sint r.floorVal +
  Tariff.listBits (fun (p : Int × Int) => Tariff.sint p.1 + Tariff.sint p.2) r.table +
  Tariff.listBits (fun (c : Column f) =>
    1 + Tariff.sint c.bias + Tariff.natBits f.code.length +
      Tariff.listBits (fun (_ : Reg f × Reg f) => 2*Tariff.natBits f.code.length) c.keys) r.cols

def calls (r : Row f) := pull (seen r.cols) + 1
def word (r : Row f) := Binary.frameBits r.width
def ops (r : Row f) :=
  8 + r.cols.length + pull (seen r.cols) + (seen r.cols).length*(r.table.length+8)
def fast (r : Row f) :=
  assets r + (32 + 4*(r.width+2))*word r
def peak (r : Row f) :=
  fast r + (f.code.length+1)*word r
def traffic (r : Row f) :=
  assets r + (calls r + 1)*word r
def work (r : Row f) :=
  traffic r + ops r * (Binary.fee r.width + 8*word r)

def fits (r : Row f) (p : Limit) :=
  ops r ≤ p.ops ∧ traffic r ≤ p.io ∧ fast r ≤ p.fast ∧ peak r ≤ p.peak ∧ work r ≤ p.bitOps
instance (r : Row f) (p : Limit) : Decidable (fits r p) := by unfold fits; infer_instance

def span (w : Nat) (z : Int) := decide (-(2^w : Int) < z ∧ z < (2^w : Int))

def dotOK (x : Ports f) (w : Nat) : List (Reg f × Reg f) → Bool
  | [] => true
  | (q,k)::l =>
    span w (x q) && span w (x k) && span w (x q*x k) &&
    span w (dot x ((q,k)::l)) && dotOK x w l

-- Recheck all partial sums in the actual order. The accumulator
-- bounds cannot be inferred from a small final answer.
def prefixes (r : Row f) (x : Ports f) : List (Column f) → Int → Int → Bool
  | [], _, _ => true
  | c::l, u, z =>
    let w := r.width
    let a := mass r x c
    let t := u + a*x c.value
    let b := z + a
    (lookup (address r x c) r.table).isSome && decide (0 ≤ a) &&
    dotOK x w c.keys && span w (address r x c) && span w a &&
    span w (x c.value) && span w (a*x c.value) && span w t && span w b &&
    prefixes r x l t b

def ready (r : Row f) (x : Ports f) :=
  let a := den r x (seen r.cols)
  let u := num r x (seen r.cols)
  prefixes r x (seen r.cols) 0 0 && span r.width (x r.residual) && span r.width (out r x) &&
    decide (0 < r.floorVal ∧ r.floorVal ≤ a ∧ a < (2^r.width:Int) ∧
      -(2^r.width:Int) < u ∧ u < (2^r.width:Int))

def emit (r : Row f) (x : Ports f) :=
  let v := run r x r.cols 0 0 0
  (x r.residual + Binary.nearest r.width v.2.1 v.1, v.2.2 + 1)

def issue (r : Row f) (x : Ports f) :=
  if ready r x then some (emit r x) else none

theorem issued (r : Row f) (x : Ports f) (ok : ready r x = true) :
    issue r x = some (out r x,calls r) := by
  have h := ok
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [issue,ok,if_true,emit,streamed,Int.zero_add,Nat.zero_add,calls,out]
  rw [Binary.nearest_eq r.width _ _ ⟨Int.lt_of_lt_of_le h.2.1 h.2.2.1,h.2.2.2.1⟩
    h.2.2.2.2]

theorem masked (r : Row f) (x : Ports f) (h : seen r.cols = []) :
    issue r x = none := by
  have bad : ready r x ≠ true := by
    intro ok
    simp only [ready,h,den,num,Bool.and_eq_true,decide_eq_true_eq] at ok
    have a := ok.2.1
    have b := ok.2.2.1
    omega
  simp only [issue,if_neg bad]

theorem invalid (r : Row f) (x : Ports f) (u z : Int) (l : List (Column f))
    (c : Column f) (m : c ∈ l) (bad : lookup (address r x c) r.table = none) :
    prefixes r x l u z = false := by
  induction l generalizing u z with
  | nil => simp at m
  | cons j l ih =>
    rcases List.mem_cons.mp m with e|e
    · subst j
      simp [prefixes,bad]
    · rw [prefixes]
      simp only [ih _ _ e,Bool.and_false]

-- Numerator perturbation uses the *observed mass changes*, never a
-- smoothness promise about an unknown exponential implementation.
def budget (r : Row f) (x y : Ports f) (F : Int) : List (Column f) → Int
  | [] => 0
  | c::l => (iabs (mass r x c)*F +
      iabs (mass r x c - mass r y c)*iabs (y c.value)) + budget r x y F l

private theorem twoTerms {a b c d r s : Int} (h : iabs (a-b) ≤ r) (t : iabs (c-d) ≤ s) :
    iabs ((a+c)-(b+d)) ≤ r+s := by
  have m := (iabs_le_iff _ _).mp h
  have n := (iabs_le_iff _ _).mp t
  apply (iabs_le_iff _ _).mpr
  omega

theorem numerator (r : Row f) (x y : Ports f) (F : Int) (h : ∀ i, iabs (x i-y i) ≤ F)
    (l : List (Column f)) :
    iabs (num r x l - num r y l) ≤ budget r x y F l := by
  induction l with
  | nil =>
    rw [num,num,budget]
    apply (iabs_le_iff _ _).mpr
    omega
  | cons c l ih =>
    rw [num,num,budget]
    refine twoTerms ?_ ih
    have a : iabs (mass r x c * x c.value - mass r x c * y c.value) ≤ iabs (mass r x c)*F := by
      rw [← Int.mul_sub,iabs_mul]
      exact Int.mul_le_mul_of_nonneg_left (h c.value) (iabs_nonneg _)
    have b : iabs (mass r x c * y c.value - mass r y c * y c.value) ≤
        iabs (mass r x c - mass r y c)*iabs (y c.value) := by
      rw [← Int.sub_mul,iabs_mul]
      exact Int.le_refl _
    exact distillation_pointwise_triangle _ _ _ _ _ a b

def radius (r : Row f) (x y : Ports f) (F : Int) :=
  let l := seen r.cols
  let a := den r x l
  let b := den r y l
  F + Interval.up (a/2 + budget r x y F l + b/2 +
    iabs (Delta.nearest b (num r y l))*iabs (a-b)) r.floorVal

theorem distortion (r : Row f) (x y : Ports f) (F : Int)
    (h : ∀ i, iabs (x i-y i) ≤ F) (hx : ready r x = true) (hy : ready r y = true) :
    iabs (out r x - out r y) ≤ radius r x y F := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at hx hy
  exact twoTerms (h r.residual) (Interval.ratio _ _ _ _ _ _ _
    hx.2.1 hx.2.2.1 hy.2.2.1 (numerator r x y F h (seen r.cols)) (Int.le_refl _))

def apart (r : Row f) :=
  decide (r.residual ≠ r.target) && r.cols.all fun c =>
    decide (c.value ≠ r.target) &&
    c.keys.all (fun e => decide (e.1 ≠ r.target ∧ e.2 ≠ r.target))

-- The calibration target is reserved for the verifier. Altering that
-- port alone, with all other addresses fixed, cannot change execution.
theorem independent (r : Row f) (ok : apart r = true) (x y : Ports f)
    (same : ∀ i, i ≠ r.target → x i = y i) :
    emit r x = emit r y := by
  simp only [apart,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  have eq : ∀ l : List (Reg f × Reg f),
      (∀ e ∈ l, e.1 ≠ r.target ∧ e.2 ≠ r.target) → dot x l = dot y l := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons e l ih =>
      obtain ⟨q,k⟩ := e
      intro h
      have z := h (q,k) (List.mem_cons_self)
      rw [dot,dot,same q z.1,same k z.2,ih (fun i m => h i (List.mem_cons_of_mem _ m))]
  have trace : ∀ (l : List (Column f)) (u v : Int) (n : Nat),
      (∀ c ∈ l, c ∈ r.cols) → run r x l u v n = run r y l u v n := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons c l ih =>
      intro u v n sub
      have good := ok.2 c (sub c List.mem_cons_self)
      have addr : mass r x c = mass r y c := by
        simp only [mass,address,eq c.keys good.2]
      have rest := fun (a b : Int) (j : Nat) => ih a b j (fun i m => sub i (List.mem_cons_of_mem _ m))
      rw [run,run,addr,same c.value good.1]
      split <;> exact rest _ _ _
  unfold emit
  rw [trace r.cols 0 0 0 (fun _ m => m),same r.residual ok.1]

-- Only the reference row is compared with the target projection.
-- The changed computation inherits the bound by composition.
def test (r : Row f) (x y : Ports f) (F : Int) (p : Limit) :=
  ready r x && ready r y &&
    decide (radius r x y F + iabs (out r y - y r.target) + F ≤ p.error)

def check (d : Rig f J) (chart : Window.Chart f) (r : Row f) (F : Int) (p : Limit) :=
  decide (fits r p ∧ 0 < r.divisor ∧ r.divisor < (2^r.width:Int) ∧
    (r.table.map Prod.fst).Nodup ∧ peak r < 2^r.width ∧ apart r = true) &&
    r.table.all (fun pair => span r.width pair.1 && span r.width pair.2) &&
    r.cols.all (fun c => span r.width c.bias) &&
    chart.rows.all (fun z => test r (score d z) (ideal d z) F p)

structure Cert (d : Rig f J) (r : Row f) (F : Int) (p : Limit) (z : Input f) : Prop where
  resources : fits r p
  scale : 0 < r.divisor
  disjoint : apart r = true
  lane : issue r (score d z) = some (out r (score d z),calls r)
  reference : issue r (ideal d z) = some (out r (ideal d z),calls r)
  both : iabs (out r (score d z) - out r (ideal d z)) ≤ radius r (score d z) (ideal d z) F
  bound : iabs (out r (score d z) - score d z r.target) ≤ p.error

theorem verify [DecidableEq J] (d : Rig f J) (chart : Window.Chart f) (r : Row f) (F : Int) (p : Limit)
    {a : Slice f} {g : Panel.Registry f Y} {E : Int} {y : State f Y}
    (ok : check d chart r F p = true) (hit : Panel.Hit d a chart g F E y) :
    Cert d r F p y.1 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨z,hz,_,eq,_⟩ := hit.witness
  have value := ok.2 z hz
  have fine : score d z = score d y.1 := by
    funext i
    simp only [score,expr,eq]
  have base : ideal d z = ideal d y.1 := by
    funext i
    simp only [ideal,expr,eq]
  rw [fine,base] at value
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at value
  have input : ∀ i, iabs (score d y.1 i - ideal d y.1 i) ≤ F :=
    fun i => (hit.result i).1.2.1
  have e := distortion r _ _ F input value.1.1 value.1.2
  refine ⟨ok.1.1.1.1,ok.1.1.1.2.1,ok.1.1.1.2.2.2.2.2,issued r _ value.1.1,issued r _ value.1.2,e,?_⟩
  have tail := input r.target
  rw [iabs_sub_comm] at tail
  exact Int.le_trans (distillation_pointwise_triangle _ _ _ _ _
    (distillation_pointwise_triangle _ _ _ _ _ e (Int.le_refl (iabs (out r (ideal d y.1)-ideal d y.1 r.target)))) tail) value.2

theorem point (d : Rig f J) (r : Row f) (F : Int) (p : Limit) {z : Input f}
    (h : Cert d r F p z) {x budget : Int} (near : iabs (score d z r.target - x) ≤ budget) :
    iabs (out r (score d z) - x) ≤ p.error + budget :=
  distillation_pointwise_triangle _ _ _ _ _ h.bound near


def binaryDot (x : Ports f) (w : Nat) : List (Reg f × Reg f) → Int
  | [] => 0
  | (q,k)::l => Binary.mul w (x q) (x k) + binaryDot x w l

theorem scaledDot (r : Row f) (x : Ports f) (c : Column f)
    (scale : 0 < r.divisor ∧ r.divisor < (2^r.width:Int))
    (ok : dotOK x r.width c.keys = true) :
    Binary.nearest r.width r.divisor (binaryDot x r.width c.keys) + c.bias =
      address r x c := by
  have eq : ∀ l, dotOK x r.width l = true →
      binaryDot x r.width l = dot x l ∧ span r.width (dot x l) = true := by
    intro l
    induction l with
    | nil =>
      intro _
      have pos := Int.lt_trans scale.1 scale.2
      refine ⟨rfl,?_⟩
      change span r.width 0 = true
      rw [span,decide_eq_true_eq]
      exact ⟨by omega,pos⟩
    | cons e l ih =>
      obtain ⟨q,k⟩ := e
      intro testOK
      simp only [dotOK,Bool.and_eq_true] at testOK
      refine ⟨?_,testOK.1.2⟩
      rw [binaryDot,dot,
        Binary.mul_eq _ _ _ (of_decide_eq_true testOK.1.1.1.1)
          (of_decide_eq_true testOK.1.1.1.2),(ih testOK.2).1]
  obtain ⟨same,range⟩ := eq _ ok
  rw [same,Binary.nearest_eq _ _ _ scale (of_decide_eq_true range),address]

-- A fixed streamed schedule with cold initialization and no data-port
-- reuse between rows. Only frozen layout reads can be amortized.
def resident (r : Row f) (n : Nat) := assets r + n*((calls r + 1)*word r)

theorem reuse (r : Row f) (n : Nat) :
    (n+1)*traffic r = resident r (n+1) + n*assets r := by
  unfold resident traffic
  rw [Nat.mul_add,Nat.succ_mul n (assets r)]
  omega

theorem issuedTraffic (r : Row f) (x : Ports f) (n : Nat) (v : Int)
    (ok : issue r x = some (v,n)) :
    assets r + (n+1)*word r = traffic r := by
  cases h : ready r x with
  | false => simp [issue,h] at ok
  | true =>
    rw [issued _ _ h] at ok
    have he := congrArg Prod.snd (Option.some.inj ok)
    change calls r = n at he
    rw [← he,traffic]

end Kernel17
