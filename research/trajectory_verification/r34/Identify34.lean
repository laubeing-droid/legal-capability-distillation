import Inverse34
import Probe34

namespace Identify34
open Inverse34

variable {u : Measure} {n : Nat}

def value (p : Route u n) (x : Row n) := eval x (plug p.1 p.2)

def identify (front : List (Expr u n)) (back : List (List (Frame u n)))
    (legal : List (Route u n)) (rs : List (Anchor n)) (asks : List (Row n))
    (reply : Row n → Option Int) :=
  let bucket := routes front back legal
  let kept := scan rs bucket
  let fuel := kept.1.length - 1
  let r := Probe34.active value asks reply fuel kept.1
  (r.1, r.2, kept.2)

-- The library is structural. External observations concern only authorized
-- arguments. There is no assumption that the scan or the search succeeded.
theorem recovered (front : List (Expr u n)) (back : List (List (Frame u n)))
    (legal : List (Route u n)) (rs : List (Anchor n)) (asks : List (Row n))
    (reply : Row n → Option Int) (t : Route u n)
    (hf : t.1 ∈ front) (hb : t.2 ∈ back) (hl : t ∈ legal)
    (audit : ∀ r ∈ rs, value t r.1 = r.2)
    (auth : ∀ x ∈ asks, reply x = some (value t x))
    (sep : (routes front back legal).Pairwise
      (fun a b => ∃ x ∈ asks, value a x ≠ value b x)) :
    let b := routes front back legal
    let out := identify front back legal rs asks reply
    out.1 = some t ∧
    out.2.1.length ≤ (scan rs b).1.length - 1 ∧
    (∀ pair ∈ out.2.1, pair.1 ∈ asks ∧ reply pair.1 = pair.2) ∧
    out.2.2 = b.length * rs.length := by
  let b := routes front back legal
  have hm : t ∈ (scan rs b).1 := (joined front back legal rs t).mpr ⟨hf,hb,hl,audit⟩
  let rel : Route u n → Route u n → Prop :=
    fun a b => ∃ x ∈ asks, value a x ≠ value b x
  have inherits : ∀ ps : List (Route u n), ps.Pairwise rel → (scan rs ps).1.Pairwise rel := by
    intro ps
    induction ps with
    | nil => intro; exact .nil
    | cons p ps ih =>
      intro pw
      obtain ⟨first,rest⟩ := List.pairwise_cons.mp pw
      simp only [scan]
      split
      · exact List.pairwise_cons.mpr ⟨fun q hq => first _ (((scanExact rs ps q).1.mp hq).1),ih rest⟩
      · exact ih rest
  have hw := Probe34.activeCalls value asks reply ((scan rs b).1.length-1) (scan rs b).1
  exact ⟨Probe34.identify value asks reply t auth _ _ hm (inherits _ sep) (by omega),
    hw.1,hw.2,(scanExact _ _ t).2⟩

-- A batch with one common observation can preserve arbitrarily many distinct
-- routes. Each different k also defines a different function on all integers.
def candidate (k : Nat) : Route .ticks 1 := (.read 0,[(.cap,.fixed (k : Int))])
def repeated (m : Nat) : List (Anchor 1) := List.replicate m (fun _ => 0,0)

theorem distinctCaps {i j : Nat} (ne : i ≠ j) :
    ∃ x, value (candidate i) x ≠ value (candidate j) x := by
  refine ⟨fun _ => (i : Int) + j,?_⟩
  change min (i : Int) (i + (j : Int)) ≠ min (j : Int) (i + (j : Int))
  omega

theorem fullBucket (m b : Nat) :
    let bucket := (List.range b).map candidate
    scan (repeated m) bucket = (bucket,b*m) := by
  have all : ∀ is : List Nat, scan (repeated m) (is.map candidate) =
      (is.map candidate,is.length*m) := by
    intro is
    induction is with
    | nil => simp [scan]
    | cons i is ih =>
      have h : (checkRows (candidate i) (repeated m)).1 = true := by
        apply (checked _ _).1.mpr
        intro r hr
        have er := (List.mem_replicate.mp hr).2
        rw [er]
        change min (i : Int) 0 = 0
        omega
      simp only [List.map_cons,scan,h,if_true,ih,(checked _ _).2,List.length_cons]
      simp [repeated,Nat.succ_mul,Nat.add_comm]
  simpa using all (List.range b)

-- One-shot January to March vs two January-February-March steps, in a
-- non-leap year. These are counterfactual day-port observations only.
def d : Expr .dayIndex 1 := .read 0
def direct : List (Frame .dayIndex 1) := [(.cap,.fixed 31)]
def via : List (Frame .dayIndex 1) := [(.cap,.fixed 31),(.cap,.fixed 28)]
def choices : List (Route .dayIndex 1) := [(d,direct),(d,via)]
def day (i : Int) : Row 1 := fun _ => i
def first : List (Anchor 1) := [(day 15,15)]

theorem calendarTrace :
    let bucket := routes [d] [direct,via] choices
    scan first bucket = (choices,2) ∧
    value (d,direct) (day 31) = 31 ∧ value (d,via) (day 31) = 28 ∧
    (identify [d] [direct,via] choices first [day 15] (fun _ => some 15)).1 = none ∧
    (identify [d] [direct,via] choices first [day 31] (fun _ => none)).1 = none := by
  decide

theorem calendarReply (reply : Row 1 → Option Int) (p : Route .dayIndex 1)
    (hp : p ∈ choices) (live : reply (day 31) = some (value p (day 31))) :
    let out := identify [d] [direct,via] choices first [day 31] reply
    out.1 = some p ∧ out.2.1.length ≤ 1 ∧ out.2.2 = 2 := by
  have hmem : p.1 ∈ [d] ∧ p.2 ∈ [direct,via] ∧ ∀ r ∈ first, value p r.1 = r.2 := by
    rcases List.mem_cons.mp hp with a|b
    · rw [a]
      simp only [first,List.mem_singleton]
      exact ⟨trivial,by simp,fun _ hr => hr.symm ▸ (show value (d,direct) (day 15) = 15 from rfl)⟩
    · rw [List.eq_of_mem_singleton b]
      simp only [first,List.mem_singleton]
      exact ⟨trivial,by simp,fun _ hr => hr.symm ▸ (show value (d,via) (day 15) = 15 from rfl)⟩
  have sep : (routes [d] [direct,via] choices).Pairwise
      (fun a b => ∃ x ∈ [day 31], value a x ≠ value b x) := by
    change choices.Pairwise _
    simp only [choices,List.pairwise_cons,List.mem_singleton]
    exact ⟨fun b h => ⟨day 31,by simp,h.symm ▸
      (show value (d,direct) (day 31) ≠ value (d,via) (day 31) by decide)⟩,
      fun _ h => False.elim (List.not_mem_nil h),.nil⟩
  have h := recovered [d] [direct,via] choices first [day 31] reply p hmem.1 hmem.2.1
    hp hmem.2.2 (fun x hx => by rw [List.eq_of_mem_singleton hx]; exact live) sep
  exact ⟨h.1,h.2.1,h.2.2.2⟩

end Identify34
