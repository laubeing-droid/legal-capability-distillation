import Requests

namespace Prune
open LegalAnonymizer.Spec.DistillationBound
variable {I : Type} [DecidableEq I]

-- A simultaneous cut. An edit cannot replace a protected input.
structure Spec (I : Type) where
  rows : List (I → Int)
  heads : List I
  edits : List (I → Int)
  ports : List I
  eval : (I → Int) → I → Option Int
  tol : Int

def patch (ports keep : List I) (x v : I → Int) (i : I) :=
  if i ∈ ports ∧ i ∉ keep then v i else x i

theorem protectedRead (ports keep : List I) (x v : I → Int) (i : I) (h : i ∉ ports) :
    patch ports keep x v i = x i := by simp [patch,h]

def near (r : Int) : Option Int → Option Int → Bool
  | some u, some w => decide (iabs (w-u) ≤ r)
  | _, _ => false

def good (c : Spec I) (keep : List I) :=
  c.rows.all (fun x => c.edits.all (fun v => c.heads.all (fun i =>
    near c.tol (c.eval x i) (c.eval (patch c.ports keep x v) i))))

def start (c : Spec I) := good c c.ports

-- Test whether each single insertion has a witness on the same cut.
def spliceOK (c : Spec I) :=
  c.rows.all (fun x => c.edits.all (fun v => c.ports.all (fun i =>
    c.edits.any (fun w => c.ports.all (fun j =>
      decide (w j = if j = i then x j else v j))))))

private theorem combine (c : Spec I) (mix : spliceOK c = true)
    (x : I → Int) (hx : x ∈ c.rows) (v : I → Int) (hv : v ∈ c.edits)
    (keep : List I) :
    ∃ w ∈ c.edits, ∀ j ∈ c.ports, w j = if j ∈ keep then x j else v j := by
  simp only [spliceOK,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at mix
  induction keep with
  | nil => exact ⟨v,hv,fun j _ => by simp⟩
  | cons i rest ih =>
    obtain ⟨u,hu,prev⟩ := ih
    by_cases h : i ∈ c.ports
    · obtain ⟨w,hw,eq⟩ := mix x hx u hu i h
      refine ⟨w,hw,?_⟩
      intro j hj
      by_cases e : j = i
      · subst j
        simp [eq i h]
      · simp [eq j hj,e,prev j hj]
    · refine ⟨u,hu,?_⟩
      intro j hj
      have e : j ≠ i := fun a => h (a ▸ hj)
      simp [e,prev j hj]

-- Keep the SAME base row throughout the inclusion argument.
theorem nested (c : Spec I) (mix : spliceOK c = true)
    (lo hi : List I) (sub : ∀ i ∈ lo, i ∈ hi)
    (x : I → Int) (hx : x ∈ c.rows) (v : I → Int) (hv : v ∈ c.edits) :
    ∃ w ∈ c.edits, patch c.ports hi x v = patch c.ports lo x w := by
  obtain ⟨w,hw,e⟩ := combine c mix x hx v hv hi
  refine ⟨w,hw,?_⟩
  funext i
  by_cases h : i ∈ c.ports
  · by_cases l : i ∈ lo
    · simp [patch,l,sub i l]
    · by_cases r : i ∈ hi <;> simp [patch,h,l,r,e i h]
  · simp [patch,h]

theorem monotone (c : Spec I) (mix : spliceOK c = true)
    (lo hi : List I) (sub : ∀ i ∈ lo, i ∈ hi) (pass : good c lo = true) :
    good c hi = true := by
  simp only [good,List.all_eq_true] at pass ⊢
  intro x hx v hv i hiMem
  obtain ⟨w,hw,e⟩ := nested c mix lo hi sub x hx v hv
  rw [e]
  exact pass x hx w hw i hiMem

def dropPort (s : List I) (j : I) := s.filter (fun i => decide (i ≠ j))

private theorem deleted (s : List I) (i j : I) :
    i ∈ dropPort s j ↔ i ∈ s ∧ i ≠ j := by
  simp only [dropPort,List.mem_filter,decide_eq_true_eq]

def step (c : Spec I) (s : List I) (i : I) :=
  if good c (dropPort s i) then dropPort s i else s

-- Traversal order is explicit. Each step tries exactly one deletion.
def scan (c : Spec I) : List I → List I → List I × Nat
  | [], s => (s,0)
  | i::rest, s =>
    let u := scan c rest (step c s i)
    (u.1,u.2+1)

def selected (c : Spec I) := (scan c c.ports c.ports).1
def budget (c : Spec I) :=
  (c.ports.length+1)*c.rows.length*c.edits.length*c.heads.length*2

theorem trials (c : Spec I) (order s : List I) : (scan c order s).2 = order.length := by
  induction order generalizing s with
  | nil => rfl
  | cons i l ih => simp only [scan,ih,List.length_cons]

theorem charge (c : Spec I) :
    ((scan c c.ports c.ports).2+1)*c.rows.length*c.edits.length*c.heads.length*2 =
      budget c := by rw [trials,budget]

private theorem smaller (c : Spec I) (s : List I) (i : I) :
    ∀ j ∈ step c s i, j ∈ s := by
  unfold step
  split
  · exact fun j h => ((deleted s j i).mp h).1
  · exact fun _ h => h

theorem decreases (c : Spec I) (order s : List I) : ∀ i ∈ (scan c order s).1, i ∈ s := by
  induction order generalizing s with
  | nil => exact fun _ a => a
  | cons i l ih =>
    intro j h
    exact smaller c s i j (ih (step c s i) j h)

private theorem maintains (c : Spec I) (order s : List I) (h : good c s = true) :
    good c (scan c order s).1 = true := by
  induction order generalizing s with
  | nil => exact h
  | cons i l ih =>
    apply ih (step c s i)
    unfold step
    split
    · assumption
    · exact h

theorem retained (c : Spec I) (ok : start c = true) (x : I → Int) (hx : x ∈ c.rows)
    (v : I → Int) (hv : v ∈ c.edits) (i : I) (hi : i ∈ c.heads) :
    ∃ u w, c.eval x i = some u ∧ c.eval (patch c.ports (selected c) x v) i = some w ∧
      iabs (w-u) ≤ c.tol := by
  have all : good c (selected c) = true := maintains c c.ports c.ports ok
  simp only [good,List.all_eq_true] at all
  have r := all x hx v hv i hi
  cases a : c.eval x i with
  | none => simp [a,near] at r
  | some u =>
    cases b : c.eval (patch c.ports (selected c) x v) i with
    | none => simp [a,b,near] at r
    | some w => exact ⟨u,w,rfl,rfl,by simpa only [a,b,near,decide_eq_true_eq] using r⟩

private theorem necessary (c : Spec I) (mix : spliceOK c = true)
    (t order s : List I) (faith : good c t = true)
    (sub : ∀ i ∈ t, i ∈ (scan c order s).1)
    (j : I) (last : j ∈ (scan c order s).1) (visit : j ∈ order) : j ∈ t := by
  induction order generalizing s with
  | nil => simp at visit
  | cons i l ih =>
    rcases List.mem_cons.mp visit with e | visited
    · subst j
      by_cases kept : i ∈ t
      · exact kept
      · have le (a : I) (m : a ∈ t) : a ∈ dropPort s i := by
          have small := decreases c (i::l) s a (sub a m)
          exact (deleted s a i).mpr ⟨small,fun h => kept (h ▸ m)⟩
        have passed : step c s i = dropPort s i := by
          rw [step,if_pos (monotone c mix t (dropPort s i) le faith)]
        have m := decreases c l (step c s i) i last
        rw [passed] at m
        exact False.elim (((deleted s i i).mp m).2 rfl)
    · exact ih (step c s i) sub last visited

theorem minimal (c : Spec I) (_ok : start c = true) (mix : spliceOK c = true)
    (t : List I) (sub : ∀ i ∈ t, i ∈ selected c) (faith : good c t = true) :
    ∀ i ∈ selected c, i ∈ t := by
  intro i last
  have visit := decreases c c.ports c.ports i last
  exact necessary c mix t c.ports c.ports faith sub i last visit

-- Correlated patches can pass after two deletions although both
-- individual attempts fail. Exact bounded evaluation, no sampling.
def cancel : Spec Bool :=
  ⟨[fun _ => 1],[true],[fun _ => 0],[false,true],
    fun x _ => some (x false - x true),0⟩

theorem trap :
    start cancel = true ∧ spliceOK cancel = false ∧
    selected cancel = [false,true] ∧ good cancel [] = true := by
  decide

-- Projecting out the base row and then forming a Cartesian product
-- changes the error, even when the two functions are identical.
theorem wrongProduct :
    (∀ x : Int, 0 ≤ x → x ≤ 1 → iabs (x-x) ≤ 0) ∧
    (∃ x y : Int, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ ¬ iabs (y-x) ≤ 0) := by
  constructor
  · intro x _ _
    exact (iabs_le_iff _ _).mpr (by omega)
  · exact ⟨0,1,by omega,by omega,by omega,by omega,fun h => by
      have p := (iabs_le_iff _ _).mp h
      omega⟩

omit [DecidableEq I] in
private theorem splitSize (a : I) (b : Int) (vs : List (I → Int)) :
    (vs.filter (fun v => decide (v a = b))).length +
      (vs.filter (fun v => decide (v a ≠ b))).length = vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    by_cases e : v a = b
    · have ne : ¬(v a ≠ b) := fun t => t e
      simp only [List.filter_cons,decide_eq_true_eq,if_pos e,if_neg ne,
        List.length_cons]
      omega
    · simp only [List.filter_cons,decide_eq_true_eq,if_neg e,if_pos e,List.length_cons]
      omega

private theorem cube (p : List I) (vs : List (I → Int)) (x v : I → Int)
    (nd : p.Nodup) (apart : ∀ i ∈ p, x i ≠ v i)
    (h : ∀ t : List I, ∃ w ∈ vs, ∀ i ∈ p, w i = if i ∈ t then x i else v i) :
    2^p.length ≤ vs.length := by
  induction p generalizing vs with
  | nil =>
    obtain ⟨w,hw,_⟩ := h []
    cases vs with
    | nil => simp at hw
    | cons a l => simp
  | cons a p ih =>
    rw [List.nodup_cons] at nd
    have miss (i : I) (m : i ∈ p) : i ≠ a := fun e => nd.1 (e ▸ m)
    have rest (i : I) (m : i ∈ p) := apart i (List.mem_cons.mpr (Or.inr m))
    have l : 2^p.length ≤ (vs.filter (fun w => decide (w a = x a))).length := by
      apply ih _ nd.2 rest
      intro t
      obtain ⟨w,m,e⟩ := h (a::t)
      have atA : w a = x a := by simpa using e a (by simp)
      refine ⟨w,List.mem_filter.mpr ⟨m,by simpa only [decide_eq_true_eq] using atA⟩,?_⟩
      intro i mi
      simpa [miss i mi] using e i (List.mem_cons.mpr (Or.inr mi))
    have r : 2^p.length ≤ (vs.filter (fun w => decide (w a ≠ x a))).length := by
      apply ih _ nd.2 rest
      intro t
      obtain ⟨w,m,e⟩ := h (dropPort t a)
      have atA : w a = v a := by simpa [deleted] using e a (by simp)
      have ne : w a ≠ x a := by rw [atA]; exact Ne.symm (apart a (by simp))
      refine ⟨w,List.mem_filter.mpr ⟨m,by simpa only [decide_eq_true_eq] using ne⟩,?_⟩
      intro i mi
      simpa [deleted,miss i mi] using e i (List.mem_cons.mpr (Or.inr mi))
    rw [List.length_cons,Nat.pow_succ]
    have n := splitSize a (x a) vs
    omega

-- Replacing an axis by an explicit splice-closed edit table can
-- itself require exponentially many vectors.
theorem editFloor (c : Spec I) (mix : spliceOK c = true)
    (x : I → Int) (hx : x ∈ c.rows) (v : I → Int) (hv : v ∈ c.edits)
    (nd : c.ports.Nodup) (apart : ∀ i ∈ c.ports, x i ≠ v i) :
    2^c.ports.length ≤ c.edits.length :=
  cube _ _ x v nd apart (combine c mix x hx v hv)

end Prune
