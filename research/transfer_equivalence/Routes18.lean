import Choice18

namespace Routes18
open Choice18 Clocked Bridge Flow Interpreter
variable {f : Origin.Image} {Y K : Type}

abbrev Backend (f : Origin.Image) (Y K : Type) :=
  Finite.Data (State f Y) (Reg f) Int K

variable (c : Window.Chart f) (reg : Panel.Registry f Y) (d : Backend f Y K)
variable (q : Clocked.Task f Y K)

-- No hidden state in this selector. Terminal checks precede graph work.
def choose (p : Reader) (s : List (State f Y)) : Option (Reg f) :=
  match s with
  | [] => none
  | y::_ =>
    let l := row (Finite.machine d) s
    if l.isEmpty then none
    else if Panel.renew reg.bound (reg.current y) (reg.live y) then
      match p (Window.trim c.k y.1.val) with
      | none => none
      | some cells => Swap17.ballot (Heads18.read cells) l
    else none

def Enabled := ∀ s, Reach q s → ∀ y, s y →
  Panel.renew reg.bound (reg.current y) (reg.live y) = true

theorem locked (h : Finite.Link d q) (fresh : Enabled reg q)
    (p : Reader) (ok : Consistent c q p) (s : List (State f Y))
    (rs : Reach q (Finite.view s)) : choose c reg d p s = select q (Finite.view s) := by
  classical
  have z := Finite.implements d q h
  have lists : row (Finite.machine d) s = menu q (Finite.view s) := by
    have pred : (Finite.machine d).legal s =
        fun a => decide ((obs q).legal (Finite.view s) a) := by
      funext a
      apply Bool.eq_iff_iff.mpr
      simp only [z.legal,decide_eq_true_eq]
    simp only [row,menu,z.go s,z.options s,pred]
  cases s with
  | nil =>
    obtain ⟨y,hy⟩ := Flow.inhabited q rs
    simp [Finite.view] at hy
  | cons y l =>
    have mem : Finite.view (y::l) y := List.mem_cons_self
    obtain ⟨u,run,out⟩ := ok _ rs y mem
    rw [choose,lists,fresh _ rs y mem]
    cases e : menu q (Finite.view (y::l)) with
    | nil => rw [e] at out; exact out
    | cons i t =>
      rw [e] at out
      simp only [List.isEmpty_cons,Bool.false_eq_true,if_false,if_true,run]
      exact out

private theorem weave {A B : Type} (l : List A) (u v : A → List B)
    (eq : ∀ x ∈ l, u x = v x) : l.flatMap u = l.flatMap v := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,eq _ List.mem_cons_self,
      ih (fun y hy => eq _ (List.mem_cons_of_mem _ hy))]

theorem replay (h : Finite.Link d q) (fresh : Enabled reg q) (p : Reader) (ok : Consistent c q p)
    (n : Nat) (s : List (State f Y)) (x : State f Y)
    (rs : Reach q (Finite.view s)) (hx : Finite.view s x) :
    Repair.traces d (choose c reg d p) n s x = Repair.traces d (Repair.old d) n s x := by
  induction n generalizing s x with
  | zero => rfl
  | succ n ih =>
    have eq : Repair.old d s = select q (Finite.view s) :=
      Interpreter.equivalent _ _ (Finite.implements d q h) s
    rw [Repair.traces, Repair.traces d (Repair.old d), locked c reg d q h fresh p ok s rs, eq]
    cases sel : select q (Finite.view s) with
    | none => rfl
    | some i =>
      have access := Flow.selection q (Finite.view s)
      rw [sel] at access
      have legal := ((Flow.offered q (Finite.view s) i).mp access.1).2.2
      apply weave
      intro oy mem
      have step := (h.moves x i oy.1 oy.2).mp mem
      have hy : Flow.next q (Finite.view s) i oy.1 oy.2 := ⟨x,hx,step⟩
      have reach : Reach q (Flow.next q (Finite.view s) i oy.1) := .advance rs legal ⟨_,hy⟩
      have post := Finite.posterior d q h s i oy.1
      rw [← post] at hy reach
      rw [ih _ _ reach hy]

end Routes18
