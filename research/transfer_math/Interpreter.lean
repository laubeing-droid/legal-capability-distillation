import Evolution

namespace Interpreter
open Program SystemProof EndToEnd Flow Interfaces Evolution
variable {X Z I O K M : Type} [DecidableEq I]

/-- Data needed on line. No hidden state, teacher, action oracle, future
    receipt, truth predicate or search over arbitrary propositions. -/
structure Machine (M I O : Type) where
  init : M
  continueNow : M → Bool
  candidates : M → List I
  legal : M → I → Bool
  plan : M → Instance I
  retry : M → Bool
  update : M → I → O → M
  verifiedNow : M → Bool

variable (b : Machine M I O)

def row (s : M) :=
  if b.continueNow s then (b.candidates s).filter (b.legal s) else []

def output (s : M) :=
  if b.retry s then revised (b.plan s) else cached (b.plan s)

def action (s : M) : Option I :=
  match row b s with
  | [] => none
  | a :: rest =>
    let bank := output b s
    some (Rate.pick (fun (_ : Unit) i => -read (bank i)) () a rest)

inductive Event (I : Type) where
  | pass
  | hold
  | request (a : I)

def dispatch (s : M) (fuel : Nat) : Event I :=
  if b.verifiedNow s then .pass else
  match fuel with
  | 0 => .hold
  | _+1 => match action b s with
    | none => .hold
    | some a => .request a

def play (s : M) (log : List (I × O)) := log.foldl (fun d e => b.update d e.1 e.2) s

variable (p : Job X Z I O K)

structure Refines (view : M → X → Prop) : Prop where
  init : view b.init = p.start
  go : ∀ m, b.continueNow m = true ↔ openFor p (view m)
  options : ∀ m, b.candidates m = p.options (view m)
  legal : ∀ m a, b.legal m a = true ↔ (obs p).legal (view m) a
  plan : ∀ m, b.plan m = net p (view m)
  retry : ∀ m, b.retry m = true ↔ gate (b.plan m) 1
  after : ∀ m a o, view (b.update m a o) = Flow.next p (view m) a o
  verify : ∀ m, b.verifiedNow m = true ↔ ready p (view m)

variable {view : M → X → Prop}

theorem equivalent (r : Refines b p view) (m : M) :
    action b m = select p (view m) := by
  classical
  have list : row b m = menu p (view m) := by
    have pred : b.legal m = fun a => decide ((obs p).legal (view m) a) := by
      funext a
      apply Bool.eq_iff_iff.mpr
      simp only [r.legal,decide_eq_true_eq]
    simp only [row, menu, r.go m, r.options m, pred]
  have values : output b m = result (net p (view m)) := by
    simp only [output,r.retry m,r.plan m,result,choose]
  unfold action select
  rw [list]
  cases menu p (view m) with
  | nil => rfl
  | cons a t =>
    have eq (xs : List I) :
        Rate.pick (fun (_ : Unit) i => -read (output b m i)) () a xs =
        Rate.pick (fun j i => -score p j i) (view m) a xs := by
      induction xs with
      | nil => rfl
      | cons i xs ih => simp only [Rate.pick,ih] <;> simp only [values,score]
    exact congrArg some (eq t)

/- This finite-support interpreter branches only AFTER action selection.
   It can also be evaluated lazily, retaining a single returned pair. -/
abbrev Env (X I O : Type) := X → I → List (O × X)
variable (env : Env X I O)

def support := ∀ x a o y, (o,y) ∈ env x a ↔ p.transfer x a o y

def walk : Nat → M → X → List (History I O X × M × X)
  | 0, m, x => [([],m,x)]
  | n+1, m, x =>
    match action b m with
    | none => [([],m,x)]
    | some a => (env x a).flatMap fun oy =>
      (walk n (b.update m a oy.1) oy.2).map fun rest =>
        ((a,oy.1,oy.2)::rest.1, rest.2)

def generated (view : M → X → Prop) (n : Nat) (m : M) (x : X) (t : History I O X) (d : X → Prop) (z : X) :=
  ∃ f, (t,f,z) ∈ walk b env n m x ∧ view f = d

theorem forward (r : Refines b p view) (e : support p env) (n : Nat) (m : M)
    (x : X) (t : History I O X) (f : M) (z : X)
    (member : (t,f,z) ∈ walk b env n m x) :
    Path p n (view m) x t (view f) z := by
  induction n generalizing m x t with
  | zero =>
    simp only [walk,List.mem_singleton,Prod.mk.injEq] at member
    obtain ⟨rfl,rfl,rfl⟩ := member
    exact .stop (.inl rfl)
  | succ n ih =>
    rw [walk] at member
    cases choice : action b m with
    | none =>
      rw [choice] at member
      simp only [List.mem_singleton,Prod.mk.injEq] at member
      obtain ⟨rfl,rfl,rfl⟩ := member
      exact .stop (.inr ((equivalent b p r _).symm.trans choice))
    | some a =>
      rw [choice] at member
      obtain ⟨⟨o,y⟩,move,rest⟩ := List.mem_flatMap.mp member
      obtain ⟨⟨tail,j,v⟩,mem,eq⟩ := List.mem_map.mp rest
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl,rfl⟩ := eq
      have later := ih (b.update m a o) y tail mem
      rw [r.after] at later
      exact .send ((equivalent b p r _).symm.trans choice) ((e _ _ _ _).mp move) later

theorem backward (r : Refines b p view) (e : support p env)
    {n s x t d z} (run : Path p n s x t d z)
    (m : M) (start : view m = s) : generated b env view n m x t d z := by
  induction run generalizing m with
  | @stop n s x halt =>
    refine ⟨m,?_,start⟩
    cases n with
    | zero => simp [walk]
    | succ n =>
      have eq := halt.resolve_left (Nat.succ_ne_zero n)
      rw [walk, equivalent b p r, start, eq]
      simp
  | @send n s x a o y t d z pick mv _ ih =>
    obtain ⟨f,mem,last⟩ := ih (b.update m a o) (by rw [r.after,start])
    refine ⟨f,?_,last⟩
    rw [walk,equivalent b p r,start,pick]
    exact List.mem_flatMap.mpr ⟨(o,y),(e x a o y).mpr mv,
      List.mem_map.mpr ⟨(t,f,z),mem,rfl⟩⟩

theorem exactPaths (r : Refines b p view) (e : support p env) (n : Nat)
    (x : X) (t : History I O X) (d : X → Prop) (z : X) :
    generated b env view n b.init x t d z ↔ Path p n p.start x t d z := by
  constructor
  · rintro ⟨f,member,rfl⟩
    rw [← r.init]
    exact forward b p env r e n _ x t f z member
  · intro run
    exact backward b p env r e run _ r.init

end Interpreter
