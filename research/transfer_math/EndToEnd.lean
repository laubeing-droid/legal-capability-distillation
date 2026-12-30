import Flow

namespace EndToEnd
open Flow Dynamics Program Contracts SystemProof
variable {X Z I O K : Type} [DecidableEq I]
variable (p : Job X Z I O K)

-- The third field is a semantic witness, never fed to the policy.
abbrev History (I O X : Type) := List (I × O × X)

inductive Path : Nat → (X → Prop) → X → History I O X → (X → Prop) → X → Prop where
  | stop {n s x} : n = 0 ∨ select p s = none → Path n s x [] s x
  | send {n s x a o y t d z} : select p s = some a → p.transfer x a o y →
      Path n (next p s a o) y t d z → Path (n+1) s x ((a,o,y)::t) d z

def publicLog (t : History I O X) := t.map (fun e => (e.1,e.2.1))
def rerun (s : X → Prop) (log : List (I × O)) :=
  log.foldl (fun d e => next p d e.1 e.2) s

def checks : (X → Prop) → X → History I O X → Prop
  | _, _, [] => True
  | s, x, (a,o,y)::t => Decision p s a ∧ p.rights x a ∧ p.transfer x a o y ∧
      p.fee x a o y ≤ p.ceiling ∧ select p s = some a ∧ checks (next p s a o) y t

/-- Work, serial time and persistent live slots are bounded separately
    by their sum, including the log. No deallocation credit. -/
def volume (r : Instance I) (u : Stage) := u.work + u.time + (r.resident + u.live)

def envelope (r : Instance I) := r.budget.work + r.budget.time + r.budget.live

noncomputable def charge : (X → Prop) → X → History I O X → Nat
  | _, _, [] => p.overhead
  | s, x, (a,o,y)::t => (p.overhead + volume (net p s) (bill (net p s)) + p.fee x a o y) +
      charge (next p s a o) y t

abbrev Rival (X I : Type) := (X → Prop) → X → I → I
def allowedRival (b : Rival X I) := ∀ s, Reach p s → ∀ x, s x →
  ∀ a, (obs p).legal s a → (obs p).legal s (b s x a)
def gap (b : Rival X I) : (X → Prop) → X → History I O X → Int
  | _, _, [] => 0
  | s, x, (a,o,y)::t => (teacher p x (b s x a) - teacher p x a) +
      gap b (next p s a o) y t

structure Limits (cap : Nat) (err : Int) : Prop where
  nn : 0 ≤ err
  budget : ∀ s, Reach p s → envelope (net p s) ≤ cap
  accuracy : ∀ s, Reach p s → openFor p s → ∀ i, (obs p).legal s i →
    radiusAt p s i ≤ err

structure Drift (rank : (X → Prop) → Nat) : Prop where
  positive : ∀ s, Reach p s → ¬ ready p s → 0 < rank s
  afford : ∀ s, Reach p s → ¬ ready p s → funds p s
  option : ∀ s, Reach p s → ¬ ready p s → ∃ a, (obs p).legal s a
  -- A locally nondecreasing possibility must be dominated at some
  -- compatible hidden state by more than the two certified radii.
  separate : ∀ s, Reach p s → ¬ ready p s → ∀ a, (obs p).legal s a →
    ∀ o, (obs p).possible s a o → rank s ≤ rank (next p s a o) →
    ∃ x, s x ∧ ∃ i, (obs p).legal s i ∧
      radiusAt p s i + radiusAt p s a < teacher p x i - teacher p x a

theorem existsPath (h : Inputs p) (n : Nat) {s : X → Prop} (hs : Reach p s)
    {x : X} (hx : s x) : ∃ t d y, Path p n s x t d y := by
  induction n generalizing s x with
  | zero => exact ⟨[],s,x,.stop (.inl rfl)⟩
  | succ n ih =>
    cases ht : select p s with
    | none => exact ⟨[],s,x,.stop (.inr ht)⟩
    | some a =>
      have dec := decideStep p h hs ht
      obtain ⟨o,y,tr⟩ := (dec.legal x hx).2
      have hy : next p s a o y := ⟨x,hx,tr⟩
      have nextReach : Reach p (next p s a o) := .advance hs dec.legal ⟨y,hy⟩
      obtain ⟨t,d,z,tail⟩ := ih nextReach hy
      exact ⟨_,d,z,.send ht tr tail⟩

def allowance (cap n : Nat) := n * (p.overhead + cap + p.ceiling) + p.overhead

structure Report (cap : Nat) (err : Int) (n : Nat) (s : X → Prop) (x : X)
    (t : History I O X) (d : X → Prop) (z : X) : Prop where
  log : checks p s x t
  replay : rerun p s (publicLog t) = d
  finalReach : Reach p d
  actual : d z
  length : t.length ≤ n
  cost : charge p s x t ≤ allowance p cap n
  regret : ∀ b, allowedRival p b → gap p b s x t ≤ (n : Int) * (err + err)
  success : ∀ rank, Drift p rank → rank s ≤ n → ready p d

theorem inductionBound (h : Inputs p) {cap : Nat} {err : Int} (l : Limits p cap err)
    {n : Nat} {s d : X → Prop} {x z : X} {t : History I O X}
    (run : Path p n s x t d z) (hs : Reach p s) (hx : s x) :
    Report p cap err n s x t d z := by
  induction run with
  | @stop n s x halt =>
    refine ⟨by simp [checks], rfl, hs, hx, by simp, ?_, ?_, ?_⟩
    · simp [charge,allowance]
    · intro b _
      rw [gap]
      exact Int.mul_nonneg (by omega) (Int.add_nonneg l.nn l.nn)
    · intro rank k bound
      by_cases done : ready p s
      · exact done
      have pos := k.positive s hs done
      rcases halt with empty | none
      · omega
      · obtain ⟨a,ha⟩ := k.option s hs done
        have active := k.afford s hs done
        have mem := (offered p s a).mpr ⟨⟨done,active⟩,h.complete s hs a ha,ha⟩
        have sel := selection p s
        rw [none] at sel
        have eq : menu p s = [] := sel
        simp [eq] at mem
  | @send n s x a o y t d z pick mv _ ih =>
    have dec := decideStep p h hs pick
    have legal := (dec.legal x hx).1
    have rate := legal.2 o y mv
    have hy : next p s a o y := ⟨x,hx,mv⟩
    have ho : (obs p).possible s a o := ⟨y,hy⟩
    have tail := ih (.advance hs dec.legal ho) hy
    refine ⟨?_,tail.replay,tail.finalReach,tail.actual,?_,?_,?_,?_⟩
    · rw [checks]
      exact ⟨dec, legal.1, mv, rate, pick, tail.log⟩
    · simpa only [List.length_cons] using Nat.succ_le_succ tail.length
    · obtain ⟨w,u,v⟩ := dec.record.paid
      have budget := l.budget s hs
      have old := tail.cost
      rw [charge,allowance,Nat.succ_mul]
      unfold allowance at old
      unfold volume
      unfold envelope at budget
      omega
    · intro b legalB
      have hi := legalB s hs x hx a dec.legal
      have now := dec.regret x hx _ hi
      have first := l.accuracy s hs dec.active a dec.legal
      have alt := l.accuracy s hs dec.active _ hi
      have old := tail.regret b legalB
      rw [gap, show ((n+1 : Nat) : Int) = (n : Int)+1 by omega, Int.add_mul, Int.one_mul]
      omega
    · intro rank k bound
      apply tail.success rank k
      by_cases fail : rank s ≤ rank (next p s a o)
      · obtain ⟨w,hw,i,hi,larger⟩ := k.separate s hs dec.active.1 a dec.legal o ho fail
        have smaller := dec.regret w hw i hi
        omega
      · omega

theorem stopped {n : Nat} {s d : X → Prop} {x z : X} {t : History I O X}
    (run : Path p n s x t d z) : t.length = n ∨ select p d = none := by
  induction run with
  | stop halt => exact halt.imp_left Eq.symm
  | send _ _ _ ih => exact ih.imp_left (fun e => congrArg Nat.succ e)

def review (s : X → Prop) :=
  ∃ y, s y ∧ ∃ k, k ∈ p.need y ∧ p.check y k = false

omit [DecidableEq I] in
theorem status (s : X → Prop) : ¬ ready p s ↔ review p s := by
  classical
  change (¬ ∀ y, s y → ∀ k, k ∈ p.need y → p.check y k = true) ↔ _
  simp [review]

structure Pipeline (cap : Nat) (err : Int) (n : Nat) (x : X) : Prop where
  file : p.fit.code < 2 ^ p.fit.bits
  existsRun : ∃ t d z, Path p n p.start x t d z
  routes : ∀ s, Reach p s → openFor p s → ∀ k a, First (obs p) k s a →
    a ∈ menu p s ∧ ∀ o, (obs p).possible s a o →
      Reach p (next p s a o) ∧ Trajectory.viable (obs p) k (next p s a o)
  every : ∀ t d z, Path p n p.start x t d z →
    Report p cap err n p.start x t d z ∧
    p.setup + charge p p.start x t ≤ p.setup + allowance p cap n ∧
    (t.length = n ∨ select p d = none) ∧
    ((ready p d ∧ verified p z) ∨ (¬ ready p d ∧ review p d)) ∧
    (∀ rank, Drift p rank → rank p.start ≤ n → verified p z)

/-- Quantifies over all real branches of one closed-loop program.
    No existence of a successful policy is assumed. -/
theorem pipeline (h : Inputs p) {cap : Nat} {err : Int} (l : Limits p cap err)
    (n : Nat) (x : X) (hx : p.start x) : Pipeline p cap err n x := by
  have hs : Reach p p.start := .start ⟨x,hx⟩
  refine ⟨Compiler.storage p.fit,existsPath p h n hs hx,
          fun _ reach f => keep p h reach f,?_⟩
  intro t d z run
  have r := inductionBound p h l run hs hx
  refine ⟨r,Nat.add_le_add_left r.cost _,stopped p run,?_,?_⟩
  · by_cases goal : ready p d
    · exact .inl ⟨goal,goal z r.actual⟩
    · exact .inr ⟨goal,(status p d).mp goal⟩
  · intro rank k size
    exact r.success rank k size z r.actual

end EndToEnd
