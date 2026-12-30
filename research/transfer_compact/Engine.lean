import Shared
namespace Engine
open Gate Gate.Expr
abbrev Result := Option (Int × Nat)
def link (p : Result) (v : Int) (n : Nat) :=
  ∀ z, p = some z → z.1 = v ∧ z.2 ≤ n

def unitVal (w : Nat) (a : Int) := run w (lit a)
theorem start (w : Nat) (a : Int) : link (unitVal w a) a 1 := by
  intro p ok
  rw [(measured w (lit a) ok).1]
  exact ⟨rfl,Nat.le_refl _⟩

def join (w : Nat) (f : Int → Int → Expr) (u v : Result) : Result := do
  let x ← u
  let y ← v
  let r ← run w (f x.1 y.1)
  pure (r.1,x.2+y.2+r.2)

theorem combine {u v : Result} {a b : Int} {m n : Nat}
    (w : Nat) (f : Int → Int → Expr) (x : link u a m) (y : link v b n)
    (k : Nat) (len : size (f a b) ≤ k) :
    link (join w f u v) (value (f a b)) (m+n+k) := by
  intro z ok
  cases u with
  | none => simp [join] at ok
  | some p =>
    cases v with
    | none => simp [join] at ok
    | some q =>
      obtain ⟨xp,yp⟩ := x p rfl
      obtain ⟨xq,yq⟩ := y q rfl
      cases e : run w (f a b) with
      | none => simp [join,xp,xq,e] at ok
      | some r =>
        have eq : (r.1,p.2+q.2+r.2) = z := by simpa [join,xp,xq,e] using ok
        subst z
        rw [(measured _ _ e).1]
        exact ⟨rfl,Nat.add_le_add (Nat.add_le_add yp yq) len⟩

abbrev Table := List (Int × Int × Int)
def pick (b : Bool) (k : Int) : Table → Option Int
  | [] => none
  | (i,u,v)::t => if i = k then some (if b then u else v) else pick b k t

def table (w : Nat) (b : Bool) (g : Lattice.Grid) (t : Table) (p : Result) : Result := do
  let v ← p
  if g.lo ≤ v.1 ∧ v.1 ≤ g.hi then
    let r ← pick b v.1 t
    let u ← Binary.narrow w r
    pure (u,v.2+t.length+1)
  else none

def covers (g : Lattice.Grid) (t : Table) :=
  ∀ k, g.lo ≤ k → k ≤ g.hi → ∀ b : Bool, pick b k t = some ((if b then g.ref else g.approx) k)

theorem mapped (w : Nat) (b : Bool) (g : Lattice.Grid) (t : Table) (h : covers g t)
    {p : Result} {v : Int} {n : Nat} (ih : link p v n) :
    link (table w b g t p) ((if b then g.ref else g.approx) v) (n+t.length+1) := by
  intro z ok
  cases p with
  | none => simp [table] at ok
  | some r =>
    obtain ⟨eq,len⟩ := ih r rfl
    by_cases localRange : g.lo ≤ v ∧ v ≤ g.hi
    · have k := h v localRange.1 localRange.2 b
      cases e : Binary.narrow w ((if b then g.ref else g.approx) v) with
      | none => simp [table,eq,localRange,k,e] at ok
      | some u =>
        have zz : (u,r.2+t.length+1) = z := by simpa [table,eq,localRange,k,e] using ok
        subst z
        exact ⟨((Binary.noWrap _ _ _).mp e).1.symm,Nat.succ_le_succ (Nat.add_le_add_right len _)⟩
    · simp [table,eq,localRange] at ok

abbrev Path := List Bool
abbrev Tables := List (Path × Table)
def sheet (path : Path) : Tables → Table
  | [] => []
  | (k,t)::l => if k = path then t else sheet path l

variable {I J : Type} (s : Heads.Bundle I J) (book : Tables)

def group (n : Nat) := s.group (s.route n).1
def amount (n : Nat) := Shared.cap (group s n).sites.length (group s n).tokens.length

def cap : Path → Frozen.Plan I → Nat
  | _, .input _ | _, .weight _ => 1
  | _, .cache j _ => amount s j
  | p, .unary _ _ u => cap (false::p) u + (sheet p book).length + 1
  | p, .cast _ _ _ _ _ u | p, .linear _ u | p, .relu u => 1 + cap (false::p) u + 3
  | p, .add u v => cap (false::p) u + cap (true::p) v + 3
  | p, .product _ _ u v => cap (false::p) u + cap (true::p) v + 7

def full : Path → Frozen.Plan I → Prop
  | p, .unary g _ u => covers g (sheet p book) ∧ full (false::p) u
  | p, .cast _ _ _ _ _ u | p, .linear _ u | p, .relu u => full (false::p) u
  | p, .add u v | p, .product _ _ u v => full (false::p) u ∧ full (true::p) v
  | _, _ => True

def pair (op : Gate.Op) (a b : Int) := bin op (lit a) (lit b)
def prod (i j : Nat) (a b : Int) := bin .mul (pair .clip i a) (pair .clip j b)

variable [DecidableEq J] (w : Nat) (x : I → Int) (b : Bool)

def drive : Path → Frozen.Plan I → Result
  | _, .input i => unitVal w (x i)
  | _, .weight v => unitVal w v
  | _, .cache n _ => Shared.execute (group s n) (s.route n).2 x b w
  | p, .unary g _ u => table w b g (sheet p book) (drive (false::p) u)
  | p, .cast d _ _ _ _ u => join w (pair .round) (unitVal w d) (drive (false::p) u)
  | p, .linear k u => join w (pair .mul) (unitVal w k) (drive (false::p) u)
  | p, .relu u => join w (fun a y => pair .rect y a) (unitVal w 0) (drive (false::p) u)
  | p, .add u v => join w (pair .add) (drive (false::p) u) (drive (true::p) v)
  | p, .product i j u v => join w (prod i j) (drive (false::p) u) (drive (true::p) v)

def signals (s : Heads.Bundle I J) (x : I → Int) (t : Frozen.Plan I) :=
  Frozen.expand x (fun n => Kernel.run ((Heads.schema s).tapes n) x) t

theorem simulate (env : Heads.envelope s.w x) (p : Path) (t : Frozen.Plan I)
    (tables : full book p t) :
    link (drive s book w x b p t) (Mixed.eval b (signals s x t)) (cap s book p t) := by
  induction t generalizing p with
  | input i => exact start w (x i)
  | weight k => exact start w k
  | cache n _ =>
    intro out ok
    exact Shared.same (group s n) (s.route n).2 x b s.w w env
      (s.legal (s.route n).1 (s.route n).2).2.1 ok
  | unary g _ u ih =>
    rw [full] at tables
    exact mapped w b g _ tables.1 (ih (false::p) tables.2)
  | cast d _ _ _ _ u ih =>
    exact combine w (pair .round) (start w d) (ih (false::p) tables) 3 (Nat.le_refl _)
  | linear k u ih =>
    exact combine w (pair .mul) (start w k) (ih (false::p) tables) 3 (Nat.le_refl _)
  | relu u ih =>
    exact combine w (fun a y => pair .rect y a) (start w 0) (ih (false::p) tables) 3 (Nat.le_refl _)
  | add u v iu iv =>
    rw [full] at tables
    exact combine w (pair .add) (iu (false::p) tables.1) (iv (true::p) tables.2) 3 (Nat.le_refl _)
  | product i j u v iu iv =>
    rw [full] at tables
    exact combine w (prod i j) (iu (false::p) tables.1) (iv (true::p) tables.2) 7 (Nat.le_refl _)

end Engine
