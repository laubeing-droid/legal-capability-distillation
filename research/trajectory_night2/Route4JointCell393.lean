import Std
import RoundedCellCertificate
namespace Route4JointCell393
open RoundedCellCertificate

abbrev Box := List (Int × Int)

def inBox : Box → List Int → Bool
  | [],[] => true
  | (lo,hi)::bs,x::xs => decide (lo ≤ x ∧ x ≤ hi) && inBox bs xs
  | _,_ => false

def grid (lo hi : Int) : List Int :=
  (List.range (hi-lo+1).toNat).map (fun (k : Nat) => lo+(k:Int))

theorem grid_exact (lo hi x : Int) : x ∈ grid lo hi ↔ lo ≤ x ∧ x ≤ hi := by
  simp only [grid,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨k,hk,rfl⟩
    omega
  · rintro ⟨a,b⟩
    exact ⟨(x-lo).toNat,by omega,by omega⟩

def points : Box → List (List Int)
  | [] => [[]]
  | (lo,hi)::bs => (grid lo hi).flatMap (fun x => (points bs).map (x::·))

theorem points_exact (b : Box) (xs : List Int) : xs ∈ points b ↔ inBox b xs = true := by
  induction b generalizing xs with
  | nil => cases xs <;> simp [points,inBox]
  | cons bb bs ih =>
    rcases bb with ⟨lo,hi⟩
    cases xs with
    | nil => simp [points,inBox,List.mem_flatMap]
    | cons x xs =>
      simp [points,inBox,List.mem_flatMap,List.mem_map,grid_exact,ih,and_assoc]
      grind

structure Expr where
  base : Int
  coeffs : List Int
  denom : Nat
  deriving DecidableEq

def compile : Box → List Int → Option (List Term)
  | [],[] => some []
  | (lo,hi)::bs,c::cs => (compile bs cs).map (fun ts => ⟨c,lo,hi⟩::ts)
  | _,_ => none

theorem aligned (b : Box) (cs : List Int) (ts : List Term) (h : compile b cs = some ts)
    (xs : List Int) (hx : inBox b xs = true) : Valid ts xs := by
  induction b generalizing cs ts xs with
  | nil =>
    cases cs <;> cases xs <;> simp [compile,inBox] at h hx
    subst ts; exact Valid.nil
  | cons bb bs ih =>
    rcases bb with ⟨lo,hi⟩
    cases cs <;> simp [compile] at h
    rename_i c cs
    obtain ⟨tail,ht,rfl⟩ := h
    cases xs <;> simp [inBox] at hx
    rename_i x xs
    exact Valid.cons ⟨c,lo,hi⟩ tail x xs hx.1.1 hx.1.2 (ih cs tail ht xs hx.2)

inductive Sign where
  | neg | zero | pos
  deriving DecidableEq, Repr

def sign (x : Int) : Sign :=
  if x < 0 then .neg else if x = 0 then .zero else .pos

def signCert (e : Expr) (ts : List Term) (s : Sign) : Bool :=
  decide (0 < e.denom) &&
  (match s with
   | .neg => decide (e.base+maxSum ts < 0)
   | .zero => decide (e.base+minSum ts = 0 ∧ e.base+maxSum ts = 0)
   | .pos => decide (0 < e.base+minSum ts))

theorem signCert_sound (e : Expr) (ts : List Term) (s : Sign) (xs : List Int)
    (hv : Valid ts xs) (h : signCert e ts s = true) :
    0 < e.denom ∧ sign (e.base+rawSum ts xs) = s := by
  have lo := minSum_le_rawSum ts xs hv
  have hi := rawSum_le_maxSum ts xs hv
  cases s <;> simp [signCert,sign] at h ⊢
  all_goals grind

def cellCert (e : Expr) (ts : List Term) (k : Int) : Bool :=
  decide (0 < e.denom ∧ (2*k-1)*(e.denom:Int) ≤ 2*(e.base+minSum ts) ∧
    2*(e.base+maxSum ts) < (2*k+1)*(e.denom:Int))

theorem cellCert_sound (e : Expr) (ts : List Term) (k : Int) (xs : List Int)
    (hv : Valid ts xs) (h : cellCert e ts k = true) :
    0 < e.denom ∧ roundDiv (e.base+rawSum ts xs) e.denom = k := by
  have lo := minSum_le_rawSum ts xs hv
  have hi := rawSum_le_maxSum ts xs hv
  have a : 0 < e.denom ∧ (2*k-1)*(e.denom:Int) ≤ 2*(e.base+minSum ts) ∧
      2*(e.base+maxSum ts) < (2*k+1)*(e.denom:Int) := by simpa [cellCert] using h
  refine ⟨a.1,(roundDiv_eq_iff _ _ a.1 k).mpr ?_⟩
  omega

-- A branch is the actual sequence of signs, not just a leaf label.
inductive Tree where
  | leaf (amount : Expr)
  | node (guard : Expr) (negative zero positive : Tree)

def eval (b : Box) (xs : List Int) : Tree → Option (List Sign × Int)
  | .leaf e =>
    match compile b e.coeffs with
    | none => none
    | some ts => if 0 < e.denom then some ([],roundDiv (e.base+rawSum ts xs) e.denom) else none
  | .node e n z p =>
    match compile b e.coeffs with
    | none => none
    | some ts =>
      if 0 < e.denom then
        match sign (e.base+rawSum ts xs) with
        | .neg => (eval b xs n).map (fun (path,k) => (Sign.neg::path,k))
        | .zero => (eval b xs z).map (fun (path,k) => (Sign.zero::path,k))
        | .pos => (eval b xs p).map (fun (path,k) => (Sign.pos::path,k))
      else none

def run (b : Box) (legal : List Int → Bool) (xs : List Int) (t : Tree) : Option (List Sign × Int) :=
  if inBox b xs && legal xs then eval b xs t else none

def certify (b : Box) (k : Int) : Tree → List Sign → Bool
  | .leaf e,[] =>
    match compile b e.coeffs with | none => false | some ts => cellCert e ts k
  | .node e n z p,s::ss =>
    match compile b e.coeffs with
    | none => false
    | some ts =>
      signCert e ts s && (match s with
        | .neg => certify b k n ss
        | .zero => certify b k z ss
        | .pos => certify b k p ss)
  | _,_ => false

theorem certify_sound (b : Box) (k : Int) (t : Tree) (path : List Sign) (xs : List Int)
    (valid : inBox b xs = true) (h : certify b k t path = true) :
    eval b xs t = some (path,k) := by
  induction t generalizing path with
  | leaf e =>
    cases path <;> cases hc : compile b e.coeffs <;> simp [certify,hc] at h
    rename_i ts
    have q := cellCert_sound e ts k xs (aligned b e.coeffs ts hc xs valid) h
    simp [eval,hc,q.1,q.2]
  | node e n z p ihn ihz ihp =>
    cases path with
    | nil => simp [certify] at h
    | cons s ss =>
      cases hc : compile b e.coeffs with
      | none => simp [certify,hc] at h
      | some ts =>
        cases s <;> simp [certify,hc] at h
        · have q := signCert_sound e ts .neg xs (aligned b e.coeffs ts hc xs valid) h.1
          simp [eval,hc,q.1,q.2,ihn ss h.2]
        · have q := signCert_sound e ts .zero xs (aligned b e.coeffs ts hc xs valid) h.1
          simp [eval,hc,q.1,q.2,ihz ss h.2]
        · have q := signCert_sound e ts .pos xs (aligned b e.coeffs ts hc xs valid) h.1
          simp [eval,hc,q.1,q.2,ihp ss h.2]

def legalPoints (b : Box) (legal : List Int → Bool) := (points b).filter legal

theorem legal_points_exact (b : Box) (legal : List Int → Bool) (xs : List Int) :
    xs ∈ legalPoints b legal ↔ inBox b xs = true ∧ legal xs = true := by
  simp [legalPoints,points_exact]

def closedCheck (box : Box) (legal : List Int → Bool) (t : Tree) (path : List Sign) (k : Int) : Bool :=
  let rows := legalPoints box legal
  !rows.isEmpty && rows.all (fun xs => decide (eval box xs t = some (path,k)))

theorem exact_closed_check (box : Box) (legal : List Int → Bool) (t : Tree) (path : List Sign) (k : Int) :
    closedCheck box legal t path k = true ↔
      (∃ xs, inBox box xs = true ∧ legal xs = true) ∧
      ∀ xs, inBox box xs = true → legal xs = true → run box legal xs t = some (path,k) := by
  let rows := legalPoints box legal
  change ((!rows.isEmpty) && rows.all (fun xs => decide (eval box xs t = some (path,k)))) = true ↔ _
  have nempty : (!rows.isEmpty) = true ↔ ∃ xs, inBox box xs = true ∧ legal xs = true := by
    rw [Bool.not_eq_true',List.isEmpty_eq_false_iff_exists_mem]
    simp [rows,legal_points_exact]
  rw [Bool.and_eq_true,nempty,List.all_eq_true]
  constructor
  · rintro ⟨he,h⟩
    refine ⟨he,?_⟩
    intro xs xv xl
    have mm : xs ∈ rows := (legal_points_exact box legal xs).mpr ⟨xv,xl⟩
    simpa [run,xv,xl] using h xs mm
  · rintro ⟨he,h⟩
    refine ⟨he,?_⟩
    intro xs mm
    obtain ⟨a,c⟩ := (legal_points_exact box legal xs).mp mm
    simpa [run,a,c] using h xs a c

theorem conservative_then_exact (box : Box) (legal : List Int → Bool) (t : Tree) (path : List Sign)
    (k : Int) (hn : ∃ xs, inBox box xs = true ∧ legal xs = true)
    (h : certify box k t path = true) : closedCheck box legal t path k = true := by
  apply (exact_closed_check box legal t path k).mpr
  refine ⟨hn,?_⟩
  intro xs xv xl; simp [run,xv,xl,certify_sound box k t path xs xv h]

inductive Audit where
  | empty
  | stable
  | counterexample (input : List Int)
  deriving DecidableEq

def audit (box : Box) (legal : List Int → Bool) (t : Tree) (path : List Sign) (k : Int) : Audit :=
  let rows := legalPoints box legal
  if rows.isEmpty then .empty
  else
    match rows.find? (fun xs => decide (eval box xs t ≠ some (path,k))) with
    | none => .stable
    | some xs => .counterexample xs

theorem empty_audit (box : Box) (legal : List Int → Bool) (t : Tree) (path : List Sign) (k : Int)
    (h : legalPoints box legal = []) : audit box legal t path k = .empty := by simp [audit,h]

theorem counterexample_sound (box : Box) (legal : List Int → Bool) (t : Tree) (path : List Sign)
    (k : Int) (xs : List Int) (h : audit box legal t path k = .counterexample xs) :
    inBox box xs = true ∧ legal xs = true ∧ run box legal xs t ≠ some (path,k) := by
  simp only [audit] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · rename_i y e
      cases h
      have m := List.mem_of_find?_eq_some e
      obtain ⟨a,c⟩ := (legal_points_exact box legal xs).mp m
      have ne := List.find?_some e
      exact ⟨a,c,by simpa [run,a,c] using ne⟩

theorem audit_stable_iff (box : Box) (legal : List Int → Bool) (t : Tree) (path : List Sign) (k : Int) :
    audit box legal t path k = .stable ↔ closedCheck box legal t path k = true := by
  by_cases he : legalPoints box legal = []
  · simp [audit,closedCheck,he]
  · have hne : (legalPoints box legal).isEmpty = false := by simpa using he
    simp only [audit,closedCheck,hne,Bool.not_false, Bool.true_and]
    cases h : (legalPoints box legal).find? (fun xs => decide (eval box xs t ≠ some (path,k))) with
    | none =>
      have hall : ∀ xs ∈ legalPoints box legal, eval box xs t = some (path,k) := by
        simpa [List.find?_eq_none] using h
      simp [List.all_eq_true]
      exact hall
    | some xs =>
      have mem := List.mem_of_find?_eq_some h
      have fact : eval box xs t ≠ some (path,k) := by simpa using List.find?_some h
      simp [List.all_eq_true]
      exact ⟨xs,mem,fact⟩

theorem out_of_box (box : Box) (legal : List Int → Bool) (xs : List Int) (t : Tree)
    (h : inBox box xs = false) : run box legal xs t = none := by simp [run,h]

def demoBox : Box := [(-1,1)]
def e : Expr := ⟨0,[1],1⟩
def constant (a : Int) : Tree := .leaf ⟨a,[0],1⟩
def demoTree : Tree := .node e (constant 3) (constant 3) (constant 3)

theorem different_guard_same_amount :
    run demoBox (fun _ => true) [-1] demoTree = some ([.neg],3) ∧
    run demoBox (fun _ => true) [0] demoTree = some ([.zero],3) ∧
    run demoBox (fun _ => true) [1] demoTree = some ([.pos],3) ∧
    closedCheck demoBox (fun _ => true) demoTree [.neg] 3 = false := by decide

theorem same_path_different_rounding :
    run [(1,5)] (fun _ => true) [1] (.leaf ⟨0,[1],2⟩) = some ([],1) ∧
    run [(1,5)] (fun _ => true) [5] (.leaf ⟨0,[1],2⟩) = some ([],3) ∧
    closedCheck [(1,5)] (fun _ => true) (.leaf ⟨0,[1],2⟩) [] 1 = false := by decide

end Route4JointCell393
