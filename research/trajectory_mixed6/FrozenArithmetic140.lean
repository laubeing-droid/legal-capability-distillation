import Std
namespace FrozenArithmetic140

inductive Value where
  | int (n : Int)
  | bool (b : Bool)
deriving DecidableEq

inductive Failure where
  | missingField (k : Nat)
  | wrongField (k : Nat)
  | badRef (i : Nat)
deriving DecidableEq

inductive Result where
  | ok (n : Int)
  | fail (f : Failure)
deriving DecidableEq

abbrev Table := List (Nat × Value)

def lookup : Table → Nat → Option Value
  | [],_ => none
  | (k,v)::rest,q => if k=q then some v else lookup rest q

def Compatible (frozen env : Table) : Prop :=
  ∀ k v, lookup frozen k = some v → lookup env k = some v

inductive Row where
  | const (n : Int)
  | read (k : Nat)
  | add (left right : Nat)
  | mul (left right : Nat)
  | min (left right : Nat)
  | choose (k yes no : Nat)
  | copy (i : Nat)
deriving DecidableEq

def refs : Row → List Nat
  | .const _ | .read _ => []
  | .add i j | .mul i j | .min i j | .choose _ i j => [i,j]
  | .copy i => [i]

def legalAt (n : Nat) (r : Row) : Prop := ∀ i ∈ refs r, i<n

def legalFrom : Nat → List Row → Prop
  | _,[] => True
  | n,r::rs => legalAt n r ∧ legalFrom (n+1) rs

def Legal (rs : List Row) := legalFrom 0 rs

def get (vs : List Result) (i : Nat) : Result :=
  (vs[i]?).getD (.fail (.badRef i))

def strict (op : Int → Int → Int) (a b : Result) : Result :=
  match a with
  | .fail e => .fail e
  | .ok x => match b with
    | .fail e => .fail e
    | .ok y => .ok (op x y)

def evalRow (env : Table) (vs : List Result) : Row → Result
  | .const n => .ok n
  | .read k => match lookup env k with
    | some (.int n) => .ok n
    | some (.bool _) => .fail (.wrongField k)
    | none => .fail (.missingField k)
  | .add i j => strict (·+·) (get vs i) (get vs j)
  | .mul i j => strict (·*·) (get vs i) (get vs j)
  | .min i j => strict min (get vs i) (get vs j)
  | .choose k i j => match lookup env k with
    | some (.bool b) => get vs (if b then i else j)
    | some (.int _) => .fail (.wrongField k)
    | none => .fail (.missingField k)
  | .copy i => get vs i

def evalAux (env : Table) : List Row → List Result → List Result
  | [],vs => vs
  | r::rs,vs => evalAux env rs (vs++[evalRow env vs r])

def eval (env : Table) (rs : List Row) : List Result := evalAux env rs []

def constAt (rs : List Row) (i : Nat) : Option Int :=
  match rs[i]? with
  | some (.const n) => some n
  | _ => none

def foldTwo (op : Int → Int → Int) (fallback : Row) (rs : List Row) (i j : Nat) : Row :=
  match constAt rs i,constAt rs j with
  | some a,some b => .const (op a b)
  | _,_ => fallback

def specializeRow (frozen : Table) (prior : List Row) : Row → Row
  | .read k => match lookup frozen k with
    | some (.int n) => .const n
    | _ => .read k
  | .add i j => foldTwo (·+·) (.add i j) prior i j
  | .mul i j => foldTwo (·*·) (.mul i j) prior i j
  | .min i j => foldTwo min (.min i j) prior i j
  | .choose k i j => match lookup frozen k with
    | some (.bool b) => .copy (if b then i else j)
    | _ => .choose k i j
  | r => r

-- Each original row produces exactly one residual row, in original order.
-- Prior residual rows are addresses, never copied as expressions.
def specializeFrom (frozen : Table) : List Row → List Row → List Row
  | _,[] => []
  | prior,r::rs =>
    let new := specializeRow frozen prior r
    new :: specializeFrom frozen (prior++[new]) rs

def specialize (frozen : Table) (rs : List Row) := specializeFrom frozen [] rs

theorem strict_first_failure (op : Int → Int → Int) (e : Failure) (b : Result) :
    strict op (.fail e) b = .fail e := rfl

theorem choice_failure_precedes_parents (env : Table) (vs : List Result) (k i j : Nat)
    (h : lookup env k = none) : evalRow env vs (.choose k i j) = .fail (.missingField k) := by
  simp [evalRow,h]

theorem choice_ignores_unselected (env : Table) (vs : List Result) (k i j : Nat) (b : Bool)
    (h : lookup env k = some (.bool b)) :
    evalRow env vs (.choose k i j) = get vs (if b then i else j) := by simp [evalRow,h]

theorem evalAux_append (env : Table) (rs ts : List Row) (vs : List Result) :
    evalAux env (rs++ts) vs = evalAux env ts (evalAux env rs vs) := by
  induction rs generalizing vs with
  | nil => rfl
  | cons r rs ih => simp only [List.cons_append,evalAux]; exact ih _

theorem eval_append_one (env : Table) (rs : List Row) (r : Row) :
    eval env (rs++[r]) = eval env rs ++ [evalRow env (eval env rs) r] := by
  simp [eval,evalAux_append,evalAux]

theorem evalAux_prefix (env : Table) (rs : List Row) (vs : List Result) :
    ∃ suffix, evalAux env rs vs = vs++suffix := by
  induction rs generalizing vs with
  | nil => exact ⟨[],by simp [evalAux]⟩
  | cons r rs ih =>
    obtain ⟨tail,h⟩ := ih (vs++[evalRow env vs r])
    exact ⟨evalRow env vs r::tail,by simpa [evalAux,List.append_assoc] using h⟩

theorem evalAux_length (env : Table) (rs : List Row) (vs : List Result) :
    (evalAux env rs vs).length = vs.length+rs.length := by
  induction rs generalizing vs with
  | nil => simp [evalAux]
  | cons r rs ih => rw [evalAux,ih,List.length_append]; simp; omega

theorem constant_at_evalAux (env : Table) (rs : List Row) (vs : List Result) (i : Nat) (n : Int)
    (h : constAt rs i = some n) : (evalAux env rs vs)[vs.length+i]? = some (.ok n) := by
  induction rs generalizing vs i with
  | nil => simp [constAt] at h
  | cons r rs ih =>
    cases i with
    | zero =>
      cases r <;> simp [constAt] at h
      rename_i v
      subst n
      obtain ⟨tail,eq⟩ := evalAux_prefix env rs (vs++[evalRow env vs (.const v)])
      rw [evalAux,eq,List.append_assoc]
      simp [evalRow]
    | succ i =>
      have h' : constAt rs i = some n := by simpa [constAt] using h
      have he := ih (vs++[evalRow env vs r]) i h'
      simp only [List.length_append,List.length_singleton] at he
      rw [evalAux]
      have off : vs.length+(i+1) = vs.length+1+i := by omega
      rw [off]; exact he

theorem constant_at_sound (env : Table) (rs : List Row) (i : Nat) (n : Int)
    (h : constAt rs i = some n) : get (eval env rs) i = .ok n := by
  have e := constant_at_evalAux env rs [] i n h
  simp only [List.length_nil,Nat.zero_add] at e
  simp [get,eval,e]

theorem foldTwo_sound (env : Table) (prior : List Row) (i j : Nat)
    (op : Int → Int → Int) (r : Row)
    (h : evalRow env (eval env prior) r = strict op (get (eval env prior) i) (get (eval env prior) j)) :
    evalRow env (eval env prior) (foldTwo op r prior i j) =
      evalRow env (eval env prior) r := by
  cases hi : constAt prior i <;> cases hj : constAt prior j <;> simp [foldTwo,hi,hj]
  rename_i x y
  rw [h,constant_at_sound env prior i x hi,constant_at_sound env prior j y hj]
  rfl

theorem specialized_row_sound (frozen env : Table) (prior : List Row) (r : Row)
    (h : Compatible frozen env) :
    evalRow env (eval env prior) (specializeRow frozen prior r) = evalRow env (eval env prior) r := by
  cases r with
  | const n => rfl
  | copy i => rfl
  | read k =>
    cases hf : lookup frozen k with
    | none => simp [specializeRow,hf]
    | some v =>
      have hv := h k v hf
      cases v <;> simp [specializeRow,hf,evalRow,hv]
  | add i j => exact foldTwo_sound env prior i j (·+·) (.add i j) rfl
  | mul i j => exact foldTwo_sound env prior i j (·*·) (.mul i j) rfl
  | min i j => exact foldTwo_sound env prior i j min (.min i j) rfl
  | choose k i j =>
    cases hf : lookup frozen k with
    | none => simp [specializeRow,hf]
    | some v =>
      have hv := h k v hf
      cases v <;> simp [specializeRow,hf,evalRow,hv]

theorem specialized_from_preservation (frozen env : Table) (rs prior : List Row)
    (h : Compatible frozen env) :
    evalAux env (specializeFrom frozen prior rs) (eval env prior) =
      evalAux env rs (eval env prior) := by
  induction rs generalizing prior with
  | nil => rfl
  | cons r rs ih =>
    let new := specializeRow frozen prior r
    have hs := specialized_row_sound frozen env prior r h
    change evalRow env (eval env prior) new = evalRow env (eval env prior) r at hs
    simp only [specializeFrom,evalAux]
    change evalAux env (specializeFrom frozen (prior++[new]) rs)
      (eval env prior ++ [evalRow env (eval env prior) new]) =
      evalAux env rs (eval env prior ++ [evalRow env (eval env prior) r])
    rw [← eval_append_one env prior new,ih (prior++[new]),eval_append_one,hs]

theorem all_rows_preserved (frozen env : Table) (rs : List Row) (h : Compatible frozen env) :
    eval env (specialize frozen rs) = eval env rs :=
  specialized_from_preservation frozen env rs [] h

theorem each_required_row_preserved (frozen env : Table) (rs : List Row)
    (required : List Nat) (h : Compatible frozen env) :
    ∀ i ∈ required, (eval env (specialize frozen rs))[i]? = (eval env rs)[i]? := by
  rw [all_rows_preserved frozen env rs h]; simp

theorem specialization_same_rows (frozen : Table) (prior rs : List Row) :
    (specializeFrom frozen prior rs).length = rs.length := by
  induction rs generalizing prior with
  | nil => rfl
  | cons r rs ih => simp [specializeFrom,ih]

theorem foldTwo_refs (op : Int → Int → Int) (fallback : Row) (prior : List Row) (i j : Nat) :
    ∀ k ∈ refs (foldTwo op fallback prior i j), k ∈ refs fallback := by
  cases hi : constAt prior i <;> cases hj : constAt prior j <;> simp [foldTwo,hi,hj,refs]

theorem specialization_refs (frozen : Table) (prior : List Row) (r : Row) :
    ∀ i ∈ refs (specializeRow frozen prior r), i ∈ refs r := by
  cases r with
  | const n => simp [specializeRow]
  | copy i => simp [specializeRow]
  | read k => cases h : lookup frozen k with
    | none => simp [specializeRow,h]
    | some v => cases v <;> simp [specializeRow,h,refs]
  | add i j => exact foldTwo_refs (·+·) (.add i j) prior i j
  | mul i j => exact foldTwo_refs (·*·) (.mul i j) prior i j
  | min i j => exact foldTwo_refs min (.min i j) prior i j
  | choose k i j =>
    cases h : lookup frozen k with
    | none => simp [specializeRow,h]
    | some v =>
      cases v with
      | int n => simp [specializeRow,h]
      | bool b => cases b <;> simp [specializeRow,h,refs]

theorem legal_specializeFrom (frozen : Table) (prior rs : List Row)
    (h : legalFrom prior.length rs) : legalFrom prior.length (specializeFrom frozen prior rs) := by
  induction rs generalizing prior with
  | nil => trivial
  | cons r rs ih =>
    let new := specializeRow frozen prior r
    obtain ⟨hh,ht⟩ := h
    have hp : legalAt prior.length new := by
      intro i hi
      exact hh i (specialization_refs frozen prior r i hi)
    have len : (prior++[new]).length = prior.length+1 := by simp
    have ht' : legalFrom (prior++[new]).length rs := by rw [len]; exact ht
    have e := ih (prior++[new]) ht'
    rw [len] at e
    exact ⟨hp,e⟩

theorem specialization_legal (frozen : Table) (rs : List Row) (h : Legal rs) :
    Legal (specialize frozen rs) :=
  legal_specializeFrom frozen [] rs h

def demo : List Row :=
  [.read 0,.const 3,.mul 0 1,.add 2 2,.read 9,.choose 1 3 4]

def freeze : Table := [(0,.int 4),(1,.bool true)]
def correct : Table := freeze
def stale : Table := [(0,.int 5),(1,.bool true)]

theorem stale_freeze_counterexample :
    eval stale demo = [.ok 5,.ok 3,.ok 15,.ok 30,.fail (.missingField 9),.ok 30] ∧
    eval stale (specialize freeze demo) =
      [.ok 4,.ok 3,.ok 12,.ok 24,.fail (.missingField 9),.ok 24] := by decide

theorem unchosen_failure_and_shared_fanout :
    specialize freeze demo = [.const 4,.const 3,.const 12,.const 24,.read 9,.copy 3] ∧
    eval correct demo = eval correct (specialize freeze demo) ∧
    (eval correct demo)[4]? = some (.fail (.missingField 9)) ∧
    (eval correct demo)[5]? = some (.ok 24) := by decide

theorem typed_and_first_error :
    let rs : List Row := [.read 1,.read 2,.mul 0 1,.choose 3 0 1]
    eval [(1,.bool true),(3,.int 7)] rs =
      [.fail (.wrongField 1),.fail (.missingField 2),.fail (.wrongField 1),.fail (.wrongField 3)] := by decide
end FrozenArithmetic140
