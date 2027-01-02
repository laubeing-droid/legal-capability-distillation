import Std

namespace SparseAddressVerifier

inductive BOp where
  | bxor
  | band
  | bor
  deriving DecidableEq, Repr

def BOp.apply2 : BOp → Bool → Bool → Bool
  | .bxor, a, b => (a && !b) || (!a && b)
  | .band, a, b => a && b
  | .bor, a, b => a || b

def BOp.neutral : BOp → Bool
  | .bxor => false
  | .band => true
  | .bor => false

def foldOp (op : BOp) (init : Bool) : List Bool → Bool
  | [] => init
  | x :: xs => foldOp op (BOp.apply2 op init x) xs

def evalInputs (op : BOp) : List Bool → Bool
  | [] => BOp.neutral op
  | x :: rest => foldOp op (BOp.apply2 op (BOp.neutral op) x) rest

structure RawInstr where
  addr : Nat
  op : BOp
  inputs : List Nat
  deriving DecidableEq, Repr

structure RawTable where
  inputCount : Nat
  instrs : List RawInstr
  deriving DecidableEq, Repr

inductive TempRef where
  | input (slot : Nat)
  | node (pos : Nat)
  deriving DecidableEq, Repr

structure TempInstr where
  op : BOp
  refs : List TempRef
  deriving DecidableEq, Repr

structure CInstr where
  op : BOp
  inputs : List Nat
  deriving DecidableEq, Repr

structure CTable where
  primaryCount : Nat
  instrs : List CInstr
  deriving DecidableEq, Repr

structure CResult where
  table : CTable
  usedInputs : List Nat
  deriving DecidableEq, Repr

def nthVal {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: rest, n + 1 => nthVal d rest n

def lookupIndex (x : Nat) : List Nat → Option Nat
  | [] => none
  | a :: rest =>
      if a = x then some 0
      else
        match lookupIndex x rest with
        | some j => some (j + 1)
        | none => none

def lookupRaw (env : Nat → Bool) (inputCount : Nat)
    (prevAddrs : List Nat) (prevOuts : List Bool) (x : Nat) : Bool :=
  if x < inputCount then env x
  else
    match lookupIndex x prevAddrs with
    | some j => nthVal false prevOuts j
    | none => false

def addUsed (x : Nat) (used : List Nat) : List Nat :=
  match lookupIndex x used with
  | some _ => used
  | none => used ++ [x]

def collectInputs (inputCount : Nat) (used : List Nat) :
    List Nat → List Nat
  | [] => used
  | x :: xs =>
      let used1 := if x < inputCount then addUsed x used else used
      collectInputs inputCount used1 xs

def collectInstr (inputCount : Nat) (used : List Nat) (ins : RawInstr) : List Nat :=
  collectInputs inputCount used ins.inputs

def collectPrimary (inputCount : Nat) :
    List RawInstr → List Nat → List Nat
  | [], used => used
  | ins :: rest, used =>
      collectPrimary inputCount rest (collectInstr inputCount used ins)

def processInputs (inputCount : Nat) (prevAddrs used : List Nat) :
    List Nat → Option (List TempRef)
  | [] => some []
  | x :: xs =>
      if x < inputCount then
        match lookupIndex x used with
        | some slot =>
            match processInputs inputCount prevAddrs used xs with
            | none => none
            | some refs => some (TempRef.input slot :: refs)
        | none => none
      else
        match lookupIndex x prevAddrs with
        | some j =>
            match processInputs inputCount prevAddrs used xs with
            | none => none
            | some refs => some (TempRef.node j :: refs)
        | none => none

def processInstrs (inputCount : Nat) (used : List Nat) :
    List RawInstr → List Nat → Option (List TempInstr)
  | [], _ => some []
  | ins :: rest, prevAddrs =>
      if ins.addr < inputCount then none
      else
        match lookupIndex ins.addr prevAddrs with
        | some _ => none
        | none =>
            match processInputs inputCount prevAddrs used ins.inputs with
            | none => none
            | some refs =>
                match processInstrs inputCount used rest (prevAddrs ++ [ins.addr]) with
                | none => none
                | some tsRest =>
                    some ({ op := ins.op, refs := refs } :: tsRest)

def convertTemp (k : Nat) : TempRef → Nat
  | .input slot => slot
  | .node pos => k + pos

def toCInstr (k : Nat) (t : TempInstr) : CInstr :=
  { op := t.op, inputs := t.refs.map (convertTemp k) }

theorem toCInstr_mk_op (k : Nat) (op : BOp) (refs : List TempRef) :
    (toCInstr k { op := op, refs := refs }).op = op := rfl

theorem toCInstr_mk_inputs (k : Nat) (op : BOp) (refs : List TempRef) :
    (toCInstr k { op := op, refs := refs }).inputs
      = refs.map (convertTemp k) := rfl

def buildResult (used : List Nat) (temps : List TempInstr) : CResult :=
  { table :=
      { primaryCount := used.length,
        instrs := temps.map (toCInstr used.length) },
    usedInputs := used }

def verifyCore (inputCount : Nat) (used : List Nat)
    (instrs : List RawInstr) : Option CResult :=
  match processInstrs inputCount used instrs [] with
  | none => none
  | some temps => some (buildResult used temps)

def verify (tbl : RawTable) : Option CResult :=
  verifyCore tbl.inputCount
    (collectPrimary tbl.inputCount tbl.instrs [])
    tbl.instrs

def evalRawGo (env : Nat → Bool) (inputCount : Nat) :
    List Nat → List Bool → List RawInstr → List Bool
  | _, _, [] => []
  | prevAddrs, prevOuts, ins :: rest =>
      let out := evalInputs ins.op
        (ins.inputs.map (lookupRaw env inputCount prevAddrs prevOuts))
      out :: evalRawGo env inputCount
        (prevAddrs ++ [ins.addr]) (prevOuts ++ [out]) rest

def evalRaw (env : Nat → Bool) (tbl : RawTable) : List Bool :=
  evalRawGo env tbl.inputCount [] [] tbl.instrs

def evalCGo (vals : List Bool) : List CInstr → List Bool
  | [] => []
  | ins :: rest =>
      let out := evalInputs ins.op
        (ins.inputs.map (fun i => nthVal false vals i))
      out :: evalCGo (vals ++ [out]) rest

theorem evalRawGo_cons (env : Nat → Bool) (inputCount : Nat)
    (prevAddrs : List Nat) (prevOuts : List Bool)
    (ins : RawInstr) (rest : List RawInstr) :
    evalRawGo env inputCount prevAddrs prevOuts (ins :: rest)
      = (let out := evalInputs ins.op
            (ins.inputs.map (lookupRaw env inputCount prevAddrs prevOuts))
         out :: evalRawGo env inputCount
            (prevAddrs ++ [ins.addr]) (prevOuts ++ [out]) rest) := rfl

theorem evalCGo_cons (vals : List Bool) (ins : CInstr) (rest : List CInstr) :
    evalCGo vals (ins :: rest)
      = (let out := evalInputs ins.op
            (ins.inputs.map (fun i => nthVal false vals i))
         out :: evalCGo (vals ++ [out]) rest) := rfl

def evalC (base : List Bool) (ct : CTable) : List Bool :=
  evalCGo base ct.instrs

def evalCResult (env : Nat → Bool) (res : CResult) : List Bool :=
  evalC (res.usedInputs.map env) res.table

def evalTempRef (base priorOuts : List Bool) : TempRef → Bool
  | .input slot => nthVal false base slot
  | .node pos => nthVal false priorOuts pos

theorem lookupIndex_sound : ∀ (xs : List Nat) (x j : Nat),
    lookupIndex x xs = some j → nthVal 0 xs j = x := by
  intro xs
  induction xs with
  | nil =>
      intro x j h
      simp only [lookupIndex] at h
      cases h
  | cons a rest ih =>
      intro x j h
      simp only [lookupIndex] at h
      by_cases hax : a = x
      · rw [if_pos hax] at h
        injection h with hj
        have hj0 : j = 0 := by omega
        rw [hj0]
        exact hax
      · rw [if_neg hax] at h
        cases hrec : lookupIndex x rest with
        | none =>
            rw [hrec] at h
            dsimp only at h
            cases h
        | some k =>
            rw [hrec] at h
            dsimp only at h
            injection h with hj
            have hjk : j = k + 1 := by omega
            rw [hjk]
            simp only [nthVal]
            exact ih x k hrec

theorem lookupIndex_lt : ∀ (xs : List Nat) (x j : Nat),
    lookupIndex x xs = some j → j < xs.length := by
  intro xs
  induction xs with
  | nil =>
      intro x j h
      simp only [lookupIndex] at h
      cases h
  | cons a rest ih =>
      intro x j h
      simp only [lookupIndex] at h
      by_cases hax : a = x
      · rw [if_pos hax] at h
        injection h with hj
        have hj0 : j = 0 := by omega
        rw [hj0]
        simp
      · rw [if_neg hax] at h
        cases hrec : lookupIndex x rest with
        | none =>
            rw [hrec] at h
            dsimp only at h
            cases h
        | some k =>
            rw [hrec] at h
            dsimp only at h
            injection h with hj
            have hjk : j = k + 1 := by omega
            rw [hjk]
            have hk := ih x k hrec
            simp only [List.length_cons]
            omega

theorem nthVal_append_left {α : Type} (d : α) (xs ys : List α) (j : Nat)
    (h : j < xs.length) :
    nthVal d (xs ++ ys) j = nthVal d xs j := by
  induction xs generalizing j with
  | nil =>
      simp only [List.length_nil] at h
      omega
  | cons a rest ih =>
      cases j with
      | zero => rfl
      | succ j =>
          simp only [List.length_cons] at h
          simp only [List.cons_append, nthVal]
          exact ih j (by omega)

theorem nthVal_append_right {α : Type} (d : α) (xs ys : List α) (j : Nat) :
    nthVal d (xs ++ ys) (xs.length + j) = nthVal d ys j := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      have hpow : rest.length + 1 + j = (rest.length + j) + 1 := by omega
      rw [List.length_cons, List.cons_append, hpow]
      simp only [nthVal]
      exact ih

theorem nthVal_map (xs : List Nat) (f : Nat → Bool) (j : Nat)
    (hj : j < xs.length) :
    nthVal false (xs.map f) j = f (nthVal 0 xs j) := by
  induction xs generalizing j with
  | nil =>
      simp only [List.length_nil] at hj
      omega
  | cons a rest ih =>
      cases j with
      | zero => rfl
      | succ j =>
          simp only [List.length_cons] at hj
          simp only [List.map_cons, nthVal]
          exact ih j (by omega)

theorem length_map_eq {α : Type} {β : Type} (f : α → β) (xs : List α) :
    (xs.map f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.map_cons, List.length_cons]
      rw [ih]

theorem processInputs_values
    (inputCount : Nat) (prevAddrs used : List Nat)
    (env : Nat → Bool) (prevOuts : List Bool) :
    ∀ (xs : List Nat) (refs : List TempRef),
      processInputs inputCount prevAddrs used xs = some refs →
      xs.map (lookupRaw env inputCount prevAddrs prevOuts)
        = refs.map (fun r => evalTempRef (used.map env) prevOuts r) := by
  intro xs
  induction xs with
  | nil =>
      intro refs h
      simp only [processInputs] at h
      cases h
      rfl
  | cons x xs ih =>
      intro refs h
      simp only [processInputs] at h
      by_cases hx : x < inputCount
      · rw [if_pos hx] at h
        cases hlu : lookupIndex x used with
        | none =>
            rw [hlu] at h
            dsimp only at h
            cases h
        | some slot =>
            rw [hlu] at h
            dsimp only at h
            cases hrec : processInputs inputCount prevAddrs used xs with
            | none =>
                rw [hrec] at h
                dsimp only at h
                cases h
            | some refsRest =>
                rw [hrec] at h
                dsimp only at h
                cases h
                simp only [List.map_cons]
                have hraw : lookupRaw env inputCount prevAddrs prevOuts x = env x := by
                  simp only [lookupRaw]
                  rw [if_pos hx]
                have hslotLt := lookupIndex_lt used x slot hlu
                have hslotSound := lookupIndex_sound used x slot hlu
                have heval : evalTempRef (used.map env) prevOuts
                    (TempRef.input slot) = env x := by
                  simp only [evalTempRef]
                  rw [nthVal_map used env slot hslotLt, hslotSound]
                rw [hraw, heval]
                exact congrArg (List.cons (env x)) (ih refsRest hrec)
      · rw [if_neg hx] at h
        cases hlu : lookupIndex x prevAddrs with
        | none =>
            rw [hlu] at h
            dsimp only at h
            cases h
        | some j =>
            rw [hlu] at h
            dsimp only at h
            cases hrec : processInputs inputCount prevAddrs used xs with
            | none =>
                rw [hrec] at h
                dsimp only at h
                cases h
            | some refsRest =>
                rw [hrec] at h
                dsimp only at h
                cases h
                simp only [List.map_cons]
                have hraw : lookupRaw env inputCount prevAddrs prevOuts x
                    = nthVal false prevOuts j := by
                  simp only [lookupRaw]
                  rw [if_neg hx, hlu]
                have heval : evalTempRef (used.map env) prevOuts
                    (TempRef.node j) = nthVal false prevOuts j := rfl
                rw [hraw, heval]
                exact congrArg (List.cons (nthVal false prevOuts j)) (ih refsRest hrec)

theorem processInputs_slots_lt
    (inputCount : Nat) (prevAddrs used : List Nat) :
    ∀ (xs : List Nat) (refs : List TempRef),
      processInputs inputCount prevAddrs used xs = some refs →
      ∀ r ∈ refs,
        (match r with
        | TempRef.input slot => slot < used.length
        | TempRef.node _ => True) := by
  intro xs
  induction xs with
  | nil =>
      intro refs h
      simp only [processInputs] at h
      cases h
      intro r hr
      cases hr
  | cons x xs ih =>
      intro refs h
      simp only [processInputs] at h
      by_cases hx : x < inputCount
      · rw [if_pos hx] at h
        cases hlu : lookupIndex x used with
        | none =>
            rw [hlu] at h
            dsimp only at h
            cases h
        | some slot =>
            rw [hlu] at h
            dsimp only at h
            cases hrec : processInputs inputCount prevAddrs used xs with
            | none =>
                rw [hrec] at h
                dsimp only at h
                cases h
            | some refsRest =>
                rw [hrec] at h
                dsimp only at h
                cases h
                intro r hr
                simp only [List.mem_cons] at hr
                rcases hr with hr | hr
                · cases hr
                  dsimp only
                  exact lookupIndex_lt used x slot hlu
                · exact ih refsRest hrec r hr
      · rw [if_neg hx] at h
        cases hlu : lookupIndex x prevAddrs with
        | none =>
            rw [hlu] at h
            dsimp only at h
            cases h
        | some j =>
            rw [hlu] at h
            dsimp only at h
            cases hrec : processInputs inputCount prevAddrs used xs with
            | none =>
                rw [hrec] at h
                dsimp only at h
                cases h
            | some refsRest =>
                rw [hrec] at h
                dsimp only at h
                cases h
                intro r hr
                simp only [List.mem_cons] at hr
                rcases hr with hr | hr
                · cases hr
                  trivial
                · exact ih refsRest hrec r hr

theorem convertRef_value (base priorOuts : List Bool) (k : Nat)
    (hbase : base.length = k) (r : TempRef)
    (hslot : match r with
      | TempRef.input slot => slot < k
      | TempRef.node _ => True) :
    nthVal false (base ++ priorOuts) (convertTemp k r)
      = evalTempRef base priorOuts r := by
  cases r with
  | input slot =>
      simp only [convertTemp, evalTempRef]
      have hs : slot < base.length := by
        rw [hbase]
        exact hslot
      exact nthVal_append_left false base priorOuts slot hs
  | node pos =>
      simp only [convertTemp, evalTempRef]
      have hright := nthVal_append_right false base priorOuts pos
      rw [hbase] at hright
      exact hright

theorem refs_map_values_eq (base priorOuts : List Bool) (k : Nat)
    (hbase : base.length = k) :
    ∀ (refs : List TempRef),
      (∀ r ∈ refs,
        (match r with
        | TempRef.input slot => slot < k
        | TempRef.node _ => True)) →
      refs.map (fun r => evalTempRef base priorOuts r)
        = (refs.map (convertTemp k)).map
            (fun i => nthVal false (base ++ priorOuts) i) := by
  intro refs
  induction refs with
  | nil => intro _; rfl
  | cons r rest ih =>
      intro hslots
      have hr := convertRef_value base priorOuts k hbase r (hslots r (by simp))
      have hrest := ih (fun r' hr' => hslots r' (by simp [hr']))
      simp only [List.map_cons]
      rw [hr]
      exact congrArg (List.cons (evalTempRef base priorOuts r)) hrest

theorem processInstrs_eval
    (inputCount : Nat) (used : List Nat) (env : Nat → Bool) :
    ∀ (instrs : List RawInstr) (prevAddrs : List Nat) (prevOuts : List Bool)
      (temps : List TempInstr),
      prevAddrs.length = prevOuts.length →
      processInstrs inputCount used instrs prevAddrs = some temps →
      evalRawGo env inputCount prevAddrs prevOuts instrs
        = evalCGo ((used.map env) ++ prevOuts)
            (temps.map (toCInstr used.length)) := by
  intro instrs
  induction instrs with
  | nil =>
      intro prevAddrs prevOuts temps hlen h
      simp only [processInstrs] at h
      cases h
      rfl
  | cons ins rest ih =>
      intro prevAddrs prevOuts temps hlen h
      simp only [processInstrs] at h
      by_cases haddr : ins.addr < inputCount
      · rw [if_pos haddr] at h
        cases h
      · rw [if_neg haddr] at h
        cases hdup : lookupIndex ins.addr prevAddrs with
        | some _ =>
            rw [hdup] at h
            dsimp only at h
            cases h
        | none =>
            rw [hdup] at h
            dsimp only at h
            cases hpin : processInputs inputCount prevAddrs used ins.inputs with
            | none =>
                rw [hpin] at h
                dsimp only at h
                cases h
            | some refs =>
                rw [hpin] at h
                dsimp only at h
                cases hrec : processInstrs inputCount used rest
                    (prevAddrs ++ [ins.addr]) with
                | none =>
                    rw [hrec] at h
                    dsimp only at h
                    cases h
                | some tsRest =>
                    rw [hrec] at h
                    dsimp only at h
                    cases h
                    simp only [List.map_cons]
                    have hbase : (used.map env).length = used.length :=
                      length_map_eq env used
                    have hslots := processInputs_slots_lt inputCount prevAddrs used
                      ins.inputs refs hpin
                    have hconv := refs_map_values_eq (used.map env) prevOuts
                      used.length hbase refs hslots
                    have hvals := processInputs_values inputCount prevAddrs used
                      env prevOuts ins.inputs refs hpin
                    have hinputEq : ins.inputs.map
                          (lookupRaw env inputCount prevAddrs prevOuts)
                        = (refs.map (convertTemp used.length)).map
                            (fun i => nthVal false ((used.map env) ++ prevOuts) i) := by
                      rw [hvals, hconv]
                    have hOutEq :
                        evalInputs ins.op
                          (ins.inputs.map (lookupRaw env inputCount prevAddrs prevOuts))
                        = evalInputs ins.op
                            ((refs.map (convertTemp used.length)).map
                              (fun i => nthVal false ((used.map env) ++ prevOuts) i)) := by
                      rw [hinputEq]
                    have hlen' : (prevAddrs ++ [ins.addr]).length
                        = (prevOuts ++ [evalInputs ins.op
                            (ins.inputs.map (lookupRaw env inputCount prevAddrs prevOuts))]).length := by
                      simp [hlen]
                    have htail := ih (prevAddrs ++ [ins.addr])
                      (prevOuts ++ [evalInputs ins.op
                        (ins.inputs.map (lookupRaw env inputCount prevAddrs prevOuts))])
                      tsRest hlen' hrec
                    rw [hOutEq] at htail
                    rw [← List.append_assoc] at htail
                    rw [evalRawGo_cons, evalCGo_cons]
                    dsimp only
                    rw [toCInstr_mk_op, toCInstr_mk_inputs]
                    rw [hOutEq]
                    rw [htail]

theorem verify_eval_preserved (tbl : RawTable) (res : CResult)
    (h : verify tbl = some res) (env : Nat → Bool) :
    evalRaw env tbl = evalCResult env res := by
  unfold verify verifyCore at h
  cases hproc : processInstrs tbl.inputCount
      (collectPrimary tbl.inputCount tbl.instrs []) tbl.instrs [] with
  | none =>
      rw [hproc] at h
      dsimp only at h
      cases h
  | some temps =>
      rw [hproc] at h
      dsimp only at h
      cases h
      have hmain := processInstrs_eval tbl.inputCount
        (collectPrimary tbl.inputCount tbl.instrs []) env
        tbl.instrs [] [] temps rfl hproc
      simpa [evalRaw, evalCResult, evalC, buildResult] using hmain

theorem verify_entry_eval_preserved (tbl : RawTable) (res : CResult)
    (h : verify tbl = some res) (env : Nat → Bool) (i : Nat) :
    nthVal false (evalRaw env tbl) i
      = nthVal false (evalCResult env res) i := by
  rw [verify_eval_preserved tbl res h env]

theorem verify_primaryCount (tbl : RawTable) (res : CResult)
    (h : verify tbl = some res) :
    res.table.primaryCount = res.usedInputs.length := by
  unfold verify verifyCore at h
  cases hproc : processInstrs tbl.inputCount
      (collectPrimary tbl.inputCount tbl.instrs []) tbl.instrs [] with
  | none =>
      rw [hproc] at h
      dsimp only at h
      cases h
  | some temps =>
      rw [hproc] at h
      dsimp only at h
      cases h
      rfl

def allWith {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && allWith p xs

def fitsInstr (W : Nat) (ins : RawInstr) : Bool :=
  (decide (ins.addr < 2 ^ W) &&
    decide (ins.inputs.length < 2 ^ W)) &&
    allWith (fun x => decide (x < 2 ^ W)) ins.inputs

def fitsW (W : Nat) (tbl : RawTable) : Bool :=
  (decide (1 ≤ W) && decide (tbl.inputCount < 2 ^ W)) &&
    (decide (tbl.instrs.length < 2 ^ W) &&
      allWith (fitsInstr W) tbl.instrs)

def lsum : List Nat → Nat
  | [] => 0
  | x :: xs => x + lsum xs

def totalInputs (tbl : RawTable) : Nat :=
  lsum (tbl.instrs.map (fun ins => ins.inputs.length))

def encodedBits (W : Nat) (tbl : RawTable) : Nat :=
  3 * W + lsum (tbl.instrs.map (fun ins =>
    2 + 2 * W + ins.inputs.length * W))

def sparseSize (tbl : RawTable) : Nat :=
  tbl.instrs.length + totalInputs tbl + 1

def parseCost (W : Nat) (tbl : RawTable) : Nat :=
  encodedBits W tbl

def renumberCost (W : Nat) (tbl : RawTable) : Nat :=
  3 * (sparseSize tbl * sparseSize tbl * W)

def evalCost (W : Nat) (tbl : RawTable) : Nat :=
  4 * (sparseSize tbl * sparseSize tbl * W)

def twoEvalCost (W : Nat) (tbl : RawTable) : Nat :=
  2 * evalCost W tbl

def totalPipelineCost (W : Nat) (tbl : RawTable) : Nat :=
  parseCost W tbl + renumberCost W tbl + twoEvalCost W tbl

def costBound (B : Nat) : Nat :=
  (3 * B) * (3 * B) * B

theorem lsum_map_mul_const {α : Type} (xs : List α) (f : α → Nat) (W : Nat) :
    lsum (xs.map (fun x => f x * W)) = lsum (xs.map f) * W := by
  induction xs with
  | nil => simp [lsum]
  | cons a rest ih =>
      simp only [List.map_cons, lsum, ih]
      exact (Nat.add_mul (f a) (lsum (rest.map f)) W).symm

theorem lsum_map_ge {α : Type} (f g : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    lsum (xs.map f) ≤ lsum (xs.map g) := by
  induction xs with
  | nil => simp [lsum]
  | cons a rest ih =>
      simp only [List.map_cons, lsum]
      have ha : f a ≤ g a := h a (by simp)
      have hrest : lsum (rest.map f) ≤ lsum (rest.map g) :=
        ih (fun x hx => h x (by simp [hx]))
      omega

theorem lsum_map_ge_const {α : Type} (c : Nat) (f : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, c ≤ f x) :
    c * xs.length ≤ lsum (xs.map f) := by
  induction xs with
  | nil => simp [lsum]
  | cons a rest ih =>
      simp only [List.map_cons, lsum, List.length_cons]
      have ha : c ≤ f a := h a (by simp)
      have hrest : c * rest.length ≤ lsum (rest.map f) :=
        ih (fun x hx => h x (by simp [hx]))
      rw [Nat.mul_succ]
      omega

theorem W_le_encodedBits (W : Nat) (tbl : RawTable) :
    W ≤ encodedBits W tbl := by
  unfold encodedBits
  have h0 : 0 ≤ lsum (tbl.instrs.map (fun ins =>
      2 + 2 * W + ins.inputs.length * W)) := Nat.zero_le _
  omega

theorem length_le_encodedBits (W : Nat) (tbl : RawTable) :
    tbl.instrs.length ≤ encodedBits W tbl := by
  unfold encodedBits
  have h2 : 2 * tbl.instrs.length ≤
      lsum (tbl.instrs.map (fun ins =>
        2 + 2 * W + ins.inputs.length * W)) := by
    apply lsum_map_ge_const 2
      (fun ins : RawInstr => 2 + 2 * W + ins.inputs.length * W)
      tbl.instrs
    intro ins hins
    omega
  have h3 : 0 ≤ 3 * W := by omega
  omega

theorem totalInputs_mul_W_le_encodedBits (W : Nat) (tbl : RawTable)
    (hW : 1 ≤ W) :
    totalInputs tbl * W ≤ encodedBits W tbl := by
  have hsum : lsum (tbl.instrs.map (fun ins => ins.inputs.length * W))
      ≤ lsum (tbl.instrs.map (fun ins =>
          2 + 2 * W + ins.inputs.length * W)) := by
    apply lsum_map_ge
    intro ins hins
    omega
  have hmul : lsum (tbl.instrs.map (fun ins => ins.inputs.length * W))
      = totalInputs tbl * W := by
    unfold totalInputs
    exact lsum_map_mul_const tbl.instrs
      (fun ins : RawInstr => ins.inputs.length) W
  unfold encodedBits
  rw [← hmul]
  have h3 : 0 ≤ 3 * W := by omega
  omega

theorem totalInputs_le_encodedBits (W : Nat) (tbl : RawTable)
    (hW : 1 ≤ W) :
    totalInputs tbl ≤ encodedBits W tbl := by
  have hmul := totalInputs_mul_W_le_encodedBits W tbl hW
  have hle : totalInputs tbl ≤ totalInputs tbl * W := by
    have h := Nat.mul_le_mul (Nat.le_refl (totalInputs tbl)) hW
    simpa using h
  omega

theorem sparseSize_le_three_mul (W : Nat) (tbl : RawTable) (hW : 1 ≤ W) :
    sparseSize tbl ≤ 3 * encodedBits W tbl := by
  have hn := length_le_encodedBits W tbl
  have hK := totalInputs_le_encodedBits W tbl hW
  have hWle := W_le_encodedBits W tbl
  have hB1 : 1 ≤ encodedBits W tbl := by omega
  unfold sparseSize
  omega

theorem S_mul_le_costBound (S W B : Nat)
    (hS : S ≤ 3 * B) (hW : W ≤ B) :
    S * S * W ≤ costBound B := by
  unfold costBound
  exact Nat.mul_le_mul (Nat.mul_le_mul hS hS) hW

theorem le_costBound (B : Nat) (hB : 1 ≤ B) : B ≤ costBound B := by
  unfold costBound
  have h3 : 1 ≤ 3 * B := by omega
  have h1 : 3 * B ≤ (3 * B) * (3 * B) := by
    have h := Nat.mul_le_mul (Nat.le_refl (3 * B)) h3
    simpa using h
  have h2 : (3 * B) * (3 * B) ≤ (3 * B) * (3 * B) * B := by
    have h := Nat.mul_le_mul (Nat.le_refl ((3 * B) * (3 * B))) hB
    simpa using h
  have hb3 : B ≤ 3 * B := by omega
  omega

theorem parseCost_upper (W : Nat) (tbl : RawTable) (hW : 1 ≤ W) :
    parseCost W tbl ≤ costBound (encodedBits W tbl) := by
  unfold parseCost
  apply le_costBound
  have hWle := W_le_encodedBits W tbl
  omega

theorem renumberCost_upper (W : Nat) (tbl : RawTable) (hW : 1 ≤ W) :
    renumberCost W tbl ≤ 3 * costBound (encodedBits W tbl) := by
  unfold renumberCost
  have hS := sparseSize_le_three_mul W tbl hW
  have hWle := W_le_encodedBits W tbl
  have hprod := S_mul_le_costBound (sparseSize tbl) W
    (encodedBits W tbl) hS hWle
  omega

theorem evalCost_upper (W : Nat) (tbl : RawTable) (hW : 1 ≤ W) :
    evalCost W tbl ≤ 4 * costBound (encodedBits W tbl) := by
  unfold evalCost
  have hS := sparseSize_le_three_mul W tbl hW
  have hWle := W_le_encodedBits W tbl
  have hprod := S_mul_le_costBound (sparseSize tbl) W
    (encodedBits W tbl) hS hWle
  omega

theorem twoEvalCost_upper (W : Nat) (tbl : RawTable) (hW : 1 ≤ W) :
    twoEvalCost W tbl ≤ 8 * costBound (encodedBits W tbl) := by
  unfold twoEvalCost
  have h := evalCost_upper W tbl hW
  omega

theorem totalPipelineCost_upper (W : Nat) (tbl : RawTable) (hW : 1 ≤ W) :
    totalPipelineCost W tbl ≤ 12 * costBound (encodedBits W tbl) := by
  unfold totalPipelineCost
  have hp := parseCost_upper W tbl hW
  have hr := renumberCost_upper W tbl hW
  have he := twoEvalCost_upper W tbl hW
  omega

theorem map_eq_of_mem {α : Type} {β : Type} (f g : α → β) :
    ∀ (xs : List α), (∀ x ∈ xs, f x = g x) → xs.map f = xs.map g := by
  intro xs
  induction xs with
  | nil => intro h; rfl
  | cons a rest ih =>
      intro h
      simp only [List.map_cons]
      have ha : f a = g a := h a (by simp)
      have hrest : rest.map f = rest.map g :=
        ih (fun x hx => h x (by simp [hx]))
      rw [ha]
      exact congrArg (List.cons (g a)) hrest

theorem evalCResult_ext (res : CResult) (env1 env2 : Nat → Bool)
    (h : ∀ x ∈ res.usedInputs, env1 x = env2 x) :
    evalCResult env1 res = evalCResult env2 res := by
  unfold evalCResult
  have hmap : res.usedInputs.map env1 = res.usedInputs.map env2 :=
    map_eq_of_mem env1 env2 res.usedInputs h
  rw [hmap]

theorem evalRawGo_ext (inputCount : Nat) (env1 env2 : Nat → Bool) :
    ∀ (instrs : List RawInstr) (prevAddrs : List Nat) (prevOuts : List Bool),
      (∀ x, (∃ ins ∈ instrs, x ∈ ins.inputs) → env1 x = env2 x) →
      evalRawGo env1 inputCount prevAddrs prevOuts instrs
        = evalRawGo env2 inputCount prevAddrs prevOuts instrs := by
  intro instrs
  induction instrs with
  | nil =>
      intro prevAddrs prevOuts h
      rfl
  | cons ins rest ih =>
      intro prevAddrs prevOuts h
      have hheadValues : ins.inputs.map
            (lookupRaw env1 inputCount prevAddrs prevOuts)
          = ins.inputs.map
            (lookupRaw env2 inputCount prevAddrs prevOuts) := by
        apply map_eq_of_mem
        intro x hx
        by_cases hxi : x < inputCount
        · have hocc : ∃ i ∈ ins :: rest, x ∈ i.inputs :=
            ⟨ins, by simp, hx⟩
          have heq := h x hocc
          unfold lookupRaw
          simp only [if_pos hxi]
          exact heq
        · unfold lookupRaw
          simp only [if_neg hxi]
      have hout :
          evalInputs ins.op
            (ins.inputs.map (lookupRaw env1 inputCount prevAddrs prevOuts))
          = evalInputs ins.op
            (ins.inputs.map (lookupRaw env2 inputCount prevAddrs prevOuts)) := by
        rw [hheadValues]
      have hrest : ∀ x, (∃ i ∈ rest, x ∈ i.inputs) → env1 x = env2 x := by
        intro x hx
        rcases hx with ⟨i, hi, hxi⟩
        exact h x ⟨i, by simp [hi], hxi⟩
      have htail := ih (prevAddrs ++ [ins.addr])
        (prevOuts ++ [evalInputs ins.op
          (ins.inputs.map (lookupRaw env1 inputCount prevAddrs prevOuts))]) hrest
      rw [hout] at htail
      rw [evalRawGo_cons, evalRawGo_cons]
      dsimp only
      rw [hout]
      rw [htail]

theorem evalRaw_ext (tbl : RawTable) (env1 env2 : Nat → Bool)
    (h : ∀ x, (∃ ins ∈ tbl.instrs, x ∈ ins.inputs) → env1 x = env2 x) :
    evalRaw env1 tbl = evalRaw env2 tbl := by
  unfold evalRaw
  exact evalRawGo_ext tbl.inputCount env1 env2 tbl.instrs [] [] h

theorem output_difference_witness
    (tbl : RawTable) (env1 env2 : Nat → Bool)
    (hdiff : evalRaw env1 tbl ≠ evalRaw env2 tbl) :
    ∃ x, (∃ ins ∈ tbl.instrs, x ∈ ins.inputs) ∧ env1 x ≠ env2 x := by
  classical
  apply Classical.byContradiction
  intro hno
  have hagree : ∀ x, (∃ ins ∈ tbl.instrs, x ∈ ins.inputs) → env1 x = env2 x := by
    intro x hocc
    apply Classical.byContradiction
    intro hne
    exact hno ⟨x, hocc, hne⟩
  exact hdiff (evalRaw_ext tbl env1 env2 hagree)

theorem compressed_difference_witness
    (res : CResult) (env1 env2 : Nat → Bool)
    (hdiff : evalCResult env1 res ≠ evalCResult env2 res) :
    ∃ x ∈ res.usedInputs, env1 x ≠ env2 x := by
  classical
  apply Classical.byContradiction
  intro hno
  have hagree : ∀ x ∈ res.usedInputs, env1 x = env2 x := by
    intro x hx
    apply Classical.byContradiction
    intro hne
    exact hno ⟨x, hx, hne⟩
  exact hdiff (evalCResult_ext res env1 env2 hagree)

def hugeInputLimit : Nat := 18446744073709551615
def hugeInputId : Nat := 18446744073709551614

def denseBlowupTable : RawTable :=
  { inputCount := hugeInputLimit,
    instrs :=
      [{ addr := hugeInputLimit, op := BOp.bxor, inputs := [hugeInputId] }] }

theorem denseBlowup_fits64 :
    fitsW 64 denseBlowupTable = true := by decide

theorem denseBlowup_bits :
    encodedBits 64 denseBlowupTable = 386 := by decide

theorem denseBlowup_exceeds_total_bound :
    12 * costBound (encodedBits 64 denseBlowupTable) < hugeInputLimit := by
  rw [denseBlowup_bits]
  decide

end SparseAddressVerifier
