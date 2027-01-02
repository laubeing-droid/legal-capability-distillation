import Std
import SparseAddressVerifier

namespace Route4Binary255
open SparseAddressVerifier

-- Fixed width, least significant bit first. No dense address array.
def bitNum (b : Bool) : Nat := if b then 1 else 0
def value : List Bool → Nat
  | [] => 0
  | b::bs => bitNum b + 2 * value bs

structure Word (w : Nat) where
  bits : List Bool
  width : bits.length = w

def Word.num (x : Word w) : Nat := value x.bits

theorem value_bound (bs : List Bool) : value bs < 2^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp [value,bitNum,Nat.pow_succ] at * <;> omega

theorem word_fits (x : Word w) : x.num < 2^w := by
  simpa [Word.num,x.width] using value_bound x.bits

structure Packet (α : Type) where
  item : α
  rest : List Bool
  reads : Nat

def readWord : (w : Nat) → List Bool → Option (Packet (Word w))
  | 0,bs => some ⟨⟨[],rfl⟩,bs,0⟩
  | _+1,[] => none
  | n+1,b::bs => do
    let p ← readWord n bs
    pure ⟨⟨b::p.item.bits,by simp [p.item.width]⟩,p.rest,p.reads+1⟩

theorem readWord_exact (w : Nat) (bs : List Bool) (p : Packet (Word w))
    (h : readWord w bs = some p) :
    bs = p.item.bits ++ p.rest ∧ p.reads = w := by
  induction w generalizing bs with
  | zero => simp [readWord] at h; subst p; simp
  | succ n ih =>
    cases bs with
    | nil => simp [readWord] at h
    | cons b bs =>
      cases he : readWord n bs with
      | none => simp [readWord,he] at h
      | some q =>
        simp [readWord,he] at h; subst p
        obtain ⟨hb,hr⟩ := ih bs q he
        simp [hb,hr]

def bindP (x : Option (Packet α)) (k : α → List Bool → Option (Packet β)) : Option (Packet β) := do
  let a ← x
  let b ← k a.item a.rest
  pure ⟨b.item,b.rest,a.reads+b.reads⟩

def readsExact (f : List Bool → Option (Packet α)) : Prop :=
  ∀ bs p, f bs = some p → bs.length = p.reads + p.rest.length

theorem readWord_readsExact (w : Nat) : readsExact (readWord w) := by
  intro bs p h
  obtain ⟨hb,hr⟩ := readWord_exact w bs p h
  rw [hb,List.length_append,p.item.width,hr]

theorem bind_readsExact (f : List Bool → Option (Packet α))
    (g : α → List Bool → Option (Packet β)) (hf : readsExact f)
    (hg : ∀ a, readsExact (g a)) : readsExact (fun bs => bindP (f bs) g) := by
  intro bs p h
  cases ha : f bs with
  | none => simp [bindP,ha] at h
  | some a =>
    cases hb : g a.item a.rest with
    | none => simp [bindP,ha,hb] at h
    | some b =>
      simp [bindP,ha,hb] at h; subst p
      have h1 := hf bs a ha
      have h2 := hg a.item a.rest b hb
      simp; omega

def pureP (a : α) (bs : List Bool) : Option (Packet α) := some ⟨a,bs,0⟩
theorem pure_readsExact (a : α) : readsExact (pureP a) := by
  intro bs p h; simp [pureP] at h; subst p; simp

def readWords (w : Nat) : Nat → List Bool → Option (Packet (List (Word w)))
  | 0,bs => pureP [] bs
  | n+1,bs => bindP (readWord w bs) (fun x tail =>
      bindP (readWords w n tail) (fun xs rest => pureP (x::xs) rest))

theorem readWords_readsExact (w n : Nat) : readsExact (readWords w n) := by
  induction n with
  | zero => exact pure_readsExact []
  | succ n ih =>
    apply bind_readsExact _ _ (readWord_readsExact w)
    intro x; exact bind_readsExact _ _ ih (fun xs => pure_readsExact (x::xs))

structure Instr (w : Nat) where
  addr : Word w
  op : BOp
  refs : List (Word w)

structure Table (w : Nat) where
  inputs : Word w
  target : Word w
  instrs : List (Instr w)

def readOp (bs : List Bool) : Option (Packet BOp) :=
  bindP (readWord 2 bs) (fun x rest =>
    match x.bits with
    | [false,false] => pureP .bxor rest
    | [true,false] => pureP .band rest
    | [false,true] => pureP .bor rest
    | _ => none)

theorem readOp_readsExact : readsExact readOp := by
  apply bind_readsExact _ _ (readWord_readsExact 2)
  intro w bs p h
  unfold pureP at h
  split at h <;> simp at h
  all_goals subst p; simp

def readInstr (w : Nat) (bs : List Bool) : Option (Packet (Instr w)) :=
  bindP (readWord w bs) (fun a s1 =>
    bindP (readOp s1) (fun op s2 =>
      bindP (readWord w s2) (fun count s3 =>
        bindP (readWords w count.num s3) (fun refs s4 => pureP ⟨a,op,refs⟩ s4))))

theorem readInstr_readsExact (w : Nat) : readsExact (readInstr w) := by
  apply bind_readsExact _ _ (readWord_readsExact w)
  intro a
  apply bind_readsExact _ _ readOp_readsExact
  intro op
  apply bind_readsExact _ _ (readWord_readsExact w)
  intro count
  apply bind_readsExact _ _ (readWords_readsExact w count.num)
  intro refs
  exact pure_readsExact (⟨a,op,refs⟩ : Instr w)

def readInstrs (w : Nat) : Nat → List Bool → Option (Packet (List (Instr w)))
  | 0,bs => pureP [] bs
  | n+1,bs => bindP (readInstr w bs) (fun a rest =>
      bindP (readInstrs w n rest) (fun xs tail => pureP (a::xs) tail))

theorem readInstrs_readsExact (w n : Nat) : readsExact (readInstrs w n) := by
  induction n with
  | zero => exact pure_readsExact []
  | succ n ih =>
    apply bind_readsExact _ _ (readInstr_readsExact w)
    intro a; exact bind_readsExact _ _ ih (fun xs => pure_readsExact (a::xs))

def readTable (w : Nat) (bs : List Bool) : Option (Packet (Table w)) :=
  bindP (readWord w bs) (fun inputCount s1 =>
    bindP (readWord w s1) (fun count s2 =>
      bindP (readWord w s2) (fun target s3 =>
        bindP (readInstrs w count.num s3) (fun instrs s4 =>
          pureP ⟨inputCount,target,instrs⟩ s4))))

theorem readTable_readsExact (w : Nat) : readsExact (readTable w) := by
  apply bind_readsExact _ _ (readWord_readsExact w)
  intro a
  apply bind_readsExact _ _ (readWord_readsExact w)
  intro n
  apply bind_readsExact _ _ (readWord_readsExact w)
  intro target
  apply bind_readsExact _ _ (readInstrs_readsExact w n.num)
  intro rows
  exact pure_readsExact (⟨a,target,rows⟩ : Table w)

def parse (w : Nat) (bs : List Bool) : Option (Packet (Table w)) := do
  let p ← readTable w bs
  if 0 < w ∧ p.rest = [] ∧ p.item.target.num < p.item.instrs.length then some p else none

theorem parse_valid (w : Nat) (bs : List Bool) (p : Packet (Table w))
    (h : parse w bs = some p) :
    0 < w ∧ p.rest = [] ∧ p.item.target.num < p.item.instrs.length ∧
    readTable w bs = some p ∧ p.reads = bs.length := by
  unfold parse at h
  cases he : readTable w bs with
  | none => simp [he] at h
  | some x =>
    rw [he] at h
    change (if 0 < w ∧ x.rest = [] ∧ x.item.target.num < x.item.instrs.length then some x else none) = some p at h
    split at h
    · rename_i ok
      cases h
      have reads := readTable_readsExact w bs p he
      simp [ok.2.1] at reads
      exact ⟨ok.1,ok.2.1,ok.2.2,rfl,reads.symm⟩
    · contradiction


theorem bind_success (x : Option (Packet α)) (k : α → List Bool → Option (Packet β))
    (p : Packet β) (h : bindP x k = some p) :
    ∃ a b, x = some a ∧ k a.item a.rest = some b ∧
      p = ⟨b.item,b.rest,a.reads+b.reads⟩ := by
  cases ha : x with
  | none => simp [bindP,ha] at h
  | some a =>
    cases hb : k a.item a.rest with
    | none => simp [bindP,ha,hb] at h
    | some b =>
      simp [bindP,ha,hb] at h
      exact ⟨a,b,rfl,hb,h.symm⟩

theorem readWords_shape (w n : Nat) (bs : List Bool) (p : Packet (List (Word w)))
    (h : readWords w n bs = some p) :
    p.item.length = n ∧ p.reads = n*w := by
  induction n generalizing bs p with
  | zero => simp [readWords,pureP] at h; subst p; simp
  | succ n ih =>
    unfold readWords at h
    obtain ⟨a,b,ha,hb,hp⟩ := bind_success _ _ _ h
    obtain ⟨q,r,hq,hr,hbr⟩ := bind_success _ _ _ hb
    simp [pureP] at hr
    subst r
    obtain ⟨hlen,hcost⟩ := ih a.rest q hq
    have ar := (readWord_exact w bs a ha).2
    subst b; subst p
    simp [hlen,hcost,ar,Nat.succ_mul,Nat.add_comm]

theorem readOp_shape (bs : List Bool) (p : Packet BOp) (h : readOp bs = some p) :
    p.reads = 2 := by
  obtain ⟨a,b,ha,hb,hp⟩ := bind_success _ _ _ h
  have ha' := (readWord_exact 2 bs a ha).2
  split at hb <;> simp [pureP] at hb
  all_goals subst b; subst p; simp [ha']

def instrBits (w : Nat) (i : Instr w) : Nat := 2*w+2+i.refs.length*w

theorem readInstr_shape (w : Nat) (bs : List Bool) (p : Packet (Instr w))
    (h : readInstr w bs = some p) : p.reads = instrBits w p.item := by
  obtain ⟨a,b,ha,hb,hp⟩ := bind_success _ _ _ h
  obtain ⟨op,c,ho,hc,hb'⟩ := bind_success _ _ _ hb
  obtain ⟨n,d,hn,hd,hc'⟩ := bind_success _ _ _ hc
  obtain ⟨refs,e,hr,he,hd'⟩ := bind_success _ _ _ hd
  simp [pureP] at he
  have ha' := (readWord_exact w bs a ha).2
  have ho' := readOp_shape a.rest op ho
  have hn' := (readWord_exact w op.rest n hn).2
  have ⟨nr,cr⟩ := readWords_shape w n.item.num n.rest refs hr
  subst e; subst d; subst c; subst b; subst p
  simp [instrBits,ha',ho',hn',nr,cr]
  omega

theorem readInstrs_shape (w n : Nat) (bs : List Bool) (p : Packet (List (Instr w)))
    (h : readInstrs w n bs = some p) :
    p.item.length = n ∧ p.reads = (p.item.map (instrBits w)).sum := by
  induction n generalizing bs p with
  | zero => simp [readInstrs,pureP] at h; subst p; simp
  | succ n ih =>
    unfold readInstrs at h
    obtain ⟨a,b,ha,hb,hp⟩ := bind_success _ _ _ h
    obtain ⟨q,r,hq,hr,hbr⟩ := bind_success _ _ _ hb
    simp [pureP] at hr
    subst r
    obtain ⟨hlen,hcost⟩ := ih a.rest q hq
    have ar := readInstr_shape w bs a ha
    subst b; subst p; simp [hlen,hcost,ar]

theorem table_binary_length (w : Nat) (bs : List Bool) (p : Packet (Table w))
    (h : parse w bs = some p) :
    bs.length = 3*w + (p.item.instrs.map (instrBits w)).sum := by
  obtain ⟨_,_,_,hr,hread⟩ := parse_valid w bs p h
  obtain ⟨a,b,ha,hb,hp⟩ := bind_success _ _ _ hr
  obtain ⟨n,c,hn,hc,hb'⟩ := bind_success _ _ _ hb
  obtain ⟨target,d,ht,hd,hc'⟩ := bind_success _ _ _ hc
  obtain ⟨rows,e,hs,he,hd'⟩ := bind_success _ _ _ hd
  simp [pureP] at he
  have ha' := (readWord_exact w bs a ha).2
  have hn' := (readWord_exact w a.rest n hn).2
  have ht' := (readWord_exact w n.rest target ht).2
  have ⟨ln,cr⟩ := readInstrs_shape w n.item.num target.rest rows hs
  subst e; subst d; subst c; subst b; subst p
  simp [ha',hn',ht',cr] at *
  omega

def rawInstr (i : Instr w) : RawInstr := ⟨i.addr.num,i.op,i.refs.map Word.num⟩
def raw (t : Table w) : RawTable := ⟨t.inputs.num,t.instrs.map rawInstr⟩

-- Compare two word bit strings, high bits decide. Count each inspected pair.
structure Compared where
  ord : Ordering
  pairs : Nat

def cmpBits : List Bool → List Bool → Compared
  | [],[] => ⟨.eq,0⟩
  | [],_::_ => ⟨.lt,0⟩
  | _::_,[] => ⟨.gt,0⟩
  | a::as,b::bs =>
    let high := cmpBits as bs
    ⟨if high.ord = .eq then (if a = b then .eq else if a then .gt else .lt) else high.ord,
      high.pairs+1⟩

theorem cmpBits_exact (as bs : List Bool) (same : as.length = bs.length) :
    ((cmpBits as bs).ord = .eq ↔ value as = value bs) ∧
    ((cmpBits as bs).ord = .lt ↔ value as < value bs) ∧
    ((cmpBits as bs).ord = .gt ↔ value bs < value as) ∧
    (cmpBits as bs).pairs = as.length := by
  induction as generalizing bs with
  | nil => cases bs <;> simp [cmpBits,value] at *
  | cons a as ih =>
    cases bs with
    | nil => simp at same
    | cons b bs =>
      have hh := ih bs (by simp at same; exact same)
      cases ho : (cmpBits as bs).ord <;> cases a <;> cases b <;>
        simp [cmpBits,ho,value,bitNum,hh.2.2.2] at * <;> omega

def cmp (a b : Word w) : Compared := cmpBits a.bits b.bits

theorem cmp_word (a b : Word w) :
    ((cmp a b).ord = .eq ↔ a.num = b.num) ∧
    ((cmp a b).ord = .lt ↔ a.num < b.num) ∧
    ((cmp a b).ord = .gt ↔ b.num < a.num) ∧
    (cmp a b).pairs = w := by
  have h := cmpBits_exact a.bits b.bits (a.width.trans b.width.symm)
  simpa [cmp,Word.num,a.width] using h

-- A sparse lookup that actually reads address pairs. No address-sized memory.
structure Measured (α : Type) where
  result : α
  work : Nat

def seek (x : Word w) : List (Word w × Bool) → Measured (Option Bool)
  | [] => ⟨none,0⟩
  | (key,bit)::rs =>
      let c := cmp x key
      if c.ord = .eq then ⟨some bit,c.pairs⟩
      else let p := seek x rs; ⟨p.result,c.pairs+p.work⟩

def envOf (assign : List (Word w × Bool)) (n : Nat) : Bool :=
  match assign with
  | [] => false
  | (key,b)::rest => if key.num = n then b else envOf rest n

theorem seek_env (x : Word w) (assign : List (Word w × Bool)) :
    (seek x assign).result.getD false = envOf assign x.num := by
  induction assign with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨key,b⟩
    have eq := (cmp_word x key).1
    by_cases h : x.num = key.num
    · have hc := eq.mpr h
      simp [seek,envOf,hc,h.symm]
    · have hn : key.num ≠ x.num := Ne.symm h
      have he : (cmp x key).ord ≠ .eq := fun t => h (eq.mp t)
      simp [seek,envOf,hn,he,ih]

theorem seek_work (x : Word w) (rs : List (Word w × Bool)) :
    (seek x rs).work ≤ w*rs.length := by
  induction rs with
  | nil => simp [seek]
  | cons r rs ih =>
    rcases r with ⟨k,b⟩
    have eq := (cmp_word x k).2.2.2
    by_cases h : (cmp x k).ord = .eq <;> simp [seek,h,eq,Nat.mul_succ] <;> omega

-- Lookup in already computed node table. Same as the old sparse address index.
theorem seek_raw (x : Word w) (rs : List (Word w × Bool)) :
    (seek x rs).result =
    (lookupIndex x.num (rs.map (fun r => r.1.num))).map
      (nthVal false (rs.map Prod.snd)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨k,b⟩
    have eq := (cmp_word x k).1
    by_cases h : x.num = k.num
    · have hc := eq.mpr h
      simp [seek,lookupIndex,nthVal,hc,h.symm]
    · have hn : k.num ≠ x.num := Ne.symm h
      have he : (cmp x k).ord ≠ .eq := fun t => h (eq.mp t)
      simp [seek,lookupIndex,hn,he,ih]
      cases hf : lookupIndex x.num (List.map (fun r => r.1.num) rs) <;>
        simp [nthVal]

def consult (input : Word w) (assign prev : List (Word w × Bool)) (x : Word w) : Measured (Option Bool) :=
  let c := cmp x input
  if c.ord = .lt then
    let q := seek x assign
    ⟨some (q.result.getD false),c.pairs+q.work⟩
  else
    let q := seek x prev
    ⟨q.result,c.pairs+q.work⟩

theorem consult_raw (input : Word w) (assign prev : List (Word w × Bool)) (x : Word w) (b : Bool)
    (ok : (consult input assign prev x).result = some b) :
    b = lookupRaw (envOf assign) input.num (prev.map (fun r => r.1.num)) (prev.map Prod.snd) x.num := by
  have hl := (cmp_word x input).2.1
  by_cases h : x.num < input.num
  · have ht := hl.mpr h
    simp [consult,ht] at ok
    subst b
    simp [lookupRaw,h,seek_env]
  · have ht : (cmp x input).ord ≠ .lt := fun a => h (hl.mp a)
    simp [consult,ht,seek_raw] at ok
    simp [lookupRaw,h]
    cases hh : lookupIndex x.num (List.map (fun r => r.1.num) prev) <;> simp_all

def refsEval (input : Word w) (assign prev : List (Word w × Bool)) :
    List (Word w) → Measured (Option (List Bool))
  | [] => ⟨some [],0⟩
  | x::xs =>
    let q := consult input assign prev x
    let r := refsEval input assign prev xs
    ⟨do let b ← q.result; let bs ← r.result; pure (b::bs), q.work+r.work⟩

theorem refs_eval_raw (input : Word w) (assign prev : List (Word w × Bool))
    (xs : List (Word w)) (vs : List Bool) (h : (refsEval input assign prev xs).result = some vs) :
    vs = (xs.map Word.num).map (lookupRaw (envOf assign) input.num
      (prev.map (fun r => r.1.num)) (prev.map Prod.snd)) := by
  induction xs generalizing vs with
  | nil => simpa [refsEval] using h.symm
  | cons x xs ih =>
    cases hq : (consult input assign prev x).result with
    | none => simp [refsEval,hq] at h
    | some b =>
      cases hr : (refsEval input assign prev xs).result with
      | none => simp [refsEval,hq,hr] at h
      | some bs =>
        simp [refsEval,hq,hr] at h
        subst vs
        simp [consult_raw input assign prev x b hq,ih bs hr]

-- Explicit gate-level execution. XOR is two conjunctions, two negations, one disjunction.
def gate (op : BOp) (a b : Bool) : Measured Bool :=
  match op with
  | .bxor => ⟨(a && !b) || (!a && b),5⟩
  | .band => ⟨a && b,1⟩
  | .bor => ⟨a || b,1⟩

def foldGate (op : BOp) (a : Bool) : List Bool → Measured Bool
  | [] => ⟨a,0⟩
  | b::bs =>
    let g := gate op a b
    let t := foldGate op g.result bs
    ⟨t.result,g.work+t.work⟩

theorem gate_same (op : BOp) (a b : Bool) : (gate op a b).result = op.apply2 a b := by cases op <;> rfl

theorem foldGate_same (op : BOp) (a : Bool) (bs : List Bool) :
    (foldGate op a bs).result = foldOp op a bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => simp [foldGate,foldOp,gate_same,ih]

theorem foldGate_work (op : BOp) (a : Bool) (bs : List Bool) :
    (foldGate op a bs).work = bs.length * (if op = .bxor then 5 else 1) := by
  induction bs generalizing a with
  | nil => simp [foldGate]
  | cons b bs ih =>
    cases op <;> simp [foldGate,gate,ih,Nat.succ_mul] <;> omega

-- Validate and evaluate actual sparse addresses in their original instruction order.
-- Address comparison plus lookup work plus gate bit operations is returned.
def evaluate (input : Word w) (assign : List (Word w × Bool)) :
    List (Word w × Bool) → List (Instr w) → Measured (Option (List Bool))
  | _,[] => ⟨some [],0⟩
  | prev,i::is =>
    let c := cmp i.addr input
    let dup := seek i.addr prev
    if c.ord = .lt ∨ dup.result.isSome then ⟨none,c.pairs+dup.work⟩
    else
      let r := refsEval input assign prev i.refs
      match r.result with
      | none => ⟨none,c.pairs+dup.work+r.work⟩
      | some vs =>
        let g := foldGate i.op i.op.neutral vs
        let t := evaluate input assign (prev++[(i.addr,g.result)]) is
        ⟨t.result.map (fun xs => g.result::xs),c.pairs+dup.work+r.work+g.work+t.work⟩

theorem evaluate_raw (input : Word w) (assign prev : List (Word w × Bool))
    (is : List (Instr w)) (outs : List Bool)
    (h : (evaluate input assign prev is).result = some outs) :
    outs = evalRawGo (envOf assign) input.num
      (prev.map (fun r => r.1.num)) (prev.map Prod.snd) (is.map rawInstr) := by
  induction is generalizing prev outs with
  | nil => simpa [evaluate,evalRawGo] using h.symm
  | cons i is ih =>
    simp only [evaluate] at h
    split at h
    · contradiction
    · cases hr : (refsEval input assign prev i.refs).result with
      | none => simp [hr] at h
      | some vs =>
        simp only [hr] at h
        cases he : (evaluate input assign (prev ++ [(i.addr,(foldGate i.op i.op.neutral vs).result)]) is).result with
        | none => simp [he] at h
        | some xs =>
          simp [he] at h; subst outs
          have hvs := refs_eval_raw input assign prev i.refs vs hr
          have hg : (foldGate i.op i.op.neutral vs).result = evalInputs i.op vs := by
            rw [foldGate_same]; cases vs <;> rfl
          have hh := ih _ xs he
          rw [hg] at hh
          simp only [List.map_append,List.map_cons,List.map_nil] at hh
          rw [hg,hvs] at *
          simpa [rawInstr,evalRawGo,List.map_append] using congrArg
            (List.cons (evalInputs i.op ((i.refs.map Word.num).map
              (lookupRaw (envOf assign) input.num (List.map (fun r => r.1.num) prev) (List.map Prod.snd prev))))) hh

theorem evaluate_length (input : Word w) (assign prev : List (Word w × Bool))
    (is : List (Instr w)) (outs : List Bool)
    (h : (evaluate input assign prev is).result = some outs) : outs.length = is.length := by
  induction is generalizing prev outs with
  | nil => simp [evaluate] at h; simp [← h]
  | cons i is ih =>
    simp only [evaluate] at h; split at h
    · contradiction
    · cases hr : (refsEval input assign prev i.refs).result with
      | none => simp [hr] at h
      | some vs =>
        simp only [hr] at h
        cases he : (evaluate input assign (prev ++ [(i.addr,(foldGate i.op i.op.neutral vs).result)]) is).result with
        | none => simp [he] at h
        | some xs =>
          simp [he] at h; subst outs
          simp [ih _ xs he]

def targetBit (t : Table w) (outs : List Bool) : Option Bool := outs[t.target.num]?

theorem target_present (t : Table w) (outs : List Bool) (valid : t.target.num < t.instrs.length)
    (h : outs.length = t.instrs.length) : ∃ b, targetBit t outs = some b := by
  unfold targetBit
  have hi : t.target.num < outs.length := by omega
  exact ⟨outs[t.target.num],List.getElem?_eq_getElem hi⟩

def certificate (t : Table w) (left right : List (Word w × Bool)) : Measured (Option (Bool × Bool)) :=
  let l := evaluate t.inputs left [] t.instrs
  let r := evaluate t.inputs right [] t.instrs
  ⟨do let ls ← l.result; let rs ← r.result
      let a ← targetBit t ls; let b ← targetBit t rs
      pure (a,b),l.work+r.work⟩

theorem certificate_cost (t : Table w) (left right : List (Word w × Bool)) :
    (certificate t left right).work =
      (evaluate t.inputs left [] t.instrs).work + (evaluate t.inputs right [] t.instrs).work := rfl

theorem certificate_targets (t : Table w) (left right : List (Word w × Bool)) (a b : Bool)
    (h : (certificate t left right).result = some (a,b)) :
    (evalRaw (envOf left) (raw t))[t.target.num]? = some a ∧
    (evalRaw (envOf right) (raw t))[t.target.num]? = some b := by
  cases hl : (evaluate t.inputs left [] t.instrs).result with
  | none => simp [certificate,hl] at h
  | some ls =>
    cases hr : (evaluate t.inputs right [] t.instrs).result with
    | none => simp [certificate,hl,hr] at h
    | some rs =>
      cases ha : targetBit t ls with
      | none => simp [certificate,hl,hr,ha] at h
      | some x =>
        cases hb : targetBit t rs with
        | none => simp [certificate,hl,hr,hb] at h
        | some y =>
          simp [certificate,hl,hr,ha,hb] at h
          obtain ⟨rfl,rfl⟩ := h
          rw [evaluate_raw t.inputs left [] t.instrs ls hl] at ha
          rw [evaluate_raw t.inputs right [] t.instrs rs hr] at hb
          exact ⟨ha,hb⟩

theorem certificate_target_nonconstant (t : Table w) (left right : List (Word w × Bool)) (a b : Bool)
    (h : (certificate t left right).result = some (a,b)) (different : a ≠ b) :
    (evalRaw (envOf left) (raw t))[t.target.num]? ≠
    (evalRaw (envOf right) (raw t))[t.target.num]? := by
  obtain ⟨ha,hb⟩ := certificate_targets t left right a b h
  rw [ha,hb]; simp [different]


theorem primary_reference_ext (inputCount : Nat) (f g : Nat → Bool)
    (is : List RawInstr) (prev : List Nat) (outs : List Bool)
    (h : ∀ x, x < inputCount → (∃ i ∈ is, x ∈ i.inputs) → f x = g x) :
    evalRawGo f inputCount prev outs is = evalRawGo g inputCount prev outs is := by
  induction is generalizing prev outs with
  | nil => rfl
  | cons i is ih =>
    have head : i.inputs.map (lookupRaw f inputCount prev outs) =
        i.inputs.map (lookupRaw g inputCount prev outs) := by
      apply map_eq_of_mem
      intro x hx
      by_cases hp : x < inputCount
      · simp [lookupRaw,hp,h x hp ⟨i,List.mem_cons_self,hx⟩]
      · simp [lookupRaw,hp]
    rw [evalRawGo_cons,evalRawGo_cons,head]
    apply congrArg (List.cons _)
    exact ih _ _ (fun x hx ⟨j,jm,xm⟩ => h x hx ⟨j,List.mem_cons_of_mem _ jm,xm⟩)

theorem changed_primary_witness (t : Table w) (f g : Nat → Bool)
    (diff : (evalRaw f (raw t))[t.target.num]? ≠ (evalRaw g (raw t))[t.target.num]?) :
    ∃ x, x < (raw t).inputCount ∧ (∃ i ∈ (raw t).instrs, x ∈ i.inputs) ∧ f x ≠ g x := by
  classical
  apply Classical.byContradiction
  intro no
  have agree : ∀ x, x < (raw t).inputCount →
      (∃ i ∈ (raw t).instrs, x ∈ i.inputs) → f x = g x := by
    intro x hi ho
    apply Classical.byContradiction
    intro he
    exact no ⟨x,hi,ho,he⟩
  have eq := primary_reference_ext (raw t).inputCount f g (raw t).instrs [] [] agree
  exact diff (congrArg (fun xs : List Bool => xs[t.target.num]?) eq)

-- Explicit target-list inspection, separately charged from evaluator bit pairs.
def targetRead : List Bool → Nat → Measured (Option Bool)
  | [],_ => ⟨none,0⟩
  | b::_,0 => ⟨some b,1⟩
  | _::bs,n+1 => let r := targetRead bs n; ⟨r.result,r.work+1⟩

theorem targetRead_exact (xs : List Bool) (i : Nat) : (targetRead xs i).result = xs[i]? := by
  induction xs generalizing i with
  | nil => simp [targetRead]
  | cons b xs ih => cases i <;> simp [targetRead,ih]

theorem targetRead_work (xs : List Bool) (i : Nat) : (targetRead xs i).work = min (i+1) xs.length := by
  induction xs generalizing i with
  | nil => simp [targetRead]
  | cons b xs ih => cases i <;> simp [targetRead,ih] <;> omega

structure CertificateBill where
  codeBitReads : Nat
  evaluationBitPairsAndGates : Nat
  targetCellReads : Nat

def runParsed (p : Packet (Table w)) (left right : List (Word w × Bool)) :
    Option (Bool × Bool) × CertificateBill :=
  let l := evaluate p.item.inputs left [] p.item.instrs
  let r := evaluate p.item.inputs right [] p.item.instrs
  let lt := (l.result.map (fun xs => targetRead xs p.item.target.num)).getD ⟨none,0⟩
  let rt := (r.result.map (fun xs => targetRead xs p.item.target.num)).getD ⟨none,0⟩
  let result := do let a ← lt.result; let b ← rt.result; pure (a,b)
  (result,⟨p.reads,l.work+r.work,lt.work+rt.work⟩)

theorem parsed_bill_exact (w : Nat) (bs : List Bool) (p : Packet (Table w))
    (left right : List (Word w × Bool)) (h : parse w bs = some p)
    (lo ro : List Bool)
    (hl : (evaluate p.item.inputs left [] p.item.instrs).result = some lo)
    (hr : (evaluate p.item.inputs right [] p.item.instrs).result = some ro) :
    (runParsed p left right).2.codeBitReads = bs.length ∧
    (runParsed p left right).2.evaluationBitPairsAndGates = (certificate p.item left right).work ∧
    (runParsed p left right).2.targetCellReads = 2*(p.item.target.num+1) := by
  have hp := parse_valid w bs p h
  have llen := evaluate_length p.item.inputs left [] p.item.instrs lo hl
  have rlen := evaluate_length p.item.inputs right [] p.item.instrs ro hr
  simp [runParsed,certificate,hl,hr,targetRead_work,hp.2.2.2.2,llen,rlen,
    show p.item.target.num+1 ≤ p.item.instrs.length by omega]
  omega


theorem runParsed_result_exact (p : Packet (Table w))
    (left right : List (Word w × Bool)) :
    (runParsed p left right).1 = (certificate p.item left right).result := by
  cases hl : (evaluate p.item.inputs left [] p.item.instrs).result <;>
    cases hr : (evaluate p.item.inputs right [] p.item.instrs).result <;>
    simp [runParsed,certificate,hl,hr,targetRead_exact,targetBit]

theorem seek_none_exact (x : Word w) (xs : List (Word w × Bool)) :
    (seek x xs).result = none ↔ ∀ p ∈ xs, p.1.num ≠ x.num := by
  induction xs with
  | nil => simp [seek]
  | cons p xs ih =>
    rcases p with ⟨k,b⟩
    by_cases h : x.num = k.num
    · have hc := (cmp_word x k).1.mpr h
      simp [seek,hc,h.symm]
    · have hn : k.num ≠ x.num := Ne.symm h
      have he : (cmp x k).ord ≠ .eq := fun a => h ((cmp_word x k).1.mp a)
      simp [seek,he,hn,ih]

theorem read_ref_legal (input : Word w) (assign prev : List (Word w × Bool))
    (x : Word w) (v : Bool) (h : (consult input assign prev x).result = some v) :
    x.num < input.num ∨ ∃ p ∈ prev, p.1.num = x.num := by
  by_cases hlt : x.num < input.num
  · exact Or.inl hlt
  · apply Or.inr
    have he : (cmp x input).ord ≠ .lt := fun a => hlt ((cmp_word x input).2.1.mp a)
    have hs : (seek x prev).result = some v := by simpa [consult,he] using h
    classical
    apply Classical.byContradiction
    intro no
    have hx : ∀ p ∈ prev, p.1.num ≠ x.num := fun p pm eq => no ⟨p,pm,eq⟩
    rw [(seek_none_exact x prev).mpr hx] at hs
    contradiction

theorem all_refs_legal (input : Word w) (assign prev : List (Word w × Bool))
    (xs : List (Word w)) (vs : List Bool) (h : (refsEval input assign prev xs).result = some vs) :
    ∀ x ∈ xs, x.num < input.num ∨ ∃ p ∈ prev, p.1.num = x.num := by
  induction xs generalizing vs with
  | nil => simp
  | cons x xs ih =>
    cases hq : (consult input assign prev x).result with
    | none => simp [refsEval,hq] at h
    | some b =>
      cases hr : (refsEval input assign prev xs).result with
      | none => simp [refsEval,hq,hr] at h
      | some bs =>
        intro y ym
        rcases List.mem_cons.mp ym with eq | mem
        · subst y; exact read_ref_legal input assign prev x b hq
        · exact ih bs hr y mem

theorem head_address_legal (input : Word w) (assign prev : List (Word w × Bool))
    (i : Instr w) (is : List (Instr w)) (outs : List Bool)
    (h : (evaluate input assign prev (i::is)).result = some outs) :
    input.num ≤ i.addr.num ∧ (∀ p ∈ prev, p.1.num ≠ i.addr.num) ∧
    (∀ x ∈ i.refs, x.num < input.num ∨ ∃ p ∈ prev, p.1.num = x.num) := by
  simp only [evaluate] at h
  split at h
  · contradiction
  · rename_i hh
    have a : (cmp i.addr input).ord ≠ .lt := fun hl => hh (Or.inl hl)
    have b : (seek i.addr prev).result = none := by
      cases he : (seek i.addr prev).result with
      | none => rfl
      | some v => exact False.elim (hh (Or.inr (by simp [he])))
    cases hr : (refsEval input assign prev i.refs).result with
    | none => simp [hr] at h
    | some vs =>
      exact ⟨by have n : ¬ i.addr.num < input.num := fun h => a ((cmp_word i.addr input).2.1.mpr h); omega,
        (seek_none_exact i.addr prev).mp b,all_refs_legal input assign prev i.refs vs hr⟩

end Route4Binary255
