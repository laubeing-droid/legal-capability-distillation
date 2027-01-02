import Std

namespace TotalDispatch

/-! ## 基础小工具 -/

theorem decideT {p : Prop} [d : Decidable p] (h : decide p = true) : p := of_decide_eq_true h

theorem decide_true {p : Prop} [d : Decidable p] (h : p) : decide p = true := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

theorem decide_lt_true {v s : Nat} (h : v < s) : decide (v < s) = true := decide_true h

theorem beq_true_of_eq : ∀ n m : Nat, n = m → (n == m) = true := by
  intro n m h
  rw [Nat.beq_eq_true_eq]
  exact h

theorem eq_of_beqT : ∀ n m : Nat, (n == m) = true → n = m := by
  intro n m h
  rwa [Nat.beq_eq_true_eq] at h

theorem beq_false_of_ne : ∀ n m : Nat, n ≠ m → (n == m) = false := by
  intro n m hne
  cases hh : n == m with
  | false => rfl
  | true => exact absurd (eq_of_beqT n m hh) hne

theorem bool_false_of_not {b : Bool} (h : ¬(b = true)) : b = false := by
  cases h' : b with
  | true => exact absurd h' h
  | false => rfl

def b2n : Bool → Nat
  | true => 1
  | false => 0

theorem b2n_true : b2n true = 1 := rfl

theorem b2n_false : b2n false = 0 := rfl

/-! ## 模型：字段值域、分派行、规约 -/

abbrev Cell := Option (List Nat)

structure Row where
  cells : List Cell
  action : Nat

structure Spec where
  sizes : List Nat
  rows : List Row

def inListV (v : Nat) : List Nat → Bool
  | [] => false
  | w :: ws => v == w || inListV v ws

def cellMatches (c : Cell) (v : Nat) : Bool :=
  match c with
  | none => true
  | some ws => inListV v ws

def rowMatchesAux : List Cell → List Nat → Bool
  | [], [] => true
  | c :: cs, v :: vs => cellMatches c v && rowMatchesAux cs vs
  | _, _ => false

def rowMatches (r : Row) (t : List Nat) : Bool := rowMatchesAux r.cells t

def rowCount : List Row → List Nat → Nat
  | [], _ => 0
  | r :: rs, t => b2n (rowMatches r t) + rowCount rs t

theorem rowCount_nil (t : List Nat) : rowCount [] t = 0 := rfl

theorem rowCount_cons (r : Row) (rs : List Row) (t : List Nat) :
    rowCount (r :: rs) t = b2n (rowMatches r t) + rowCount rs t := rfl

/-! ## 混合进制：值域、合法元组、编码、表空间 -/

def inRange : List Nat → List Nat → Bool
  | [], [] => true
  | s :: ss, v :: vs => decide (v < s) && inRange ss vs
  | _, _ => false

theorem inRange_nil_nil : inRange [] [] = true := rfl

theorem inRange_nil_cons (v : Nat) (vs : List Nat) : inRange [] (v :: vs) = false := rfl

theorem inRange_cons_nil (s : Nat) (ss : List Nat) : inRange (s :: ss) [] = false := rfl

theorem inRange_cons (s : Nat) (ss : List Nat) (v : Nat) (vs : List Nat) :
    inRange (s :: ss) (v :: vs) = (decide (v < s) && inRange ss vs) := rfl

def encode : List Nat → List Nat → Nat
  | [], [] => 0
  | s :: ss, v :: vs => v + s * encode ss vs
  | _, _ => 0

theorem encode_nil_nil : encode [] [] = 0 := rfl

theorem encode_nil_cons (v : Nat) (vs : List Nat) : encode [] (v :: vs) = 0 := rfl

theorem encode_cons_nil (s : Nat) (ss : List Nat) : encode (s :: ss) [] = 0 := rfl

theorem encode_cons (s : Nat) (ss : List Nat) (v : Nat) (vs : List Nat) :
    encode (s :: ss) (v :: vs) = v + s * encode ss vs := rfl

def spaceSize : List Nat → Nat
  | [] => 1
  | s :: ss => s * spaceSize ss

theorem spaceSize_nil : spaceSize [] = 1 := rfl

theorem spaceSize_cons (s : Nat) (ss : List Nat) : spaceSize (s :: ss) = s * spaceSize ss := rfl

def allTuples : List Nat → List (List Nat)
  | [] => [[]]
  | s :: ss => (allTuples ss).flatMap (fun t => (List.range s).map (fun v => v :: t))

theorem allTuples_nil : allTuples [] = [[]] := rfl

theorem allTuples_cons (s : Nat) (ss : List Nat) :
    allTuples (s :: ss) = (allTuples ss).flatMap (fun t => (List.range s).map (fun v => v :: t)) := rfl

theorem inRange_mem_allTuples : ∀ (s t : List Nat), inRange s t = true → t ∈ allTuples s := by
  intro s
  induction s with
  | nil =>
    intro t h
    cases t with
    | nil => rw [allTuples_nil, List.mem_cons]; exact Or.inl rfl
    | cons v vs => rw [inRange_nil_cons] at h; exact Bool.noConfusion h
  | cons s ss ih =>
    intro t h
    cases t with
    | nil => rw [inRange_cons_nil] at h; exact Bool.noConfusion h
    | cons v vs =>
      rw [inRange_cons, Bool.and_eq_true] at h
      rw [allTuples_cons]
      rw [List.mem_flatMap]
      refine ⟨vs, ih vs h.2, ?_⟩
      rw [List.mem_map]
      refine ⟨v, List.mem_range.mpr (decideT h.1), rfl⟩

theorem allTuples_mem_legal (s : List Nat) : ∀ t, t ∈ allTuples s → inRange s t = true := by
  induction s with
  | nil =>
    intro t hmem
    rw [allTuples_nil, List.mem_cons] at hmem
    cases hmem with
    | inl heq => rw [heq]; exact inRange_nil_nil
    | inr h' => cases h'
  | cons s ss ih =>
    intro t hmem
    rw [allTuples_cons, List.mem_flatMap] at hmem
    cases hmem with
    | intro u hu =>
      cases hu with
      | intro hu1 hu2 =>
        rw [List.mem_map] at hu2
        cases hu2 with
        | intro v hv =>
          cases hv with
          | intro hvr hveq =>
            have hvlt : v < s := List.mem_range.mp hvr
            have hveq' : v :: u = t := hveq
            rw [← hveq', inRange_cons, decide_lt_true hvlt, Bool.true_and, ih u hu1]

theorem encode_lt_space : ∀ (sizes t : List Nat), inRange sizes t = true →
    encode sizes t < spaceSize sizes := by
  intro sizes
  induction sizes with
  | nil =>
    intro t h
    cases t with
    | nil => exact Nat.lt_succ_self 0
    | cons v vs => rw [inRange_nil_cons] at h; exact Bool.noConfusion h
  | cons s ss ih =>
    intro t h
    cases t with
    | nil => rw [inRange_cons_nil] at h; exact Bool.noConfusion h
    | cons v vs =>
      rw [inRange_cons, Bool.and_eq_true] at h
      have hvlt : v < s := decideT h.1
      have hE := ih vs h.2
      rw [encode_cons, spaceSize_cons]
      have h1 : s * (encode ss vs + 1) ≤ s * spaceSize ss :=
        Nat.mul_le_mul_left s (by omega)
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega

theorem encode_inj : ∀ (sizes t t' : List Nat), inRange sizes t = true → inRange sizes t' = true →
    encode sizes t = encode sizes t' → t = t' := by
  intro sizes
  induction sizes with
  | nil =>
    intro t t' hl hl' _
    cases t with
    | nil =>
      cases t' with
      | nil => rfl
      | cons v' vs' => rw [inRange_nil_cons] at hl'; exact Bool.noConfusion hl'
    | cons v vs => rw [inRange_nil_cons] at hl; exact Bool.noConfusion hl
  | cons s ss ih =>
    intro t t' hl hl' henc
    cases t with
    | nil => rw [inRange_cons_nil] at hl; exact Bool.noConfusion hl
    | cons v vs =>
      cases t' with
      | nil => rw [inRange_cons_nil] at hl'; exact Bool.noConfusion hl'
      | cons v' vs' =>
        rw [inRange_cons, Bool.and_eq_true] at hl hl'
        rw [encode_cons, encode_cons] at henc
        have hvlt : v < s := decideT hl.1
        have hvlt' : v' < s := decideT hl'.1
        have hveq : v = v' := by
          have hm : (v + s * encode ss vs) % s = (v' + s * encode ss vs') % s := by rw [henc]
          rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at hm
          rw [Nat.mod_eq_of_lt hvlt, Nat.mod_eq_of_lt hvlt'] at hm
          exact hm
        rw [hveq] at henc
        have hE : encode ss vs = encode ss vs' := by
          apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < s)
          omega
        have hveq2 : vs = vs' := ih vs vs' hl.2 hl'.2 hE
        rw [hveq, hveq2]

/-! ## 逐行检查：命中动作列表、首中扫描、末中覆盖 -/

def orElseOpt (fallback : Option Nat) : Option Nat → Option Nat
  | some a => some a
  | none => fallback

theorem orElseOpt_some (fallback : Option Nat) (a : Nat) :
    orElseOpt fallback (some a) = some a := rfl

theorem orElseOpt_none (fallback : Option Nat) : orElseOpt fallback none = fallback := rfl

def lastMatch : List Row → List Nat → Option Nat
  | [], _ => none
  | r :: rs, t => orElseOpt (if rowMatches r t then some r.action else none) (lastMatch rs t)

theorem lastMatch_nil (t : List Nat) : lastMatch [] t = none := rfl

theorem lastMatch_cons (r : Row) (rs : List Row) (t : List Nat) :
    lastMatch (r :: rs) t =
      orElseOpt (if rowMatches r t then some r.action else none) (lastMatch rs t) := rfl

def rowScan : List Row → List Nat → Option Nat
  | [], _ => none
  | r :: rs, t => if rowMatches r t then some r.action else rowScan rs t

theorem rowScan_nil (t : List Nat) : rowScan [] t = none := rfl

theorem rowScan_cons (r : Row) (rs : List Row) (t : List Nat) :
    rowScan (r :: rs) t = if rowMatches r t then some r.action else rowScan rs t := rfl

def hitActions : List Row → List Nat → List Nat
  | [], _ => []
  | r :: rs, t => if rowMatches r t then r.action :: hitActions rs t else hitActions rs t

theorem hitActions_nil (t : List Nat) : hitActions [] t = [] := rfl

theorem hitActions_cons (r : Row) (rs : List Row) (t : List Nat) :
    hitActions (r :: rs) t =
      if rowMatches r t then r.action :: hitActions rs t else hitActions rs t := rfl

/-! ## 通配命中探测 hitAt -/

def hitAt (r : Row) (sizes : List Nat) (i : Nat) : List (List Nat) → Bool
  | [] => false
  | t :: ts => (rowMatches r t && (encode sizes t == i)) || hitAt r sizes i ts

theorem hitAt_nil (r : Row) (sizes : List Nat) (i : Nat) : hitAt r sizes i [] = false := rfl

theorem hitAt_cons (r : Row) (sizes : List Nat) (i : Nat) (t : List Nat) (ts : List (List Nat)) :
    hitAt r sizes i (t :: ts) =
      ((rowMatches r t && (encode sizes t == i)) || hitAt r sizes i ts) := rfl

theorem noHit_of_all : ∀ (r : Row) (sizes : List Nat) (i : Nat) (ts : List (List Nat)),
    (∀ t', t' ∈ ts → rowMatches r t' = false ∨ encode sizes t' ≠ i) →
    hitAt r sizes i ts = false := by
  intro r sizes i ts
  induction ts with
  | nil => intro _; exact hitAt_nil r sizes i
  | cons t₀ ts' ih =>
    intro hall
    rw [hitAt_cons]
    cases h0 : rowMatches r t₀ with
    | false =>
      rw [Bool.false_and, Bool.false_or]
      exact ih (fun t' hm => hall t' (List.mem_cons_of_mem t₀ hm))
    | true =>
      have hne : encode sizes t₀ ≠ i := by
        cases hall t₀ List.mem_cons_self with
        | inl hcontra => rw [h0] at hcontra; exact Bool.noConfusion hcontra
        | inr hne => exact hne
      rw [beq_false_of_ne (encode sizes t₀) i hne, Bool.and_false, Bool.false_or]
      exact ih (fun t' hm => hall t' (List.mem_cons_of_mem t₀ hm))

theorem hitAt_true_of_mem : ∀ (r : Row) (sizes : List Nat) (ts : List (List Nat)) (t : List Nat),
    t ∈ ts → rowMatches r t = true → hitAt r sizes (encode sizes t) ts = true := by
  intro r sizes ts
  induction ts with
  | nil => intro t hmem _; cases hmem
  | cons t₀ ts' ih =>
    intro t hmem hrm
    rw [hitAt_cons]
    rw [List.mem_cons] at hmem
    cases hmem with
    | inl heq =>
      rw [heq] at hrm ⊢
      rw [hrm, beq_true_of_eq (encode sizes t₀) (encode sizes t₀) rfl, Bool.true_and, Bool.true_or]
    | inr hm' =>
      cases h0 : (rowMatches r t₀ && (encode sizes t₀ == encode sizes t)) with
      | true => rw [Bool.true_or]
      | false =>
        rw [Bool.false_or]
        exact ih t hm' hrm

theorem hitAt_eq_rowMatches (r : Row) (sizes : List Nat) (ts : List (List Nat)) (t : List Nat)
    (hlegal : ∀ t', t' ∈ ts → inRange sizes t' = true) (hmem : t ∈ ts) :
    hitAt r sizes (encode sizes t) ts = rowMatches r t := by
  cases hr : rowMatches r t with
  | true => exact hitAt_true_of_mem r sizes ts t hmem hr
  | false =>
    apply noHit_of_all r sizes (encode sizes t) ts
    intro t' hm'
    have hleg' : inRange sizes t' = true := hlegal t' hm'
    have hlegt : inRange sizes t = true := hlegal t hmem
    by_cases heq : encode sizes t' = encode sizes t
    · left
      rw [encode_inj sizes t' t hleg' hlegt heq]
      exact hr
    · right
      exact heq

/-! ## 直接寻址表：单元格写、数组读、建表 -/

def setAt : Nat → Option Nat → List (Option Nat) → List (Option Nat)
  | _, _, [] => []
  | 0, x, _ :: rest => x :: rest
  | i + 1, x, y :: rest => y :: setAt i x rest

theorem setAt_nil (i : Nat) (v : Option Nat) : setAt i v [] = [] := by cases i <;> rfl

theorem setAt_zero (v : Option Nat) (y : Option Nat) (rest : List (Option Nat)) :
    setAt 0 v (y :: rest) = v :: rest := rfl

theorem setAt_succ (i : Nat) (v : Option Nat) (y : Option Nat) (rest : List (Option Nat)) :
    setAt (i + 1) v (y :: rest) = y :: setAt i v rest := rfl

theorem setAt_length : ∀ (l : List (Option Nat)) (i : Nat) (v : Option Nat),
    (setAt i v l).length = l.length := by
  intro l
  induction l with
  | nil => intro i v; rw [setAt_nil]
  | cons y rest ih =>
    intro i v
    cases i with
    | zero => rfl
    | succ i' => rw [setAt_succ, List.length_cons, List.length_cons, ih]

def atIdx : Nat → List (Option Nat) → Option Nat
  | _, [] => none
  | 0, x :: _ => x
  | i + 1, _ :: rest => atIdx i rest

theorem atIdx_nil (i : Nat) : atIdx i [] = none := by cases i <;> rfl

theorem atIdx_zero (x : Option Nat) (rest : List (Option Nat)) :
    atIdx 0 (x :: rest) = x := rfl

theorem atIdx_succ (i : Nat) (x : Option Nat) (rest : List (Option Nat)) :
    atIdx (i + 1) (x :: rest) = atIdx i rest := rfl

theorem atIdx_setAt_self : ∀ (l : List (Option Nat)) (i : Nat) (v : Option Nat), i < l.length →
    atIdx i (setAt i v l) = v := by
  intro l
  induction l with
  | nil => intro i v h; simp at h
  | cons y rest ih =>
    intro i v h
    cases i with
    | zero => rfl
    | succ i' =>
      show atIdx i' (setAt i' v rest) = v
      exact ih i' v (by simp only [List.length_cons] at h; omega)

theorem atIdx_setAt_ne : ∀ (l : List (Option Nat)) (i j : Nat) (v : Option Nat), i ≠ j →
    atIdx j (setAt i v l) = atIdx j l := by
  intro l
  induction l with
  | nil => intro i j v _; rw [setAt_nil]
  | cons y rest ih =>
    intro i j v hne
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' => rfl
    | succ i' =>
      cases j with
      | zero => rfl
      | succ j' =>
        show atIdx j' (setAt i' v rest) = atIdx j' rest
        exact ih i' j' v (by omega)

def mkNone : Nat → List (Option Nat)
  | 0 => []
  | n + 1 => none :: mkNone n

theorem mkNone_zero : mkNone 0 = [] := rfl

theorem mkNone_succ (n : Nat) : mkNone (n + 1) = none :: mkNone n := rfl

theorem mkNone_length : ∀ n : Nat, (mkNone n).length = n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [mkNone_succ, List.length_cons, ih]

theorem atIdx_mkNone : ∀ (n i : Nat), atIdx i (mkNone n) = none := by
  intro n
  induction n with
  | zero => intro i; exact atIdx_nil i
  | succ n ih =>
    intro i
    cases i with
    | zero => rfl
    | succ i' => show atIdx i' (mkNone n) = none; exact ih i'

/-! ## 建表循环 -/

def writeIf (sizes : List Nat) (r : Row) (t : List Nat) (tbl : List (Option Nat)) :
    List (Option Nat) :=
  if rowMatches r t then setAt (encode sizes t) (some r.action) tbl else tbl

def fillTuples (sizes : List Nat) (r : Row) :
    List (List Nat) → List (Option Nat) → List (Option Nat)
  | [], tbl => tbl
  | t :: ts, tbl => fillTuples sizes r ts (writeIf sizes r t tbl)

theorem fillTuples_nil (sizes : List Nat) (r : Row) (tbl : List (Option Nat)) :
    fillTuples sizes r [] tbl = tbl := rfl

theorem fillTuples_cons (sizes : List Nat) (r : Row) (t : List Nat) (ts : List (List Nat))
    (tbl : List (Option Nat)) :
    fillTuples sizes r (t :: ts) tbl = fillTuples sizes r ts (writeIf sizes r t tbl) := rfl

theorem fillTuples_length : ∀ (sizes : List Nat) (r : Row) (ts : List (List Nat))
    (tbl : List (Option Nat)), (fillTuples sizes r ts tbl).length = tbl.length := by
  intro sizes r ts
  induction ts with
  | nil => intro tbl; rfl
  | cons t₀ ts' ih =>
    intro tbl
    rw [fillTuples_cons]
    by_cases hrb : rowMatches r t₀ = true
    · simp only [writeIf, if_pos hrb]
      rw [ih, setAt_length]
    · simp only [writeIf, if_neg hrb]
      exact ih tbl

theorem fillTuples_get : ∀ (r : Row) (sizes : List Nat) (ts : List (List Nat))
    (tbl : List (Option Nat)) (i : Nat), i < tbl.length →
    atIdx i (fillTuples sizes r ts tbl) =
      if hitAt r sizes i ts then some r.action else atIdx i tbl := by
  intro r sizes ts
  induction ts with
  | nil => intro tbl i _; rfl
  | cons t₀ ts' ih =>
    intro tbl i hlt
    rw [fillTuples_cons, hitAt_cons]
    by_cases hrb : rowMatches r t₀ = true
    · simp only [writeIf, hrb, if_true]
      rw [ih (setAt (encode sizes t₀) (some r.action) tbl) i
        (by rw [setAt_length]; exact hlt)]
      by_cases heq : encode sizes t₀ = i
      · rw [beq_true_of_eq (encode sizes t₀) i heq, Bool.true_and, Bool.true_or]
        cases hh : hitAt r sizes i ts' with
        | true => rfl
        | false =>
          rw [heq]
          exact atIdx_setAt_self tbl i (some r.action) hlt
      · rw [beq_false_of_ne (encode sizes t₀) i heq, Bool.and_false, Bool.false_or]
        cases hh : hitAt r sizes i ts' with
        | true => rfl
        | false => exact atIdx_setAt_ne tbl (encode sizes t₀) i (some r.action) heq
    · have hrbn : rowMatches r t₀ = false := bool_false_of_not hrb
      simp only [writeIf, hrbn, Bool.false_eq_true, if_false, Bool.false_and, Bool.false_or]
      rw [ih tbl i hlt]

def fillRows (sizes : List Nat) :
    List Row → List (List Nat) → List (Option Nat) → List (Option Nat)
  | [], _, tbl => tbl
  | r :: rs, ts, tbl => fillRows sizes rs ts (fillTuples sizes r ts tbl)

theorem fillRows_nil (sizes : List Nat) (ts : List (List Nat)) (tbl : List (Option Nat)) :
    fillRows sizes [] ts tbl = tbl := rfl

theorem fillRows_cons (sizes : List Nat) (r : Row) (rs : List Row) (ts : List (List Nat))
    (tbl : List (Option Nat)) :
    fillRows sizes (r :: rs) ts tbl = fillRows sizes rs ts (fillTuples sizes r ts tbl) := rfl

theorem fillRows_length : ∀ (sizes : List Nat) (rows : List Row) (ts : List (List Nat))
    (tbl : List (Option Nat)), (fillRows sizes rows ts tbl).length = tbl.length := by
  intro sizes rows
  induction rows with
  | nil => intro ts tbl; rfl
  | cons r rs ih =>
    intro ts tbl
    show (fillRows sizes rs ts (fillTuples sizes r ts tbl)).length = tbl.length
    rw [ih, fillTuples_length]

/-! ## 建表不变量：槽位值 = 最末命中行动作，否则回落原表 -/

theorem fillRows_inv : ∀ (sizes : List Nat) (rows : List Row) (ts : List (List Nat))
    (tbl : List (Option Nat)),
    (∀ t', t' ∈ ts → inRange sizes t' = true) → ∀ t, t ∈ ts → encode sizes t < tbl.length →
    atIdx (encode sizes t) (fillRows sizes rows ts tbl) =
      orElseOpt (atIdx (encode sizes t) tbl) (lastMatch rows t) := by
  intro sizes rows
  induction rows with
  | nil =>
    intro ts tbl _ t _ _
    rw [fillRows_nil, lastMatch_nil, orElseOpt_none]
  | cons r rs ih =>
    intro ts tbl hlegal t hmem hlt
    rw [fillRows_cons, lastMatch_cons]
    rw [ih ts (fillTuples sizes r ts tbl) hlegal t hmem
      (by rw [fillTuples_length]; exact hlt)]
    rw [fillTuples_get r sizes ts tbl (encode sizes t) hlt]
    rw [hitAt_eq_rowMatches r sizes ts t hlegal hmem]
    cases hlm : lastMatch rs t with
    | some a => simp only [orElseOpt_some]
    | none =>
      simp only [orElseOpt_none]
      cases hr : rowMatches r t with
      | true =>
        show some r.action = orElseOpt (atIdx (encode sizes t) tbl) (some r.action)
        rw [orElseOpt_some]
      | false =>
        show atIdx (encode sizes t) tbl = orElseOpt (atIdx (encode sizes t) tbl) none
        rw [orElseOpt_none]

def buildTable (sp : Spec) : List (Option Nat) :=
  fillRows sp.sizes sp.rows (allTuples sp.sizes) (mkNone (spaceSize sp.sizes))

theorem buildTable_length (sp : Spec) : (buildTable sp).length = spaceSize sp.sizes := by
  show (fillRows sp.sizes sp.rows (allTuples sp.sizes)
    (mkNone (spaceSize sp.sizes))).length = spaceSize sp.sizes
  rw [fillRows_length, mkNone_length]

/-! ## 数组读取成本 -/

def atIdxCost : Nat → List (Option Nat) → Nat
  | _, [] => 1
  | 0, _ :: _ => 1
  | i + 1, _ :: rest => 1 + atIdxCost i rest

theorem atIdxCost_exact : ∀ (l : List (Option Nat)) (i : Nat), i < l.length →
    atIdxCost i l = i + 1 := by
  intro l
  induction l with
  | nil => intro i h; simp at h
  | cons y rest ih =>
    intro i h
    cases i with
    | zero => rfl
    | succ i' =>
      show 1 + atIdxCost i' rest = i' + 1 + 1
      rw [ih i' (by simp only [List.length_cons] at h; omega)]
      omega

/-! ## 覆盖检查：空缺与重叠探测 -/

def hitFrom : List Row → List Nat → Nat → Option Nat
  | [], _, _ => none
  | r :: rs, t, i => if rowMatches r t then some i else hitFrom rs t (i + 1)

theorem hitFrom_cons (r : Row) (rs : List Row) (t : List Nat) (i : Nat) :
    hitFrom (r :: rs) t i = if rowMatches r t then some i else hitFrom rs t (i + 1) := rfl

def twoHitFrom : List Row → List Nat → Nat → Option (Nat × Nat)
  | [], _, _ => none
  | r :: rs, t, i =>
    if rowMatches r t then
      match hitFrom rs t (i + 1) with
      | some j => some (i, j)
      | none => twoHitFrom rs t (i + 1)
    else twoHitFrom rs t (i + 1)

theorem twoHitFrom_cons (r : Row) (rs : List Row) (t : List Nat) (i : Nat) :
    twoHitFrom (r :: rs) t i =
      if rowMatches r t then
        match hitFrom rs t (i + 1) with
        | some j => some (i, j)
        | none => twoHitFrom rs t (i + 1)
      else twoHitFrom rs t (i + 1) := rfl

theorem hitFrom_none_zero : ∀ (rows : List Row) (t : List Nat) (i : Nat),
    hitFrom rows t i = none → rowCount rows t = 0 := by
  intro rows
  induction rows with
  | nil => intro t i _; rfl
  | cons r rs ih =>
    intro t i h
    rw [hitFrom_cons] at h
    by_cases hr : rowMatches r t = true
    · rw [if_pos hr] at h; cases h
    · rw [if_neg hr] at h
      have hz := ih t (i + 1) h
      rw [rowCount_cons, bool_false_of_not hr, b2n_false]
      omega

theorem hitFrom_ge : ∀ (rows : List Row) (t : List Nat) (i j : Nat),
    hitFrom rows t i = some j → i ≤ j := by
  intro rows
  induction rows with
  | nil => intro t i j h; simp [hitFrom] at h
  | cons r rs ih =>
    intro t i j h
    rw [hitFrom_cons] at h
    by_cases hr : rowMatches r t = true
    · rw [if_pos hr] at h
      exact Nat.le_of_eq (Option.some.inj h)
    · rw [if_neg hr] at h
      exact Nat.le_of_succ_le (ih t (i + 1) j h)

theorem hitFrom_some_count : ∀ (rows : List Row) (t : List Nat) (i j : Nat),
    hitFrom rows t i = some j → 1 ≤ rowCount rows t := by
  intro rows
  induction rows with
  | nil => intro t i j h; simp [hitFrom] at h
  | cons r rs ih =>
    intro t i j h
    rw [hitFrom_cons] at h
    by_cases hr : rowMatches r t = true
    · rw [if_pos hr] at h
      rw [rowCount_cons, hr, b2n_true]
      omega
    · rw [if_neg hr] at h
      have h1 := ih t (i + 1) j h
      rw [rowCount_cons, bool_false_of_not hr, b2n_false]
      omega

theorem twoHitFrom_le : ∀ (rows : List Row) (t : List Nat) (i : Nat),
    twoHitFrom rows t i = none → rowCount rows t ≤ 1 := by
  intro rows
  induction rows with
  | nil => intro t i _; exact Nat.zero_le _
  | cons r rs ih =>
    intro t i h
    rw [twoHitFrom_cons] at h
    by_cases hr : rowMatches r t = true
    · rw [if_pos hr] at h
      cases hh : hitFrom rs t (i + 1) with
      | some j => rw [hh] at h; simp at h
      | none =>
        rw [hh] at h
        have hz := hitFrom_none_zero rs t (i + 1) hh
        rw [rowCount_cons, hr, b2n_true]
        omega
    · rw [if_neg hr] at h
      have h1 := ih t (i + 1) h
      rw [rowCount_cons, bool_false_of_not hr, b2n_false]
      omega

theorem twoHitFrom_ge : ∀ (rows : List Row) (t : List Nat) (i : Nat) (p : Nat × Nat),
    twoHitFrom rows t i = some p → 2 ≤ rowCount rows t := by
  intro rows
  induction rows with
  | nil => intro t i p h; simp [twoHitFrom] at h
  | cons r rs ih =>
    intro t i p h
    rw [twoHitFrom_cons] at h
    by_cases hr : rowMatches r t = true
    · rw [if_pos hr] at h
      cases hh : hitFrom rs t (i + 1) with
      | some j =>
        rw [hh] at h
        have hc := hitFrom_some_count rs t (i + 1) j hh
        rw [rowCount_cons, hr, b2n_true]
        omega
      | none =>
        rw [hh] at h
        have hc := ih t (i + 1) p h
        rw [rowCount_cons, hr, b2n_true]
        omega
    · rw [if_neg hr] at h
      have hc := ih t (i + 1) p h
      rw [rowCount_cons, bool_false_of_not hr, b2n_false]
      omega

theorem twoHitFrom_distinct : ∀ (rows : List Row) (t : List Nat) (i i₁ j₁ : Nat),
    twoHitFrom rows t i = some (i₁, j₁) → i₁ ≠ j₁ := by
  intro rows
  induction rows with
  | nil => intro t i i₁ j₁ h; simp [twoHitFrom] at h
  | cons r rs ih =>
    intro t i i₁ j₁ h
    rw [twoHitFrom_cons] at h
    by_cases hr : rowMatches r t = true
    · rw [if_pos hr] at h
      cases hh : hitFrom rs t (i + 1) with
      | some j =>
        rw [hh] at h
        have hinj := Option.some.inj h
        rw [Prod.mk.injEq] at hinj
        have hge := hitFrom_ge rs t (i + 1) j hh
        intro heq
        rw [← hinj.1, ← hinj.2] at heq
        omega
      | none =>
        rw [hh] at h
        exact ih t (i + 1) i₁ j₁ h
    · rw [if_neg hr] at h
      exact ih t (i + 1) i₁ j₁ h

def findMiss (rows : List Row) : List (List Nat) → Option (List Nat)
  | [] => none
  | t :: rest => if rowCount rows t = 0 then some t else findMiss rows rest

theorem findMiss_cons (rows : List Row) (t : List Nat) (rest : List (List Nat)) :
    findMiss rows (t :: rest) =
      if rowCount rows t = 0 then some t else findMiss rows rest := rfl

def findOver (rows : List Row) : List (List Nat) → Option (List Nat × Nat × Nat)
  | [] => none
  | t :: rest =>
    match twoHitFrom rows t 0 with
    | some p => some (t, p.1, p.2)
    | none => findOver rows rest

theorem findOver_cons (rows : List Row) (t : List Nat) (rest : List (List Nat)) :
    findOver rows (t :: rest) =
      match twoHitFrom rows t 0 with
      | some p => some (t, p.1, p.2)
      | none => findOver rows rest := rfl

theorem findMiss_none_all : ∀ (rows : List Row) (ts : List (List Nat)),
    findMiss rows ts = none → ∀ t, t ∈ ts → rowCount rows t ≠ 0 := by
  intro rows ts
  induction ts with
  | nil => intro _ t hmem; cases hmem
  | cons t₀ ts' ih =>
    intro hnone t hmem
    rw [findMiss_cons] at hnone
    rw [List.mem_cons] at hmem
    by_cases hz : rowCount rows t₀ = 0
    · rw [if_pos hz] at hnone; cases hnone
    · rw [if_neg hz] at hnone
      cases hmem with
      | inl heq => rw [heq]; exact hz
      | inr hm' => exact ih hnone t hm'

theorem findMiss_some : ∀ (rows : List Row) (ts : List (List Nat)) (t : List Nat),
    findMiss rows ts = some t → rowCount rows t = 0 ∧ t ∈ ts := by
  intro rows ts
  induction ts with
  | nil => intro t h; simp [findMiss] at h
  | cons t₀ ts' ih =>
    intro t h
    rw [findMiss_cons] at h
    by_cases hz : rowCount rows t₀ = 0
    · rw [if_pos hz] at h
      have hinj := Option.some.inj h
      rw [hinj] at hz ⊢
      exact ⟨hz, List.mem_cons_self⟩
    · rw [if_neg hz] at h
      exact ⟨(ih t h).1, List.mem_cons_of_mem _ (ih t h).2⟩

theorem findOver_none_all : ∀ (rows : List Row) (ts : List (List Nat)),
    findOver rows ts = none → ∀ t, t ∈ ts → rowCount rows t ≤ 1 := by
  intro rows ts
  induction ts with
  | nil => intro _ t hmem; cases hmem
  | cons t₀ ts' ih =>
    intro hnone t hmem
    rw [findOver_cons] at hnone
    rw [List.mem_cons] at hmem
    cases hth : twoHitFrom rows t₀ 0 with
    | some p => rw [hth] at hnone; simp at hnone
    | none =>
      rw [hth] at hnone
      cases hmem with
      | inl heq => rw [heq]; exact twoHitFrom_le rows t₀ 0 hth
      | inr hm' => exact ih hnone t hm'

theorem findOver_some : ∀ (rows : List Row) (ts : List (List Nat)) (p : List Nat × Nat × Nat),
    findOver rows ts = some p → p.1 ∈ ts ∧ twoHitFrom rows p.1 0 = some (p.2.1, p.2.2) := by
  intro rows ts
  induction ts with
  | nil => intro p h; simp [findOver] at h
  | cons t₀ ts' ih =>
    intro p h
    rw [findOver_cons] at h
    cases hth : twoHitFrom rows t₀ 0 with
    | some q =>
      rw [hth] at h
      cases p with
      | mk t p2 =>
        cases p2 with
        | mk i' j' =>
          have hinj := Option.some.inj h
          simp only [Prod.mk.injEq] at hinj
          refine ⟨?_, ?_⟩
          · rw [← hinj.1]; exact List.mem_cons_self
          · rw [← hinj.1, hth, ← hinj.2.1, ← hinj.2.2]
    | none =>
      rw [hth] at h
      exact ⟨List.mem_cons_of_mem _ (ih p h).1, (ih p h).2⟩

/-! ## 检查裁决与证人定理 -/

inductive Verdict where
  | ok
  | missing (t : List Nat)
  | overlap (t : List Nat) (i : Nat) (j : Nat)

def check (sp : Spec) : Verdict :=
  match findMiss sp.rows (allTuples sp.sizes) with
  | some t => Verdict.missing t
  | none =>
    match findOver sp.rows (allTuples sp.sizes) with
    | some p => Verdict.overlap p.1 p.2.1 p.2.2
    | none => Verdict.ok

theorem check_ok_exact_one (sp : Spec) (hok : check sp = Verdict.ok) :
    ∀ t, inRange sp.sizes t = true → rowCount sp.rows t = 1 := by
  intro t hleg
  have hmem : t ∈ allTuples sp.sizes := inRange_mem_allTuples sp.sizes t hleg
  unfold check at hok
  cases hm : findMiss sp.rows (allTuples sp.sizes) with
  | some t' => rw [hm] at hok; exact Verdict.noConfusion hok
  | none =>
    rw [hm] at hok
    cases ho : findOver sp.rows (allTuples sp.sizes) with
    | some p => rw [ho] at hok; exact Verdict.noConfusion hok
    | none =>
      rw [ho] at hok
      have hz := findMiss_none_all sp.rows (allTuples sp.sizes) hm t hmem
      have h1 := findOver_none_all sp.rows (allTuples sp.sizes) ho t hmem
      omega

theorem check_missing_witness (sp : Spec) (t : List Nat) (hmiss : check sp = Verdict.missing t) :
    inRange sp.sizes t = true ∧ rowCount sp.rows t = 0 := by
  unfold check at hmiss
  cases hm : findMiss sp.rows (allTuples sp.sizes) with
  | none =>
    rw [hm] at hmiss
    cases ho : findOver sp.rows (allTuples sp.sizes) <;> simp [ho] at hmiss
  | some t' =>
    rw [hm] at hmiss
    have hinj := Verdict.missing.inj hmiss
    have hfs := findMiss_some sp.rows (allTuples sp.sizes) t' hm
    rw [hinj] at hfs
    exact ⟨allTuples_mem_legal sp.sizes t hfs.2, hfs.1⟩

theorem check_overlap_witness (sp : Spec) (t : List Nat) (i j : Nat)
    (hov : check sp = Verdict.overlap t i j) :
    inRange sp.sizes t = true ∧ 2 ≤ rowCount sp.rows t ∧ i ≠ j := by
  unfold check at hov
  cases hm : findMiss sp.rows (allTuples sp.sizes) with
  | some t' => rw [hm] at hov; exact Verdict.noConfusion hov
  | none =>
    rw [hm] at hov
    cases ho : findOver sp.rows (allTuples sp.sizes) with
    | none => rw [ho] at hov; exact Verdict.noConfusion hov
    | some p =>
      rw [ho] at hov
      have hinj := Verdict.overlap.inj hov
      have hfs := findOver_some sp.rows (allTuples sp.sizes) p ho
      rw [hinj.1, hinj.2.1, hinj.2.2] at hfs
      refine ⟨?_, ?_, ?_⟩
      · exact allTuples_mem_legal sp.sizes t hfs.1
      · exact twoHitFrom_ge sp.rows t 0 (i, j) hfs.2
      · exact twoHitFrom_distinct sp.rows t 0 i j hfs.2

/-! ## 建表查询：未知字段拒绝、查询等同逐行检查 -/

def dispatch (sp : Spec) (t : List Nat) : Option Nat :=
  if inRange sp.sizes t then atIdx (encode sp.sizes t) (buildTable sp) else none

theorem dispatch_rejects_illegal (sp : Spec) (t : List Nat) (hil : inRange sp.sizes t = false) :
    dispatch sp t = none := by
  unfold dispatch
  rw [if_neg (by intro h; rw [hil] at h; exact Bool.noConfusion h)]

theorem lastMatch_zero : ∀ (rows : List Row) (t : List Nat), rowCount rows t = 0 →
    lastMatch rows t = none := by
  intro rows
  induction rows with
  | nil => intro t _; rfl
  | cons r rs ih =>
    intro t hc
    rw [rowCount_cons] at hc
    rw [lastMatch_cons]
    cases hr : rowMatches r t with
    | true =>
      rw [hr] at hc; rw [b2n_true] at hc
      exfalso; omega
    | false =>
      rw [hr] at hc; rw [b2n_false] at hc
      have hc0 : rowCount rs t = 0 := by omega
      show orElseOpt none (lastMatch rs t) = none
      rw [ih t hc0, orElseOpt_none]

theorem rowScan_zero : ∀ (rows : List Row) (t : List Nat), rowCount rows t = 0 →
    rowScan rows t = none := by
  intro rows
  induction rows with
  | nil => intro t _; rfl
  | cons r rs ih =>
    intro t hc
    rw [rowCount_cons] at hc
    rw [rowScan_cons]
    cases hr : rowMatches r t with
    | true =>
      rw [hr] at hc; rw [b2n_true] at hc
      exfalso; omega
    | false =>
      rw [hr] at hc; rw [b2n_false] at hc
      have hc0 : rowCount rs t = 0 := by omega
      show rowScan rs t = none
      exact ih t hc0

theorem lastMatch_eq_rowScan_of_count : ∀ (rows : List Row) (t : List Nat),
    rowCount rows t ≤ 1 → lastMatch rows t = rowScan rows t := by
  intro rows
  induction rows with
  | nil => intro t _; rfl
  | cons r rs ih =>
    intro t hc
    rw [rowCount_cons] at hc
    rw [lastMatch_cons, rowScan_cons]
    cases hr : rowMatches r t with
    | true =>
      rw [hr] at hc; rw [b2n_true] at hc
      have hz : rowCount rs t = 0 := by omega
      rw [lastMatch_zero rs t hz]
      rfl
    | false =>
      rw [hr] at hc; rw [b2n_false] at hc
      have hc1 : rowCount rs t ≤ 1 := by omega
      show orElseOpt none (lastMatch rs t) = rowScan rs t
      rw [ih t hc1]
      cases hh : rowScan rs t with
      | some a => rw [orElseOpt_some]
      | none => rw [orElseOpt_none]

theorem dispatch_eq_rowScan (sp : Spec) (hok : check sp = Verdict.ok) :
    ∀ t, inRange sp.sizes t = true → dispatch sp t = rowScan sp.rows t := by
  intro t hleg
  have hmem : t ∈ allTuples sp.sizes := inRange_mem_allTuples sp.sizes t hleg
  have hlt : encode sp.sizes t < spaceSize sp.sizes := encode_lt_space sp.sizes t hleg
  unfold dispatch buildTable
  rw [if_pos hleg]
  rw [fillRows_inv sp.sizes sp.rows (allTuples sp.sizes) (mkNone (spaceSize sp.sizes))
    (allTuples_mem_legal sp.sizes) t hmem
    (by rw [mkNone_length]; exact hlt)]
  rw [atIdx_mkNone]
  have he : orElseOpt none (lastMatch sp.rows t) = lastMatch sp.rows t := by
    cases lastMatch sp.rows t <;> rfl
  rw [he]
  have h1 : rowCount sp.rows t = 1 := check_ok_exact_one sp hok t hleg
  exact lastMatch_eq_rowScan_of_count sp.rows t (by omega)

/-! ## 动作编号与并列动作组 -/

theorem hitActions_zero : ∀ (rows : List Row) (t : List Nat), rowCount rows t = 0 →
    hitActions rows t = [] := by
  intro rows
  induction rows with
  | nil => intro t _; rfl
  | cons r rs ih =>
    intro t hc
    rw [rowCount_cons] at hc
    rw [hitActions_cons]
    cases hr : rowMatches r t with
    | true =>
      rw [hr] at hc; rw [b2n_true] at hc
      exfalso; omega
    | false =>
      rw [hr] at hc; rw [b2n_false] at hc
      have hc0 : rowCount rs t = 0 := by omega
      show hitActions rs t = []
      rw [ih t hc0]

theorem count_one_pair : ∀ (rows : List Row) (t : List Nat), rowCount rows t = 1 →
    ∃ a, hitActions rows t = [a] ∧ rowScan rows t = some a := by
  intro rows
  induction rows with
  | nil => intro t hc; rw [rowCount_nil] at hc; exfalso; omega
  | cons r rs ih =>
    intro t hc
    rw [rowCount_cons] at hc
    rw [hitActions_cons, rowScan_cons]
    cases hr : rowMatches r t with
    | true =>
      rw [hr] at hc; rw [b2n_true] at hc
      have hz : rowCount rs t = 0 := by omega
      refine ⟨r.action, ?_, ?_⟩
      · show r.action :: hitActions rs t = [r.action]
        rw [hitActions_zero rs t hz]
      · rfl
    | false =>
      rw [hr] at hc; rw [b2n_false] at hc
      have hc1 : rowCount rs t = 1 := by omega
      cases ih t hc1 with
      | intro a hpair =>
        cases hpair with
        | intro ha hs =>
          refine ⟨a, ?_, ?_⟩
          · show hitActions rs t = [a]; exact ha
          · show rowScan rs t = some a; exact hs

theorem hitActions_len : ∀ (rows : List Row) (t : List Nat),
    (hitActions rows t).length = rowCount rows t := by
  intro rows
  induction rows with
  | nil => intro t; rfl
  | cons r rs ih =>
    intro t
    rw [hitActions_cons, rowCount_cons]
    cases hr : rowMatches r t with
    | true =>
      show (r.action :: hitActions rs t).length = b2n true + rowCount rs t
      simp only [List.length_cons, ih, b2n_true]
      omega
    | false =>
      show (hitActions rs t).length = b2n false + rowCount rs t
      rw [ih, b2n_false]
      omega

/-! ## 三项成本分开计：建表、编码、数组读取 -/

def encodeCost (sizes : List Nat) (t : List Nat) : Nat := let _ := t; sizes.length

def encodeC : List Nat → List Nat → Nat × Nat
  | [], [] => (0, 0)
  | s :: ss, v :: vs => (v + s * (encodeC ss vs).1, (encodeC ss vs).2 + 1)
  | _, _ => (0, 0)

theorem encodeC_nil_nil : encodeC [] [] = (0, 0) := rfl

theorem encodeC_cons (s : Nat) (ss : List Nat) (v : Nat) (vs : List Nat) :
    encodeC (s :: ss) (v :: vs) = (v + s * (encodeC ss vs).1, (encodeC ss vs).2 + 1) := rfl

theorem encodeC_value : ∀ (sizes t : List Nat), inRange sizes t = true →
    (encodeC sizes t).1 = encode sizes t := by
  intro sizes
  induction sizes with
  | nil =>
    intro t h
    cases t with
    | nil => rfl
    | cons v vs => rw [inRange_nil_cons] at h; exact Bool.noConfusion h
  | cons s ss ih =>
    intro t h
    cases t with
    | nil => rw [inRange_cons_nil] at h; exact Bool.noConfusion h
    | cons v vs =>
      rw [inRange_cons, Bool.and_eq_true] at h
      rw [encodeC_cons, encode_cons, ih vs h.2]

theorem encodeC_cost : ∀ (sizes t : List Nat), inRange sizes t = true →
    (encodeC sizes t).2 = encodeCost sizes t := by
  intro sizes
  induction sizes with
  | nil =>
    intro t h
    cases t with
    | nil => rfl
    | cons v vs => rw [inRange_nil_cons] at h; exact Bool.noConfusion h
  | cons s ss ih =>
    intro t h
    cases t with
    | nil => rw [inRange_cons_nil] at h; exact Bool.noConfusion h
    | cons v vs =>
      rw [inRange_cons, Bool.and_eq_true] at h
      show (encodeC (s :: ss) (v :: vs)).2 = (s :: ss).length
      rw [encodeC_cons, List.length_cons, ih vs h.2]
      rfl

def fillTuplesC (sizes : List Nat) (r : Row) :
    List (List Nat) → List (Option Nat) → Nat × List (Option Nat)
  | [], tbl => (0, tbl)
  | t :: ts, tbl =>
    ((fillTuplesC sizes r ts (writeIf sizes r t tbl)).1 + 1,
     (fillTuplesC sizes r ts (writeIf sizes r t tbl)).2)

theorem fillTuplesC_nil (sizes : List Nat) (r : Row) (tbl : List (Option Nat)) :
    fillTuplesC sizes r [] tbl = (0, tbl) := rfl

theorem fillTuplesC_cons (sizes : List Nat) (r : Row) (t : List Nat) (ts : List (List Nat))
    (tbl : List (Option Nat)) :
    fillTuplesC sizes r (t :: ts) tbl =
      ((fillTuplesC sizes r ts (writeIf sizes r t tbl)).1 + 1,
       (fillTuplesC sizes r ts (writeIf sizes r t tbl)).2) := rfl

theorem fillTuplesC_cost : ∀ (sizes : List Nat) (r : Row) (ts : List (List Nat))
    (tbl : List (Option Nat)), (fillTuplesC sizes r ts tbl).1 = ts.length := by
  intro sizes r ts
  induction ts with
  | nil => intro tbl; rfl
  | cons t₀ ts' ih =>
    intro tbl
    rw [fillTuplesC_cons]
    by_cases hrb : rowMatches r t₀ = true
    · simp only [writeIf, if_pos hrb]
      rw [ih, List.length_cons]
    · simp only [writeIf, if_neg hrb]
      rw [ih, List.length_cons]

theorem fillTuplesC_table : ∀ (sizes : List Nat) (r : Row) (ts : List (List Nat))
    (tbl : List (Option Nat)), (fillTuplesC sizes r ts tbl).2 = fillTuples sizes r ts tbl := by
  intro sizes r ts
  induction ts with
  | nil => intro tbl; rfl
  | cons t₀ ts' ih =>
    intro tbl
    rw [fillTuplesC_cons, fillTuples_cons]
    by_cases hrb : rowMatches r t₀ = true
    · simp only [writeIf, if_pos hrb]
      rw [ih]
    · simp only [writeIf, if_neg hrb]
      rw [ih]

def fillRowsC (sizes : List Nat) :
    List Row → List (List Nat) → List (Option Nat) → Nat × List (Option Nat)
  | [], _, tbl => (0, tbl)
  | r :: rs, ts, tbl =>
    ((fillTuplesC sizes r ts tbl).1 + (fillRowsC sizes rs ts (fillTuplesC sizes r ts tbl).2).1,
     (fillRowsC sizes rs ts (fillTuplesC sizes r ts tbl).2).2)

theorem fillRowsC_nil (sizes : List Nat) (ts : List (List Nat)) (tbl : List (Option Nat)) :
    fillRowsC sizes [] ts tbl = (0, tbl) := rfl

theorem fillRowsC_cons (sizes : List Nat) (r : Row) (rs : List Row) (ts : List (List Nat))
    (tbl : List (Option Nat)) :
    fillRowsC sizes (r :: rs) ts tbl =
      ((fillTuplesC sizes r ts tbl).1 +
        (fillRowsC sizes rs ts (fillTuplesC sizes r ts tbl).2).1,
       (fillRowsC sizes rs ts (fillTuplesC sizes r ts tbl).2).2) := rfl

theorem fillRowsC_cost : ∀ (sizes : List Nat) (rows : List Row) (ts : List (List Nat))
    (tbl : List (Option Nat)), (fillRowsC sizes rows ts tbl).1 = rows.length * ts.length := by
  intro sizes rows
  induction rows with
  | nil => intro ts tbl; simp [fillRowsC_nil]
  | cons r rs ih =>
    intro ts tbl
    rw [fillRowsC_cons, fillTuplesC_cost, ih, List.length_cons, Nat.add_mul]
    omega

theorem fillRowsC_table : ∀ (sizes : List Nat) (rows : List Row) (ts : List (List Nat))
    (tbl : List (Option Nat)), (fillRowsC sizes rows ts tbl).2 = fillRows sizes rows ts tbl := by
  intro sizes rows
  induction rows with
  | nil => intro ts tbl; rfl
  | cons r rs ih =>
    intro ts tbl
    show (fillRowsC sizes rs ts (fillTuplesC sizes r ts tbl).2).2 =
      fillRows sizes rs ts (fillTuples sizes r ts tbl)
    rw [ih, fillTuplesC_table]

def buildCost (sp : Spec) : Nat :=
  spaceSize sp.sizes + sp.rows.length * (allTuples sp.sizes).length

def buildTableC (sp : Spec) : Nat × List (Option Nat) :=
  ((fillRowsC sp.sizes sp.rows (allTuples sp.sizes)
      (mkNone (spaceSize sp.sizes))).1 + spaceSize sp.sizes,
   (fillRowsC sp.sizes sp.rows (allTuples sp.sizes)
      (mkNone (spaceSize sp.sizes))).2)

theorem buildTableC_table (sp : Spec) : (buildTableC sp).2 = buildTable sp := by
  show (fillRowsC sp.sizes sp.rows (allTuples sp.sizes)
    (mkNone (spaceSize sp.sizes))).2 =
    fillRows sp.sizes sp.rows (allTuples sp.sizes) (mkNone (spaceSize sp.sizes))
  exact fillRowsC_table _ _ _ _

theorem buildTableC_cost (sp : Spec) : (buildTableC sp).1 = buildCost sp := by
  show (fillRowsC sp.sizes sp.rows (allTuples sp.sizes)
    (mkNone (spaceSize sp.sizes))).1 + spaceSize sp.sizes =
    spaceSize sp.sizes + sp.rows.length * (allTuples sp.sizes).length
  rw [fillRowsC_cost]
  omega

def readCost (sp : Spec) (t : List Nat) : Nat := atIdxCost (encode sp.sizes t) (buildTable sp)

theorem readCost_exact (sp : Spec) (t : List Nat) (hleg : inRange sp.sizes t = true) :
    readCost sp t = encode sp.sizes t + 1 :=
  atIdxCost_exact (buildTable sp) (encode sp.sizes t)
    (by rw [buildTable_length]; exact encode_lt_space sp.sizes t hleg)

/-! ## 反例：多条件同时成立而无合并分支 → 重叠裁决 -/

def badRowA : Row := ⟨[some [0], some [1]], 1⟩
def badRowB : Row := ⟨[none, some [1]], 2⟩
def badRowC : Row := ⟨[some [0], some [0]], 3⟩
def badRowD : Row := ⟨[some [1], some [0]], 4⟩

def badSpec : Spec := ⟨[2, 2], [badRowA, badRowB, badRowC, badRowD]⟩

theorem condCounterexample :
    rowMatches badRowA [0, 1] = true ∧
    rowMatches badRowB [0, 1] = true ∧
    rowCount badSpec.rows [0, 1] = 2 ∧
    check badSpec = Verdict.overlap [0, 1] 0 1 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have hfm : findMiss badSpec.rows (allTuples badSpec.sizes) = none := by decide
  have hov : findOver badSpec.rows (allTuples badSpec.sizes) = some ([0, 1], 0, 1) := by decide
  unfold check
  rw [hfm, hov]

end TotalDispatch
