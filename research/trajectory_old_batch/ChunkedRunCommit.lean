import Std

namespace ChunkedRunCommit

/-!九字段请求标识 -/

structure RunId where
  f1 : Nat
  f2 : Nat
  f3 : Nat
  f4 : Nat
  f5 : Nat
  f6 : Nat
  f7 : Nat
  f8 : Nat
  f9 : Nat

def runEq (a b : RunId) : Bool :=
  a.f1 == b.f1 && a.f2 == b.f2 && a.f3 == b.f3 && a.f4 == b.f4 &&
    a.f5 == b.f5 && a.f6 == b.f6 && a.f7 == b.f7 && a.f8 == b.f8 && a.f9 == b.f9

theorem runEq_iff (a b : RunId) : runEq a b = true ↔ a = b := by
  cases a
  cases b
  simp [runEq, and_assoc]

/-!片段与状态 -/

structure Chunk where
  rid : RunId
  off : Nat
  bytes : List Nat

structure State where
  rid : RunId
  buf : Nat → Option Nat
  auth : Bool
  done : Bool

def init (R : RunId) : State :=
  { rid := R, buf := fun _ => none, auth := true, done := false }

/-!字节合法性 -/

def okBytes : List Nat → Bool
  | [] => true
  | v :: vs => decide (v < 256) && okBytes vs

theorem okBytes_nil : okBytes [] = true := rfl

theorem okBytes_cons (v : Nat) (vs : List Nat) :
    okBytes (v :: vs) = (decide (v < 256) && okBytes vs) := rfl

theorem okBytes_iff (l : List Nat) : okBytes l = true ↔ ∀ v ∈ l, v < 256 := by
  induction l with
  | nil => simp [okBytes]
  | cons v vs ih =>
    constructor
    · intro h
      rw [okBytes_cons, Bool.and_eq_true, decide_eq_true_iff] at h
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · omega
      · exact ih.mp h.2 u hu'
    · intro h
      rw [okBytes_cons, Bool.and_eq_true, decide_eq_true_iff]
      refine ⟨h v (List.mem_cons.mpr (Or.inl rfl)), ?_⟩
      apply ih.mpr
      intro u hu'
      exact h u (List.mem_cons.mpr (Or.inr hu'))

/-!内容冲突检查 -/

def ncFrom (buf : Nat → Option Nat) (off : Nat) : List Nat → Bool
  | [] => true
  | v :: vs =>
    (match buf off with | none => true | some u => u == v) && ncFrom buf (off + 1) vs

theorem ncFrom_nil (buf : Nat → Option Nat) (off : Nat) : ncFrom buf off [] = true := rfl

theorem ncFrom_cons (buf : Nat → Option Nat) (off : Nat) (v : Nat) (vs : List Nat) :
    ncFrom buf off (v :: vs) =
      ((match buf off with | none => true | some u => u == v) && ncFrom buf (off + 1) vs) :=
  rfl

theorem ncFrom_iff (buf : Nat → Option Nat) (off : Nat) (l : List Nat) :
    ncFrom buf off l = true ↔
      ∀ i < l.length, ∀ u, buf (off + i) = some u → l.getD i 0 = u := by
  induction l generalizing off with
  | nil =>
    constructor
    · intro _ i hi
      simp [List.length_nil] at hi
    · intro _; rfl
  | cons v vs ih =>
    have hlen : (v :: vs).length = vs.length + 1 := rfl
    constructor
    · intro h
      rw [ncFrom_cons, Bool.and_eq_true] at h
      obtain ⟨hm, ht⟩ := h
      intro i hi u hu
      cases i with
      | zero =>
        rw [Nat.add_zero] at hu
        rw [hu] at hm
        have hm2 : (u == v) = true := hm
        rw [beq_iff_eq] at hm2
        show v = u
        exact hm2.symm
      | succ k =>
        have hk : k < vs.length := by omega
        have hu' : buf (off + 1 + k) = some u := by
          have hass : off + 1 + k = off + (k + 1) := by omega
          rw [hass]
          exact hu
        exact (ih (off + 1)).mp ht k hk u hu'
    · intro h
      rw [ncFrom_cons, Bool.and_eq_true]
      refine ⟨?_, (ih (off + 1)).mpr ?_⟩
      · cases hb : buf off with
        | none => rfl
        | some u =>
          apply (beq_iff_eq).mpr
          have hb' : buf (off + 0) = some u := by rw [Nat.add_zero]; exact hb
          exact (h 0 (by simp) u hb').symm
      · intro i hi u hu
        apply h (i + 1) (by omega) u
        simpa only [Nat.add_assoc, Nat.add_comm 1 i] using hu


/-!写入（小端位置写入，重复写入同值幂等）-/

def writeFrom (buf : Nat → Option Nat) (off : Nat) : List Nat → Nat → Option Nat
  | [], p => buf p
  | v :: vs, p => if p = off then some v else writeFrom buf (off + 1) vs p

theorem writeFrom_nil (buf : Nat → Option Nat) (off p : Nat) :
    writeFrom buf off [] p = buf p := rfl

theorem writeFrom_cons (buf : Nat → Option Nat) (off : Nat) (v : Nat) (vs : List Nat)
    (p : Nat) :
    writeFrom buf off (v :: vs) p =
      (if p = off then some v else writeFrom buf (off + 1) vs p) := rfl

theorem writeFrom_self (buf : Nat → Option Nat) (off v : Nat) (vs : List Nat) :
    writeFrom buf off (v :: vs) off = some v := by
  rw [writeFrom_cons, if_pos rfl]

theorem writeFrom_other (buf : Nat → Option Nat) (off : Nat) (l : List Nat) :
    ∀ p, p < off ∨ off + l.length ≤ p → writeFrom buf off l p = buf p := by
  induction l generalizing off with
  | nil => intro p _; rfl
  | cons v vs ih =>
    intro p hp
    have hlen : (v :: vs).length = vs.length + 1 := rfl
    have h1 : p ≠ off := by rcases hp with h | h <;> omega
    rw [writeFrom_cons, if_neg h1]
    exact ih (off + 1) p (by rcases hp with h | h <;> omega)

theorem writeFrom_set (buf : Nat → Option Nat) (off : Nat) (l : List Nat) :
    ∀ i, i < l.length → writeFrom buf off l (off + i) = some (l.getD i 0) := by
  induction l generalizing off with
  | nil => intro i hi; simp [List.length_nil] at hi
  | cons v vs ih =>
    intro i hi
    have hlen : (v :: vs).length = vs.length + 1 := rfl
    rw [writeFrom_cons]
    cases i with
    | zero => rw [if_pos (Nat.add_zero off)]; rfl
    | succ k =>
      have hc : ¬(off + (k + 1) = off) := by omega
      have hk : k < vs.length := by omega
      have hassoc : off + (k + 1) = off + 1 + k := by omega
      rw [if_neg hc, hassoc]
      exact ih (off + 1) k hk

theorem ncFrom_self (buf : Nat → Option Nat) (off : Nat) (l : List Nat) :
    ncFrom (writeFrom buf off l) off l = true := by
  rw [ncFrom_iff]
  intro i hi u hu
  rw [writeFrom_set buf off l i hi] at hu
  exact Option.some.inj hu

theorem writeFrom_idem (buf : Nat → Option Nat) (off : Nat) (l : List Nat) (p : Nat) :
    writeFrom (writeFrom buf off l) off l p = writeFrom buf off l p := by
  rcases Nat.lt_or_ge p (off + l.length) with hlt | hge
  · rcases Nat.lt_or_ge p off with h1 | h1
    · rw [writeFrom_other (writeFrom buf off l) off l p (Or.inl h1),
        writeFrom_other buf off l p (Or.inl h1)]
    · have hi : p - off < l.length := by omega
      have hp : p = off + (p - off) := by omega
      rw [hp, writeFrom_set (writeFrom buf off l) off l (p - off) hi,
        writeFrom_set buf off l (p - off) hi]
  · rw [writeFrom_other (writeFrom buf off l) off l p (Or.inr hge),
      writeFrom_other buf off l p (Or.inr hge)]

/-!四十字节是否填满 -/

def filledFrom (buf : Nat → Option Nat) (base : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    (match buf (base + k) with | some _ => true | none => false) && filledFrom buf base k

theorem filledFrom_succ (buf : Nat → Option Nat) (base k : Nat) :
    filledFrom buf base (k + 1) =
      ((match buf (base + k) with | some _ => true | none => false) && filledFrom buf base k) :=
  rfl

theorem filledFrom_true_iff (buf : Nat → Option Nat) (base : Nat) : ∀ k : Nat,
    filledFrom buf base k = true ↔
      ∀ p, base ≤ p → p < base + k → ∃ v, buf p = some v := by
  intro k
  induction k with
  | zero =>
    constructor
    · intro _ p hp1 hp2
      exfalso
      omega
    · intro _; rfl
  | succ k ih =>
    constructor
    · intro h p hp1 hp2
      rw [filledFrom_succ, Bool.and_eq_true] at h
      obtain ⟨hm, hk⟩ := h
      rcases Nat.lt_or_ge p (base + k) with hlt | hge
      · exact ih.mp hk p hp1 hlt
      · have heq : p = base + k := by omega
        rw [heq] at hp2 ⊢
        cases hbx : buf (base + k) with
        | none => rw [hbx] at hm; simp at hm
        | some u => exact ⟨u, rfl⟩
    · intro h
      rw [filledFrom_succ, Bool.and_eq_true]
      obtain ⟨v, hv⟩ := h (base + k) (by omega) (by omega)
      refine ⟨?_, ih.mpr (fun p hp1 hp2 => h p hp1 (by omega))⟩
      cases hbx : buf (base + k) with
      | none => rw [hbx] at hv; cases hv
      | some u => rfl

def full (s : State) : Bool := filledFrom s.buf 0 40

theorem full_true_of (s : State) (h : ∀ p, p < 40 → ∃ v, s.buf p = some v) :
    full s = true := by
  show filledFrom s.buf 0 40 = true
  exact (filledFrom_true_iff s.buf 0 40).mpr (fun p hp1 hp2 => h p (by omega))

/-!小端解码 -/

def expByte (E : Nat → Nat) (p : Nat) : Nat := (E (p / 8) / 256 ^ (p % 8)) % 256

theorem expByte_at (E : Nat → Nat) (w k : Nat) (hk : k < 8) :
    expByte E (8 * w + k) = (E w / 256 ^ k) % 256 := by
  have hdiv : (8 * w + k) / 8 = w := by omega
  have hmod : (8 * w + k) % 8 = k := by omega
  simp only [expByte, hdiv, hmod]

def decAcc (buf : Nat → Option Nat) (base : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    decAcc buf base k
      + (match buf (base + k) with | some v => v | none => 0) * 256 ^ k

theorem decAcc_zero (buf : Nat → Option Nat) (base : Nat) : decAcc buf base 0 = 0 := rfl

theorem decAcc_succ (buf : Nat → Option Nat) (base k : Nat) :
    decAcc buf base (k + 1) =
      decAcc buf base k
        + (match buf (base + k) with | some v => v | none => 0) * 256 ^ k :=
  rfl

theorem pow256_pos (k : Nat) : 0 < 256 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    exact Nat.pos_of_ne_zero (Nat.mul_ne_zero (Nat.ne_of_gt ih) (by omega))

theorem digitSplit (x B : Nat) (hB : 0 < B) :
    x % (B * 256) = x % B + x / B % 256 * B := by
  have _ := hB
  have h1 : B * (x / B) + x % B = x := Nat.div_add_mod x B
  have h2 : 256 * (x / (B * 256)) + x / B % 256 = x / B := by
    have hb := Nat.div_add_mod (x / B) 256
    rw [Nat.div_div_eq_div_mul x B 256] at hb
    exact hb
  have h3 : B * 256 * (x / (B * 256)) + x % (B * 256) = x := Nat.div_add_mod x (B * 256)
  have e : B * 256 * (x / (B * 256)) + (x % B + x / B % 256 * B) = x := by
    rw [Nat.mul_assoc B 256 (x / (B * 256)),
      Nat.add_comm (x % B) (x / B % 256 * B),
      ← Nat.add_assoc (B * (256 * (x / (B * 256)))) (x / B % 256 * B) (x % B),
      Nat.mul_comm (x / B % 256) B,
      ← Nat.mul_add B (256 * (x / (B * 256))) (x / B % 256),
      h2, h1]
  have prem : B * 256 * (x / (B * 256)) + x % (B * 256)
      = B * 256 * (x / (B * 256)) + (x % B + x / B % 256 * B) := by
    rw [h3, e]
  exact Nat.add_left_cancel prem

theorem decAcc_full (buf : Nat → Option Nat) (E : Nat → Nat) (w : Nat) :
    ∀ k : Nat, k ≤ 8 →
      (∀ p, 8 * w ≤ p → p < 8 * w + k → buf p = some (expByte E p)) →
      decAcc buf (8 * w) k = E w % 256 ^ k := by
  intro k
  induction k with
  | zero => intro _ _; simp [decAcc, Nat.pow_zero, Nat.mod_one]
  | succ k ih =>
    intro hk hfill
    have hk8 : k < 8 := by omega
    rw [decAcc_succ, ih (by omega) (fun p hp1 hp2 => hfill p hp1 (by omega)),
      hfill (8 * w + k) (by omega) (by omega), expByte_at E w k hk8]
    show E w % 256 ^ k + (E w / 256 ^ k) % 256 * 256 ^ k = E w % 256 ^ (k + 1)
    rw [Nat.pow_succ]
    exact (digitSplit (E w) (256 ^ k) (pow256_pos k)).symm

theorem decodeWord_eq (buf : Nat → Option Nat) (E : Nat → Nat) (w : Nat) (hw : w < 5)
    (h : ∀ p, p < 40 → buf p = some (expByte E p)) (hEw : E w < 256 ^ 8) :
    decAcc buf (8 * w) 8 = E w := by
  have h1 := decAcc_full buf E w 8 (by omega) (fun p hp1 hp2 => h p (by omega))
  rw [h1, Nat.mod_eq_of_lt hEw]

/-!状态机：合法性判定与单步 -/

def legalB (s : State) (c : Chunk) : Bool :=
  runEq c.rid s.rid
    && decide (c.off + c.bytes.length ≤ 40)
    && okBytes c.bytes
    && ncFrom s.buf c.off c.bytes

theorem legalB_spec (s : State) (c : Chunk) (h : legalB s c = true) :
    c.rid = s.rid ∧ c.off + c.bytes.length ≤ 40 ∧
      (∀ i < c.bytes.length, ∀ u, s.buf (c.off + i) = some u → c.bytes.getD i 0 = u) ∧
      (∀ v, v ∈ c.bytes → v < 256) := by
  simp only [legalB, Bool.and_eq_true, decide_eq_true_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨(runEq_iff _ _).mp h1, h2, (ncFrom_iff _ _ _).mp h4, (okBytes_iff _).mp h3⟩

def step (s : State) (c : Chunk) : State :=
  if legalB s c then { s with buf := writeFrom s.buf c.off c.bytes } else s

theorem step_of_not_legal (s : State) (c : Chunk) (h : legalB s c = false) :
    step s c = s := by
  show (if legalB s c then { s with buf := writeFrom s.buf c.off c.bytes } else s) = s
  rw [if_neg (by simp [h])]

theorem step_of_legal (s : State) (c : Chunk) (h : legalB s c = true) :
    step s c = { s with buf := writeFrom s.buf c.off c.bytes } := by
  show (if legalB s c then { s with buf := writeFrom s.buf c.off c.bytes } else s)
      = { s with buf := writeFrom s.buf c.off c.bytes }
  rw [if_pos h]

/-- 标识不符拒收。 -/
theorem reject_mismatch (s : State) (c : Chunk) (h : c.rid ≠ s.rid) : step s c = s := by
  refine step_of_not_legal s c ?_
  show (runEq c.rid s.rid && decide (c.off + c.bytes.length ≤ 40) && okBytes c.bytes
      && ncFrom s.buf c.off c.bytes) = false
  have hrid : runEq c.rid s.rid = false := by
    cases hh : runEq c.rid s.rid with
    | false => rfl
    | true => exact absurd ((runEq_iff _ _).mp hh) h
  rw [hrid]
  simp

/-- 越界拒收。 -/
theorem reject_oob (s : State) (c : Chunk) (h : 40 < c.off + c.bytes.length) :
    step s c = s := by
  refine step_of_not_legal s c ?_
  show (runEq c.rid s.rid && decide (c.off + c.bytes.length ≤ 40) && okBytes c.bytes
      && ncFrom s.buf c.off c.bytes) = false
  have hd : decide (c.off + c.bytes.length ≤ 40) = false :=
    decide_eq_false_iff_not.mpr (by omega)
  rw [hd]
  simp

/-- 字节值非法拒收。 -/
theorem reject_badByte (s : State) (c : Chunk) (h : ∃ v, v ∈ c.bytes ∧ ¬(v < 256)) :
    step s c = s := by
  refine step_of_not_legal s c ?_
  show (runEq c.rid s.rid && decide (c.off + c.bytes.length ≤ 40) && okBytes c.bytes
      && ncFrom s.buf c.off c.bytes) = false
  have hob : okBytes c.bytes = false := by
    cases hb : okBytes c.bytes with
    | false => rfl
    | true =>
      obtain ⟨v, hv, h256⟩ := h
      exact absurd (((okBytes_iff _).mp hb) v hv) h256
  rw [hob]
  simp

/-- 内容冲突拒收。 -/
theorem reject_conflict (s : State) (c : Chunk) (i : Nat) (hi : i < c.bytes.length)
    (u : Nat) (hu : s.buf (c.off + i) = some u) (hd : c.bytes.getD i 0 ≠ u) :
    step s c = s := by
  refine step_of_not_legal s c ?_
  show (runEq c.rid s.rid && decide (c.off + c.bytes.length ≤ 40) && okBytes c.bytes
      && ncFrom s.buf c.off c.bytes) = false
  have hnc : ncFrom s.buf c.off c.bytes = false := by
    cases hb : ncFrom s.buf c.off c.bytes with
    | false => rfl
    | true => exact absurd ((ncFrom_iff _ _ _).mp hb i hi u hu) hd
  rw [hnc]
  simp

/-- 接收片写入：块内位置获得片的字节值。 -/
theorem accept_sets (s : State) (c : Chunk) (h : legalB s c = true) (i : Nat)
    (hi : i < c.bytes.length) :
    (step s c).buf (c.off + i) = some (c.bytes.getD i 0) := by
  rw [step_of_legal s c h]
  exact writeFrom_set s.buf c.off c.bytes i hi

/-- 接收片不动块外已有内容。 -/
theorem accept_keeps (s : State) (c : Chunk) (h : legalB s c = true) (p : Nat)
    (hp : p < c.off ∨ c.off + c.bytes.length ≤ p) :
    (step s c).buf p = s.buf p := by
  rw [step_of_legal s c h]
  exact writeFrom_other s.buf c.off c.bytes p hp

/-- 合法步保持既有值（含冲突时的同值重写）。 -/
theorem step_preserves (s : State) (c : Chunk) (h : legalB s c = true) (p v : Nat)
    (hv : s.buf p = some v) : (step s c).buf p = some v := by
  rw [step_of_legal s c h]
  show writeFrom s.buf c.off c.bytes p = some v
  obtain ⟨h1, h2, h3, _⟩ := legalB_spec s c h
  rcases Nat.lt_or_ge p (c.off + c.bytes.length) with hlt | hge
  · rcases Nat.lt_or_ge p c.off with h1' | h1'
    · rw [writeFrom_other s.buf c.off c.bytes p (Or.inl h1')]
      exact hv
    · have hi : p - c.off < c.bytes.length := by omega
      have hp : p = c.off + (p - c.off) := by omega
      rw [hp, writeFrom_set s.buf c.off c.bytes (p - c.off) hi]
      have hv' : s.buf (c.off + (p - c.off)) = some v := by rw [← hp]; exact hv
      rw [h3 (p - c.off) hi v hv']
  · rw [writeFrom_other s.buf c.off c.bytes p (Or.inr hge)]
    exact hv

theorem step_auth (s : State) (c : Chunk) : (step s c).auth = s.auth := by
  simp only [step]
  cases hb : legalB s c <;> rfl

theorem step_rid (s : State) (c : Chunk) : (step s c).rid = s.rid := by
  simp only [step]
  cases hb : legalB s c <;> rfl

theorem step_done (s : State) (c : Chunk) : (step s c).done = s.done := by
  simp only [step]
  cases hb : legalB s c <;> rfl

/-- 重复同片幂等。 -/
theorem step_idem (s : State) (c : Chunk) (h : legalB s c = true) :
    step (step s c) c = step s c := by
  obtain ⟨h1, h2, _, h4⟩ := legalB_spec s c h
  have hlb : legalB { s with buf := writeFrom s.buf c.off c.bytes } c = true :=
    by
      rw [legalB, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨⟨⟨(runEq_iff _ _).mpr h1, decide_eq_true h2⟩, (okBytes_iff _).mpr h4⟩, ncFrom_self _ _ _⟩
  have hfun : writeFrom (writeFrom s.buf c.off c.bytes) c.off c.bytes
      = writeFrom s.buf c.off c.bytes := by
    funext p
    exact writeFrom_idem s.buf c.off c.bytes p
  rw [step_of_legal s c h, step_of_legal { s with buf := writeFrom s.buf c.off c.bytes } c hlb,
    hfun]

/-!任意顺序的片段运行 -/

def runFrom (s : State) : List Chunk → State
  | [] => s
  | c :: cs => runFrom (step s c) cs

theorem runFrom_nil (s : State) : runFrom s [] = s := rfl

theorem runFrom_cons (s : State) (c : Chunk) (cs : List Chunk) :
    runFrom s (c :: cs) = runFrom (step s c) cs := rfl

def allLegalFrom (s : State) : List Chunk → Prop
  | [] => True
  | c :: cs => legalB s c = true ∧ allLegalFrom (step s c) cs

theorem allLegalFrom_nil (s : State) : allLegalFrom s [] = True := rfl

theorem allLegalFrom_cons (s : State) (c : Chunk) (cs : List Chunk) :
    allLegalFrom s (c :: cs) = (legalB s c = true ∧ allLegalFrom (step s c) cs) := rfl

theorem run_auth (s : State) (Cs : List Chunk) : (runFrom s Cs).auth = s.auth := by
  induction Cs generalizing s with
  | nil => rfl
  | cons c cs ih => rw [runFrom_cons, ih (step s c), step_auth]

theorem run_rid (s : State) (Cs : List Chunk) : (runFrom s Cs).rid = s.rid := by
  induction Cs generalizing s with
  | nil => rfl
  | cons c cs ih => rw [runFrom_cons, ih (step s c), step_rid]

theorem run_done (s : State) (Cs : List Chunk) : (runFrom s Cs).done = s.done := by
  induction Cs generalizing s with
  | nil => rfl
  | cons c cs ih => rw [runFrom_cons, ih (step s c), step_done]

/-- 合法运行保持既有缓冲值。 -/
theorem run_preserves (s : State) : ∀ Cs : List Chunk, allLegalFrom s Cs →
    ∀ p v, s.buf p = some v → (runFrom s Cs).buf p = some v := by
  intro Cs
  induction Cs generalizing s with
  | nil => intro _ p _ hv; exact hv
  | cons c cs ih =>
    intro hall p v hv
    rw [allLegalFrom_cons] at hall
    obtain ⟨hc, hcs⟩ := hall
    rw [runFrom_cons]
    exact ih (step s c) hcs p v (step_preserves s c hc p v hv)

/-!覆盖谓词与逐位重建 -/

def writesAt (c : Chunk) (p v : Nat) : Prop :=
  ∃ i, i < c.bytes.length ∧ c.off + i = p ∧ c.bytes.getD i 0 = v

def CoverTo : List Chunk → Nat → Nat → Prop
  | [], _, _ => False
  | c :: cs, p, v => writesAt c p v ∨ CoverTo cs p v

theorem CoverTo_cons (c : Chunk) (cs : List Chunk) (p v : Nat) :
    CoverTo (c :: cs) p v = (writesAt c p v ∨ CoverTo cs p v) := rfl

theorem coverTo_of_mem (Cs : List Chunk) : ∀ p v c, c ∈ Cs → writesAt c p v →
    CoverTo Cs p v := by
  induction Cs with
  | nil => intro p v c hm _; simp at hm
  | cons c' cs ih =>
    intro p v c hm hw
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact Or.inl hw
    · exact Or.inr (ih p v c hm' hw)

theorem run_cover (s : State) : ∀ Cs : List Chunk, allLegalFrom s Cs →
    ∀ p v, CoverTo Cs p v → (runFrom s Cs).buf p = some v := by
  intro Cs
  induction Cs generalizing s with
  | nil => intro _ p _ h; exact False.elim h
  | cons c cs ih =>
    intro hall p v hcov
    rw [CoverTo_cons] at hcov
    rw [allLegalFrom_cons] at hall
    obtain ⟨hc, hcs⟩ := hall
    rcases hcov with hw | hrest
    · obtain ⟨i, hi, hp, hv⟩ := hw
      have hset := accept_sets s c hc i hi
      rw [hp] at hset
      rw [hv] at hset
      rw [runFrom_cons]
      exact run_preserves (step s c) cs hcs p v hset
    · rw [runFrom_cons]
      exact ih (step s c) hcs p v hrest

def coversAll (Cs : List Chunk) (E : Nat → Nat) : Prop :=
  ∀ p, p < 40 → ∃ c, c ∈ Cs ∧ writesAt c p (expByte E p)

theorem run_buf_pointwise (R : RunId) (E : Nat → Nat) (Cs : List Chunk)
    (hall : allLegalFrom (init R) Cs) (hcov : coversAll Cs E) :
    ∀ p, p < 40 → (runFrom (init R) Cs).buf p = some (expByte E p) := by
  intro p hp
  obtain ⟨c, hm, hw⟩ := hcov p hp
  exact run_cover (init R) Cs hall p (expByte E p)
    (coverTo_of_mem Cs p (expByte E p) c hm hw)

/-!提交 -/

def tryCommit (s : State) : Option State :=
  if s.done || !s.auth || !full s then none else some { s with done := true }

def committedWords (s : State) : List Nat :=
  [decAcc s.buf 0 8, decAcc s.buf 8 8, decAcc s.buf 16 8,
    decAcc s.buf 24 8, decAcc s.buf 32 8]

theorem tryCommit_done (s : State) (h : s.done = true) : tryCommit s = none := by
  simp [tryCommit, h]

theorem tryCommit_revoked (s : State) (h : s.auth = false) : tryCommit s = none := by
  simp [tryCommit, h]

theorem tryCommit_incomplete (s : State) (h : full s = false) : tryCommit s = none := by
  simp [tryCommit, h]

/-- 仅当未提交、权限有效且四十字节全部一致时才提交一次。 -/
theorem tryCommit_ok (s : State) (hd : s.done = false) (ha : s.auth = true)
    (hf : full s = true) :
    tryCommit s = some { s with done := true } := by
  simp [tryCommit, hd, ha, hf]

/-- 提交恰好一次：提交后再次提交被拒。 -/
theorem commit_once (s : State) : tryCommit { s with done := true } = none :=
  tryCommit_done _ rfl

theorem tryCommit_missing (s : State) (p : Nat) (hp : p < 40) (h : s.buf p = none) :
    tryCommit s = none := by
  cases hfull : full s with
  | false => exact tryCommit_incomplete s hfull
  | true =>
    exfalso
    have hf := filledFrom_true_iff s.buf 0 40
    obtain ⟨v, hv⟩ := hf.mp hfull p (by omega) (by omega)
    rw [h] at hv
    cases hv

/-- 未覆盖位置在整个合法运行中保持为空。 -/
theorem run_uncovered_none (p : Nat) : ∀ (s : State) (Cs : List Chunk),
    allLegalFrom s Cs → s.buf p = none → (¬ ∃ v, CoverTo Cs p v) →
    (runFrom s Cs).buf p = none := by
  intro s Cs
  induction Cs generalizing s with
  | nil => intro _ h _; exact h
  | cons c cs ih =>
    intro hall hnone hnoc
    rw [allLegalFrom_cons] at hall
    obtain ⟨hc, hcs⟩ := hall
    have hstep_none : (step s c).buf p = none := by
      cases hx : (step s c).buf p with
      | none => rfl
      | some v =>
        exfalso
        rcases Nat.lt_or_ge p (c.off + c.bytes.length) with hlt | hge
        · rcases Nat.lt_or_ge p c.off with h1 | h1
          · have hk := accept_keeps s c hc p (Or.inl h1)
            rw [hx] at hk
            rw [← hk] at hnone
            cases hnone
          · have hi : p - c.off < c.bytes.length := by omega
            have hp : p = c.off + (p - c.off) := by omega
            refine hnoc ⟨v, Or.inl ⟨p - c.off, hi, hp.symm, ?_⟩⟩
            have hset := accept_sets s c hc (p - c.off) hi
            rw [← hp] at hset
            rw [hx] at hset
            exact (Option.some.inj hset).symm
        · have hk := accept_keeps s c hc p (Or.inr hge)
          rw [hx] at hk
          rw [← hk] at hnone
          cases hnone
    rw [runFrom_cons]
    exact ih (step s c) hcs hstep_none (fun ⟨v, hv⟩ => hnoc ⟨v, Or.inr hv⟩)

/-- 缺片时无完成保证：合法运行后存在从未被覆盖且初值为空的位置，则不提交。 -/
theorem missing_chunk_no_commit (s : State) (Cs : List Chunk)
    (hall : allLegalFrom s Cs) (p : Nat) (hp : p < 40)
    (h0 : s.buf p = none) (hnocov : ¬ ∃ v, CoverTo Cs p v) :
    tryCommit (runFrom s Cs) = none := by
  exact tryCommit_missing _ p hp
    (run_uncovered_none p s Cs hall h0 hnocov)

/-- 空运行（无一片段）不提交。 -/
theorem no_chunks_no_commit (R : RunId) :
    tryCommit (runFrom (init R) []) = none := by
  refine missing_chunk_no_commit (init R) [] (by trivial) 0 (by omega) rfl ?_
  rintro ⟨v, hv⟩
  exact hv

/-- 主定理：起初获准、权限不变、合法片覆盖全部四十字节时必定提交，且解码还原原五字。 -/
theorem commit_complete (R : RunId) (E : Nat → Nat)
    (hE : ∀ w, w < 5 → E w < 256 ^ 8) (Cs : List Chunk)
    (hall : allLegalFrom (init R) Cs) (hcov : coversAll Cs E) :
    tryCommit (runFrom (init R) Cs)
        = some { runFrom (init R) Cs with done := true } ∧
      committedWords (runFrom (init R) Cs) = [E 0, E 1, E 2, E 3, E 4] := by
  have hbuf := run_buf_pointwise R E Cs hall hcov
  have hfull : full (runFrom (init R) Cs) = true :=
    full_true_of _ (fun p hp => ⟨expByte E p, hbuf p hp⟩)
  have hauth : (runFrom (init R) Cs).auth = true := by
    rw [run_auth (init R) Cs]
    rfl
  have hdone : (runFrom (init R) Cs).done = false := by
    rw [run_done (init R) Cs]
    rfl
  refine ⟨tryCommit_ok _ hdone hauth hfull, ?_⟩
  show [decAcc (runFrom (init R) Cs).buf 0 8, decAcc (runFrom (init R) Cs).buf 8 8,
      decAcc (runFrom (init R) Cs).buf 16 8, decAcc (runFrom (init R) Cs).buf 24 8,
      decAcc (runFrom (init R) Cs).buf 32 8] = [E 0, E 1, E 2, E 3, E 4]
  rw [decodeWord_eq _ E 0 (by omega) (fun p hp => hbuf p hp) (hE 0 (by omega)),
    decodeWord_eq _ E 1 (by omega) (fun p hp => hbuf p hp) (hE 1 (by omega)),
    decodeWord_eq _ E 2 (by omega) (fun p hp => hbuf p hp) (hE 2 (by omega)),
    decodeWord_eq _ E 3 (by omega) (fun p hp => hbuf p hp) (hE 3 (by omega)),
    decodeWord_eq _ E 4 (by omega) (fun p hp => hbuf p hp) (hE 4 (by omega))]

/-!撤权与更换运行编号 -/

def revoke (s : State) : State := { s with auth := false }

/-- 撤权后不得提交。 -/
theorem revoke_blocks_commit (s : State) (Cs : List Chunk) :
    tryCommit (runFrom (revoke s) Cs) = none := by
  refine tryCommit_revoked _ ?_
  rw [run_auth (revoke s) Cs]
  simp [revoke]

def newRun (s : State) (R' : RunId) : State :=
  { s with rid := R', buf := fun _ => none, done := false }

/-- 换批后旧编号片被拒收（状态不变）。 -/
theorem oldChunk_rejected (s : State) (R' : RunId) (c : Chunk) (h : c.rid ≠ R') :
    step (newRun s R') c = newRun s R' := by
  exact reject_mismatch _ c (by
    intro hc
    exact h (by rw [hc]; simp [newRun]))

theorem runFrom_const (s : State) : ∀ Cs : List Chunk,
    (∀ c ∈ Cs, step s c = s) → runFrom s Cs = s := by
  intro Cs
  induction Cs with
  | nil => intro _; rfl
  | cons c cs ih =>
    intro h
    rw [runFrom_cons, h c (List.mem_cons.mpr (Or.inl rfl)),
      ih (fun c' hc' => h c' (List.mem_cons.mpr (Or.inr hc')))]

/-- 更换运行编号后，旧编号片不得补全新批。 -/
theorem newRun_incomplete (s : State) (R' : RunId) (Cs : List Chunk)
    (hold : ∀ c ∈ Cs, c.rid ≠ R') :
    tryCommit (runFrom (newRun s R') Cs) = none := by
  have hrun : runFrom (newRun s R') Cs = newRun s R' := by
    refine runFrom_const _ Cs (fun c hc => ?_)
    exact oldChunk_rejected s R' c (hold c hc)
  rw [hrun]
  exact tryCommit_missing _ 0 (by omega) (by simp [newRun])

/-!反例：只比内容会误收迟回 -/

def naiveLegalB (s : State) (c : Chunk) : Bool :=
  decide (c.off + c.bytes.length ≤ 40) && okBytes c.bytes && ncFrom s.buf c.off c.bytes

def naiveStep (s : State) (c : Chunk) : State :=
  if naiveLegalB s c then { s with buf := writeFrom s.buf c.off c.bytes } else s

theorem naiveStep_of_legal (s : State) (c : Chunk) (h : naiveLegalB s c = true) :
    naiveStep s c = { s with buf := writeFrom s.buf c.off c.bytes } := by
  show (if naiveLegalB s c then { s with buf := writeFrom s.buf c.off c.bytes } else s)
      = { s with buf := writeFrom s.buf c.off c.bytes }
  rw [if_pos h]

/-- 正确状态机拒收迟回的旧编号片。 -/
theorem late_chunk_correct_rejects :
    step (init (RunId.mk 9 8 7 6 5 4 3 2 1))
        { rid := RunId.mk 1 2 3 4 5 6 7 8 9, off := 0, bytes := [7] }
      = init (RunId.mk 9 8 7 6 5 4 3 2 1) := by
  refine step_of_not_legal _ _ ?_
  decide

/-- 只比内容的机器会误收同一迟回片。 -/
theorem late_chunk_naive_accepts :
    (naiveStep (init (RunId.mk 9 8 7 6 5 4 3 2 1))
        { rid := RunId.mk 1 2 3 4 5 6 7 8 9, off := 0, bytes := [7] }).buf 0
      = some 7 := by
  rw [naiveStep_of_legal _ _ (by decide)]
  exact writeFrom_self (init (RunId.mk 9 8 7 6 5 4 3 2 1)).buf 0 7 []

theorem late_chunk_divergence :
    step (init (RunId.mk 9 8 7 6 5 4 3 2 1))
        { rid := RunId.mk 1 2 3 4 5 6 7 8 9, off := 0, bytes := [7] }
      ≠ naiveStep (init (RunId.mk 9 8 7 6 5 4 3 2 1))
        { rid := RunId.mk 1 2 3 4 5 6 7 8 9, off := 0, bytes := [7] } := by
  intro hc
  rw [late_chunk_correct_rejects] at hc
  have h2 := late_chunk_naive_accepts
  rw [← hc] at h2
  simp only [init] at h2
  cases h2

/-! Safe outer machine binds expected words to the run; original raw functions are internal
    building blocks, NOT the submission interface. -/
structure BoundState where
  raw : State
  expected : Nat → Nat

def beginBound (r : RunId) (e : Nat → Nat) : BoundState := ⟨init r, e⟩

def matchesExpected (s : BoundState) : Bool :=
  (List.range 40).all (fun p => decide (s.raw.buf p = some (expByte s.expected p)))

theorem matches_iff (s : BoundState) : matchesExpected s = true ↔
    ∀ p, p < 40 → s.raw.buf p = some (expByte s.expected p) := by
  simp [matchesExpected, List.all_eq_true]

def boundStep (s : BoundState) (c : Chunk) : BoundState :=
  if s.raw.auth && !s.raw.done then { s with raw := step s.raw c } else s

theorem boundStep_revoked (s : BoundState) (c : Chunk) (h : s.raw.auth = false) :
    boundStep s c = s := by simp [boundStep, h]

theorem boundStep_done (s : BoundState) (c : Chunk) (h : s.raw.done = true) :
    boundStep s c = s := by simp [boundStep, h]

theorem boundStep_active (s : BoundState) (c : Chunk)
    (ha : s.raw.auth = true) (hd : s.raw.done = false) :
    boundStep s c = { s with raw := step s.raw c } := by simp [boundStep, ha, hd]

theorem boundStep_wrongRun (s : BoundState) (c : Chunk) (h : c.rid ≠ s.raw.rid) :
    boundStep s c = s := by
  unfold boundStep
  split
  · rw [reject_mismatch s.raw c h]
  · rfl

theorem boundStep_idem (s : BoundState) (c : Chunk) (h : legalB s.raw c = true) :
    boundStep (boundStep s c) c = boundStep s c := by
  cases ha : s.raw.auth <;> cases hd : s.raw.done
  <;> simp [boundStep, ha, hd, step_auth, step_done, step_idem s.raw c h]

def boundRun (s : BoundState) : List Chunk → BoundState
  | [] => s
  | c :: cs => boundRun (boundStep s c) cs

theorem boundRun_active (s : BoundState) (cs : List Chunk)
    (ha : s.raw.auth = true) (hd : s.raw.done = false) :
    boundRun s cs = { s with raw := runFrom s.raw cs } := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    change boundRun (boundStep s c) cs = _
    rw [boundStep_active s c ha hd, ih _ (by simp [step_auth, ha]) (by simp [step_done, hd])]
    rfl

theorem boundRun_revoked (s : BoundState) (cs : List Chunk) (h : s.raw.auth = false) :
    boundRun s cs = s := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change boundRun (boundStep s c) cs = s
    rw [boundStep_revoked s c h, ih]

def boundCommit (s : BoundState) : Option BoundState :=
  if matchesExpected s then (tryCommit s.raw).map (fun raw => { s with raw := raw }) else none

theorem boundCommit_mismatch (s : BoundState) (p : Nat) (hp : p < 40)
    (h : s.raw.buf p ≠ some (expByte s.expected p)) : boundCommit s = none := by
  have hm : matchesExpected s = false := by
    cases hh : matchesExpected s with
    | false => rfl
    | true => exact False.elim (h ((matches_iff s).mp hh p hp))
  simp [boundCommit, hm]

theorem boundCommit_revoked (s : BoundState) (h : s.raw.auth = false) :
    boundCommit s = none := by simp [boundCommit, tryCommit_revoked _ h]

theorem boundCommit_once (s : BoundState) :
    boundCommit { s with raw := { s.raw with done := true } } = none := by
  simp [boundCommit, tryCommit]

theorem boundCommit_complete (r : RunId) (e : Nat → Nat)
    (he : ∀ w, w < 5 → e w < 256 ^ 8) (cs : List Chunk)
    (hl : allLegalFrom (init r) cs) (hc : coversAll cs e) :
    let s := boundRun (beginBound r e) cs
    boundCommit s = some { s with raw := { s.raw with done := true } } ∧
      committedWords s.raw = [e 0, e 1, e 2, e 3, e 4] := by
  dsimp only
  rw [boundRun_active _ _ rfl rfl]
  have hm : matchesExpected { beginBound r e with raw := runFrom (init r) cs } = true := by
    apply (matches_iff _).mpr
    exact run_buf_pointwise r e cs hl hc
  obtain ⟨hcommit, hwords⟩ := commit_complete r e he cs hl hc
  constructor
  · simp only [boundCommit, hm, beginBound] at *
    rw [hcommit]; rfl
  · exact hwords

theorem boundCommit_sound (s t : BoundState) (h : boundCommit s = some t)
    (he : ∀ w, w < 5 → s.expected w < 256 ^ 8) :
    (∀ p, p < 40 → s.raw.buf p = some (expByte s.expected p)) ∧
      s.raw.auth = true ∧ s.raw.done = false ∧ t.raw.done = true ∧
      committedWords t.raw = [s.expected 0, s.expected 1, s.expected 2, s.expected 3, s.expected 4] := by
  by_cases hm : matchesExpected s = true
  · have hb := (matches_iff s).mp hm
    by_cases ha : s.raw.auth = true
    · by_cases hd : s.raw.done = false
      · have hf := full_true_of s.raw (fun p hp => ⟨_, hb p hp⟩)
        have hc := tryCommit_ok s.raw hd ha hf
        have ht : { s with raw := { s.raw with done := true } } = t := by
          simpa [boundCommit, hm, hc] using h
        subst t
        refine ⟨hb, ha, hd, rfl, ?_⟩
        show [decAcc s.raw.buf 0 8, decAcc s.raw.buf 8 8, decAcc s.raw.buf 16 8,
          decAcc s.raw.buf 24 8, decAcc s.raw.buf 32 8] = _
        rw [decodeWord_eq _ _ 0 (by omega) hb (he 0 (by omega)),
          decodeWord_eq _ _ 1 (by omega) hb (he 1 (by omega)),
          decodeWord_eq _ _ 2 (by omega) hb (he 2 (by omega)),
          decodeWord_eq _ _ 3 (by omega) hb (he 3 (by omega)),
          decodeWord_eq _ _ 4 (by omega) hb (he 4 (by omega))]
      · have hd' : s.raw.done = true := by cases hh : s.raw.done <;> simp_all
        simp [boundCommit, hm, tryCommit_done _ hd'] at h
    · have ha' : s.raw.auth = false := by cases hh : s.raw.auth <;> simp_all
      rw [boundCommit_revoked _ ha'] at h; cases h
  · simp [boundCommit, hm] at h

theorem boundRun_wrongRuns (s : BoundState) (cs : List Chunk)
    (h : ∀ c ∈ cs, c.rid ≠ s.raw.rid) : boundRun s cs = s := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change boundRun (boundStep s c) cs = s
    rw [boundStep_wrongRun s c (h c List.mem_cons_self)]
    exact ih (fun c hc => h c (List.mem_cons_of_mem _ hc))

theorem boundCommit_missing (s : BoundState) (p : Nat) (hp : p < 40)
    (h : s.raw.buf p = none) : boundCommit s = none := by
  apply boundCommit_mismatch s p hp
  rw [h]
  simp

theorem boundNewRun_rejects_old (r : RunId) (e : Nat → Nat) (cs : List Chunk)
    (h : ∀ c ∈ cs, c.rid ≠ r) : boundCommit (boundRun (beginBound r e) cs) = none := by
  rw [boundRun_wrongRuns _ cs h]
  exact boundCommit_missing _ 0 (by omega) rfl

end ChunkedRunCommit
