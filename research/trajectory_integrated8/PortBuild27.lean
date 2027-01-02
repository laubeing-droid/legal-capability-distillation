import PortMeet26

namespace PortBuild27

open PortMeet26

-- Each socket can redirect its input or explicitly fork its integer balance.
structure Slot where
  need : Port
  out : Port
  fork : Option (Nat × Port)

structure Op where
  key : Nat
  sockets : List Slot

def produce (p : Slot) (x : Token) : State :=
  match p.fork with
  | none => [⟨p.out,x.origin,x.units⟩]
  | some (cap,q) =>
    let a := min x.units cap
    [⟨p.out,x.origin,a⟩, ⟨q,x.origin,x.units-a⟩]

theorem splitAmount (p : Slot) (x : Token) (k : Nat) :
    amount k (produce p x) = amount k [x] := by
  unfold produce
  cases p.fork with
  | none => rfl
  | some z =>
    cases z
    by_cases h : x.origin = k
    · simp only [amount,if_pos h]
      omega
    · simp [amount,h]

-- Each index is relative to the remaining list, never to emitted outputs.
structure Row where
  indices : List Nat
  emitted : State
  rest : State

def extendRow (p : Slot) (i : Nat) (x : Token) (v : Row) : Row :=
  ⟨i :: v.indices, produce p x ++ v.emitted, v.rest⟩

-- Specification by arbitrary factorization, not by a supplied list of moves.
def Wired (c : Scope) : List Slot → State → Row → Prop
  | [], s, v => v = ⟨[],[],s⟩
  | p::ps, s, v =>
    ∃ (l : State) (x : Token) (u : State) (w : Row),
      s = l ++ x::u ∧ fits c x.tag p.need = true ∧
      Wired c ps (l ++ u) w ∧ v = extendRow p l.length x w

def wire (c : Scope) : List Slot → State → List Row
  | [], s => [⟨[],[],s⟩]
  | p::ps, s =>
    (List.range s.length).flatMap fun i =>
      match s.drop i with
      | [] => []
      | x::u =>
        if fits c x.tag p.need then
          (wire c ps (s.take i ++ u)).map (extendRow p i x)
        else []

private theorem cut (l u : State) :
    (l ++ u).drop l.length = u ∧ (l ++ u).take l.length = l := by
  exact ⟨List.drop_left,List.take_left⟩

theorem wireExact (c : Scope) (ps : List Slot) (s : State) (v : Row) :
    v ∈ wire c ps s ↔ Wired c ps s v := by
  induction ps generalizing s v with
  | nil => simp [wire,Wired]
  | cons p ps ih =>
    rw [wire,Wired]
    constructor
    · intro h
      obtain ⟨i,hi,hv⟩ := List.mem_flatMap.mp h
      rw [List.mem_range] at hi
      cases hd : s.drop i with
      | nil => simp [hd] at hv
      | cons x u =>
        by_cases hf : fits c x.tag p.need = true
        · simp only [hd,if_pos hf] at hv
          obtain ⟨w,hw,he⟩ := List.mem_map.mp hv
          have hs := List.take_append_drop i s
          rw [hd] at hs
          have hl : (s.take i).length = i := by rw [List.length_take]; omega
          refine ⟨s.take i,x,u,w,hs.symm,hf,(ih _ _).mp hw,?_⟩
          rw [hl]
          exact he.symm
        · simp [hd,hf] at hv
    · rintro ⟨l,x,u,w,hs,hf,hw,he⟩
      subst s
      subst v
      refine List.mem_flatMap.mpr ⟨l.length,List.mem_range.mpr ?_,?_⟩
      · simp only [List.length_append,List.length_cons]
        omega
      · obtain ⟨hd,ht⟩ := cut l (x::u)
        simp only [hd,ht,if_pos hf]
        exact List.mem_map.mpr ⟨w,(ih _ _).mpr hw,rfl⟩

-- Exactly one live occurrence is removed per slot, even for equal tokens.
theorem noReuse (c : Scope) (ps : List Slot) (s : State) (v : Row)
    (h : Wired c ps s v) :
    v.rest.length + ps.length = s.length ∧ v.indices.length = ps.length ∧
    ∀ k, amount k (v.emitted ++ v.rest) = amount k s := by
  induction ps generalizing s v with
  | nil =>
    rw [Wired] at h
    subst v
    simp
  | cons p ps ih =>
    rw [Wired] at h
    obtain ⟨l,x,u,w,hs,_,hw,hv⟩ := h
    obtain ⟨len,inds,bal⟩ := ih (l ++ u) w hw
    subst v
    subst s
    simp only [extendRow,List.length_append,List.length_cons] at len ⊢
    refine ⟨by omega,by omega,?_⟩
    intro k
    rw [List.append_assoc,appendAmount,splitAmount,bal,appendAmount,appendAmount]
    simp only [amount]
    omega

-- Zero terminates the address. Digits 1..n record successive picks.
def mark (n key : Nat) : List Nat → Nat
  | [] => (n+1) * key
  | i::xs => (n+1) * mark n key xs + (i+1)

theorem addressBound (c : Scope) (ps : List Slot) (s : State) (v : Row)
    (h : Wired c ps s v) :
    (∀ i ∈ v.indices, i < s.length) ∧ v.emitted.length ≤ 2 * ps.length := by
  induction ps generalizing s v with
  | nil =>
    rw [Wired] at h
    subst v
    simp
  | cons p ps ih =>
    rw [Wired] at h
    obtain ⟨l,x,u,w,hs,_,hw,hv⟩ := h
    obtain ⟨digits,size⟩ := ih (l ++ u) w hw
    subst v
    subst s
    constructor
    · intro i hi
      simp only [extendRow,List.mem_cons] at hi
      simp only [List.length_append,List.length_cons]
      rcases hi with hi | hi
      · omega
      · have b := digits i hi
        rw [List.length_append] at b
        omega
    · have b : (produce p x).length ≤ 2 := by
        unfold produce
        cases p.fork with
        | none => exact Nat.le_succ _
        | some z => cases z; exact Nat.le_refl _
      simp only [extendRow,List.length_append,List.length_cons]
      omega

theorem markUnique (n a b : Nat) (x y : List Nat)
    (hx : ∀ i ∈ x, i < n) (hy : ∀ j ∈ y, j < n)
    (e : mark n a x = mark n b y) : a = b ∧ x = y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil =>
      simp only [mark] at e
      exact ⟨Nat.mul_left_cancel (Nat.succ_pos _) e,rfl⟩
    | cons j ys =>
      have hj := hy j (by simp)
      have h := congrArg (fun k => k % (n+1)) e
      simp only [mark,Nat.mul_mod_right,Nat.mul_add_mod_self_left,
        Nat.mod_eq_of_lt (show j+1 < n+1 by omega)] at h
      omega
  | cons i xs ih =>
    have hi := hx i (by simp)
    have h := congrArg (fun k => k % (n+1)) e
    cases y with
    | nil =>
      simp only [mark,Nat.mul_mod_right,Nat.mul_add_mod_self_left,
        Nat.mod_eq_of_lt (show i+1 < n+1 by omega)] at h
      omega
    | cons j ys =>
      have hj := hy j (by simp)
      simp only [mark,Nat.mul_add_mod_self_left,
        Nat.mod_eq_of_lt (show i+1 < n+1 by omega),
        Nat.mod_eq_of_lt (show j+1 < n+1 by omega)] at h
      have ij : i = j := by omega
      subst j
      simp only [mark] at e
      have tail := Nat.mul_left_cancel (Nat.succ_pos n) (Nat.add_right_cancel e)
      obtain ⟨keys,ds⟩ := ih ys (fun k hk => hx k (List.mem_cons_of_mem _ hk))
        (fun k hk => hy k (List.mem_cons_of_mem _ hk)) tail
      exact ⟨keys,congrArg (List.cons i) ds⟩

-- Whole-row encoding for the prefix-only interface. Unused tokens travel
-- unchanged. Its original legality test is retained, including grade checks.
def pack (s : State) (op : Op) (v : Row) : Move :=
  ⟨mark s.length op.key v.indices, s.map (fun x => ⟨x,x.tag⟩),
    v.emitted ++ v.rest, []⟩

theorem sourceRow (s : State) (op : Op) (v : Row) : src (pack s op v) = s := by
  change (s.map (fun x => Link.mk x x.tag)).map Link.actual ++ [] = s
  rw [List.append_nil,List.map_map]
  exact List.map_id s

abbrev Library := List Op

def Allowed (c : Scope) (ops : Library) (s : State) (e : Move) : Prop :=
  ∃ op ∈ ops, ∃ v, Wired c op.sockets s v ∧ e = pack s op v ∧ legal c e = true

def localMoves (c : Scope) (ops : Library) (s : State) : Plan :=
  (ops.flatMap fun op => (wire c op.sockets s).map (pack s op)).filter (legal c)

theorem localExact (c : Scope) (ops : Library) (s : State) (e : Move) :
    e ∈ localMoves c ops s ↔ Allowed c ops s e := by
  unfold localMoves Allowed
  rw [List.mem_filter]
  constructor
  · rintro ⟨h,hl⟩
    obtain ⟨op,ho,r⟩ := List.mem_flatMap.mp h
    obtain ⟨v,hv,he⟩ := List.mem_map.mp r
    exact ⟨op,ho,v,(wireExact _ _ _ _).mp hv,he.symm,hl⟩
  · rintro ⟨op,ho,v,hv,he,hl⟩
    exact ⟨List.mem_flatMap.mpr ⟨op,ho,List.mem_map.mpr
      ⟨v,(wireExact _ _ _ _).mpr hv,he.symm⟩⟩,hl⟩

theorem allowedSource (c : Scope) (ops : Library) (s : State) (e : Move)
    (h : Allowed c ops s e) : src e = s ∧ legal c e = true := by
  obtain ⟨op,_,v,_,he,hl⟩ := h
  exact ⟨by rw [he,sourceRow],hl⟩

-- Generate only from the initial stock and its finite-depth successors.
def build (c : Scope) (ops : Library) : Nat → State → Plan
  | 0,_ => []
  | n+1,s =>
    let es := localMoves c ops s
    es ++ es.flatMap fun e => build c ops n (dst e)

theorem builtOrigin (c : Scope) (ops : Library) (d : Nat) (s : State) (e : Move)
    (h : e ∈ build c ops d s) : Allowed c ops (src e) e := by
  induction d generalizing s with
  | zero => simp [build] at h
  | succ d ih =>
    rw [build] at h
    rcases List.mem_append.mp h with h | h
    · have a := (localExact _ _ _ _).mp h
      rw [(allowedSource _ _ _ _ a).1]
      exact a
    · obtain ⟨f,_,hf⟩ := List.mem_flatMap.mp h
      exact ih (dst f) hf

def Walk (c : Scope) (ops : Library) (s : State) : Plan → State → Prop
  | [],t => s = t
  | e::w,t => Allowed c ops s e ∧ Walk c ops (dst e) w t

private theorem weaken (c : Scope) (a b w : Plan) (s t : State)
    (sub : ∀ e ∈ a, e ∈ b) (h : Runs c a s w t) : Runs c b s w t := by
  induction w generalizing s with
  | nil => exact h
  | cons e w ih =>
    rw [Runs] at h ⊢
    exact ⟨sub e h.1,h.2.1,h.2.2.1,ih _ h.2.2.2⟩

theorem compileWalk (c : Scope) (ops : Library) (d : Nat) (s t : State) (w : Plan)
    (l : w.length ≤ d) (h : Walk c ops s w t) :
    Runs c (build c ops d s) s w t := by
  induction d generalizing s w with
  | zero =>
    cases w with
    | nil => exact h
    | cons e w => simp at l
  | succ d ih =>
    cases w with
    | nil => exact h
    | cons e w =>
      rw [Walk] at h
      have he := (localExact _ _ _ _).mpr h.1
      obtain ⟨hs,hl⟩ := allowedSource _ _ _ _ h.1
      have tail := ih (dst e) w (Nat.le_of_succ_le_succ l) h.2
      rw [Runs,build]
      refine ⟨List.mem_append.mpr (.inl he),hl,hs,?_⟩
      exact weaken c (build c ops d (dst e)) _ w (dst e) t (fun _ hf =>
        List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨e,he,hf⟩))) tail

theorem decodeWalk (c : Scope) (ops : Library) (d : Nat) (root s t : State) (w : Plan)
    (h : Runs c (build c ops d root) s w t) : Walk c ops s w t := by
  induction w generalizing s with
  | nil => exact h
  | cons e w ih =>
    rw [Runs] at h
    have a := builtOrigin _ _ _ _ _ h.1
    rw [h.2.2.1] at a
    rw [Walk]
    exact ⟨a,ih _ h.2.2.2⟩

theorem stateBound (c : Scope) (ops : Library) (s t : State) (w : Plan)
    (h : Walk c ops s w t) : t.length ≤ 2 ^ w.length * s.length := by
  induction w generalizing s with
  | nil =>
    rw [Walk] at h
    subst t
    simp
  | cons e w ih =>
    rw [Walk] at h
    obtain ⟨⟨op,_,v,hv,he,_⟩,tail⟩ := h
    have len := (noReuse _ _ _ _ hv).1
    have cap := (addressBound _ _ _ _ hv).2
    have step : (dst e).length ≤ 2 * s.length := by
      rw [he]
      simp only [dst,pack,List.append_nil,List.length_append]
      omega
    rw [List.length_cons,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (ih (dst e) tail) (Nat.mul_le_mul_left _ step)

def search (c : Scope) (ops : Library) (s t : State) (d : Nat) : List Plan :=
  bounded c (build c ops d s) s t d

theorem searchExact (c : Scope) (ops : Library) (s t : State) (d : Nat) (w : Plan) :
    w ∈ search c ops s t d ↔ w.length ≤ d ∧ Walk c ops s w t := by
  rw [search,complete]
  exact ⟨fun h => ⟨h.1,decodeWalk _ _ _ _ _ _ _ h.2⟩,
    fun h => ⟨h.1,compileWalk _ _ _ _ _ _ h.1 h.2⟩⟩

-- Pick the last and then the first occurrence. Keep the middle one.
def initial : State := [coin 0 1,coin 1 1,⟨sig 1,2,5⟩]
def branch : Op :=
  ⟨7,[⟨sig 1,sig 1,some (2,sig 1)⟩,⟨sig 1,sig 1,none⟩]⟩
def chosen : Row := ⟨[2,0],[⟨sig 1,2,2⟩,⟨sig 1,2,3⟩,coin 0 1],[coin 1 1]⟩

theorem nonPrefix :
    [pack initial branch chosen] ∈ search demo [branch] initial
      [⟨sig 1,2,2⟩,⟨sig 1,2,3⟩,coin 0 1,coin 1 1] 1 := by
  apply (searchExact _ _ _ _ _ _).mpr
  rw [Walk,Walk]
  refine ⟨by decide,⟨branch,by simp,chosen,?_,rfl,by decide⟩,rfl⟩
  unfold branch
  change Wired demo [⟨sig 1,sig 1,some (2,sig 1)⟩,⟨sig 1,sig 1,none⟩] initial chosen
  rw [Wired]
  refine ⟨[coin 0 1,coin 1 1],⟨sig 1,2,5⟩,[],⟨[0],[coin 0 1],[coin 1 1]⟩,
    rfl,by decide,?_,rfl⟩
  rw [Wired]
  exact ⟨[],coin 0 1,[coin 1 1],⟨[],[],[coin 1 1]⟩,rfl,by decide,rfl,rfl⟩

theorem cannotDouble (c : Scope) (p q : Slot) (x : Token) (r : Row) :
    r ∉ wire c [p,q] [x] := by
  intro h
  have len := (noReuse _ _ _ _ ((wireExact _ _ _ _).mp h)).1
  simp only [List.length_cons,List.length_nil] at len
  omega

end PortBuild27
