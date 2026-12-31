import Init

namespace Triangle18

inductive Colour where
  | red | green | blue
  deriving DecidableEq

abbrev Vertex := Nat × Colour
abbrev Word := List Colour

-- Each coordinate labels one triangle. A colour labels a vertex or,
-- independently, the opposite edge. Edge IDs have no direction.
def labels : Nat → List Vertex
  | 0 => []
  | n+1 => (n,.red)::(n,.green)::(n,.blue)::labels n

def adj (x y : Vertex) := x.1 = y.1 ∧ x.2 ≠ y.2
def joins (e x y : Vertex) :=
  e.1 = x.1 ∧ e.1 = y.1 ∧ x.2 ≠ y.2 ∧ x.2 ≠ e.2 ∧ y.2 ≠ e.2

theorem inventory (n : Nat) (x : Vertex) : x ∈ labels n ↔ x.1 < n := by
  rcases x with ⟨i,d⟩
  induction n with
  | zero => simp [labels]
  | succ n ih =>
    rw [labels,List.mem_cons,List.mem_cons,List.mem_cons,ih]
    cases d <;> simp <;> omega

theorem size (n : Nat) : (labels n).Nodup ∧ (labels n).length = 3*n := by
  induction n with
  | zero => simp [labels]
  | succ n ih =>
    simp [labels,inventory,ih.1,ih.2]
    omega

private theorem opposite (u v : Colour) (diff : u ≠ v) :
    ∃ w, u ≠ w ∧ v ≠ w ∧ ∀ t, u ≠ t → v ≠ t → t = w := by
  cases u <;> cases v <;> try contradiction
  all_goals
    first
    | exact ⟨.red,by decide,by decide,fun t => by cases t <;> simp⟩
    | exact ⟨.green,by decide,by decide,fun t => by cases t <;> simp⟩
    | exact ⟨.blue,by decide,by decide,fun t => by cases t <;> simp⟩

theorem edge (n : Nat) (x y : Vertex) :
    (x ∈ labels n ∧ y ∈ labels n ∧ adj x y) ↔
    ∃ e ∈ labels n, joins e x y ∧ ∀ f, joins f x y → f = e := by
  constructor
  · rintro ⟨hx,_,xy,diff⟩
    obtain ⟨w,l,r,k⟩ := opposite _ _ diff
    exact ⟨(x.1,w),(inventory n _).mpr ((inventory n x).mp hx),
      ⟨rfl,xy,diff,l,r⟩,fun f h => Prod.ext h.1 (k _ h.2.2.2.1 h.2.2.2.2)⟩
  · rintro ⟨e,he,⟨ex,ey,d,_,_⟩,_⟩
    have bound := (inventory _ _).mp he
    exact ⟨(inventory _ _).mpr (ex ▸ bound),(inventory _ _).mpr (ey ▸ bound),ex.symm.trans ey,d⟩

theorem realized (n : Nat) (e : Vertex) (he : e ∈ labels n) :
    ∃ x ∈ labels n, ∃ y ∈ labels n, joins e x y := by
  rcases e with ⟨i,c⟩
  have v : ∀ d, (i,d) ∈ labels n := fun _ => (inventory _ _).mpr ((inventory _ (i,c)).mp he)
  cases c with
  | red => exact ⟨_,v .green,_,v .blue,by simp [joins]⟩
  | green => exact ⟨_,v .red,_,v .blue,by simp [joins]⟩
  | blue => exact ⟨_,v .red,_,v .green,by simp [joins]⟩

def independent (n : Nat) (s : Vertex → Prop) :=
  (∀ x, s x → x.1 < n) ∧ ∀ x y, s x → s y → ¬ adj x y

def maximal (n : Nat) (s : Vertex → Prop) :=
  independent n s ∧ ∀ t, independent n t → (∀ x, s x → t x) → ∀ x, t x → s x

theorem saturation (n : Nat) (s : Vertex → Prop) :
    maximal n s ↔ independent n s ∧ ∀ i, i < n → ∃ c, s (i,c) := by
  constructor
  · rintro ⟨ind,sat⟩
    refine ⟨ind,?_⟩
    intro i hi
    apply Classical.byContradiction
    intro bad
    have ne : ∀ x, s x → x.1 ≠ i := by
      rintro ⟨j,c⟩ h eq
      change j = i at eq
      subst j
      exact bad ⟨c,h⟩
    let t := fun x => s x ∨ x = (i,Colour.red)
    have spare : independent n t := by
      constructor
      · rintro x (h|rfl)
        · exact ind.1 x h
        · exact hi
      · rintro x y (a|rfl) (b|rfl) conflict
        · exact ind.2 x y a b conflict
        · exact ne x a conflict.1
        · exact ne y b conflict.1.symm
        · exact conflict.2 rfl
    exact bad ⟨.red,sat t spare (fun _ h => .inl h) _ (.inr rfl)⟩
  · rintro ⟨ind,full⟩
    refine ⟨ind,?_⟩
    rintro t valid sub ⟨i,d⟩ hit
    obtain ⟨c,hc⟩ := full i (valid.1 _ hit)
    have eq : d = c := by
      apply Classical.byContradiction
      exact fun bad => valid.2 _ _ hit (sub _ hc) ⟨rfl,bad⟩
    exact eq.symm ▸ hc

def pick (w : Word) (v : Vertex) := w[v.1]? = some v.2

theorem onePerRow (n : Nat) (w : Word) (len : w.length = n) :
    maximal n (pick w) := by
  rw [saturation]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x h
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
    omega
  · intro x y hx hy a
    unfold pick at hx hy
    rw [a.1] at hx
    exact a.2 (Option.some.inj (hx.symm.trans hy))
  · intro i hi
    have b : i < w.length := by omega
    exact ⟨w[i],List.getElem?_eq_getElem b⟩

theorem encode (n : Nat) (s : Vertex → Prop) (h : maximal n s) :
    ∃ w : Word, w.length = n ∧ ∀ x, pick w x ↔ s x := by
  let f : Fin n → Colour := fun i => Classical.choose (((saturation _ _).mp h).2 i i.isLt)
  have ok (i : Fin n) : s (i.val,f i) := Classical.choose_spec (((saturation _ _).mp h).2 i i.isLt)
  refine ⟨List.ofFn f,List.length_ofFn,?_⟩
  rintro ⟨i,c⟩
  change ((List.ofFn f)[i]? = some c ↔ s (i,c))
  rw [List.getElem?_ofFn]
  split
  · rename_i hi
    have m := ok ⟨i,hi⟩
    constructor
    · intro eq
      exact (Option.some.inj eq) ▸ m
    · intro z
      apply congrArg some
      apply Classical.byContradiction
      exact fun bad => h.1.2 _ _ m z ⟨rfl,bad⟩
  · rename_i hi
    exact ⟨(fun e => nomatch e),fun z => False.elim (hi (h.1.1 (i,c) z))⟩

theorem distinct (u v : Word) (same : ∀ x, pick u x ↔ pick v x) : u = v := by
  apply List.ext_getElem?
  intro i
  cases hu : u[i]? with
  | some c => exact ((same (i,c)).mp hu).symm
  | none =>
    cases hv : v[i]? with
    | none => rfl
    | some c =>
      have clash : u[i]? = some c := (same (i,c)).mpr hv
      rw [hu] at clash
      contradiction

def plans : Nat → List Word
  | 0 => [[]]
  | n+1 =>
    let t := plans n
    (t.map (.red::·)) ++ (t.map (.green::·)) ++ (t.map (.blue::·))

theorem generated (n : Nat) (w : Word) : w ∈ plans n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [plans]
  | succ n ih =>
    cases w with
    | nil => simp [plans]
    | cons c cs => cases c <;> simp [plans,ih]

theorem exactCount (n : Nat) : (plans n).Nodup ∧ (plans n).length = 3^n := by
  induction n with
  | zero => simp [plans]
  | succ n ih =>
    have nd (c : Colour) : ((plans n).map (c::·)).Nodup :=
      List.pairwise_map.mpr (List.Pairwise.imp (fun m e => m (List.cons.inj e).2) ih.1)
    simp [plans,List.nodup_append,nd,ih.2,Nat.pow_succ]
    grind

theorem solutions (n : Nat) (s : Vertex → Prop) :
    maximal n s ↔ ∃ w ∈ plans n, ∀ x, pick w x ↔ s x := by
  constructor
  · intro h
    obtain ⟨w,e,k⟩ := encode n s h
    exact ⟨w,(generated _ _).mpr e,k⟩
  · rintro ⟨w,m,h⟩
    have eq : pick w = s := funext (fun x => propext (h x))
    exact eq ▸ onePerRow n w ((generated _ _).mp m)

private theorem eraseFee {B : Type} [DecidableEq B] (cost : B → Nat) (ys : List B)
    (y : B) (h : y ∈ ys) :
    (ys.map cost).sum = cost y + ((ys.erase y).map cost).sum := by
  induction ys with
  | nil => simp at h
  | cons z zs ih =>
    by_cases eq : z = y
    · subst z
      simp
    · have m := (List.mem_cons.mp h).resolve_left (Ne.symm eq)
      rw [List.erase_cons_tail (by simp [eq])]
      simp only [List.map_cons,List.sum_cons,ih m]
      omega

-- Any record can represent at most one alternative. There may be
-- duplicates or unmatched extra records. Charge only the needed ones.
private theorem cover {A B : Type} [DecidableEq B]
    (matchesRow : A → B → Prop) (cost : B → Nat) (k : Nat)
    (eq : ∀ a b y, matchesRow a y → matchesRow b y → a = b)
    (xs : List A) (ys : List B) (nd : xs.Nodup)
    (full : ∀ x ∈ xs, ∃ y ∈ ys, matchesRow x y ∧ k ≤ cost y) :
    xs.length ≤ ys.length ∧ xs.length * k ≤ (ys.map cost).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨y,hy,w,c⟩ := full x (by simp)
    obtain ⟨notin,tail⟩ := List.nodup_cons.mp nd
    have rest : ∀ z ∈ xs, ∃ b ∈ ys.erase y, matchesRow z b ∧ k ≤ cost b := by
      intro z hz
      obtain ⟨b,hb,u,v⟩ := full z (List.mem_cons_of_mem _ hz)
      have ne : b ≠ y := by
        rintro rfl
        exact notin ((eq z x _ u w) ▸ hz)
      exact ⟨b,(List.mem_erase_of_ne ne).mpr hb,u,v⟩
    obtain ⟨a,b⟩ := ih _ tail rest
    have := List.length_pos_of_mem hy
    rw [List.length_erase_of_mem hy] at a
    rw [eraseFee cost ys y hy, List.length_cons, Nat.succ_mul]
    omega

-- The decoder returns one set per record. A symbolic expression for a
-- family is outside the explicit output interface.
def complete {B : Type} (n : Nat) (decode : B → Vertex → Prop) (out : List B) :=
  ∀ s, maximal n s → ∃ y ∈ out, ∀ v, s v ↔ decode y v

theorem outputLower {B : Type} [DecidableEq B] (n : Nat)
    (decode : B → Vertex → Prop) (out : List B)
    (full : complete n decode out) (cost : B → Nat) (k : Nat)
    (per : ∀ y, maximal n (decode y) → k ≤ cost y) :
    3^n ≤ out.length ∧ 3^n*k ≤ (out.map cost).sum := by
  let ex := fun (w : Word) (y : B) => ∀ v, pick w v ↔ decode y v
  have unique : ∀ a b y, ex a y → ex b y → a = b := by
    intro a b y ha hb
    exact distinct a b (fun x => (ha x).trans (hb x).symm)
  rw [← (exactCount n).2]
  apply cover ex cost k unique _ _ (exactCount n).1
  intro w hw
  have ok := onePerRow n w ((generated _ _).mp hw)
  obtain ⟨y,h,e⟩ := full _ ok
  have eq : pick w = decode y := funext (fun x => propext (e x))
  exact ⟨y,h,e,per _ (eq ▸ ok)⟩

abbrev Row := List Vertex
def asSet (row : Row) (v : Vertex) := v ∈ row

theorem explicitLower (n : Nat) (out : List Row) (full : complete n asSet out) :
    3^n ≤ out.length ∧ 3^n*n ≤ (out.map List.length).sum := by
  apply outputLower n asSet out full List.length n
  intro y hy
  have index := cover (fun (i : Nat) (x : Vertex) => i = x.1) (fun _ => 0) 0
    (fun _ _ _ a b => a.trans b.symm) (List.range n) y List.nodup_range
  rw [← List.length_range (n:=n)]
  apply And.left
  apply index
  intro i hi
  obtain ⟨c,h⟩ := ((saturation _ _).mp hy).2 i (List.mem_range.mp hi)
  exact ⟨(i,c),h,rfl,Nat.le_refl _⟩

def expand (w : Word) : Row := List.ofFn (fun i : Fin w.length => (i.val,w[i.val]))

theorem expanded (w : Word) (x : Vertex) : pick w x ↔ asSet (expand w) x := by
  unfold asSet expand
  rw [List.mem_ofFn]
  rcases x with ⟨i,c⟩
  change w[i]? = some c ↔ ∃ j : Fin w.length, (j.val,w[j.val]) = (i,c)
  constructor
  · intro h
    obtain ⟨hi,e⟩ := List.getElem?_eq_some_iff.mp h
    exact ⟨⟨i,hi⟩,Prod.ext rfl e⟩
  · rintro ⟨⟨j,hj⟩,eq⟩
    simp at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact List.getElem?_eq_getElem hj

def enumerate (n : Nat) := (plans n).map expand

private theorem volume (n : Nat) (ws : List Word) (ok : ∀ w ∈ ws, w.length = n) :
    ((ws.map expand).map List.length).sum = ws.length*n := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have m := ok w (by simp)
    have t := ih (fun y hy => ok y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,t,List.length_cons,Nat.succ_mul]
    simp [expand,m,Nat.add_comm]

theorem tight (n : Nat) :
    complete n asSet (enumerate n) ∧
    (∀ r ∈ enumerate n, maximal n (asSet r)) ∧
    (enumerate n).length = 3^n ∧
    ((enumerate n).map List.length).sum = 3^n*n := by
  refine ⟨?_,?_,?_,?_⟩
  · intro s hs
    obtain ⟨w,m,e⟩ := (solutions n s).mp hs
    exact ⟨expand w,List.mem_map.mpr ⟨w,m,rfl⟩,fun x => (e x).symm.trans (expanded w x)⟩
  · intro r hr
    obtain ⟨w,m,rfl⟩ := List.mem_map.mp hr
    exact (solutions n _).mpr ⟨w,m,expanded w⟩
  · simp [enumerate,(exactCount n).2]
  · exact (volume n _ (fun w h => (generated n w).mp h)).trans
      (congrArg (· * n) (exactCount n).2)

theorem ten (out : List Row) (full : complete 10 asSet out) :
    (labels 10).length = 30 ∧ (plans 10).length = 59049 ∧
    59049 ≤ out.length ∧ 590490 ≤ (out.map List.length).sum := by
  exact ⟨(size 10).2,(exactCount 10).2,explicitLower 10 out full⟩

private theorem growth (n : Nat) : n*n < 3^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases h : n ≤ 1
    · have a : n = 0 ∨ n = 1 := by omega
      rcases a with rfl|rfl <;> decide
    · have q := Nat.mul_le_mul_right n (show 2 ≤ n by omega)
      rw [Nat.pow_succ]
      simp only [Nat.succ_mul,Nat.mul_succ]
      omega

-- There is no uniform affine output bound in vertices plus edges.
theorem noLinear {B : Type} [DecidableEq B] (decode : Nat → B → Vertex → Prop)
    (out : Nat → List B) (full : ∀ n, complete n (decode n) (out n)) (k c : Nat) :
    ∃ n, k * ((labels n).length + (labels n).length) + c < (out n).length := by
  let n := 6*k + c + 1
  have lb := (outputLower n _ _ (full n) (fun _ => 0) 0 (fun _ _ => Nat.le_refl _)).1
  have pos : 1 ≤ n := by unfold n; omega
  have add := Nat.mul_le_mul_left c pos
  have eq : n*n = k*(3*n + 3*n) + c*n + n := by unfold n; grind
  refine ⟨n,?_⟩
  rw [(size n).2]
  have := growth n
  omega

-- One selected vertex per group. Each one consumes one unit of the
-- same pool. Capacity two passes every pair but rejects three.
theorem pooled :
    let w : Word := [.red,.red,.red]
    maximal 3 (pick w) ∧
    (∀ x y, pick w x → pick w y → x ≠ y → ¬ adj x y ∧ [x,y].length ≤ 2) ∧
    2 < (expand w).length := by
  intro w
  have h := onePerRow 3 w rfl
  exact ⟨h,fun x y hx hy _ => ⟨h.1.2 x y hx hy,Nat.le_refl _⟩,by simp [expand,w]⟩

end Triangle18
