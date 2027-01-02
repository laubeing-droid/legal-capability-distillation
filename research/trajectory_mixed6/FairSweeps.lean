import ScopeSix
namespace FairSweeps
open ScopeSix

variable {A : Type} {n : Nat}
abbrev State (A : Type) (n : Nat) := Fin n → A
abbrev Schedule (n : Nat) := List (List (Fin n))
variable (d : Domain A) (f : State A n → State A n)

def monotonic := ∀ x y, below d x y → below d (f x) (f y)
def minimal (x : State A n) :=
  f x = x ∧ ∀ z, below d (f z) z → below d x z

def write (x : State A n) (i j : Fin n) := if i = j then f x i else x j
def pass (x : State A n) (is : List (Fin n)) := is.foldl (write f) x
def applyAll (x : State A n) (ss : Schedule n) := ss.foldl (pass f) x

def fair (ss : Schedule n) :=
  (tests d n).length ≤ ss.length ∧ ∀ is ∈ ss, ∀ i, i ∈ is

theorem sweep (mono : monotonic d f) (is : List (Fin n)) (x : State A n)
    (up : below d x (f x)) :
    let y := pass f x is
    below d x y ∧ below d y (f y) ∧
    (∀ i ∈ is, d.le (f x i) (y i)) ∧
    (∀ z, below d x z → below d (f z) z → below d y z) := by
  induction is generalizing x with
  | nil => exact ⟨fun _ => d.refl _,up,by simp,fun _ h _ => h⟩
  | cons a is ih =>
    let y := write f x a
    have xy : below d x y := by
      intro i
      by_cases e : a = i
      · subst i; simpa [y,write] using up a
      · simp only [y,write,if_neg e]; exact d.refl _
    have fy := mono x y xy
    have step : below d y (f y) := by
      intro i
      by_cases e : a = i
      · subst i; simpa [y,write] using fy a
      · simp only [y,write,if_neg e]
        exact d.trans (up i) (fy i)
    obtain ⟨u,v,k,l⟩ := ih y step
    refine ⟨fun i => d.trans (xy i) (u i),v,?_,?_⟩
    · intro i m
      rcases List.mem_cons.mp m with e|h
      · subst i
        have h := u a
        rw [show y a = f x a by simp [y,write]] at h
        exact h
      · exact d.trans (fy i) (k i h)
    · intro z xz hz
      apply l z _ hz
      intro i
      by_cases e : a = i
      · subst i
        rw [show y a = f x a by simp [y,write]]
        exact d.trans (mono _ _ xz a) (hz a)
      · simp only [y,write,if_neg e]
        exact xz i

theorem bounded (mono : monotonic d f) (ss : Schedule n) (complete : fair d ss) :
    minimal d f (applyAll f (fun _ => d.bot) ss) := by
  have aux (plans : Schedule n) (x : State A n)
      (up : below d x (f x)) (lo : ∀ z, below d (f z) z → below d x z)
      (bound : (tests d n).length ≤ mass d x + plans.length)
      (all : ∀ is ∈ plans, ∀ i, i ∈ is) : minimal d f (applyAll f x plans) := by
    induction plans generalizing x with
    | nil =>
      have h : mass d (f x) ≤ mass d x :=
        Nat.le_trans (List.length_filter_le _ _) (by simpa using bound)
      have back := (countOrder _ _ _ ((reflects (d:=d) _ _).mp up)).2 h
      exact ⟨funext (fun i => d.antisym (((reflects (d:=d) _ _).mpr back) i) (up i)),lo⟩
    | cons is plans ih =>
      obtain ⟨inc,stay,each,lowest⟩ := sweep d f mono is x up
      let y := pass f x is
      have pre : ∀ z, below d (f z) z → below d y z :=
        fun z hz => lowest z (lo z hz) hz
      by_cases strict : mass d x < mass d y
      · apply ih y stay pre _ (fun js m => all js (List.mem_cons_of_mem _ m))
        rw [List.length_cons] at bound
        omega
      · have back := (countOrder _ _ _ ((reflects (d:=d) _ _).mp inc)).2 (Nat.le_of_not_lt strict)
        have yx : below d y x := (reflects _ _).mpr back
        have equal : y = x := funext fun i => d.antisym (yx i) (inc i)
        have fx : f x = x :=
          funext fun i => d.antisym (d.trans (each i (all is List.mem_cons_self i)) (yx i)) (up i)
        have stable (zs : Schedule n) : applyAll f x zs = x := by
          have same (js : List (Fin n)) : pass f x js = x := by
            have step (a : Fin n) : write f x a = x := by
              funext i
              simp [write,fx]
              grind
            induction js <;> simp_all only [pass,List.foldl_nil,List.foldl_cons]
          induction zs <;> simp_all only [applyAll,List.foldl_nil,List.foldl_cons]
        change minimal d f (applyAll f y plans)
        rw [equal,stable]
        exact ⟨fx,lo⟩
  exact aux ss _ (fun _ => d.low _) (fun _ _ _ => d.low _)
    (Nat.le_trans complete.1 (Nat.le_add_left _ _)) complete.2

theorem independent (mono : monotonic d f) (s t : Schedule n) (hs : fair d s) (ht : fair d t) :
    applyAll f (fun _ => d.bot) s = applyAll f (fun _ => d.bot) t := by
  obtain ⟨a,b⟩ := bounded d f mono s hs
  obtain ⟨c,e⟩ := bounded d f mono t ht
  exact funext fun i => d.antisym (b _ (by rw [c]; exact fun _ => d.refl _) i)
    (e _ (by rw [a]; exact fun _ => d.refl _) i)

theorem scopeSchedule (es : List (Edge d n)) (seed : State A n) (ss : Schedule n)
    (hs : fair d ss) :
    applyAll (flow es seed) (fun _ => d.bot) ss = solve es seed := by
  obtain ⟨a,b⟩ := bounded d _ (monotone es seed) ss hs
  obtain ⟨c,e⟩ := least es seed
  exact funext fun i => d.antisym (b _ (by rw [c]; exact fun _ => d.refl _) i)
    (e _ (by rw [a]; exact fun _ => d.refl _) i)


def agrees (fixedRegion : Fin n → Prop) (x y : State A n) :=
  ∀ i, fixedRegion i → x i = y i

theorem cut (fixedRegion : Fin n → Prop) (g : State A n → State A n)
    (x y : State A n) (hx : minimal d f x) (hy : minimal d g y)
    (same : ∀ a b, agrees fixedRegion a b → agrees fixedRegion (f a) (g b)) :
    agrees fixedRegion x y := by
  classical
  have one (u v : State A n → State A n) (a b : State A n)
      (minA : minimal d u a) (fixed : v b = b)
      (loc : ∀ c z, agrees fixedRegion c z → agrees fixedRegion (u c) (v z)) :
      ∀ i, fixedRegion i → d.le (a i) (b i) := by
    let z := fun i => if fixedRegion i then b i else d.top
    have eq : agrees fixedRegion z b := fun i p => if_pos p
    have pre : below d (u z) z := by
      intro i
      by_cases p : fixedRegion i
      · rw [loc z b eq i p,fixed,eq i p]
        exact d.refl _
      · simp only [z,if_neg p]
        exact d.high _
    intro i p
    rw [← eq i p]
    exact minA.2 z pre i
  intro i p
  exact d.antisym (one f g x y hx hy.1 same i p)
    (one g f y x hy hx.1 (fun a b eq j e => (same b a (fun k m => (eq k m).symm) j e).symm) i p)

theorem noEscape (g : State A n → State A n) (mf : monotonic d f) (mg : monotonic d g)
    (s t : Schedule n) (hs : fair d s) (ht : fair d t)
    {B : Type} {scope : Domain B} (es : List (Edge scope n)) (seed : State B n)
    (loc : ∀ a b i, seed i = scope.bot →
      (∀ e ∈ es, e.dst = i → a e.src = b e.src) → f a i = g b i)
    (i : Fin n) (diff : applyAll f (fun _ => d.bot) s i ≠ applyAll g (fun _ => d.bot) t i) :
    Path es seed i := by
  apply Classical.byContradiction
  intro outside
  apply diff
  apply cut d f (fun j => ¬ Path es seed j) g _ _
    (bounded d f mf s hs) (bounded d g mg t ht) _ i outside
  intro a b eq j out
  apply loc a b j
  · exact Classical.byContradiction fun h => out (.initial j h)
  · intro e he dest
    exact eq _ fun p => out (dest ▸ Path.next e he p)


-- Positive and defeated bits are ordered by information, never by the truth value.
abbrev Labels (n : Nat) := State (Bool → Bool) n
def coherent (x : Labels n) := ∀ i, x i true = true → x i false = false

structure Attacks (n : Nat) where
  parents : Fin n → List (Fin n)
  rank : Fin n → Nat

def rivals (r : Attacks n) (i : Fin n) :=
  (r.parents i).filter fun j => decide (r.rank i ≤ r.rank j)

def label (r : Attacks n) (log : List (Fin n)) (x : Labels n) (i : Fin n) (side : Bool) :=
  if side then decide (i ∈ log) && (rivals r i).all (fun j => x j false)
  else decide (i ∉ log) || (rivals r i).any (fun j => x j true)

theorem increasing (r : Attacks n) (log : List (Fin n)) :
    monotonic two (label r log) := by
  intro x y le i b h
  cases b
  · simp [label,List.any_eq_true] at h ⊢
    rcases h with m|⟨j,k,l⟩
    · exact .inl m
    · exact .inr ⟨j,k,le j true l⟩
  · simp [label,List.all_eq_true] at h ⊢
    exact ⟨h.1,fun j m => le j false (h.2 j m)⟩

theorem consistent (r : Attacks n) (log : List (Fin n)) (s : Schedule n) :
    coherent (applyAll (label r log) (fun _ => two.bot) s) := by
  have update (x : Labels n) (h : coherent x) (i : Fin n) :
      coherent (write (label r log) x i) := by
    intro j
    by_cases e : i = j
    · subst j
      simp only [write,if_true,label,if_false,Bool.false_eq_true,Bool.and_eq_true,
        decide_eq_true_eq,List.all_eq_true,Bool.or_eq_false_iff,decide_eq_false_iff_not,
        List.any_eq_false]
      rintro ⟨mem,a⟩
      refine ⟨by simp [mem],?_⟩
      intro k m
      intro b
      have c := h k b
      rw [a k m] at c
      contradiction
    · simpa [write,e] using h j
  have sweepOK (xs : List (Fin n)) (x : Labels n) (h : coherent x) :
      coherent (pass (label r log) x xs) := by
    induction xs generalizing x with
    | nil => exact h
    | cons a _ ih => exact ih _ (update _ h a)
  have all (x : Labels n) (h : coherent x) : coherent (applyAll (label r log) x s) := by
    induction s generalizing x with
    | nil => exact h
    | cons a _ ih => exact ih _ (sweepOK _ _ h)
  exact all _ (fun _ _ => rfl)

theorem arrival (r : Attacks n) (a b : List (Fin n)) (same : ∀ i, i ∈ a ↔ i ∈ b)
    (s t : Schedule n) (hs : fair two s) (ht : fair two t) :
    applyAll (label r a) (fun _ => two.bot) s =
      applyAll (label r b) (fun _ => two.bot) t := by
  have eq : label r a = label r b := by funext x i v; simp [label,same]
  rw [eq]
  exact independent two _ (increasing r b) s t hs ht

theorem alternative :
    let r : Attacks 2 := ⟨fun i => if i = 0 then [1] else [0],fun _ => 0⟩
    let f := label r [0,1]
    let x := fun (i : Fin 2) (b : Bool) => decide ((i = 0) ↔ b = true)
    let y := fun (i : Fin 2) (b : Bool) => decide ((i = 1) ↔ b = true)
    f (fun _ => two.bot) = (fun _ => two.bot) ∧ f x = x ∧ f y = y ∧ x 0 true ≠ y 0 true := by
  dsimp only
  refine ⟨?_,?_,?_,by decide⟩ <;> funext i b <;>
    have h : i = 0 ∨ i = 1 := by omega
  all_goals rcases h with rfl|rfl <;> cases b <;> decide

end FairSweeps
