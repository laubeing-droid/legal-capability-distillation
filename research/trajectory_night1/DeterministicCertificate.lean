import FiniteObservedBisim

namespace DeterministicCertificate
open FiniteObservedBisim

structure Machine where
  states : List Nat
  observe : Nat → Protected
  step : Nat → Nat → Nat

def Closed (m : Machine) (alphabet : List Nat) :=
  ∀ s ∈ m.states, ∀ a ∈ alphabet, m.step s a ∈ m.states

def successor (l r : Machine) (p : Pair) (a : Nat) : Pair :=
  (l.step p.1 a,r.step p.2 a)

def checkSync (l r : Machine) (alphabet : List Nat) (rel : Relation) (p : Pair) : Bool :=
  decide (l.observe p.1 = r.observe p.2) &&
    alphabet.all (fun a => rel.contains (successor l r p a))

theorem sync_iff (l r : Machine) (alphabet : List Nat) (rel : Relation) (p : Pair) :
    checkSync l r alphabet rel p = true ↔
      l.observe p.1 = r.observe p.2 ∧ ∀ a ∈ alphabet, successor l r p a ∈ rel := by
  simp [checkSync,List.all_eq_true]

theorem sync_monotone (l r : Machine) (alphabet : List Nat) :
    Monotone (checkSync l r alphabet) := by
  intro x y hs p h
  obtain ⟨ho,hm⟩ := (sync_iff _ _ _ _ _).mp h
  exact (sync_iff _ _ _ _ _).mpr ⟨ho,fun a ha => hs _ (hm a ha)⟩

def runWord (m : Machine) (s : Nat) : List Nat → Nat
  | [] => s
  | a::as => runWord m (m.step s a) as

theorem successor_in_initial (l r : Machine) (alphabet : List Nat)
    (hl : Closed l alphabet) (hr : Closed r alphabet) (p : Pair)
    (hp : p ∈ initial l.states r.states) (a : Nat) (ha : a ∈ alphabet) :
    successor l r p a ∈ initial l.states r.states :=
  let h := (mem_initial _ _ _).mp hp
  (mem_initial _ _ _).mpr ⟨hl p.1 h.1 a ha,hr p.2 h.2 a ha⟩

theorem removed_pair_has_short_bad_word (l r : Machine) (alphabet : List Nat)
    (hl : Closed l alphabet) (hr : Closed r alphabet) (p : Pair)
    (hp : p ∈ initial l.states r.states) (n : Nat)
    (hn : p ∉ iterate (checkSync l r alphabet) (initial l.states r.states) n) :
    ∃ w : List Nat, w.length < n ∧ (∀ a ∈ w, a ∈ alphabet) ∧
      l.observe (runWord l p.1 w) ≠ r.observe (runWord r p.2 w) := by
  induction n generalizing p with
  | zero => exact False.elim (hn hp)
  | succ n ih =>
      by_cases hm : p ∈ iterate (checkSync l r alphabet) (initial l.states r.states) n
      · by_cases ho : l.observe p.1 = r.observe p.2
        · have missing : ∃ a ∈ alphabet,
              successor l r p a ∉ iterate (checkSync l r alphabet) (initial l.states r.states) n := by
            apply Classical.byContradiction
            intro h
            apply hn
            apply List.mem_filter.mpr
            refine ⟨hm,(sync_iff _ _ _ _ _).mpr ⟨ho,?_⟩⟩
            intro a ha
            exact Classical.byContradiction (fun hmem => h ⟨a,ha,hmem⟩)
          obtain ⟨a,ha,hnot⟩ := missing
          obtain ⟨w,hw,hal,hbad⟩ := ih _ (successor_in_initial _ _ _ hl hr _ hp _ ha) hnot
          refine ⟨a::w,by simp; omega,?_,hbad⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl|hx
          · exact ha
          · exact hal _ hx
        · exact ⟨[],by simp,by simp,ho⟩
      · obtain ⟨w,hw,hal,hbad⟩ := ih _ hp hm
        exact ⟨w,by omega,hal,hbad⟩

def words (alphabet : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => [] :: alphabet.flatMap (fun a => (words alphabet n).map fun w => a::w)

theorem words_complete (alphabet : List Nat) (n : Nat) (w : List Nat) :
    w ∈ words alphabet n ↔ w.length ≤ n ∧ ∀ a ∈ w, a ∈ alphabet := by
  induction n generalizing w with
  | zero => cases w <;> simp [words]
  | succ n ih =>
      cases w with
      | nil => simp [words]
      | cons x xs =>
          simp only [words,List.mem_cons,List.cons_ne_nil,false_or,List.mem_flatMap,
            List.mem_map,List.cons.injEq,List.length_cons]
          constructor
          · rintro ⟨a,ha,ws,hw,rfl,rfl⟩
            obtain ⟨hl,hm⟩ := (ih _).mp hw
            refine ⟨by omega,?_⟩
            intro b hb
            rcases hb with rfl|hb
            · exact ha
            · exact hm _ hb
          · rintro ⟨hl,hm⟩
            refine ⟨x,hm _ (by simp),xs,(ih _).mpr ⟨by omega,?_⟩,rfl,rfl⟩
            exact fun b hb => hm _ (Or.inr hb)

def finiteTest (l r : Machine) (alphabet : List Nat) (p : Pair) : Bool :=
  (words alphabet (initial l.states r.states).length).all (fun w =>
    decide (l.observe (runWord l p.1 w) = r.observe (runWord r p.2 w)))

def certificate (l r : Machine) (alphabet : List Nat) :=
  solve (checkSync l r alphabet) (initial l.states r.states)

theorem failed_certificate_short_witness (l r : Machine) (alphabet : List Nat)
    (hl : Closed l alphabet) (hr : Closed r alphabet) (p : Pair)
    (hp : p ∈ initial l.states r.states) (h : p ∉ certificate l r alphabet) :
    ∃ w ∈ words alphabet (initial l.states r.states).length,
      l.observe (runWord l p.1 w) ≠ r.observe (runWord r p.2 w) := by
  obtain ⟨w,hsize,hwords,hdiff⟩ := removed_pair_has_short_bad_word _ _ _ hl hr _ hp _ h
  exact ⟨w,(words_complete _ _ _).mpr ⟨by omega,hwords⟩,hdiff⟩

theorem certificate_all_words_equal (l r : Machine) (alphabet : List Nat)
    (p : Pair) (hp : p ∈ certificate l r alphabet)
    (w : List Nat) (hw : ∀ a ∈ w, a ∈ alphabet) :
    l.observe (runWord l p.1 w) = r.observe (runWord r p.2 w) := by
  have hstable := (solve_exact (checkSync l r alphabet) (initial l.states r.states)
    (sync_monotone _ _ _)).1
  have hlocal : ∀ q ∈ certificate l r alphabet, checkSync l r alphabet (certificate l r alphabet) q = true :=
    (stable_iff _ _).mp hstable
  induction w generalizing p with
  | nil => exact ((sync_iff _ _ _ _ _).mp (hlocal p hp)).1
  | cons a as ih =>
      have hnext := ((sync_iff _ _ _ _ _).mp (hlocal p hp)).2 a (hw a (by simp))
      exact ih _ hnext (fun b hb => hw b (List.mem_cons_of_mem _ hb))

theorem finite_certificate_exact (l r : Machine) (alphabet : List Nat)
    (hl : Closed l alphabet) (hr : Closed r alphabet) (p : Pair)
    (hp : p ∈ initial l.states r.states) :
    finiteTest l r alphabet p = true ↔ p ∈ certificate l r alphabet := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    obtain ⟨w,hw,hbad⟩ := failed_certificate_short_witness _ _ _ hl hr _ hp hn
    have ht := (List.all_eq_true.mp h) w hw
    exact hbad (of_decide_eq_true ht)
  · intro h
    apply List.all_eq_true.mpr
    intro w hw
    exact decide_eq_true (certificate_all_words_equal _ _ _ _ h _ ((words_complete _ _ _).mp hw).2)

def chain (bound : Nat) (different : Bool) : Machine :=
  ⟨List.range (bound+1),fun x => ⟨if different && x == bound then 1 else 0,[],0,none⟩,
    fun x _ => min (x+1) bound⟩

theorem run_chain (bound : Nat) (different : Bool) (s : Nat)
    (hs : s ≤ bound) (w : List Nat) :
    runWord (chain bound different) s w = min (s+w.length) bound := by
  induction w generalizing s with
  | nil => simp [runWord,Nat.min_eq_left hs]
  | cons a as ih =>
      change runWord (chain bound different) (min (s+1) bound) as = _
      rw [ih _ (by omega)]
      simp only [List.length_cons]
      omega

theorem finite_depth_not_enough (n : Nat) :
    (∀ w : List Nat, w.length ≤ n →
      (chain (n+1) false).observe (runWord (chain (n+1) false) 0 w) =
      (chain (n+1) true).observe (runWord (chain (n+1) true) 0 w)) ∧
    let w := List.replicate (n+1) 0
    (chain (n+1) false).observe (runWord (chain (n+1) false) 0 w) ≠
      (chain (n+1) true).observe (runWord (chain (n+1) true) 0 w) := by
  constructor
  · intro w hw
    rw [run_chain _ _ _ (by omega),run_chain _ _ _ (by omega)]
    have hn : min w.length (n+1) ≠ n+1 := by omega
    simp [chain,hn]
  · dsimp only
    rw [run_chain _ _ _ (by omega),run_chain _ _ _ (by omega)]
    simp [chain]

end DeterministicCertificate
