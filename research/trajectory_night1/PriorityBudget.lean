import PriorityResume
namespace PriorityBudget
open PriorityResume

def IsPaused : Outcome → Prop
  | .paused _ => True
  | _ => False

theorem selected_from_queue (c : Config) (s : State) (x : Nat) (xs : List Nat)
    (he : (normalized s).queue = x :: xs) :
    select c x xs ∈ s.queue ∧ select c x xs ∉ s.visited := by
  have h := select_member c x xs
  rw [←he] at h
  exact (active_iff s.queue s.visited _).mp h

theorem run_nodup (c : Config) (fuel : Nat) (s : State) (hn : s.visited.Nodup) :
    (run c fuel s).state.visited.Nodup := by
  induction fuel generalizing s with
  | zero => simp only [run]; split <;> exact hn
  | succ fuel ih =>
    simp only [run]
    cases he : (normalized s).queue with
    | nil => exact hn
    | cons x xs =>
      have ha := (selected_from_queue c s x xs he).2
      have hnew : (select c x xs :: s.visited).Nodup := List.nodup_cons.mpr ⟨ha,hn⟩
      simp only [he]
      split
      · exact hnew
      · exact ih _ hnew

theorem run_spent_range (c : Config) (fuel : Nat) (s : State) :
    s.spent ≤ (run c fuel s).state.spent ∧
    (run c fuel s).state.spent ≤ s.spent+fuel ∧
    (run c fuel s).state.visited.length + s.spent =
      s.visited.length + (run c fuel s).state.spent := by
  induction fuel generalizing s with
  | zero => simp only [run]; split <;> simp [Outcome.state,normalized]
  | succ k ih =>
    simp only [run]
    cases he : (normalized s).queue with
    | nil => simp [Outcome.state,normalized]
    | cons x xs =>
      simp only [he]
      split
      · simp [Outcome.state]; omega
      · have h := ih (advance c (select c x xs) (x::xs) s)
        simp only [advance,List.length_cons] at h ⊢
        omega

theorem paused_consumes_fuel (c : Config) (fuel : Nat) (s t : State)
    (h : run c fuel s = .paused t) : t.spent = s.spent+fuel := by
  induction fuel generalizing s with
  | zero =>
    simp only [run] at h
    split at h
    · cases h
    · cases h; simp [normalized]
  | succ k ih =>
    simp only [run] at h
    cases he : (normalized s).queue with
    | nil => simp [he] at h
    | cons x xs =>
      simp only [he] at h
      split at h
      · cases h
      · have hk := ih _ h
        simp only [advance] at hk
        omega

/-- Generic termination lemma with an explicit natural potential and checkable
one-step condition. Goal halts immediately. The actual run is used. -/
theorem no_pause_of_potential (c : Config) (I : State → Prop) (P : State → Nat)
    (positive : ∀ s, I s → (normalized s).queue ≠ [] → 0 < P s)
    (decreases : ∀ s x xs, I s → (normalized s).queue = x :: xs →
      I (advance c (select c x xs) (x::xs) s) ∧
      P (advance c (select c x xs) (x::xs) s) < P s)
    (fuel : Nat) (s : State) (hs : I s) (hb : P s ≤ fuel) :
    ¬ IsPaused (run c fuel s) := by
  induction fuel generalizing s with
  | zero =>
    simp only [run]
    cases he : (normalized s).queue with
    | nil => simp [he,IsPaused]
    | cons x xs =>
      have hp := positive s hs (by simp [he])
      omega
  | succ k ih =>
    simp only [run]
    cases he : (normalized s).queue with
    | nil => simp [he,IsPaused]
    | cons x xs =>
      simp only [he]
      split
      · simp [IsPaused]
      · obtain ⟨hi,hp⟩ := decreases s x xs hs he
        exact ih _ hi (by omega)

def InUniverse (U : List Nat) (s : State) : Prop :=
  ∀ a ∈ s.queue, a ∈ U

def ClosedChildren (c : Config) (U : List Nat) : Prop :=
  ∀ a ∈ U, ∀ b ∈ c.children a, b ∈ U

def remaining (U : List Nat) (s : State) : Nat := (active U s.visited).length

theorem active_cons (U seen : List Nat) (a : Nat) :
    active U (a :: seen) = (active U seen).filter (fun b => !(decide (b = a))) := by
  simp [active,List.filter_filter,Bool.not_or]

theorem remaining_strict (U seen : List Nat) (a : Nat)
    (hm : a ∈ U) (hn : a ∉ seen) :
    (active U (a :: seen)).length < (active U seen).length := by
  rw [active_cons]
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨a,(active_iff U seen a).mpr ⟨hm,hn⟩,by simp⟩

theorem universe_positive (U : List Nat) (s : State) (h : InUniverse U s)
    (hne : (normalized s).queue ≠ []) : 0 < remaining U s := by
  cases he : (normalized s).queue with
  | nil => exact False.elim (hne he)
  | cons x xs =>
    have hm : x ∈ active s.queue s.visited := by
      change x ∈ (normalized s).queue
      simp [he]
    have hx := (active_iff s.queue s.visited x).mp hm
    have hl : x ∈ active U s.visited := (active_iff U s.visited x).mpr ⟨h x hx.1,hx.2⟩
    cases ht : active U s.visited with
    | nil => simp [ht] at hl
    | cons a as => simp [remaining,ht]

theorem universe_step (c : Config) (U : List Nat) (hc : ClosedChildren c U)
    (s : State) (x : Nat) (xs : List Nat) (hs : InUniverse U s)
    (he : (normalized s).queue = x::xs) :
    InUniverse U (advance c (select c x xs) (x::xs) s) ∧
    remaining U (advance c (select c x xs) (x::xs) s) < remaining U s := by
  let a := select c x xs
  have ha := selected_from_queue c s x xs he
  have hu := hs a ha.1
  constructor
  · intro b hb
    have hm := (active_iff _ _ b).mp hb
    rcases List.mem_append.mp hm.1 with hrest | hchild
    · have hx : b ∈ x::xs := List.mem_of_mem_erase hrest
      rw [←he] at hx
      exact hs b ((active_iff s.queue s.visited b).mp hx).1
    · by_cases hd : c.depth a < c.limit
      · exact hc a hu b (by simpa [a,hd] using hchild)
      · simp [a,hd] at hchild
  · exact remaining_strict U s.visited a hu ha.2

/-- A finite, closed set of reachable keys is a valid dedup termination
certificate. The exact unvisited count is enough, regardless of cycles. -/
theorem finite_universe_terminates (c : Config) (U : List Nat)
    (hc : ClosedChildren c U) (s : State) (hs : InUniverse U s) :
    ¬ IsPaused (run c (remaining U s) s) :=
  no_pause_of_potential c (InUniverse U) (remaining U) (universe_positive U)
    (universe_step c U hc) _ s hs (Nat.le_refl _)

theorem finite_key_count_terminates (c : Config) (U : List Nat)
    (hc : ClosedChildren c U) (s : State) (hs : InUniverse U s) :
    ¬ IsPaused (run c U.length s) :=
  no_pause_of_potential c (InUniverse U) (remaining U) (universe_positive U)
    (universe_step c U hc) _ s hs (List.length_filter_le _ _)

/-- Branching/depth potential: a pending node with d remaining depth
accounts for itself plus B children of remaining depth d-1. -/
def treeCap (B : Nat) : Nat → Nat
  | 0 => 1
  | d+1 => 1+B*treeCap B d

theorem treeCap_positive (B d : Nat) : 0 < treeCap B d := by
  cases d <;> simp [treeCap] <;> omega

theorem treeCap_monotone_step (B d : Nat) : treeCap B d ≤ treeCap B (d+1) := by
  induction d with
  | zero => simp [treeCap]
  | succ d ih =>
    simp only [treeCap]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left B ih) 1

theorem treeCap_mono (B : Nat) {d e : Nat} (h : d ≤ e) : treeCap B d ≤ treeCap B e := by
  induction e with
  | zero =>
    have he : d = 0 := by omega
    subst d
    exact Nat.le_refl _
  | succ e ih =>
    by_cases he : d=e+1
    · simp [he]
    · exact Nat.le_trans (ih (by omega)) (treeCap_monotone_step B e)

def weight (c : Config) (B x : Nat) : Nat := treeCap B (c.limit - c.depth x)

def mass (w : Nat → Nat) (q : List Nat) : Nat := (q.map w).sum

theorem mass_append (w : Nat → Nat) (q r : List Nat) :
    mass w (q++r) = mass w q + mass w r := by
  simp [mass,List.sum_append]

theorem mass_filter_le (w : Nat → Nat) (p : Nat → Bool) (q : List Nat) :
    mass w (q.filter p) ≤ mass w q := by
  induction q with
  | nil => simp [mass]
  | cons x xs ih =>
    cases hp : p x <;> simp [mass,List.filter_cons,hp,mass] at *
    · omega
    · omega

theorem mass_remove (w : Nat → Nat) (q : List Nat) (a : Nat) (h : a ∈ q) :
    mass w q = w a + mass w (q.erase a) := by
  have hp := (List.perm_cons_erase h).map w
  exact hp.sum_nat

theorem mass_upper (w : Nat → Nat) (q : List Nat) (C : Nat)
    (h : ∀ x ∈ q, w x ≤ C) : mass w q ≤ q.length*C := by
  induction q with
  | nil => simp [mass]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [mass,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    omega

def DepthBranch (c : Config) (B : Nat) : Prop :=
  ∀ a, c.depth a < c.limit → (c.children a).length ≤ B ∧
     ∀ b ∈ c.children a, c.depth a < c.depth b

theorem children_mass_strict (c : Config) (B : Nat) (h : DepthBranch c B) (a : Nat) :
    mass (weight c B) (if c.depth a < c.limit then c.children a else []) <
      weight c B a := by
  by_cases hd : c.depth a < c.limit
  · obtain ⟨hlen,hdepth⟩ := h a hd
    let d := c.limit - c.depth a - 1
    have he : c.limit - c.depth a = d+1 := by dsimp [d]; omega
    have hcap : ∀ b ∈ c.children a, weight c B b ≤ treeCap B d := by
      intro b hb
      unfold weight
      exact treeCap_mono B (by have hh := hdepth b hb; dsimp [d]; omega)
    have hh := mass_upper (weight c B) (c.children a) (treeCap B d) hcap
    have hm := Nat.mul_le_mul_right (treeCap B d) hlen
    simp only [if_pos hd,weight,he,treeCap]
    omega
  · simp [hd,mass,weight,treeCap_positive]

def depthPotential (c : Config) (B : Nat) (s : State) : Nat :=
  mass (weight c B) (normalized s).queue

theorem depth_positive (c : Config) (B : Nat) (s : State)
    (hne : (normalized s).queue ≠ []) : 0 < depthPotential c B s := by
  cases he : (normalized s).queue with
  | nil => exact False.elim (hne he)
  | cons x xs =>
    have hp := treeCap_positive B (c.limit - c.depth x)
    simp only [depthPotential,he,mass,List.map_cons,List.sum_cons]
    change 0 < treeCap B (c.limit-c.depth x)+_
    omega

theorem depth_step (c : Config) (B : Nat) (hc : DepthBranch c B) (s : State)
    (x : Nat) (xs : List Nat) (he : (normalized s).queue = x::xs) :
    depthPotential c B (advance c (select c x xs) (x::xs) s) < depthPotential c B s := by
  let a := select c x xs
  let q := x::xs
  have hrem := mass_remove (weight c B) q a (select_member c x xs)
  have hchild := children_mass_strict c B hc a
  have hf := mass_filter_le (weight c B) (fun b => !(a::s.visited).contains b)
      (q.erase a ++ (if c.depth a < c.limit then c.children a else []))
  rw [mass_append] at hf
  have he' : (normalized (advance c a q s)).queue =
      active (q.erase a ++ (if c.depth a < c.limit then c.children a else [])) (a::s.visited) := by
    simp [normalized,advance,active_idempotent]
  change mass (weight c B) (normalized (advance c a q s)).queue <
    mass (weight c B) (normalized s).queue
  rw [he',he]
  change mass (weight c B) (active (q.erase a ++ _) (a::s.visited)) < mass (weight c B) q
  change mass (weight c B) (active (q.erase a ++ _) (a::s.visited)) ≤ _ at hf
  omega

theorem strict_depth_terminates (c : Config) (B : Nat) (hc : DepthBranch c B) (s : State) :
    ¬ IsPaused (run c (depthPotential c B s) s) :=
  no_pause_of_potential c (fun _ => True) (depthPotential c B)
    (fun t _ h => depth_positive c B t h)
    (fun t x xs _ h => ⟨trivial,depth_step c B hc t x xs h⟩) _ s trivial (Nat.le_refl _)

theorem strict_depth_closed_bound (c : Config) (B : Nat) (hc : DepthBranch c B) (s : State) :
    ¬ IsPaused (run c (s.queue.length * treeCap B c.limit) s) := by
  apply no_pause_of_potential c (fun _ => True) (depthPotential c B)
    (fun t _ h => depth_positive c B t h)
    (fun t x xs _ h => ⟨trivial,depth_step c B hc t x xs h⟩) _ s trivial
  have h1 := mass_filter_le (weight c B) (fun x => !s.visited.contains x) s.queue
  have h2 := mass_upper (weight c B) s.queue (treeCap B c.limit)
      (fun x _ => treeCap_mono B (by omega))
  exact Nat.le_trans h1 h2

/-- Finite branching and a cap by themselves do not imply termination. -/
def loopConfig : Config :=
  ⟨0,fun _ => 0,fun _ => false,fun _ => 0,fun a => [a+1],1⟩

-- A concrete first step with fresh keys at fixed depth; cap does not establish progress.
theorem cap_not_depth_progress : ¬ DepthBranch loopConfig 1 := by
  intro h
  have hh := (h 0 (by decide)).2 1 (by decide)
  change 0 < 0 at hh
  omega

/-- Even deduplication cannot stop an infinite chain of new keys at fixed depth. -/
theorem loop_pauses (k a spent : Nat) (vs : List Nat) (h : ∀ x ∈ vs, x < a) :
    IsPaused (run loopConfig k ⟨[a],vs,spent⟩) := by
  induction k generalizing a spent vs with
  | zero =>
    have hn : a ∉ vs := fun hh => Nat.lt_irrefl _ (h a hh)
    simp [run,loopConfig,normalized,active,hn,IsPaused]
  | succ k ih =>
    have hn : a ∉ vs := fun hh => Nat.lt_irrefl _ (h a hh)
    have hn' : a+1 ∉ vs := by
      intro hh
      have ht := h _ hh
      omega
    have hlt : ∀ x ∈ a :: vs, x < a+1 := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have ht := h x hx; omega
    have hstep : advance loopConfig a [a] ⟨[a],vs,spent⟩ =
        ⟨[a+1],a::vs,spent+1⟩ := by
      simp [advance,active,loopConfig,hn',show a+1 ≠ a by omega]
    have hr : run loopConfig (k+1) ⟨[a],vs,spent⟩ =
        run loopConfig k ⟨[a+1],a::vs,spent+1⟩ := by
      have he : (normalized (⟨[a],vs,spent⟩ : State)).queue = [a] := by
        simp [normalized,active,hn]
      simp only [run,he,select]
      change run loopConfig k (advance loopConfig a [a] ⟨[a],vs,spent⟩) = _
      rw [hstep]
    rw [hr]
    exact ih _ _ _ hlt

end PriorityBudget
