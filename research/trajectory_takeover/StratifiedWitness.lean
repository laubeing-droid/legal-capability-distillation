import StratifiedGaps

namespace StratifiedWitness
open StratifiedGaps

/-- A certificate entry records a derived atom and either initial/supplied
    basis (none) or the zero-based original rule index (some i).
    Positive operands are that rule's ordered pos list and point to earlier
    entries with the same atoms. The entire finite prefix is the proof DAG. -/
structure Node where
  atom : Nat
  ruleIndex : Option Nat
  deriving DecidableEq, Repr

def atoms (xs : List Node) : List Nat := xs.map Node.atom

def carrier (ctx : Ctx) (G : List Nat) : List Nat :=
  ctx.facts ++ G ++ ctx.rules.map Rule.concl

def ready (ctx : Ctx) (G seen : List Nat) (a : Nat) (r : Rule) : Bool :=
  ((decide (r.concl = a) && ruleOK ctx r) &&
    r.pos.all (fun p => seen.contains p)) &&
    r.neg.all (fun n => !(final ctx G n))

def nodeOK (ctx : Ctx) (G seen : List Nat) (n : Node) : Bool :=
  match n.ruleIndex with
  | none => base ctx G n.atom
  | some i =>
    match ctx.rules[i]? with
    | none => false
    | some r => ready ctx G seen n.atom r

-- Independent replay: a positive premise must be present in the actual
-- accepted prefix, not merely in the final Boolean assignment.
def check (ctx : Ctx) (G : List Nat) : List Nat → List Node → Bool
  | _, [] => true
  | seen, n :: ns => nodeOK ctx G seen n && check ctx G (seen ++ [n.atom]) ns

theorem base_final (ctx : Ctx) (G : List Nat) (hG : SubOf G ctx.leaves)
    (a : Nat) (h : base ctx G a = true) : final ctx G a = true := by
  let k := ctx.lvl a
  let low := state ctx G k
  let S := doneK ctx G low k
  have hstep : stepK ctx G low k S a = true := by
    simp [stepK, h, k]
  have hf := congrFun (doneK_fixed ctx G low k hG) a
  change stepK ctx G low k S a = S a at hf
  rw [hf] at hstep
  change (low a || S a) = true
  simp [hstep]

/-- A rule valid against the stratified final assignment is a genuine
    derivation in the existing least closed layer, using its fixed-point lemma. -/
theorem rule_final (ctx : Ctx) (G : List Nat) (hG : SubOf G ctx.leaves)
    (r : Rule) (hr : r ∈ ctx.rules) (hok : ruleOK ctx r = true)
    (hp : ∀ p ∈ r.pos, final ctx G p = true)
    (hn : ∀ n ∈ r.neg, final ctx G n = false) : final ctx G r.concl = true := by
  let k := ctx.lvl r.concl
  let low := state ctx G k
  let S := doneK ctx G low k
  have posOK : ∀ p ∈ r.pos, (low p || S p) = true := by
    intro p hpm
    have hx := hok
    unfold ruleOK at hx
    rw [Bool.and_eq_true] at hx
    have hb := all_memB _ _ hx.1 p hpm
    have hle : ctx.lvl p ≤ k := of_decide_eq_true hb
    by_cases hlt : ctx.lvl p < k
    · have hlo : low p = final ctx G p := neg_after_lower ctx G p k hlt
      simp [hlo, hp p hpm]
    · have heq : ctx.lvl p = k := by omega
      have hfin := hp p hpm
      rw [final, heq, state_succ_eq_def] at hfin
      exact hfin
  have negOK : ∀ n ∈ r.neg, (!(low n)) = true := by
    intro n hm
    have hz : low n = final ctx G n := negJudgedAfterLower ctx G r n hm hok
    simp [hz, hn n hm]
  have hfire : ruleFire ctx low S k r.concl r = true := by
    rw [ruleFire_eq, and4_eq_true]
    exact ⟨decide_eq_true rfl, decide_eq_true rfl, all_trueB _ _ posOK, all_trueB _ _ negOK⟩
  have ha : ctx.rules.any (ruleFire ctx low S k r.concl) = true :=
    List.any_eq_true.mpr ⟨r, hr, hfire⟩
  have hstep : stepK ctx G low k S r.concl = true := by
    simp [stepK, ha]
  have hf := congrFun (doneK_fixed ctx G low k hG) r.concl
  change stepK ctx G low k S r.concl = S r.concl at hf
  rw [hf] at hstep
  change (low r.concl || S r.concl) = true
  simp [hstep]

theorem ready_mono (ctx : Ctx) (G seen more : List Nat) (a : Nat) (r : Rule)
    (inc : ∀ p ∈ seen, p ∈ more) (h : ready ctx G seen a r = true) :
    ready ctx G more a r = true := by
  unfold ready at h ⊢
  rw [and4_eq_true] at h ⊢
  refine ⟨h.1,h.2.1,?_,h.2.2.2⟩
  apply all_trueB
  intro p hp
  have z := all_memB _ _ h.2.2.1 p hp
  exact List.contains_iff_mem.mpr (inc p (List.contains_iff_mem.mp z))

theorem node_mono (ctx : Ctx) (G seen more : List Nat) (n : Node)
    (inc : ∀ p ∈ seen, p ∈ more) (h : nodeOK ctx G seen n = true) :
    nodeOK ctx G more n = true := by
  cases q : n.ruleIndex with
  | none => simpa [nodeOK, q] using h
  | some i =>
    cases e : ctx.rules[i]? with
    | none => simp [nodeOK,q,e] at h
    | some r =>
      simp only [nodeOK,q,e] at h ⊢
      exact ready_mono ctx G seen more n.atom r inc h

theorem node_final (ctx : Ctx) (G seen : List Nat) (hG : SubOf G ctx.leaves)
    (n : Node) (hs : ∀ p ∈ seen, final ctx G p = true)
    (h : nodeOK ctx G seen n = true) : final ctx G n.atom = true := by
  cases q : n.ruleIndex with
  | none =>
    apply base_final ctx G hG
    simpa [nodeOK,q] using h
  | some i =>
    cases e : ctx.rules[i]? with
    | none => simp [nodeOK,q,e] at h
    | some r =>
      have hv : ready ctx G seen n.atom r = true := by simpa [nodeOK,q,e] using h
      unfold ready at hv
      rw [and4_eq_true] at hv
      have he : r.concl = n.atom := of_decide_eq_true hv.1
      rw [← he]
      apply rule_final ctx G hG r (List.mem_of_getElem? e) hv.2.1
      · intro p hp
        exact hs p (List.contains_iff_mem.mp (all_memB _ _ hv.2.2.1 p hp))
      · intro a ha
        have z := all_memB _ _ hv.2.2.2 a ha
        cases f : final ctx G a <;> simp [f] at z ⊢

theorem check_append (ctx : Ctx) (G seen : List Nat) (xs ys : List Node) :
    check ctx G seen (xs ++ ys) =
      (check ctx G seen xs && check ctx G (seen ++ atoms xs) ys) := by
  induction xs generalizing seen with
  | nil => simp [check,atoms]
  | cons x xs ih =>
    simp [check, atoms, ih, List.append_assoc, Bool.and_assoc]

theorem check_of_each (ctx : Ctx) (G seen : List Nat) (xs : List Node)
    (h : ∀ n ∈ xs, nodeOK ctx G seen n = true) : check ctx G seen xs = true := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    simp only [check,Bool.and_eq_true]
    refine ⟨h x (by simp), ih (seen ++ [x.atom]) ?_⟩
    intro n hn
    exact node_mono ctx G seen _ n (fun p hp => List.mem_append.mpr (Or.inl hp))
      (h n (List.mem_cons.mpr (Or.inr hn)))

/-- Any checked trace is sound, even an externally supplied certificate.
    Only negative premises use the old, already-completed lower semantics. -/
theorem check_sound (ctx : Ctx) (G seen : List Nat) (hG : SubOf G ctx.leaves)
    (xs : List Node) (h : check ctx G seen xs = true)
    (hs : ∀ p ∈ seen, final ctx G p = true) :
    ∀ a ∈ seen ++ atoms xs, final ctx G a = true := by
  induction xs generalizing seen with
  | nil => simpa [atoms] using hs
  | cons x xs ih =>
    have hh := h
    simp only [check,Bool.and_eq_true] at hh
    have hx := node_final ctx G seen hG x hs hh.1
    have hnext : ∀ p ∈ seen ++ [x.atom], final ctx G p = true := by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hs p hp
      · have e : p = x.atom := List.mem_singleton.mp hp
        simpa [e] using hx
    have z := ih (seen ++ [x.atom]) hh.2 hnext
    simpa [atoms,List.append_assoc] using z

-- Construction uses one executable scan of bounded carrier, retaining one
-- original-rule index per newly added atom. No re-implementation of run.
def pick (ctx : Ctx) (G seen : List Nat) (a : Nat) : Option Node :=
  if seen.contains a then none
  else if base ctx G a then some ⟨a,none⟩
  else (ctx.rules.findIdx? (ready ctx G seen a)).map (fun i => ⟨a,some i⟩)

theorem pick_valid (ctx : Ctx) (G seen : List Nat) (a : Nat) (n : Node)
    (h : pick ctx G seen a = some n) :
    n.atom = a ∧ nodeOK ctx G seen n = true := by
  unfold pick at h
  split at h
  · simp at h
  · split at h
    · cases h
      exact ⟨rfl, ‹base ctx G a = true›⟩
    · cases e : ctx.rules.findIdx? (ready ctx G seen a) with
      | none => simp [e] at h
      | some i =>
        simp only [e,Option.map_some,Option.some.injEq] at h
        subst n
        have hready := List.of_findIdx?_eq_some e
        cases er : ctx.rules[i]? with
        | none => simp [er] at hready
        | some r =>
          exact ⟨rfl, by simpa [nodeOK,er] using hready⟩

theorem pick_exists (ctx : Ctx) (G seen : List Nat) (a : Nat) (hs : a ∉ seen)
    (h : base ctx G a = true ∨ ∃ r ∈ ctx.rules, ready ctx G seen a r = true) :
    ∃ n, pick ctx G seen a = some n := by
  have hc : ¬seen.contains a = true := fun x => hs (List.contains_iff_mem.mp x)
  unfold pick
  rw [if_neg hc]
  by_cases hb : base ctx G a = true
  · rw [if_pos hb]
    exact ⟨_, rfl⟩
  · rw [if_neg hb]
    obtain ⟨r,hr,hready⟩ := h.resolve_left hb
    rw [List.findIdx?_eq_some_of_exists ⟨r,hr,hready⟩]
    exact ⟨_, rfl⟩

def round (ctx : Ctx) (G seen : List Nat) : List Node :=
  (carrier ctx G).filterMap (pick ctx G seen)

def extend (ctx : Ctx) (G : List Nat) (xs : List Node) : List Node :=
  xs ++ round ctx G (atoms xs)

theorem round_checked (ctx : Ctx) (G seen : List Nat) :
    check ctx G seen (round ctx G seen) = true := by
  apply check_of_each
  intro n hn
  obtain ⟨a, _, hp⟩ := List.mem_filterMap.mp hn
  exact (pick_valid ctx G seen a n hp).2

theorem extend_checked (ctx : Ctx) (G : List Nat) (xs : List Node)
    (h : check ctx G [] xs = true) : check ctx G [] (extend ctx G xs) = true := by
  simp [extend,check_append,h,round_checked]

theorem extend_keeps (ctx : Ctx) (G : List Nat) (xs : List Node)
    (a : Nat) (ha : a ∈ atoms xs) : a ∈ atoms (extend ctx G xs) := by
  simp [extend,atoms] at ha ⊢
  exact Or.inl ha

theorem extend_witness (ctx : Ctx) (G : List Nat) (xs : List Node) (a : Nat)
    (hc : a ∈ carrier ctx G)
    (hen : base ctx G a = true ∨ ∃ r ∈ ctx.rules, ready ctx G (atoms xs) a r = true) :
    a ∈ atoms (extend ctx G xs) := by
  by_cases hs : a ∈ atoms xs
  · exact extend_keeps ctx G xs a hs
  · obtain ⟨n,hn⟩ := pick_exists ctx G (atoms xs) a hs hen
    have hm : n ∈ round ctx G (atoms xs) := List.mem_filterMap.mpr ⟨a,hc,hn⟩
    have he := (pick_valid ctx G (atoms xs) a n hn).1
    unfold atoms extend
    rw [List.map_append,List.mem_append]
    exact Or.inr (List.mem_map.mpr ⟨n,hm,he⟩)

def Covers (S : Nat → Bool) (xs : List Node) : Prop :=
  ∀ a, S a = true → a ∈ atoms xs

/-- One certificate round covers every fact newly established by an actual
    old layer iteration, provided the known prefix covers its input. -/
theorem cover_step (ctx : Ctx) (G : List Nat) (k : Nat) (S : Nat → Bool)
    (xs : List Node) (hok : inputOK ctx = true)
    (hl : Covers (state ctx G k) xs) (hs : Covers S xs) :
    Covers (stepK ctx G (state ctx G k) k S) (extend ctx G xs) := by
  intro a ha
  rw [stepK_eq, Bool.or_eq_true] at ha
  rcases ha with h | h
  · rw [Bool.or_eq_true] at h
    rcases h with h | h
    · exact extend_keeps ctx G xs a (hs a h)
    · rw [Bool.and_eq_true] at h
      have hb := h.1
      have hc : a ∈ carrier ctx G := by
        unfold base at hb
        rw [Bool.or_eq_true] at hb
        rcases hb with h | h
        · simp [carrier,List.contains_iff_mem.mp h]
        · simp [carrier,List.contains_iff_mem.mp h]
      exact extend_witness ctx G xs a hc (Or.inl hb)
  · obtain ⟨r,hr,hf⟩ := any_memB _ _ h
    rw [ruleFire_eq,and4_eq_true] at hf
    have hk : ctx.lvl r.concl = k := of_decide_eq_true hf.1
    have hca : r.concl = a := of_decide_eq_true hf.2.1
    have hrc : ruleOK ctx r = true := all_memB _ _ hok r hr
    have en : ready ctx G (atoms xs) a r = true := by
      unfold ready
      rw [and4_eq_true]
      refine ⟨decide_eq_true hca,hrc,?_,?_⟩
      · apply all_trueB
        intro p hp
        have hp' := all_memB _ _ hf.2.2.1 p hp
        rw [Bool.or_eq_true] at hp'
        rcases hp' with h | h
        · exact List.contains_iff_mem.mpr (hl p h)
        · exact List.contains_iff_mem.mpr (hs p h)
      · apply all_trueB
        intro n hn
        have hneg := all_memB _ _ hf.2.2.2 n hn
        have hst := negJudgedAfterLower ctx G r n hn hrc
        rw [hk] at hst
        rw [hst] at hneg
        exact hneg
    have hc : a ∈ carrier ctx G := by
      unfold carrier
      apply List.mem_append.mpr
      exact Or.inr (List.mem_map.mpr ⟨r,hr,hca⟩)
    exact extend_witness ctx G xs a hc (Or.inr ⟨r,hr,en⟩)

def grow (ctx : Ctx) (G : List Nat) : Nat → List Node → List Node
  | 0, xs => xs
  | i+1, xs => grow ctx G i (extend ctx G xs)

theorem grow_checked (ctx : Ctx) (G : List Nat) (i : Nat) (xs : List Node)
    (h : check ctx G [] xs = true) : check ctx G [] (grow ctx G i xs) = true := by
  induction i generalizing xs with
  | zero => exact h
  | succ i ih => exact ih (extend ctx G xs) (extend_checked ctx G xs h)

theorem grow_keeps (ctx : Ctx) (G : List Nat) (i : Nat) (xs : List Node)
    (a : Nat) (ha : a ∈ atoms xs) : a ∈ atoms (grow ctx G i xs) := by
  induction i generalizing xs with
  | zero => exact ha
  | succ i ih => exact ih (extend ctx G xs) (extend_keeps ctx G xs a ha)

theorem grow_covers_iteration (ctx : Ctx) (G : List Nat) (k i : Nat)
    (S : Nat → Bool) (xs : List Node) (hok : inputOK ctx = true)
    (hl : Covers (state ctx G k) xs) (hs : Covers S xs) :
    Covers (iterateB (stepK ctx G (state ctx G k) k) i S) (grow ctx G i xs) := by
  induction i generalizing S xs with
  | zero => exact hs
  | succ i ih =>
    rw [iterateB_succ]
    change Covers _ (grow ctx G i (extend ctx G xs))
    apply ih _ _ ?_ (cover_step ctx G k S xs hok hl hs)
    intro a ha
    exact extend_keeps ctx G xs a (hl a ha)

def fuel (ctx : Ctx) : Nat :=
  ctx.facts.length + ctx.leaves.length + ctx.rules.length + 2

-- One group is processed by the old layer schedule. Negative premises are
-- evaluated only against its actual, fixed final stratified interpretation.
def staged (ctx : Ctx) (G : List Nat) : Nat → List Node
  | 0 => []
  | k+1 => grow ctx G (fuel ctx) (staged ctx G k)

theorem staged_checked (ctx : Ctx) (G : List Nat) (k : Nat) :
    check ctx G [] (staged ctx G k) = true := by
  induction k with
  | zero => rfl
  | succ k ih => exact grow_checked ctx G (fuel ctx) _ ih

theorem staged_covers (ctx : Ctx) (G : List Nat) (k : Nat)
    (hok : inputOK ctx = true) : Covers (state ctx G k) (staged ctx G k) := by
  induction k with
  | zero =>
    intro a ha
    cases ha
  | succ k ih =>
    intro a ha
    rw [state_succ_eq_def,Bool.or_eq_true] at ha
    rcases ha with ha | ha
    · exact grow_keeps ctx G (fuel ctx) _ a (ih a ha)
    · have hc := grow_covers_iteration ctx G k (fuel ctx) (fun _ => false)
        (staged ctx G k) hok ih (by intro a h; cases h)
      exact hc a ha

def traceFor (ctx : Ctx) (G : List Nat) (t : Nat) : List Node :=
  staged ctx G (ctx.lvl t + 1)

def verified (ctx : Ctx) (G : List Nat) (t : Nat) (ns : List Node) : Bool :=
  inputOK ctx && check ctx G [] ns && (atoms ns).contains t

theorem verified_sound (ctx : Ctx) (G : List Nat) (hG : SubOf G ctx.leaves)
    (t : Nat) (ns : List Node) (h : verified ctx G t ns = true) :
    final ctx G t = true := by
  unfold verified at h
  rw [Bool.and_eq_true,Bool.and_eq_true] at h
  exact check_sound ctx G [] hG ns h.1.2 (by intro p hp; cases hp) t
    (by simpa using List.contains_iff_mem.mp h.2)

theorem traceFor_complete (ctx : Ctx) (G : List Nat) (t : Nat)
    (hok : inputOK ctx = true) (h : final ctx G t = true) :
    verified ctx G t (traceFor ctx G t) = true := by
  have hm : t ∈ atoms (traceFor ctx G t) :=
    staged_covers ctx G (ctx.lvl t + 1) hok t h
  have hc := staged_checked ctx G (ctx.lvl t+1)
  have hm' : (atoms (staged ctx G (ctx.lvl t + 1))).contains t = true :=
    List.contains_iff_mem.mpr hm
  unfold verified traceFor
  rw [hok,hc,hm']
  rfl

theorem traceFor_iff (ctx : Ctx) (G : List Nat) (hG : SubOf G ctx.leaves)
    (t : Nat) (hok : inputOK ctx = true) :
    verified ctx G t (traceFor ctx G t) = true ↔ final ctx G t = true :=
  ⟨verified_sound ctx G hG t _, traceFor_complete ctx G t hok⟩

structure Package where
  group : List Nat
  witnesses : List (Nat × List Node)
  deriving Repr

def package (ctx : Ctx) (G : List Nat) : Package :=
  ⟨G,ctx.targets.map (fun t => (t,traceFor ctx G t))⟩

def output (ctx : Ctx) : List Package := (run ctx).map (package ctx)

theorem output_group_iff (ctx : Ctx) (G : List Nat) (hok : inputOK ctx = true) :
    (∃ p ∈ output ctx, p.group = G) ↔ isMin ctx G ∧ SubOf G ctx.leaves := by
  constructor
  · rintro ⟨p,hp,he⟩
    obtain ⟨S,hs,hh⟩ := List.mem_map.mp hp
    have hsg : S = G := by rw [← hh] at he; exact he
    subst S
    exact (run_iff ctx hok G).mp hs
  · intro h
    exact ⟨package ctx G,List.mem_map.mpr ⟨G,(run_iff ctx hok G).mpr h,rfl⟩,rfl⟩

theorem output_witnesses (ctx : Ctx) (p : Package) (hp : p ∈ output ctx) :
    isMin ctx p.group ∧ SubOf p.group ctx.leaves ∧
    (p.witnesses.map Prod.fst = ctx.targets) ∧
    (∀ w ∈ p.witnesses, verified ctx p.group w.1 w.2 = true) := by
  obtain ⟨G,hG,hp'⟩ := List.mem_map.mp hp
  subst p
  have hmin := run_sound ctx G hG
  have hok : inputOK ctx = true := by
    cases h : inputOK ctx with
    | true => rfl
    | false => rw [run_reject ctx h] at hG; cases hG
  have ht := hmin.1.1
  unfold satisfies at ht
  rw [Bool.and_eq_true] at ht
  simp only [package]
  refine ⟨hmin.1,hmin.2,?_,?_⟩
  · rw [List.map_map]
    exact List.map_id ctx.targets
  · intro w hw
    obtain ⟨t,htm,hwt⟩ := List.mem_map.mp hw
    subst w
    exact traceFor_complete ctx G t hok (all_memB _ _ ht.1 t htm)

theorem rejected_input_no_output (ctx : Ctx) (h : inputOK ctx = false) :
    output ctx = [] := by simp [output,run_reject ctx h]

-- A concrete finite positive chain and a stratified negative premise.
def exampleLvl (a : Nat) : Nat := if a = 3 then 1 else 0

def chainCtx : Ctx where
  lvl := exampleLvl
  facts := [0]
  leaves := [1]
  rules := [⟨2,[0,1],[]⟩,⟨3,[2],[4]⟩]
  pairs := []
  targets := [3]

theorem chain_minimal : run chainCtx = [[1]] := by decide

theorem chain_certificate :
    traceFor chainCtx [1] 3 =
      [⟨0,none⟩,⟨1,none⟩,⟨2,some 0⟩,⟨3,some 1⟩] := by decide

theorem chain_verified : verified chainCtx [1] 3 (traceFor chainCtx [1] 3) = true := by decide

theorem forged_missing_premises :
    verified chainCtx [1] 3 [⟨3,some 1⟩] = false := by decide

theorem reversed_chain_rejected :
    verified chainCtx [1] 3 [⟨3,some 1⟩,⟨0,none⟩,⟨1,none⟩,⟨2,some 0⟩] = false := by decide

-- Old nonmonotonic minimal-group counterexample also yields real witness.
theorem nonmonotone_old_example_verified :
    verified exCtx [] 5 (traceFor exCtx [] 5) = true := by decide

end StratifiedWitness
