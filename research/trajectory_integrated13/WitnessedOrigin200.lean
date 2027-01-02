import WitnessedScopedSteps200
namespace WitnessedOrigin200
open ConditionalStageScope ScopedSteps36 WitnessedScopedSteps200

theorem update_origin (p : Plan) (s : State) (e a : Occurrence) (b : List Entry)
    (h : ScopedSteps36.tick p (project s) e.entry = some b)
    (m : a ∈ (update s e b).qualified) :
    a ∈ s.qualified ∨ (a=e ∧ inspect p (project s) (snapshot e.entry)=some .qualified) := by
  obtain ⟨r,hr,ok,eq⟩:=tick_ok p (project s) e.entry b h
  by_cases q:r=.qualified
  · have eb : b=snapshot e.entry::project s:=by simpa [advance,q] using eq
    rw [eb] at m
    have hx : a∈e::s.qualified:=by simpa [update,project] using m
    rcases List.mem_cons.mp hx with same|past
    · exact Or.inr ⟨same,hr.trans (congrArg some q)⟩
    · exact Or.inl past
  · have eb:b=project s:=by simpa [advance,q] using eq
    rw [eb] at m
    exact Or.inl (by simpa [update,project] using m)

theorem checked_origin (p : Plan) (ws : List OrderWitness) (s z : State) (xs : List Occurrence) (a : Occurrence)
    (h : walkChecked p ws s xs = some z) (m : a ∈ z.qualified) :
    a∈s.qualified ∨ ∃ u v k, xs=u++a::v ∧ walkChecked p ws s u=some k ∧
      inspect p (project k) (snapshot a.entry)=some .qualified := by
  induction xs generalizing s with
  | nil =>
    have e:s=z:=Option.some.inj h
    exact Or.inl (e ▸ m)
  | cons e es ih=>
    rw [walkChecked] at h
    obtain ⟨q,hq,ht⟩:=Option.bind_eq_some_iff.mp h
    rcases ih q ht with past|fresh
    · obtain ⟨_,b,hb,eq⟩:=(checked_tick_exact p ws s e q).mp hq
      rw [eq] at past
      rcases update_origin p s e a b hb past with old|⟨same,qualified⟩
      · exact Or.inl old
      · subst a
        exact Or.inr ⟨[],es,s,rfl,rfl,qualified⟩
    · obtain ⟨u,v,k,eq,hu,hqualified⟩:=fresh
      refine Or.inr ⟨e::u,v,k,?_,?_,hqualified⟩
      · rw [eq,List.cons_append]
      · rw [walkChecked,hq];exact hu

theorem checked_split (p : Plan) (ws : List OrderWitness) (s : State) (l r : List Occurrence) :
    walkChecked p ws s (l++r) = (walkChecked p ws s l).bind (fun z=>walkChecked p ws z r) := by
  induction l generalizing s with
  | nil=>rfl
  | cons e l ih=>
    simp only [List.cons_append,walkChecked]
    cases checkedTick p ws s e with
    | none=>rfl
    | some z=>exact ih z

theorem checked_at_step (p : Plan) (ws : List OrderWitness) (l r : List Occurrence) (e : Occurrence) (z : State)
    (h : walkChecked p ws start (l++e::r)=some z) :
    ∃ a b, walkChecked p ws start l=some a ∧ checkedTick p ws a e=some b ∧ walkChecked p ws b r=some z := by
  rw [checked_split] at h
  obtain ⟨a,ha,t⟩:=Option.bind_eq_some_iff.mp h
  rw [walkChecked] at t
  obtain ⟨b,hb,hz⟩:=Option.bind_eq_some_iff.mp t
  exact ⟨a,b,ha,hb,hz⟩

theorem checked_seen_nodup (p : Plan) (ws : List OrderWitness) (s z : State) (e : Occurrence)
    (h : checkedTick p ws s e=some z) (nd : (s.seen.map Occurrence.eventId).Nodup) :
    (z.seen.map Occurrence.eventId).Nodup := by
  rw [checked_seen p ws s e z h,List.map_cons,List.nodup_cons]
  refine ⟨?_,nd⟩
  intro m
  obtain ⟨a,am,eq⟩:=List.mem_map.mp m
  have g:=(checked_tick_exact p ws s e z).mp h |>.1
  exact ((gate_exact ws s e).mp g).1 a am eq

theorem trace_ids_unique (p : Plan) (ws : List OrderWitness) (s z : State) (xs : List Occurrence)
    (h:walkChecked p ws s xs=some z) (nd:(s.seen.map Occurrence.eventId).Nodup) :
    (z.seen.map Occurrence.eventId).Nodup := by
  induction xs generalizing s with
  | nil =>
    have e:s=z:=Option.some.inj h
    exact e ▸ nd
  | cons e es ih=>
    rw [walkChecked] at h
    obtain ⟨m,hm,ht⟩:=Option.bind_eq_some_iff.mp h
    exact ih m ht (checked_seen_nodup p ws s m e hm nd)

theorem accepted_prior_before (p : Plan) (ws : List OrderWitness) (l r : List Occurrence)
    (e a : Occurrence) (z : State) (h:walkChecked p ws start (l++e::r)=some z)
    (m:a∈l) (track:sameTrack a e):
    before ws a e=true ∧ a.eventId≠e.eventId := by
  obtain ⟨s,b,hs,hb,_⟩:=checked_at_step p ws l r e z h
  have seen:=walk_seen p ws start s l hs
  have member:a∈s.seen:=by rw [seen];simp [start,m]
  have g:=(checked_tick_exact p ws s e b).mp hb |>.1
  exact ⟨((gate_exact ws s e).mp g).2 a member track,((gate_exact ws s e).mp g).1 a member⟩

-- The exact event is identified in the actual accepted prefix, qualified by
-- the frozen old engine at that position and strictly earlier by the external
-- same-clock order witness. It is not enough to find a nominal stage anywhere.
theorem actual_prefix_support (p : Plan) (ws : List OrderWitness) (l r : List Occurrence)
    (e : Occurrence) (z : State) (h:walkChecked p ws start (l++e::r)=some z) (st : Stage)
    (hs:rule p e.entry.stage=some st) (ha:active st e.entry=true) (i : StageId)
    (hi:i∈st.prereqs) (hw:waived p e.entry i=false):
    ∃ u a v k, l=u++a::v ∧ walkChecked p ws start u=some k ∧
      inspect p (project k) (snapshot a.entry)=some .qualified ∧
      sameTrack a e ∧ a.entry.version=e.entry.version ∧ a.entry.stage=i ∧ before ws a e=true := by
  obtain ⟨s,b,hl,hb,_⟩:=checked_at_step p ws l r e z h
  have al0:aligned start:=by intro a m;cases m
  have al:=walk_aligned p ws start s l hl al0
  obtain ⟨a,am,track,version,stage,early⟩:=checked_active_support p ws s b e st al hs ha hb i hi hw
  rcases checked_origin p ws start s l a hl am with empty|⟨u,v,k,eq,hu,q⟩
  · cases empty
  · exact ⟨u,a,v,k,eq,hu,q,track,version,stage,early⟩

end WitnessedOrigin200
