import VersionedSharing

namespace KeyClassTrace
open VersionedSharing

theorem lookup_none_iff (k : Key) (keys : List Key) (base : Nat) :
    lookupKey k keys base = none ↔ k ∉ keys := by
  induction keys generalizing base with
  | nil => simp [lookupKey]
  | cons x xs ih =>
    by_cases h : x=k
    · subst x
      simp [lookupKey]
    · simp [lookupKey,h,Ne.symm h,ih]

private theorem nthOpt_mem {α} (xs : List α) (i : Nat) (x : α)
    (h : nthOpt xs i = some x) : x ∈ xs := by
  induction xs generalizing i with
  | nil => cases h
  | cons y ys ih =>
    cases i with
    | zero =>
      simp [nthOpt] at h
      subst y
      simp
    | succ i =>
      exact List.mem_cons_of_mem _ (ih _ h)

theorem nodup_nthOpt_injective {α} (xs : List α) (h : xs.Nodup) (i j : Nat) (x : α)
    (hi : nthOpt xs i = some x) (hj : nthOpt xs j = some x) : i=j := by
  induction xs generalizing i j with
  | nil => cases hi
  | cons a as ih =>
    obtain ⟨ha,hd⟩ := List.nodup_cons.mp h
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        have he : a=x := by simpa [nthOpt] using hi
        subst a
        exact False.elim (ha (nthOpt_mem as j x hj))
    | succ i =>
      cases j with
      | zero =>
        have he : a=x := by simpa [nthOpt] using hj
        subst a
        exact False.elim (ha (nthOpt_mem as i x hi))
      | succ j =>
        exact congrArg Nat.succ (ih hd i j hi hj)

def keyRow : Key → Row
  | .input s => .input s
  | .op f v as => .op f v as

def rewriteKey (st : BuildState) (r : Row) : Option Key :=
  match r with
  | .input src => some (.input src)
  | .op f v as => (mapArgs st.oldToNew as).map (Key.op f v)

def intern (st : BuildState) (k : Key) : BuildState :=
  match lookupKey k st.keys 0 with
  | some j => ⟨st.rows,st.keys,st.oldToNew++[j]⟩
  | none => ⟨st.rows++[keyRow k],st.keys++[k],st.oldToNew++[st.rows.length]⟩

/-- An executable decomposition of the actual source's step, not replacement
with an assumed equivalent rewrite. -/
theorem step_is_intern (st : BuildState) (r : Row) :
    step st r = (rewriteKey st r).map (intern st) := by
  cases r with
  | input src =>
    cases h : lookupKey (.input src) st.keys 0 <;> simp [step,rewriteKey,intern,h,keyRow]
  | op f v as =>
    cases h : mapArgs st.oldToNew as with
    | none => simp [step,rewriteKey,h]
    | some bs =>
      simp only [step,rewriteKey,h,Option.map_some]
      cases hk : lookupKey (.op f v bs) st.keys 0 <;> simp [intern,hk,keyRow]

structure TraceInv (st : BuildState) (hist : List Key) : Prop where
  nodup : st.keys.Nodup
  lengths : st.keys.length=st.rows.length
  histlen : hist.length=st.oldToNew.length
  aligned : ∀ i, i<hist.length →
    nthOpt st.keys (nthD st.oldToNew i) = nthOpt hist i

theorem intern_invariant (st : BuildState) (hist : List Key) (k : Key)
    (h : TraceInv st hist) : TraceInv (intern st k) (hist++[k]) := by
  unfold intern
  cases hf : lookupKey k st.keys 0 with
  | some j =>
    simp only
    have hj := lookupKey_some_get k st.keys j hf
    refine ⟨h.nodup,h.lengths,by simp [h.histlen],?_⟩
    intro i hi
    change nthOpt st.keys (nthD (st.oldToNew++[j]) i) = nthOpt (hist++[k]) i
    by_cases hb : i < hist.length
    · have hm : i<st.oldToNew.length := by rw [←h.histlen]; exact hb
      rw [nthD_append_left hm,nthOpt_append_left hist [k] i hb]
      exact h.aligned i hb
    · have hei : i=hist.length := by simp at hi; omega
      rw [hei,nthOpt_append_singleton_self]
      rw [h.histlen,nthD_append_singleton_self]
      exact hj
  | none =>
    simp only
    have hn := (lookup_none_iff k st.keys 0).mp hf
    have hd : (st.keys++[k]).Nodup := by
      simp [List.nodup_append,h.nodup]
      intro a ha he
      subst a
      exact hn ha
    refine ⟨hd,by simp [h.lengths],by simp [h.histlen],?_⟩
    intro i hi
    change nthOpt (st.keys++[k]) (nthD (st.oldToNew++[st.rows.length]) i) = nthOpt (hist++[k]) i
    by_cases hb : i < hist.length
    · have hm : i<st.oldToNew.length := by rw [←h.histlen]; exact hb
      rw [nthD_append_left hm,nthOpt_append_left hist [k] i hb]
      obtain ⟨a,ha⟩ := nthOpt_exists_of_lt hist i hb
      have hget : nthOpt st.keys (nthD st.oldToNew i) = some a := (h.aligned i hb).trans ha
      have hlt := nthOpt_some_lt_length _ _ _ hget
      rw [nthOpt_append_left st.keys [k] _ hlt]
      exact h.aligned i hb
    · have hei : i=hist.length := by simp at hi; omega
      rw [hei,nthOpt_append_singleton_self]
      rw [h.histlen,nthD_append_singleton_self,←h.lengths,nthOpt_append_singleton_self]

theorem intern_row_growth (st : BuildState) (k : Key) :
    (intern st k).rows.length ≤ st.rows.length+1 := by
  unfold intern
  cases h : lookupKey k st.keys 0 <;> simp

/-- Add the actual rewritten key to a trace on every successful old step. -/
def traceRun : BuildState → List Key → List Row → Option (BuildState × List Key)
  | st,hist,[] => some (st,hist)
  | st,hist,r::rs =>
    match rewriteKey st r with
    | none => none
    | some k => traceRun (intern st k) (hist++[k]) rs

theorem trace_projects (st : BuildState) (hist : List Key) (rs : List Row) :
    (traceRun st hist rs).map Prod.fst = buildAux st rs := by
  induction rs generalizing st hist with
  | nil => rfl
  | cons r rs ih =>
    simp only [traceRun,buildAux,step_is_intern]
    cases h : rewriteKey st r with
    | none => rfl
    | some k => exact ih (intern st k) (hist++[k])

theorem trace_invariant (st : BuildState) (hist : List Key) (rs : List Row)
    (h : TraceInv st hist) (out : BuildState) (ks : List Key)
    (hr : traceRun st hist rs = some (out,ks)) : TraceInv out ks := by
  induction rs generalizing st hist with
  | nil =>
    simp [traceRun] at hr
    obtain ⟨rfl,rfl⟩ := hr
    exact h
  | cons r rs ih =>
    simp only [traceRun] at hr
    cases hf : rewriteKey st r with
    | none => simp [hf] at hr
    | some k =>
      simp only [hf] at hr
      exact ih (intern st k) (hist++[k]) (intern_invariant st hist k h) hr

theorem trace_row_growth (st : BuildState) (hist : List Key) (rs : List Row)
    (out : BuildState) (ks : List Key) (hr : traceRun st hist rs = some (out,ks)) :
    out.rows.length ≤ st.rows.length+rs.length := by
  induction rs generalizing st hist with
  | nil =>
    simp [traceRun] at hr
    obtain ⟨rfl,rfl⟩ := hr
    simp
  | cons r rs ih =>
    simp only [traceRun] at hr
    cases hf : rewriteKey st r with
    | none => simp [hf] at hr
    | some k =>
      simp only [hf] at hr
      have h1 := ih (intern st k) (hist++[k]) hr
      have h2 := intern_row_growth st k
      simp only [List.length_cons]
      omega

theorem trace_length (st : BuildState) (hist : List Key) (rs : List Row)
    (out : BuildState) (ks : List Key) (hr : traceRun st hist rs = some (out,ks)) :
    ks.length = hist.length+rs.length := by
  induction rs generalizing st hist with
  | nil =>
    simp [traceRun] at hr
    obtain ⟨rfl,rfl⟩ := hr
    simp
  | cons r rs ih =>
    simp only [traceRun] at hr
    cases hf : rewriteKey st r with
    | none => simp [hf] at hr
    | some k =>
      simp only [hf] at hr
      have h := ih (intern st k) (hist++[k]) hr
      simp at h ⊢
      omega

theorem trace_class_iff (st : BuildState) (ks : List Key) (h : TraceInv st ks)
    (i j : Nat) (hi : i<ks.length) (hj : j<ks.length) :
    nthD st.oldToNew i = nthD st.oldToNew j ↔ nthOpt ks i = nthOpt ks j := by
  constructor
  · intro he
    rw [←h.aligned i hi,←h.aligned j hj,he]
  · intro he
    obtain ⟨a,ha⟩ := nthOpt_exists_of_lt ks i hi
    have hb : nthOpt ks j = some a := he.symm.trans ha
    exact nodup_nthOpt_injective st.keys h.nodup _ _ a
      ((h.aligned i hi).trans ha) ((h.aligned j hj).trans hb)

theorem build_key_classes (table : List Row) (out : BuildState)
    (hb : build table = some out) :
    ∃ ks, traceRun emptyState [] table = some (out,ks) ∧
      ks.length = table.length ∧ out.keys.Nodup ∧ out.rows.length ≤ table.length ∧
      ∀ i j, i<table.length → j<table.length →
        (nthD out.oldToNew i = nthD out.oldToNew j ↔ nthOpt ks i = nthOpt ks j) := by
  have hp := trace_projects emptyState [] table
  rw [← show build table = buildAux emptyState table by rfl,hb] at hp
  cases hr : traceRun emptyState [] table with
  | none => simp [hr] at hp
  | some pair =>
    obtain ⟨st,ks⟩ := pair
    simp [hr] at hp
    subst st
    have hi : TraceInv emptyState [] := by
      refine ⟨by simp [emptyState],rfl,rfl,?_⟩
      intro i h
      simp at h
    have ht := trace_invariant emptyState [] table hi out ks hr
    have hlen : ks.length = table.length := by
      simpa using trace_length emptyState [] table out ks hr
    have hg : out.rows.length ≤ table.length := by simpa [emptyState] using trace_row_growth emptyState [] table out ks hr
    refine ⟨ks,rfl,hlen,ht.nodup,hg,?_⟩
    intro i j h1 h2
    exact trace_class_iff out ks ht i j (by omega) (by omega)

end KeyClassTrace
