import ChunkedRunCommit

namespace ShortWordFrame

inductive Event where
  | data (bytes : List Nat)
  | timeout
  | cancel
  | revoked
  deriving DecidableEq, Repr

inductive WordResult where
  | ready (bytes : List Nat) (reads : Nat) (rest : List Event)
  | waiting (bytes : List Nat) (reads : Nat)
  | abandoned
  deriving DecidableEq, Repr

def DataOK (q : List Nat) : Bool := q.all (fun b => decide (b < 256))

def permitted (got fresh : List Nat) : Bool :=
  decide (0 < fresh.length ∧ got.length + fresh.length ≤ 8) && DataOK fresh

/-- The real successive short-read assembler. A successful read must be
nonempty, byte-valid and stay within the remaining word. Timeout, cancellation,
revocation, zero-progress or excess bytes abandon the current word. -/
def word : List Event → List Nat → Nat → WordResult
  | [],got,k =>
    if got.length = 8 then .ready got k [] else .waiting got k
  | e::es,got,k =>
    if got.length = 8 then .ready got k (e::es) else
    match e with
    | .data bs => if permitted got bs then word es (got++bs) (k+1) else .abandoned
    | _ => .abandoned

theorem permitted_iff (got fresh : List Nat) :
    permitted got fresh = true ↔ 0 < fresh.length ∧ got.length + fresh.length ≤ 8 ∧
      ∀ b ∈ fresh, b<256 := by
  simp [permitted,DataOK,List.all_eq_true,and_assoc]

theorem immediate_timeout (got : List Nat) (k : Nat) (es : List Event)
    (h : got.length ≠ 8) : word (.timeout::es) got k = .abandoned := by simp [word,h]

theorem immediate_cancel (got : List Nat) (k : Nat) (es : List Event)
    (h : got.length ≠ 8) : word (.cancel::es) got k = .abandoned := by simp [word,h]

theorem immediate_revoked (got : List Nat) (k : Nat) (es : List Event)
    (h : got.length ≠ 8) : word (.revoked::es) got k = .abandoned := by simp [word,h]

theorem zero_progress (got : List Nat) (k : Nat) (es : List Event)
    (h : got.length ≠ 8) : word (.data []::es) got k = .abandoned := by simp [word,h,permitted]

theorem excess_progress (got bs : List Nat) (k : Nat) (es : List Event)
    (h : got.length ≠ 8) (he : 8 < got.length+bs.length) :
    word (.data bs::es) got k = .abandoned := by
  simp [word,h,permitted,show ¬got.length+bs.length≤8 by omega]

/-- A consumed sequence of successful short reads is retained in order. -/
def concatData : List Event → List Nat
  | [] => []
  | .data b :: es => b ++ concatData es
  | _ :: es => concatData es

private theorem concatData_append (a b : List Event) :
    concatData (a++b) = concatData a ++ concatData b := by
  induction a with
  | nil => rfl
  | cons e es ih => cases e <;> simp [concatData,ih,List.append_assoc]

/-- Any complete legal positive-byte partition assembles precisely the original
word; the unconsumed following stream is left intact. -/
theorem complete_positive_partition (chunks : List (List Nat)) (got : List Nat) (k : Nat)
    (rest : List Event)
    (ht : got.length + chunks.flatten.length = 8)
    (hc : ∀ q ∈ chunks, 0 < q.length ∧ ∀ b ∈ q,b<256) :
    word (chunks.map Event.data ++ rest) got k =
      .ready (got++chunks.flatten) (k+chunks.length) rest := by
  induction chunks generalizing got k with
  | nil =>
    cases rest <;> simp [word] at ht ⊢ <;> simp [ht]
  | cons q qs ih =>
    obtain ⟨hpos,hbytes⟩ := hc q (by simp)
    simp only [List.flatten_cons,List.length_append] at ht
    have hne : got.length ≠ 8 := by omega
    have hp : permitted got q = true := (permitted_iff got q).mpr ⟨hpos,by omega,hbytes⟩
    have ht' : (got++q).length + qs.flatten.length = 8 := by simp only [List.length_append]; omega
    have hn := ih (got++q) (k+1) ht' (fun a ha => hc a (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons,List.cons_append,word,hne,if_false,hp,if_true]
    rw [hn]
    simp [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem complete_word (es : List Event) (got : List Nat) (k : Nat)
    (out : List Nat) (r : Nat) (rest : List Event)
    (hgot : got.length ≤ 8) (hk : k ≤ got.length)
    (hb : ∀ b ∈ got, b<256)
    (h : word es got k = .ready out r rest) :
    out.length = 8 ∧ r ≤ 8 ∧
    (∀ b ∈ out, b<256) ∧
    ∃ pref : List Event, es = pref ++ rest ∧
      out = got ++ concatData pref ∧
      r = k + pref.length ∧
      ∀ e ∈ pref, ∃ bs, e = .data bs ∧ 0 < bs.length := by
  induction es generalizing got k with
  | nil =>
    unfold word at h
    split at h
    · rename_i he
      cases h
      exact ⟨he,by omega,hb,[],by simp,by simp [concatData],by simp,by simp⟩
    · cases h
  | cons e es ih =>
    unfold word at h
    split at h
    · rename_i he
      cases h
      exact ⟨he,by omega,hb,[],by simp,by simp [concatData],by simp,by simp⟩
    · cases e <;> simp only at h
      case data bs =>
        split at h
        · rename_i hp
          obtain ⟨hpos,hlen,hbytes⟩ := (permitted_iff got bs).mp hp
          obtain ⟨h8,hr,hvalid,pre,hes,hout,hct,hpre⟩ :=
            ih (got++bs) (k+1) (by simp; omega) (by simp; omega)
              (fun b hm => (List.mem_append.mp hm).elim (hb b) (hbytes b)) h
          refine ⟨h8,hr,hvalid,.data bs::pre, ?_, ?_, ?_, ?_⟩
          · simp [hes]
          · simp [concatData,hout,List.append_assoc]
          · simp [hct]; omega
          · intro ev hv
            rcases List.mem_cons.mp hv with rfl | hm
            · exact ⟨bs,rfl,hpos⟩
            · exact hpre ev hm
        · cases h
      case timeout => cases h
      case cancel => cases h
      case revoked => cases h

/-- The waiting outcome also records at most eight reads, strictly less if
a word is still incomplete. No fake completion with no remaining bytes. -/
theorem waiting_bound (es : List Event) (got : List Nat) (k : Nat)
    (out : List Nat) (reads : Nat) (hgot : got.length ≤ 8) (hk : k≤got.length)
    (h : word es got k = .waiting out reads) :
      out.length < 8 ∧ reads ≤ out.length := by
  induction es generalizing got k with
  | nil =>
    unfold word at h
    split at h
    · cases h
    · rename_i hne
      cases h
      exact ⟨by omega,hk⟩
  | cons e es ih =>
    unfold word at h
    split at h
    · cases h
    · cases e <;> simp only at h
      case data bs =>
        split at h
        · rename_i hp
          obtain ⟨hpos,hlen,_⟩ := (permitted_iff got bs).mp hp
          exact ih (got++bs) (k+1) (by simp; omega) (by simp; omega) h
        · cases h
      case timeout => cases h
      case cancel => cases h
      case revoked => cases h

structure Frame where
  words : List (List Nat)
  reads : List Nat
  rest : List Event
  deriving DecidableEq, Repr

/-- Complete exactly w consecutive words, starting a fresh word only once
the preceding one reaches eight bytes. Any unfinished/abandoned word yields no frame. -/
def frame : Nat → List Event → Option Frame
  | 0,es => some ⟨[],[],es⟩
  | w+1,es =>
    match word es [] 0 with
    | .ready bs n rem =>
      (frame w rem).map (fun f => ⟨bs::f.words,n::f.reads,f.rest⟩)
    | _ => none

theorem frame_exact (w : Nat) (es : List Event) (f : Frame)
    (h : frame w es = some f) :
    f.words.length = w ∧ f.reads.length = w ∧
      (∀ a ∈ f.words, a.length=8 ∧ ∀ b ∈ a, b<256) ∧
      (∀ r ∈ f.reads, r≤8) ∧
      ∃ pre : List Event, es = pre ++ f.rest ∧
        f.words.flatten = concatData pre ∧ f.reads.sum = pre.length := by
  induction w generalizing es f with
  | zero =>
    simp [frame] at h
    cases h
    exact ⟨rfl,rfl,by simp,by simp,[],by simp,by simp [concatData],by simp⟩
  | succ w ih =>
    simp only [frame] at h
    cases hw : word es [] 0 with
    | abandoned => simp [hw] at h
    | waiting bs n => simp [hw] at h
    | ready bs n rem =>
      simp only [hw] at h
      cases hf : frame w rem with
      | none => simp [hf] at h
      | some t =>
        simp [hf] at h
        subst f
        obtain ⟨h8,hn,hbytes,pre,hes,hb,hcount,_⟩ := complete_word es [] 0 bs n rem
          (by simp) (by simp) (by simp) hw
        obtain ⟨hwl,hrl,hww,hrr,tail,ht,hwds,hct⟩ := ih rem t hf
        refine ⟨by simp [hwl],by simp [hrl],?_,?_,pre++tail,?_,?_,?_⟩
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | hm
          · exact ⟨h8,hbytes⟩
          · exact hww a hm
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hm
          · exact hn
          · exact hrr r hm
        · simp [hes,ht,List.append_assoc]
        · simp only [List.flatten_cons]
          rw [hwds,show bs = concatData pre by simpa using hb]
          exact (concatData_append pre tail).symm
        · simp [hcount,hct]

theorem flatten_length (ws : List (List Nat)) (h : ∀ w ∈ ws,w.length=8) :
    ws.flatten.length = 8*ws.length := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have hh := h w (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp [hh,ht,Nat.mul_add,Nat.add_comm]

theorem five_words_forty_bytes (es : List Event) (f : Frame) (h : frame 5 es=some f) :
    f.words.length=5 ∧ f.words.flatten.length=40 ∧ ∀ r ∈ f.reads,r≤8 := by
  obtain ⟨hwl,_,hws,hrs,_⟩ := frame_exact 5 es f h
  refine ⟨hwl,?_,hrs⟩
  rw [flatten_length f.words (fun a ha => (hws a ha).1),hwl]

/-- Only a complete exact-run five-word frame is handed to the existing
nine-field checked publication; trailing events need separate processing. -/
def publish (s : ChunkedRunCommit.BoundState) (es : List Event) :
    Option ChunkedRunCommit.BoundState :=
  match frame 5 es with
  | none => none
  | some f =>
    if f.rest.isEmpty then
      ChunkedRunCommit.boundCommit
        (ChunkedRunCommit.boundStep s { rid := s.raw.rid, off := 0, bytes := f.words.flatten })
    else none

theorem unfinished_no_publish (s : ChunkedRunCommit.BoundState) (es : List Event)
    (h : frame 5 es=none) : publish s es=none := by simp [publish,h]

theorem publish_requires_frame (s t : ChunkedRunCommit.BoundState) (es : List Event)
    (h : publish s es=some t) :
    ∃ f, frame 5 es=some f ∧ f.rest=[] ∧ f.words.flatten.length=40 ∧
      ChunkedRunCommit.boundCommit
        (ChunkedRunCommit.boundStep s {rid:=s.raw.rid,off:=0,bytes:=f.words.flatten}) = some t := by
  unfold publish at h
  cases hf : frame 5 es with
  | none => simp [hf] at h
  | some f =>
    simp only [hf] at h
    split at h
    · rename_i he
      exact ⟨f,rfl,List.isEmpty_iff.mp he,(five_words_forty_bytes es f hf).2.1,h⟩
    · cases h

theorem revoked_no_publish (s : ChunkedRunCommit.BoundState) (es : List Event)
    (h : s.raw.auth=false) : publish s es=none := by
  unfold publish
  cases hf : frame 5 es
  · simp
  · simp only
    split
    · rw [ChunkedRunCommit.boundStep_revoked _ _ h,ChunkedRunCommit.boundCommit_revoked _ h]
    · rfl

/-! Concrete examples include an eight one-byte read word and a failed
short read before completion. -/
theorem eight_positive_reads : word (List.replicate 8 (.data [1])) [] 0 =
    .ready (List.replicate 8 1) 8 [] := by decide

theorem frame_five_words_example :
    frame 5 (List.replicate 40 (.data [1])) =
    some ⟨List.replicate 5 (List.replicate 8 1),List.replicate 5 8,[]⟩ := by decide

theorem cancellation_before_full_frame :
    frame 5 ((List.replicate 39 (.data [1])) ++ [.cancel]) = none := by decide

end ShortWordFrame
