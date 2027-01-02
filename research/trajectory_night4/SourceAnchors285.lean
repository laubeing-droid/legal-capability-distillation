import LiteralBoundaryScan
namespace SourceAnchors285
open LiteralBoundaryScan

def validateFrag (tbl : Table) (f : Frag) : Bool :=
  match tbl[f.lit]? with
  | none => false
  | some e => decide (e.kind = f.kind ∧ e.word.length = f.len)

def validated (tbl : Table) (dict : List Word) (fs : List Frag) : Bool :=
  fs.all (validateFrag tbl) && dict.all (fun w => decide (w ≠ []))

theorem validateFrag_iff (tbl : Table) (f : Frag) :
    validateFrag tbl f = true ↔ Frag.Legal tbl f := by
  unfold validateFrag Frag.Legal
  cases h : tbl[f.lit]? <;> simp

theorem validated_iff (tbl : Table) (dict : List Word) (fs : List Frag) :
    validated tbl dict fs = true ↔ FragsLegal tbl fs ∧ ∀ w ∈ dict, w ≠ [] := by
  simp [validated,List.all_eq_true,validateFrag_iff,FragsLegal]

structure Anchor where
  sym : Sym
  fragment : Nat
  localPos : Nat
deriving DecidableEq

def wordAnchors (i j : Nat) : Word → List Anchor
  | [] => []
  | s::ss => ⟨s,i,j⟩::wordAnchors i (j+1) ss

def anchorsFrom (tbl : Table) : Nat → List Frag → List Anchor
  | _,[] => []
  | i,f::fs => wordAnchors i 0 (expandFrag tbl f) ++ anchorsFrom tbl (i+1) fs

def symbolAnchor (tbl : Table) (fs : List Frag) (k : Nat) : Option Anchor :=
  (anchorsFrom tbl 0 fs)[k]?

def tagged (a : Anchor) : Tagged := (a.sym,a.fragment)

theorem wordAnchors_length (i j : Nat) (w : Word) : (wordAnchors i j w).length = w.length := by
  induction w generalizing j with
  | nil => rfl
  | cons s ss ih => simp [wordAnchors,ih]

theorem word_projection (i j : Nat) (w : Word) :
    (wordAnchors i j w).map tagged = w.map (fun s => (s,i)) := by
  induction w generalizing j with
  | nil => rfl
  | cons s ss ih => simp [wordAnchors,tagged,ih]

theorem anchors_project_real (tbl : Table) (fs : List Frag) (i : Nat) :
    (anchorsFrom tbl i fs).map tagged = taggedFrom tbl i fs := by
  induction fs generalizing i with
  | nil => rfl
  | cons f fs ih => simp [anchorsFrom,taggedFrom,word_projection,ih]

theorem word_index_exact (i j k : Nat) (w : Word) :
    (wordAnchors i j w)[k]? = w[k]?.map (fun s => ⟨s,i,j+k⟩) := by
  induction w generalizing j k with
  | nil => simp [wordAnchors]
  | cons s ss ih =>
    cases k with
    | zero => simp [wordAnchors]
    | succ k => simpa [wordAnchors,Nat.add_assoc,Nat.add_comm 1 k] using ih (j+1) k

theorem anchors_append (tbl : Table) (a b : List Frag) (i : Nat) :
    anchorsFrom tbl i (a++b) = anchorsFrom tbl i a ++ anchorsFrom tbl (i+a.length) b := by
  induction a generalizing i with
  | nil => simp [anchorsFrom]
  | cons f fs ih => simp [anchorsFrom,ih,List.append_assoc,Nat.add_assoc,Nat.add_comm 1 fs.length]

theorem anchors_length (tbl : Table) (fs : List Frag) (i : Nat) :
    (anchorsFrom tbl i fs).length = readCost tbl fs := by
  have h := congrArg List.length (anchors_project_real tbl fs i)
  rw [List.length_map,taggedFrom_length] at h
  exact h

theorem source_forward (tbl : Table) (earlier later : List Frag) (f : Frag)
    (k : Nat) (s : Sym) (h : (expandFrag tbl f)[k]? = some s) :
    symbolAnchor tbl (earlier++f::later) (readCost tbl earlier+k) =
      some ⟨s,earlier.length,k⟩ := by
  have hk : k < (expandFrag tbl f).length := by
    obtain ⟨hk,_⟩ := List.getElem?_eq_some_iff.mp h; exact hk
  unfold symbolAnchor
  rw [anchors_append,anchorsFrom]
  have len := anchors_length tbl earlier 0
  rw [List.getElem?_append_right (by omega),len]
  have sub : readCost tbl earlier + k - readCost tbl earlier = k := by omega
  rw [sub,List.getElem?_append_left (by simpa [wordAnchors_length] using hk)]
  rw [word_index_exact,h]
  simp

theorem source_anchor_origin (tbl : Table) (fs : List Frag) (base p : Nat) (a : Anchor)
    (h : (anchorsFrom tbl base fs)[p]? = some a) :
    ∃ earlier f later k, fs = earlier++f::later ∧
      a.fragment = base+earlier.length ∧ a.localPos = k ∧
      p = readCost tbl earlier+k ∧ (expandFrag tbl f)[k]? = some a.sym := by
  induction fs generalizing base p with
  | nil => simp [anchorsFrom] at h
  | cons f fs ih =>
    rw [anchorsFrom] at h
    by_cases hp : p < (wordAnchors base 0 (expandFrag tbl f)).length
    · rw [List.getElem?_append_left hp,word_index_exact] at h
      cases he : (expandFrag tbl f)[p]? <;> simp [he] at h
      rename_i s
      subst a
      exact ⟨[],f,fs,p,by simp [readCost,sumLen,he]⟩
    · rw [List.getElem?_append_right (by omega),wordAnchors_length] at h
      obtain ⟨before,g,after,k,eq,frag,loc,offset,token⟩ :=
        ih (base+1) (p-(expandFrag tbl f).length) h
      refine ⟨f::before,g,after,k,by simp [eq],?_,loc,?_,token⟩
      · simp only [List.length_cons]; omega
      · have hh : readCost tbl (f::before) = (expandFrag tbl f).length + readCost tbl before := by
          simp [readCost,sumLen]
        rw [wordAnchors_length] at hp
        rw [hh]; omega

theorem source_backward (tbl : Table) (fs : List Frag) (p : Nat) (a : Anchor)
    (h : symbolAnchor tbl fs p = some a) :
    ∃ earlier f later k, fs = earlier++f::later ∧ a.fragment = earlier.length ∧
      a.localPos = k ∧ p = readCost tbl earlier+k ∧ (expandFrag tbl f)[k]? = some a.sym := by
  simpa [symbolAnchor] using source_anchor_origin tbl fs 0 p a h

def safeScan (tbl : Table) (dict : List Word) (fs : List Frag) : Option (List Hit) :=
  if validated tbl dict fs then some (segScan tbl dict fs) else none

theorem safeScan_actual (tbl : Table) (dict : List Word) (fs : List Frag) (hits : List Hit)
    (h : safeScan tbl dict fs = some hits) :
    FragsLegal tbl fs ∧ (∀ w ∈ dict, w ≠ []) ∧ hits = fullScan dict (taggedRender tbl fs) := by
  unfold safeScan at h
  split at h
  · rename_i hv
    obtain ⟨legal,words⟩ := (validated_iff tbl dict fs).mp hv
    simp only [Option.some.injEq] at h
    exact ⟨legal,words,h.symm.trans (segScan_eq_fullScan tbl dict fs legal)⟩
  · contradiction

theorem memNat_iff (x : Nat) (xs : List Nat) : memNat x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [memNat]
  | cons y ys ih =>
    by_cases e : x=y <;> simp [memNat,e,ih]

theorem dedup_membership (x : Nat) (xs : List Nat) : x ∈ dedup xs ↔ x ∈ xs := by
  induction xs generalizing x with
  | nil => simp [dedup]
  | cons y ys ih =>
    unfold dedup
    cases h : memNat y (dedup ys)
    · simp [h,ih]
    · have hy := (memNat_iff _ _).mp h
      have hym := (ih y).mp hy
      simp only [h,if_true,List.mem_cons,ih x]
      exact ⟨Or.inr,fun hz => by rcases hz with rfl | h; exact hym; exact h⟩

theorem rawTags_exact (n : Nat) (xs : List Tagged) :
    rawTags n xs = (xs.take n).map Prod.snd := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => cases xs <;> simp [rawTags,ih]

theorem report_fragment_exact (n : Nat) (xs : List Tagged) (i : Nat) :
    i ∈ hitFrags n xs ↔ ∃ x ∈ xs.take n, x.2 = i := by
  rw [hitFrags,dedup_membership,rawTags_exact,List.mem_map]

def sampleTable : Table :=
  [⟨0,[1]⟩,⟨0,[]⟩,⟨0,[2]⟩,⟨0,[1,2]⟩]
def splitFrags : List Frag := [⟨0,1,0⟩,⟨0,0,1⟩,⟨0,1,2⟩]
def joinedFrags : List Frag := [⟨0,2,3⟩]

theorem empty_and_resegmentation_example :
    symbolAnchor sampleTable splitFrags 1 = some ⟨2,2,0⟩ ∧
    symbolAnchor sampleTable joinedFrags 1 = some ⟨2,0,1⟩ ∧
    (segScan sampleTable [[1,2]] splitFrags).map (fun h => (h.start,h.stop,h.frags)) = [(0,2,[0,2])] ∧
    (segScan sampleTable [[1,2]] joinedFrags).map (fun h => (h.start,h.stop,h.frags)) = [(0,2,[0])] := by decide

theorem invalid_fragments_rejected :
    safeScan sampleTable [[1]] [⟨0,0,4⟩] = none ∧
    safeScan sampleTable [[1]] [⟨1,1,0⟩] = none ∧
    safeScan sampleTable [[1]] [⟨0,2,0⟩] = none ∧
    safeScan sampleTable [[]] splitFrags = none := by decide
end SourceAnchors285
