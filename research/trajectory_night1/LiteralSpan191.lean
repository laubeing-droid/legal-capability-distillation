import ClaimEvidenceInverse

namespace LiteralSpan191
open ClaimEvidenceInverse

-- Frozen positions are byte offsets, not UI character counts. Slices use [start,stop).
abbrev Body := List UInt8
structure Fragment where
  id : Nat
  base : Nat
  bytes : Body
deriving DecidableEq

structure Anchor where
  sid : Nat
  part : Nat
  localStart : Nat
  localStop : Nat
  actualBytes : Body
deriving DecidableEq

def slice (bs : Body) (a b : Nat) : Body := (bs.drop a).take (b-a)

def fragmentOK (body : Body) (f : Fragment) : Bool :=
  decide (f.base + f.bytes.length ≤ body.length ∧
    f.bytes = slice body f.base (f.base + f.bytes.length))

def checked (body : Body) (c : Claim) (f : Fragment) (x : Anchor) : Bool :=
  fragmentOK body f &&
  decide (c.sid = x.sid ∧ f.id = x.part ∧ x.localStart ≤ x.localStop ∧
    x.localStop ≤ f.bytes.length ∧ c.quote.start = f.base + x.localStart ∧
    c.quote.stop = f.base + x.localStop ∧
    x.actualBytes = slice f.bytes x.localStart x.localStop ∧
    x.actualBytes = slice body c.quote.start c.quote.stop)

def anchored (body : Body) (cs : List Claim) (fs : List Fragment) (xs : List Anchor) : Bool :=
  decide ((fs.map Fragment.id).Nodup ∧ (cs.map Claim.sid).Nodup ∧
    (xs.map Anchor.sid).Perm (cs.map Claim.sid)) &&
    xs.all (fun x => cs.any (fun c => fs.any (fun f => checked body c f x)))

theorem checked_bounds (body : Body) (c : Claim) (f : Fragment) (x : Anchor)
    (h : checked body c f x = true) :
    c.quote.start ≤ c.quote.stop ∧ c.quote.stop ≤ body.length ∧
      x.actualBytes = slice body c.quote.start c.quote.stop ∧
      x.actualBytes = slice f.bytes x.localStart x.localStop := by
  simp only [checked,fragmentOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hb,_⟩,_,_,ls,le,st,sp,loc,glob⟩ := h
  exact ⟨by omega,by omega,glob,loc⟩

theorem anchored_witness (body : Body) (cs : List Claim) (fs : List Fragment) (xs : List Anchor)
    (h : anchored body cs fs xs = true) (x : Anchor) (hx : x ∈ xs) :
    ∃ c ∈ cs, ∃ f ∈ fs, c.sid = x.sid ∧ f.id = x.part ∧
      c.quote.start ≤ c.quote.stop ∧ c.quote.stop ≤ body.length ∧
      x.actualBytes = slice body c.quote.start c.quote.stop := by
  simp only [anchored,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true] at h
  obtain ⟨c,hc,f,hf,ok⟩ := h.2 x hx
  have bounds := checked_bounds body c f x ok
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨c,hc,f,hf,ok.2.1,ok.2.2.1,bounds.1,bounds.2.1,bounds.2.2.1⟩

private theorem uniqueBy {α β : Type} (f : α → β) (xs : List α)
    (h : (xs.map f).Nodup) (x y : α) (hx : x ∈ xs) (hy : y ∈ xs)
    (he : f x = f y) : x = y := by
  induction xs with
  | nil => simp at hx
  | cons a as ih =>
    rw [List.map_cons,List.nodup_cons] at h
    rcases List.mem_cons.mp hx with hxa | hxa <;> rcases List.mem_cons.mp hy with hya | hya
    · exact hxa.trans hya.symm
    · subst x
      have hm : f y ∈ as.map f := List.mem_map_of_mem hya
      rw [← he] at hm
      exact False.elim (h.1 hm)
    · subst y
      have hm : f x ∈ as.map f := List.mem_map_of_mem hxa
      rw [he] at hm
      exact False.elim (h.1 hm)
    · exact ih h.2 hxa hya

theorem no_duplicate_anchor (body : Body) (cs : List Claim) (fs : List Fragment) (xs : List Anchor)
    (h : anchored body cs fs xs = true) (x y : Anchor)
    (hx : x ∈ xs) (hy : y ∈ xs) (eq : x.sid = y.sid) : x = y := by
  simp only [anchored,Bool.and_eq_true,decide_eq_true_eq] at h
  exact uniqueBy Anchor.sid xs (h.1.2.2.nodup_iff.mpr h.1.2.1) x y hx hy eq

theorem every_claim_has_one_anchor (body : Body) (cs : List Claim) (fs : List Fragment) (xs : List Anchor)
    (h : anchored body cs fs xs = true) (c : Claim) (hc : c ∈ cs) :
    ∃ x ∈ xs, x.sid = c.sid ∧
      (∀ y ∈ xs, y.sid = c.sid → y = x) ∧
      x.actualBytes = slice body c.quote.start c.quote.stop := by
  have hh := h
  simp only [anchored,Bool.and_eq_true,decide_eq_true_eq] at hh
  have hm : c.sid ∈ xs.map Anchor.sid := hh.1.2.2.mem_iff.mpr (List.mem_map_of_mem hc)
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp hm
  obtain ⟨d,hd,f,hf,de,_,_,_,bytes⟩ := anchored_witness body cs fs xs h x hx
  have ce : d = c := uniqueBy Claim.sid cs hh.1.2.1 d c hd hc (de.trans eq)
  subst d
  exact ⟨x,hx,eq,fun y hy hey => no_duplicate_anchor body cs fs xs h y x hy hx (hey.trans eq.symm),bytes⟩

-- The old nondecreasing interval counterexample: a 20-byte body cannot have
-- the cited start=100,end=110, even if the independent baseline copied that error.
def body20 : Body := List.replicate 20 7
def oldClaim : Claim := ⟨1,⟨100,110⟩,[2]⟩

theorem old_out_of_bounds_rejected :
    quoteValidClaims [oldClaim] = true ∧
    anchored body20 [oldClaim] [⟨1,0,body20⟩] [⟨1,1,100,110,[]⟩] = false := by decide

def exampleBytes : Body := [10,20,30,40]
def exampleClaim : Claim := ⟨1,⟨2,4⟩,[2]⟩

theorem exact_span_positive_and_corruption_rejected :
    anchored exampleBytes [exampleClaim] [⟨7,2,[30,40]⟩] [⟨1,7,0,2,[30,40]⟩] = true ∧
    anchored exampleBytes [exampleClaim] [⟨7,2,[30,40]⟩] [⟨1,7,0,2,[30,99]⟩] = false ∧
    anchored exampleBytes [exampleClaim] [⟨7,2,[30,99]⟩] [⟨1,7,0,2,[30,99]⟩] = false ∧
    anchored exampleBytes [exampleClaim] [⟨7,2,[30,40]⟩]
      [⟨1,7,0,2,[30,40]⟩,⟨1,7,0,2,[30,40]⟩] = false := by decide

end LiteralSpan191
