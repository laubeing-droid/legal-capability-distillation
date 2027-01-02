import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.Lex
import Mathlib.Data.List.OfFn
import Mathlib.Data.Finset.Max

namespace WireCanonical
variable {m : Nat}

inductive Ref (m : Nat) where
  | boundary (slot : Nat)
  | internal (node : Fin m) (slot : Nat)
  deriving DecidableEq

abbrev Label := List Nat
abbrev RefCode := List Nat
abbrev RowCode := List (List (List Nat))
abbrev GraphCode := List RowCode

structure Row (m : Nat) where
  opKey : Nat
  evidence : List Nat
  pins : List (Ref m)
  outputs : List Label

structure Graph (m : Nat) where
  boundary : List Label
  rows : Fin m→Row m
  terminal : List (Ref m×Label)

def refRename (σ : Equiv.Perm (Fin m)) : Ref m→Ref m
  | .boundary k=>.boundary k
  | .internal i k=>.internal (σ i) k

def rowRename (σ : Equiv.Perm (Fin m)) (r : Row m) : Row m :=
  {r with pins:=r.pins.map (refRename σ)}

def rename (σ : Equiv.Perm (Fin m)) (g : Graph m) : Graph m :=
  ⟨g.boundary,fun j=>rowRename σ (g.rows (σ.symm j)),
   g.terminal.map (fun (r,l)=>(refRename σ r,l))⟩

theorem ref_rename_comp (σ τ : Equiv.Perm (Fin m)) (r : Ref m) :
    refRename τ (refRename σ r)=refRename (σ.trans τ) r := by
  cases r <;> rfl

theorem ref_rename_id (r : Ref m) : refRename (Equiv.refl _) r=r := by cases r <;> rfl

theorem row_rename_comp (σ τ : Equiv.Perm (Fin m)) (r : Row m) :
    rowRename τ (rowRename σ r)=rowRename (σ.trans τ) r := by
  cases r
  simp [rowRename,List.map_map,Function.comp_def,ref_rename_comp]

theorem row_rename_id (r : Row m) : rowRename (Equiv.refl _) r=r := by
  have he : (refRename (Equiv.refl (Fin m)))=id := funext ref_rename_id
  cases r
  simp [rowRename,he]

theorem rename_comp (σ τ : Equiv.Perm (Fin m)) (g : Graph m) :
    rename τ (rename σ g)=rename (σ.trans τ) g := by
  cases g
  simp only [rename,Equiv.symm_trans_apply,row_rename_comp,List.map_map,Function.comp_def,ref_rename_comp]

theorem rename_id (g : Graph m) : rename (Equiv.refl _) g=g := by
  cases g
  simp [rename,row_rename_id,ref_rename_id]

def refCode : Ref m→RefCode
  | .boundary k=>[0,k]
  | .internal i k=>[1,i.val,k]

theorem refCode_injective : Function.Injective (@refCode m) := by
  intro a b h
  cases a <;> cases b <;> simp [refCode] at h ⊢
  · exact h
  · exact ⟨Fin.ext h.1,h.2⟩

def rowCode (r : Row m) : RowCode :=
  [[[r.opKey]],[r.evidence],r.pins.map refCode,r.outputs]

theorem rowCode_injective : Function.Injective (@rowCode m) := by
  intro a b h
  cases a with | mk ka ea pa oa =>
  cases b with | mk kb eb pb ob =>
  simp only [rowCode,List.cons.injEq,List.nil_eq,List.singleton_inj] at h
  obtain ⟨h1,h2,h3,h4⟩ := h
  have hp := List.map_injective_iff.mpr refCode_injective h3
  have e1 := h1.1.1
  have e2 := h2.1
  have e4 := h4.1
  subst kb;subst eb;subst pb;subst ob;rfl

def terminalCode (x : Ref m×Label) : List (List Nat) := [refCode x.1,x.2]

theorem terminalCode_injective : Function.Injective (@terminalCode m) := by
  intro a b h
  obtain ⟨x,l⟩ := a
  obtain ⟨y,k⟩ := b
  simp [terminalCode] at h
  exact Prod.ext (refCode_injective h.1) h.2

/-- Framed nested lexicographic code avoids ambiguity of concatenation.
Boundary labels, full ordered pin and output lists, stable authorization/
evidence key and ordered terminal observations are retained. Only the
internal numbering changes; search slack depths do not enter the code. -/
def encode (g : Graph m) : GraphCode :=
  [g.boundary]::(g.terminal.map terminalCode)::List.ofFn (fun i=>rowCode (g.rows i))

theorem encode_injective : Function.Injective (@encode m) := by
  intro a b h
  cases a with | mk ba ra ta =>
  cases b with | mk bb rb tb =>
  simp only [encode,List.cons.injEq,List.singleton_inj] at h
  obtain ⟨h1,h2,h3⟩ := h
  have ht := List.map_injective_iff.mpr terminalCode_injective h2
  have hrows := List.ofFn_injective h3
  have hr : ra=rb := funext (fun i=>rowCode_injective (congrFun hrows i))
  have hb := h1.1
  subst bb;subst rb;subst tb;rfl

def orbit (g : Graph m) : Finset GraphCode :=
  (Finset.univ : Finset (Equiv.Perm (Fin m))).image (fun σ=>encode (rename σ g))

theorem orbit_mem (g : Graph m) (c : GraphCode) :
    c∈orbit g ↔ ∃ σ : Equiv.Perm (Fin m),encode (rename σ g)=c := by simp [orbit]

theorem orbit_nonempty (g : Graph m) : (orbit g).Nonempty :=
  ⟨_,(orbit_mem g _).mpr ⟨Equiv.refl _,rfl⟩⟩

/-- Enumerate all internal permutations, choose least exact framed code.
This is a finite actual normalization, not a promise of a fast graph
isomorphism algorithm. -/
def canonical (g : Graph m) : GraphCode := (orbit g).min' (orbit_nonempty g)

def Isomorphic (g h : Graph m) : Prop := ∃ σ : Equiv.Perm (Fin m),rename σ g=h

theorem orbit_invariant (σ : Equiv.Perm (Fin m)) (g : Graph m) :
    orbit (rename σ g)=orbit g := by
  ext c
  rw [orbit_mem,orbit_mem]
  constructor
  · rintro ⟨τ,h⟩
    exact ⟨σ.trans τ,by rwa [rename_comp] at h⟩
  · rintro ⟨τ,h⟩
    refine ⟨σ.symm.trans τ,?_⟩
    rw [rename_comp]
    have he : σ.trans (σ.symm.trans τ)=τ := by ext i;simp
    rw [he,h]

theorem canonical_iff_iso (g h : Graph m) : canonical g=canonical h ↔ Isomorphic g h := by
  constructor
  · intro he
    have hg : canonical g∈orbit g := Finset.min'_mem _ _
    have hh : canonical h∈orbit h := Finset.min'_mem _ _
    obtain ⟨σ,hσ⟩ := (orbit_mem g _).mp hg
    obtain ⟨τ,hτ⟩ := (orbit_mem h _).mp hh
    have hs : rename σ g=rename τ h := encode_injective (hσ.trans (he.trans hτ.symm))
    refine ⟨σ.trans τ.symm,?_⟩
    rw [←rename_comp,hs,rename_comp]
    have ht : τ.trans τ.symm=Equiv.refl _ := by ext i;simp
    rw [ht,rename_id]
  · rintro ⟨σ,rfl⟩
    have hset := orbit_invariant σ g
    have ha : canonical (rename σ g)∈orbit g := by rw [←hset];exact Finset.min'_mem _ _
    have hb : canonical g∈orbit (rename σ g) := by rw [hset];exact Finset.min'_mem _ _
    exact le_antisymm (Finset.min'_le _ _ ha) (Finset.min'_le _ _ hb)

theorem canonical_member (g : Graph m) : canonical g∈orbit g := Finset.min'_mem _ _

theorem canonical_le_all (g : Graph m) (σ : Equiv.Perm (Fin m)) : canonical g≤encode (rename σ g) :=
  Finset.min'_le _ _ ((orbit_mem g _).mpr ⟨σ,rfl⟩)

theorem factorial_trial_bound (g : Graph m) : (orbit g).card≤m.factorial := by
  have hb : (orbit g).card≤(Finset.univ : Finset (Equiv.Perm (Fin m))).card := Finset.card_image_le
  simpa [Fintype.card_perm] using hb

theorem permutation_trials_exact (m : Nat) :
    (Finset.univ : Finset (Equiv.Perm (Fin m))).card=m.factorial := by simp [Fintype.card_perm]

def dedup (gs : List (Graph m)) : Finset GraphCode :=
  (gs.map canonical).toFinset

theorem dedup_exact (gs : List (Graph m)) (g : Graph m) :
    canonical g∈dedup gs ↔ ∃ h∈gs,Isomorphic h g := by
  simp [dedup,List.mem_map,canonical_iff_iso]

theorem dedup_unique (gs : List (Graph m)) : (dedup gs).toList.Nodup := Finset.nodup_toList _

end WireCanonical
