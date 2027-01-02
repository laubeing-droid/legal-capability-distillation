import DepthWires29
import WireDepthRank
namespace TaggedWireInventory
open DepthWires29 WireDepthRank
variable {n : Nat}
abbrev Tagged (n : Nat) := Fin n×Wire
abbrev Inventory (n : Nat) := List (Tagged n)

def ids (s : Inventory n) : List (Fin n) := s.map Prod.fst
def wires (s : Inventory n) : Stock := s.map Prod.snd
def address (x : Wire) : Nat×Nat := (x.birth,x.slot)
def addresses (s : Inventory n) : List (Nat×Nat) := s.map (fun p=>address p.2)

def mintTagged (book : WireGraph28.Book n) (birth depth : Nat) :
    Nat→List (Fin n)→Inventory n
  | _,[]=>[]
  | i,x::xs=>(x,⟨birth,i,depth,book x⟩)::mintTagged book birth depth (i+1) xs

theorem minted_ids (book : WireGraph28.Book n) (b d k : Nat) (xs : List (Fin n)) :
    ids (mintTagged book b d k xs)=xs := by
  induction xs generalizing k with
  | nil=>rfl
  | cons x xs ih=>simp [mintTagged,ids]; exact ih _

theorem minted_wires (book : WireGraph28.Book n) (b d k : Nat) (xs : List (Fin n)) :
    wires (mintTagged book b d k xs)=mint b d k (xs.map book) := by
  induction xs generalizing k with
  | nil=>rfl
  | cons x xs ih=>simp [mintTagged,wires,mint]; exact ih _

theorem minted_info (book : WireGraph28.Book n) (b d k : Nat) (xs : List (Fin n))
    (p : Tagged n) (h : p∈mintTagged book b d k xs) :
    p.1∈xs∧p.2.birth=b∧k≤p.2.slot∧p.2.depth=d∧p.2.val=book p.1 := by
  induction xs generalizing k with
  | nil=>simp [mintTagged] at h
  | cons x xs ih=>
    rw [mintTagged,List.mem_cons] at h
    rcases h with rfl|h
    · simp
    · obtain ⟨h1,h2,h3,h4,h5⟩ := ih _ h
      exact ⟨by simp [h1],h2,by omega,h4,h5⟩

theorem minted_addresses_unique (book : WireGraph28.Book n) (b d k : Nat) (xs : List (Fin n)) :
    (addresses (mintTagged book b d k xs)).Nodup := by
  induction xs generalizing k with
  | nil=>simp [addresses,mintTagged]
  | cons x xs ih=>
    simp only [mintTagged,addresses,List.map_cons,List.nodup_cons]
    refine ⟨?_,ih _⟩
    intro h
    obtain ⟨p,hp,he⟩ := List.mem_map.mp h
    have hk := (minted_info book b d (k+1) xs p hp).2.2.1
    have hs : p.2.slot=k := congrArg Prod.snd he
    omega

/-- Ordered ID selection without replacement, preserving the actual
remaining list order and producing an old DepthWires Draw witness. -/
theorem tagged_draw (want : List (Fin n)) (s : Inventory n)
    (hn : want.Nodup) (hs : want⊆ids s) :
    ∃ u t : Inventory n,ids u=want ∧ s.Perm (u++t) ∧
      Draw want.length (wires s) (wires u) (wires t) := by
  induction want generalizing s with
  | nil=>exact ⟨[],s,rfl,List.Perm.refl _,⟨rfl,rfl⟩⟩
  | cons id want ih=>
    obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp hn
    obtain ⟨p,hp,hpid⟩ := List.mem_map.mp (hs (by simp : id∈id::want))
    obtain ⟨a,b,he⟩ := List.mem_iff_append.mp hp
    have hsub : want⊆ids (a++b) := by
      intro i hi
      have hm := hs (List.mem_cons_of_mem id hi)
      rw [he] at hm
      simp only [ids,List.map_append,List.map_cons,List.mem_append,List.mem_cons] at hm ⊢
      rcases hm with ha | heq | hb
      · exact .inl ha
      · have he : i=id := heq.trans hpid
        exact False.elim (hnot (he ▸ hi))
      · exact .inr hb
    obtain ⟨u,t,hu,hperm,hd⟩ := ih (a++b) hnd hsub
    refine ⟨p::u,t,?_,?_,?_⟩
    · simp [ids,hpid,←hu]
    · rw [he,List.cons_append]
      exact List.perm_middle.trans (List.Perm.cons _ hperm)
    · rw [List.length_cons,Draw]
      refine ⟨p.2,wires (a++b),wires u,?_,hd,rfl⟩
      exact ⟨wires a,wires b,by simp [he,wires],by simp [wires]⟩

theorem selected_member {s u t : Inventory n} (hp : s.Perm (u++t)) : u⊆s :=
  fun _ hu=>hp.mem_iff.mpr (List.mem_append_left _ hu)

theorem remaining_member {s u t : Inventory n} (hp : s.Perm (u++t)) : t⊆s :=
  fun _ ht=>hp.mem_iff.mpr (List.mem_append_right _ ht)

theorem untouched_id {s u t : Inventory n} (hp : s.Perm (u++t))
    (i : Fin n) (hi : i∈ids s) (hn : i∉ids u) : i∈ids t := by
  have hm := (hp.map Prod.fst).mem_iff.mp hi
  rw [List.map_append,List.mem_append] at hm
  exact hm.resolve_left hn

def Valid (book : WireGraph28.Book n) (r : Rank n) (d b : Nat) (pub : Inventory n) : Prop :=
  (ids pub).Nodup ∧ (addresses pub).Nodup ∧
  ∀ p∈pub,p.2.val=book p.1∧p.2.depth=d-r p.1∧p.2.birth<b

theorem initial_valid (book : WireGraph28.Book n) (r : Rank n) (d : Nat)
    (s : List (Fin n)) (hn : s.Nodup) (hr : ∀ i∈s,r i=0) :
    Valid book r d 1 (mintTagged book 0 d 0 s) := by
  refine ⟨by simpa [minted_ids] using hn,minted_addresses_unique _ _ _ _ _,?_⟩
  intro p hp
  obtain ⟨h1,hb,_,hd,hv⟩ := minted_info book 0 d 0 s p hp
  simp [hv,hd,hr p.1 h1,hb]

theorem publish_valid (book : WireGraph28.Book n) (r : Rank n) (d b lev : Nat)
    (pub : Inventory n) (out : List (Fin n))
    (hp : Valid book r d b pub) (hnd : out.Nodup) (hf : ∀ i∈out,i∉ids pub)
    (hr : ∀ i∈out,r i=lev) :
    Valid book r d (b+1) (mintTagged book b (d-lev) 0 out++pub) := by
  obtain ⟨hi,ha,hval⟩ := hp
  refine ⟨?_,?_,?_⟩
  · simp only [ids,List.map_append]
    change (ids (mintTagged book b (d-lev) 0 out)++ids pub).Nodup
    rw [minted_ids,List.nodup_append]
    exact ⟨hnd,hi,fun a ha c hc he=>hf a ha (he ▸ hc)⟩
  · simp only [addresses,List.map_append,List.nodup_append]
    refine ⟨minted_addresses_unique _ _ _ _ _,ha,?_⟩
    intro a h1 c h2 he
    obtain ⟨x,hx,hxaddr⟩ := List.mem_map.mp h1
    obtain ⟨y,hy,hyaddr⟩ := List.mem_map.mp h2
    have hxB := (minted_info book b (d-lev) 0 out x hx).2.1
    have hyB := (hval y hy).2.2
    have heB := congrArg Prod.fst (hxaddr.trans (he.trans hyaddr.symm))
    change x.2.birth=y.2.birth at heB
    omega
  · intro p hp
    rcases List.mem_append.mp hp with hp|hp
    · obtain ⟨hi,hb,_,hd,hv⟩ := minted_info book b (d-lev) 0 out p hp
      simp [hv,hd,hb,hr p.1 hi]
    · obtain ⟨hv,hd,hborn⟩ := hval p hp
      exact ⟨hv,hd,by omega⟩

theorem published_address_injective (book : WireGraph28.Book n) (r : Rank n) (d b : Nat) (pub : Inventory n)
    (h : Valid book r d b pub) (x y : Tagged n) (hx : x∈pub) (hy : y∈pub)
    (he : address x.2=address y.2) : x.1=y.1 := by
  have aux : ∀ (ps : Inventory n),(addresses ps).Nodup → ∀ x y : Tagged n,
      x∈ps → y∈ps → address x.2=address y.2 → x=y := by
    intro ps
    induction ps with
    | nil=>intro _ x y hx; simp at hx
    | cons a ps ih =>
      intro hn x y hx hy he
      simp only [addresses,List.map_cons,List.nodup_cons] at hn
      rcases List.mem_cons.mp hx with h1|h1
      · subst x
        rcases List.mem_cons.mp hy with h2|h2
        · exact h2.symm
        · exact False.elim (hn.1 (List.mem_map.mpr ⟨y,h2,he.symm⟩))
      · rcases List.mem_cons.mp hy with h2|h2
        · subst y
          exact False.elim (hn.1 (List.mem_map.mpr ⟨x,h1,he⟩))
        · exact ih hn.2 x y h1 h2 he
  exact congrArg Prod.fst (aux pub h.2.1 x y hx hy he)

theorem tokens_exact (book : WireGraph28.Book n) (r : Rank n) (d b : Nat)
    (pub u : Inventory n) (h : Valid book r d b pub) (hs : u⊆pub) :
    tokens (wires u)=(ids u).map book := by
  unfold tokens wires ids
  simp only [List.map_map,Function.comp_def]
  exact List.map_congr_left (fun p hp=>(h.2.2 p (hs hp)).1)

end TaggedWireInventory
