import WireTraceEncoding
namespace WireExecutionAddresses
open DepthWires29 TaggedWireInventory

theorem draw_partition (k : Nat) (s u t : Stock) (h : Draw k s u t) :
    s.Perm (u++t) := by
  induction k generalizing s u t with
  | zero=>obtain ⟨rfl,rfl⟩ := h;exact List.Perm.refl _
  | succ k ih=>
    obtain ⟨x,r,v,⟨a,c,hs,hr⟩,ht,rfl⟩ := h
    have h1 : s.Perm (x::r) := by rw [hs,hr];exact List.perm_middle
    exact h1.trans (List.Perm.cons x (ih r v t ht))

theorem mint_address_list (b d start : Nat) (ys : PortMeet26.State) :
    (mint b d start ys).map address=(List.range' start ys.length).map (fun i=>(b,i)) := by
  induction ys generalizing start with
  | nil=>rfl
  | cons y ys ih=>
    simp only [mint,List.map_cons,List.length_cons,List.range'_succ,address]
    rw [ih]

theorem mint_addresses_nodup (b d start : Nat) (ys : PortMeet26.State) :
    ((mint b d start ys).map address).Nodup := by
  rw [mint_address_list]
  exact List.Nodup.map (fun _ _ h=>congrArg Prod.snd h) (List.nodup_range' 1 (by decide))

theorem mint_all_birth (b d start : Nat) (ys : PortMeet26.State) (w : Wire)
    (h : w∈mint b d start ys) : w.birth=b := by
  induction ys generalizing start with
  | nil=>simp [mint] at h
  | cons y ys ih=>
    rw [mint,List.mem_cons] at h
    rcases h with rfl|hw
    · rfl
    · exact ih _ hw

/-- Every generated step consumes only previously available wires,
and introduces fresh birth addresses. -/
theorem one_addresses (j : Job) (b : Nat) (s : Stock) (p : Step)
    (h : One j b s p) (hborn : ∀ w∈s,w.birth<b) :
    (∀ w∈p.1.pins,w.birth<b) ∧ (∀ w∈p.1.issued,w.birth=b) ∧
    (∀ w∈p.2,w.birth<b+1) ∧ (p.1.issued.map address).Nodup := by
  obtain ⟨o,_,x,xs,t,y,k,hd,_,_,rfl⟩ := h
  have hp := draw_partition _ _ _ _ hd
  simp only [post]
  refine ⟨?_,?_,?_,mint_addresses_nodup b k 0 y⟩
  · intro w hw
    exact hborn w (hp.mem_iff.mpr (List.mem_append_left _ hw))
  · intro w hw
    exact mint_all_birth b k 0 y w hw
  · intro w hw
    rcases List.mem_append.mp hw with hm|hm
    · have hh := mint_all_birth b k 0 y w hm;omega
    · have hh := hborn w (hp.mem_iff.mpr (List.mem_append_right _ hm));omega

theorem execution_edges_earlier (j : Job) (b : Nat) (s : Stock) (es : Trace) (z : Stock)
    (h : Execution j b s es z) (hborn : ∀ w∈s,w.birth<b) :
    ∀ (i : Nat) (e : Event),es[i]?=some e →
      (∀ w∈e.pins,w.birth<b+i)∧(∀ w∈e.issued,w.birth=b+i) := by
  induction es generalizing b s with
  | nil=>intro i e h; simp at h
  | cons e es ih=>
    obtain ⟨t,hstep,hrest⟩ := h
    obtain ⟨hp,hi,ht,_⟩ := one_addresses j b s (e,t) hstep hborn
    intro i v hv
    cases i with
    | zero=>
      simp at hv
      subst v
      simpa using And.intro hp hi
    | succ i=>
      obtain ⟨h1,h2⟩ := ih (b+1) t hrest ht i v (by simpa using hv)
      exact ⟨fun w hw=>by have hh := h1 w hw;omega,fun w hw=>by have hh := h2 w hw;omega⟩

theorem execution_issued_lower (j : Job) (b : Nat) (s : Stock) (es : Trace) (z : Stock)
    (h : Execution j b s es z) :
    ∀ w∈es.flatMap Event.issued,b≤w.birth := by
  induction es generalizing b s with
  | nil=>simp
  | cons e es ih=>
    obtain ⟨t,hstep,hrest⟩ := h
    intro w hw
    rcases List.mem_append.mp hw with h1|h2
    · obtain ⟨o,_,x,xs,rest,y,k,_,_,_,he⟩ := hstep
      have hp : e=(post b o (x::xs) rest y k).1 := congrArg Prod.fst he
      rw [hp] at h1
      exact Nat.le_of_eq (mint_all_birth b k 0 y w h1).symm
    · exact Nat.le_trans (by omega) (ih (b+1) t hrest w h2)

theorem global_issued_unique (j : Job) (b : Nat) (s : Stock) (es : Trace) (z : Stock)
    (h : Execution j b s es z) :
    ((es.flatMap Event.issued).map address).Nodup := by
  induction es generalizing b s with
  | nil=>simp
  | cons e es ih=>
    obtain ⟨t,hstep,hrest⟩ := h
    simp only [List.flatMap_cons,List.map_append,List.nodup_append]
    obtain ⟨o,_,x,xs,rest,y,k,_,_,_,he⟩ := hstep
    have he' : e=(post b o (x::xs) rest y k).1 := congrArg Prod.fst he
    refine ⟨?_,ih (b+1) t hrest,?_⟩
    · rw [he']; exact mint_addresses_nodup b k 0 y
    · intro a ha c hc haddr
      obtain ⟨w,hw,he1⟩ := List.mem_map.mp ha
      obtain ⟨v,hv,he2⟩ := List.mem_map.mp hc
      rw [he'] at hw
      have hb := mint_all_birth b k 0 y w hw
      have hf := execution_issued_lower j (b+1) t es z hrest v hv
      have hh := congrArg Prod.fst (he1.trans (haddr.trans he2.symm))
      change w.birth=v.birth at hh
      omega

theorem generated_addresses_acyclic (j : Job) (d : Nat) (boundary : PortMeet26.State) (es : Trace) (z : Stock)
    (h : (es,z)∈search j d boundary) :
    (((mint 0 d 0 boundary)++es.flatMap Event.issued).map address).Nodup ∧
    ∀ (i : Nat) (e : Event),es[i]?=some e →
      (∀ w∈e.pins,w.birth<1+i) ∧ (∀ w∈e.issued,w.birth=1+i) := by
  have he := (depth_exact j d boundary es z).mp h
  refine ⟨?_,execution_edges_earlier j 1 (mint 0 d 0 boundary) es z he (fun w hw=>by
    have hv := mint_all_birth 0 d 0 boundary w hw;omega)⟩
  rw [List.map_append,List.nodup_append]
  refine ⟨mint_addresses_nodup 0 d 0 boundary,global_issued_unique _ _ _ _ _ he,?_⟩
  intro a ha c hc haddr
  obtain ⟨w,hw,he1⟩ := List.mem_map.mp ha
  obtain ⟨v,hv,he2⟩ := List.mem_map.mp hc
  have hb := mint_all_birth 0 d 0 boundary w hw
  have hf := execution_issued_lower j 1 _ _ _ he v hv
  have hh := congrArg Prod.fst (he1.trans (haddr.trans he2.symm))
  change w.birth=v.birth at hh
  omega

end WireExecutionAddresses
