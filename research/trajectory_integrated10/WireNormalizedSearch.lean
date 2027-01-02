import WireExecutionAddresses
namespace WireNormalizedSearch
open PortMeet26 DepthWires29 TaggedWireInventory WireTraceEncoding WireExecutionAddresses

theorem final_birth_bound (j : Job) (b : Nat) (s : Stock) (es : Trace) (z : Stock)
    (h : Execution j b s es z) (hb : ∀ w∈s,w.birth<b) :
    ∀ w∈z,w.birth<b+es.length := by
  induction es generalizing b s with
  | nil =>
    have he : z=s := h
    subst z
    simpa using hb
  | cons e es ih =>
    obtain ⟨t,hstep,hrest⟩ := h
    have ht := (one_addresses j b s (e,t) hstep hb).2.2.1
    intro w hw
    have h' := ih (b+1) t hrest ht w hw
    simp at *
    omega

/-- Directly normalize ANY actual enumerated execution. The proof of
membership supplies the birth bound for each ordered input/terminal
address; internal indices are precisely the minted call positions. -/
def normalize (j : Job) (d : Nat) (boundary : State) (path : Path)
    (h : path∈search j d boundary) (evidence : Event→List Nat) :
    WireCanonical.Graph path.1.length :=
  let es := path.1
  let z := path.2
  ⟨boundary.map tokenCode,
    fun i=>
      let e:=es.get i
      ⟨e.key,evidence e,
        e.pins.attach.map (fun p=>refOf es.length p.1 (by
          have h' := (generated_addresses_acyclic j d boundary es z h).2 i.val e
            (List.getElem?_eq_some_iff.mpr ⟨i.isLt,rfl⟩)
          have hp := h'.1 p.1 p.2
          have hi : i.val<es.length := i.isLt
          omega)),
        e.issued.map (fun w=>tokenCode w.val)⟩,
    z.attach.map (fun w=>(refOf es.length w.1 (by
      have h' := final_birth_bound j 1 (mint 0 d 0 boundary) es z
        ((depth_exact j d boundary es z).mp h)
        (fun w hw=>by have hw' := mint_all_birth 0 d 0 boundary w hw;omega)
        w.1 w.2
      omega),tokenCode w.1.val))⟩

theorem normalize_inputs_exact (j : Job) (d : Nat) (boundary : State) (path : Path)
    (h : path∈search j d boundary) (evidence : Event→List Nat) (i : Fin path.1.length) :
    ((normalize j d boundary path h evidence).rows i).pins.map addressOf =
      (path.1.get i).pins.map address := by
  simp only [normalize,List.map_map,Function.comp_def,ref_address_exact]
  exact List.attach_map_val (l:=(path.1.get i).pins) (f:=address)

theorem normalize_terminal_exact (j : Job) (d : Nat) (boundary : State) (path : Path)
    (h : path∈search j d boundary) (evidence : Event→List Nat) :
    ((normalize j d boundary path h evidence).terminal.map (fun p=>(addressOf p.1,p.2))) =
      path.2.map (fun w=>(address w,tokenCode w.val)) := by
  simp only [normalize,List.map_map,Function.comp_def,ref_address_exact]
  exact List.attach_map_val (l:=path.2) (f:=fun w=>(address w,tokenCode w.val))

abbrev AnyGraph := (m : Nat) × WireCanonical.Graph m

def anyCanonical (g : AnyGraph) : WireCanonical.GraphCode :=
  WireCanonical.canonical g.2

def AnyIso (g h : AnyGraph) : Prop :=
  ∃ e : g.1=h.1,WireCanonical.Isomorphic (e ▸ g.2) h.2

theorem any_canonical_exact (g h : AnyGraph) :
    anyCanonical g=anyCanonical h ↔ AnyIso g h := by
  obtain ⟨m,g⟩ := g
  obtain ⟨k,h⟩ := h
  constructor
  · intro he
    have he' : m=k := by
      by_contra hn
      exact (different_graph_sizes_ne g h hn) he
    subst k
    exact ⟨rfl,(WireCanonical.canonical_iff_iso g h).mp he⟩
  · rintro ⟨he,hi⟩
    change m=k at he
    subst k
    exact (WireCanonical.canonical_iff_iso g h).mpr hi

def normalizedSearch (j : Job) (d : Nat) (boundary : State) (evidence : Event→List Nat) :
    List AnyGraph :=
  (search j d boundary).attach.map
    (fun p=>⟨p.1.1.length,normalize j d boundary p.1 p.2 evidence⟩)

def canonicalSearch (j : Job) (d : Nat) (boundary : State) (evidence : Event→List Nat) :
    Finset WireCanonical.GraphCode :=
  ((normalizedSearch j d boundary evidence).map anyCanonical).toFinset

theorem canonicalSearch_exact (j : Job) (d : Nat) (boundary : State) (evidence : Event→List Nat)
    (g : AnyGraph) :
    anyCanonical g∈canonicalSearch j d boundary evidence ↔
      ∃ (p : Path) (h : p∈search j d boundary),
        AnyIso ⟨p.1.length,normalize j d boundary p h evidence⟩ g := by
  simp only [canonicalSearch,List.mem_toFinset,List.mem_map,normalizedSearch,any_canonical_exact]
  constructor
  · rintro ⟨a,⟨p,_,rfl⟩,ha⟩
    exact ⟨p.1,p.2,ha⟩
  · rintro ⟨p,h,hiso⟩
    exact ⟨⟨p.1.length,normalize j d boundary p h evidence⟩,
      ⟨⟨p,h⟩,List.mem_attach _ _,rfl⟩,hiso⟩

theorem canonical_search_unique (j : Job) (d : Nat) (boundary : State) (evidence : Event→List Nat) :
    (canonicalSearch j d boundary evidence).toList.Nodup := Finset.nodup_toList _

/-- End-to-end graph completeness reaches the actual canonical search,
retaining the exact correspondence witness of each ordered pin and
issued position, plus published-address injection and terminal values. -/
theorem every_legal_graph_canonicalized {n : Nat} (j : Job) (book : WireGraph28.Book n) (d : Nat)
    (boundary : List (Fin n)) (g : WireGraph28.Graph n)
    (ht : WireGraph28.Top boundary g) (hf : WireDepthRank.Fresh boundary g)
    (hnd : (g.flatMap WireGraph28.takeIds).Nodup)
    (hlocal : ∀ v∈g,WireGraphExecution.Local j book v)
    (hd : ∀ l∈WireDepthRank.levelTrace (fun _=>0) g,l≤d)
    (evidence : Event→List Nat) :
    ∃ (es : List (WireGraphExecution.TaggedEvent n)) (z pub : Inventory n)
      (hmem : (es.map WireGraphExecution.forget,wires z)∈search j d (boundary.map book)),
      WireGraphExecution.Corresponds g es ∧
      Valid book (WireDepthRank.finalRank (fun _=>0) g) d (1+es.length) pub ∧
      WireCanonical.canonical (normalize j d (boundary.map book)
        (es.map WireGraphExecution.forget,wires z) hmem evidence)∈
      canonicalSearch j d (boundary.map book) evidence := by
  obtain ⟨es,z,pub,hm,hcorr,hval,_,_,_⟩ :=
    WireGraphExecution.arbitrary_graph_generated j book d boundary g ht hf hnd hlocal hd
  let p : Path := (es.map WireGraphExecution.forget,wires z)
  let a : AnyGraph := ⟨p.1.length,normalize j d (boundary.map book) p hm evidence⟩
  have hc : anyCanonical a∈canonicalSearch j d (boundary.map book) evidence :=
    (canonicalSearch_exact j d (boundary.map book) evidence a).mpr
      ⟨p,hm,rfl,Equiv.refl _,WireCanonical.rename_id _⟩
  exact ⟨es,z,pub,hm,hcorr,hval,hc⟩

end WireNormalizedSearch
