import WireGraphExecution
import WireCanonical
namespace WireTraceEncoding
open PortMeet26 DepthWires29 TaggedWireInventory WireDepthRank WireGraphExecution
variable {n : Nat}

/-- All real token fields, including the economic origin, remain in the
canonical observation. Only computation-local wire birth/name is relabeled. -/
def tokenCode (x : Token) : WireCanonical.Label :=
  [x.tag.area,x.tag.rev,x.tag.unitId,x.tag.role,x.tag.payer,x.tag.payee,
   x.tag.grade,x.tag.epoch,x.tag.receipt,x.origin,x.units]

theorem tokenCode_injective : Function.Injective tokenCode := by
  intro a b h
  cases a with | mk ap ao au =>
  cases b with | mk bp bo bu =>
  cases ap
  cases bp
  simp [tokenCode] at h ⊢
  simpa [and_assoc] using h

def addressOf {m : Nat} : WireCanonical.Ref m→Nat×Nat
  | .boundary k => (0,k)
  | .internal i k => (i.val+1,k)

/-- The actual birth index is normalized to Fin m, with boundary separate. -/
def refOf (m : Nat) (w : Wire) (hm : w.birth≤m) : WireCanonical.Ref m :=
  if hb : w.birth=0 then .boundary w.slot
  else .internal ⟨w.birth-1,by omega⟩ w.slot

theorem ref_address_exact (m : Nat) (w : Wire) (hm : w.birth≤m) :
    addressOf (refOf m w hm)=address w := by
  unfold refOf
  split
  · rename_i h
    simp [addressOf,address,h]
  · rename_i h
    simp [addressOf,address];omega

theorem normalized_ref_injective (m : Nat) (book : WireGraph28.Book n) (r : Rank n) (d : Nat)
    (pub : Inventory n) (h : Valid book r d (m+1) pub) (x y : Tagged n) (hx : x∈pub) (hy : y∈pub)
    (he : refOf m x.2 (by have h' := (h.2.2 x hx).2.2;omega)=
          refOf m y.2 (by have h' := (h.2.2 y hy).2.2;omega)) :
    x.1=y.1 := by
  have hh := congrArg addressOf he
  rw [ref_address_exact,ref_address_exact] at hh
  exact published_address_injective book r d (m+1) pub h x y hx hy hh

/-- Actual tagged execution converted row by row using published address
proof, preserves the ordered inputs, outputs, evidence IDs and terminal
observations. No default is inserted for an invalid address. -/
def traceGraph (book : WireGraph28.Book n) (r : Rank n) (d : Nat) (boundary : List (Fin n))
    (es : List (TaggedEvent n)) (z pub : Inventory n)
    (h : Valid book r d (1+es.length) pub) (hz : z⊆pub) (hrec : RecordedIn pub es)
    (evidence : TaggedEvent n→List Nat) : WireCanonical.Graph es.length :=
  ⟨boundary.map (fun i=>tokenCode (book i)),
    fun i =>
      let e:=es.get i
      ⟨e.key,evidence e,
        e.pins.attach.map (fun p=>refOf es.length p.1.2 (by
          have hp := (hrec e (List.get_mem es i)).1 p.2
          have hb := (h.2.2 p.1 hp).2.2
          omega)),
        e.issued.map (fun p=>tokenCode p.2.val)⟩,
    z.attach.map (fun p=>(refOf es.length p.1.2 (by
      have hb := (h.2.2 p.1 (hz p.2)).2.2
      omega),tokenCode p.1.2.val))⟩

theorem trace_pin_addresses (book : WireGraph28.Book n) (r : Rank n) (d : Nat) (boundary : List (Fin n))
    (es : List (TaggedEvent n)) (z pub : Inventory n)
    (h : Valid book r d (1+es.length) pub) (hz : z⊆pub) (hrec : RecordedIn pub es)
    (evidence : TaggedEvent n→List Nat) (i : Fin es.length) :
    ((traceGraph book r d boundary es z pub h hz hrec evidence).rows i).pins.map addressOf =
      addresses (es.get i).pins := by
  simp only [traceGraph,List.map_map,Function.comp_def,ref_address_exact,addresses]
  exact List.attach_map_val (l:=(es.get i).pins) (f:=fun p : Tagged n=>address p.2)

theorem trace_outputs_exact (book : WireGraph28.Book n) (r : Rank n) (d : Nat) (boundary : List (Fin n))
    (es : List (TaggedEvent n)) (z pub : Inventory n)
    (h : Valid book r d (1+es.length) pub) (hz : z⊆pub) (hrec : RecordedIn pub es)
    (evidence : TaggedEvent n→List Nat) (i : Fin es.length) :
    ((traceGraph book r d boundary es z pub h hz hrec evidence).rows i).outputs=
      (es.get i).issued.map (fun p=>tokenCode p.2.val) := rfl

theorem trace_terminal_exact (book : WireGraph28.Book n) (r : Rank n) (d : Nat) (boundary : List (Fin n))
    (es : List (TaggedEvent n)) (z pub : Inventory n)
    (h : Valid book r d (1+es.length) pub) (hz : z⊆pub) (hrec : RecordedIn pub es)
    (evidence : TaggedEvent n→List Nat) :
    ((traceGraph book r d boundary es z pub h hz hrec evidence).terminal.map
      (fun x=>(addressOf x.1,x.2))) =
      z.map (fun p=>(address p.2,tokenCode p.2.val)) := by
  simp only [traceGraph,List.map_map,Function.comp_def,ref_address_exact]
  exact List.attach_map_val (l:=z) (f:=fun p : Tagged n=>(address p.2,tokenCode p.2.val))

theorem mint_index (b depth slot : Nat) (ys : State) (k : Nat) (w : Wire)
    (h : (mint b depth slot ys)[k]?=some w) :
    w.birth=b ∧ w.slot=slot+k := by
  induction ys generalizing slot k with
  | nil=>simp [mint] at h
  | cons y ys ih=>
    cases k with
    | zero=>
      simp [mint] at h
      subst w
      simp
    | succ k=>
      have hh := ih (slot+1) k (by simpa [mint] using h)
      exact ⟨hh.1,by omega⟩

theorem execution_birth_index (j : Job) (b : Nat) (s : Stock) (es : Trace) (z : Stock)
    (h : Execution j b s es z) :
    ∀ i e,i<es.length→es[i]?=some e→∀ (k : Nat) (w : Wire),e.issued[k]?=some w→
      w.birth=b+i∧w.slot=k := by
  induction es generalizing b s with
  | nil=>intro i e hi; simp at hi
  | cons e es ih=>
    obtain ⟨t,hstep,hrest⟩ := h
    intro i a hi ha k w hw
    cases i with
    | zero=>
      simp at ha
      subst a
      obtain ⟨o,_,x,xs,rest,y,lev,_,_,_,he⟩ := hstep
      have he' := congrArg Prod.fst he
      rw [show e=(post b o (x::xs) rest y lev).1 from he'] at hw
      exact mint_index b lev 0 y k w (by simpa [post] using hw) |> fun h=>⟨by simpa using h.1,by simpa using h.2⟩
    | succ i=>
      have hi' : i<es.length := by simpa using hi
      have hh := ih (b+1) t hrest i a hi' (by simpa using ha) k w hw
      exact ⟨by omega,hh.2⟩

/-- Canonical equivalence directly for two certified real traces with the
same number of graph nodes. If different lengths, output code contains
different row counts and cannot be the same graph. -/
theorem canonical_trace_exact (book : WireGraph28.Book n) (r : Rank n) (d : Nat)
    (boundary : List (Fin n)) (es : List (TaggedEvent n)) (z pub : Inventory n)
    (h : Valid book r d (1+es.length) pub) (hz : z⊆pub) (hrec : RecordedIn pub es)
    (evidence : TaggedEvent n→List Nat) (g : WireCanonical.Graph es.length) :
    WireCanonical.canonical (traceGraph book r d boundary es z pub h hz hrec evidence)=
      WireCanonical.canonical g ↔
      WireCanonical.Isomorphic (traceGraph book r d boundary es z pub h hz hrec evidence) g :=
  WireCanonical.canonical_iff_iso _ _

theorem normalized_ref_same_identity (m : Nat) (book : WireGraph28.Book n) (r : Rank n) (d : Nat)
    (pub : Inventory n) (h : Valid book r d (m+1) pub) (x y : Tagged n) (hx : x∈pub) (hy : y∈pub)
    (he : x.1=y.1) :
    refOf m x.2 (by have h' := (h.2.2 x hx).2.2;omega)=
    refOf m y.2 (by have h' := (h.2.2 y hy).2.2;omega) := by
  have hxy : x=y := List.inj_on_of_nodup_map (f:=Prod.fst) h.1 hx hy he
  subst y
  rfl

theorem canonical_code_length {m : Nat} (g : WireCanonical.Graph m) :
    (WireCanonical.canonical g).length=m+2 := by
  obtain ⟨σ,hσ⟩ := (WireCanonical.orbit_mem g _).mp (WireCanonical.canonical_member g)
  rw [←hσ]
  simp [WireCanonical.encode,Nat.add_comm];omega

theorem different_graph_sizes_ne {m k : Nat} (g : WireCanonical.Graph m) (h : WireCanonical.Graph k)
    (hne : m≠k) :
    WireCanonical.canonical g≠WireCanonical.canonical h := by
  intro he
  have hl := congrArg List.length he
  rw [canonical_code_length,canonical_code_length] at hl
  omega

end WireTraceEncoding
