import WireNormalizedSearch
import BridgeClamps138
import Mathlib.Data.List.Nodup

namespace BridgeTraceReplay138
open DepthWires29 TaggedWireInventory WireTraceEncoding WireExecutionAddresses
open PortMeet26

-- Old proof already gives unique issuance and birth ordering. The missing
-- accounting below is all consumed addresses PLUS all remaining addresses.
def created (boundary : State) (d : Nat) (es : Trace) : Stock :=
  mint 0 d 0 boundary ++ es.flatMap Event.issued

theorem execution_partition (j : Job) (b : Nat) (s : Stock) (es : Trace) (z : Stock)
    (h : Execution j b s es z) :
    (s++es.flatMap Event.issued).Perm (es.flatMap Event.pins++z) := by
  induction es generalizing b s with
  | nil=>have hh:z=s:=h; subst z; simp
  | cons e es ih=>
    obtain ⟨t,hstep,hrest⟩:=h
    obtain ⟨o,_,x,xs,rest,y,k,hd,_,_,hp⟩:=hstep
    have he:e=(post b o (x::xs) rest y k).1:=congrArg Prod.fst hp
    have ht:t=(post b o (x::xs) rest y k).2:=congrArg Prod.snd hp
    have hdraw:=draw_partition _ _ _ _ hd
    have hpart : s.Perm (e.pins++rest) := by simpa [he,post] using hdraw
    have hnew : t=e.issued++rest := by simp [ht,he,post]
    have hnext:=ih (b+1) t hrest
    have q1 := hpart.append_right (e.issued++es.flatMap Event.issued)
    have q2 := (List.perm_append_comm_assoc rest e.issued (es.flatMap Event.issued)).append_left e.pins
    rw [hnew] at hnext
    have q3 := hnext.append_left e.pins
    simp only [List.append_assoc] at q1 q2 q3
    simpa only [List.flatMap_cons,List.append_assoc] using q1.trans (q2.trans q3)

theorem generated_partition (j : Job) (d : Nat) (boundary : State) (p : Path)
    (h : p∈search j d boundary) :
    (created boundary d p.1).Perm (p.1.flatMap Event.pins++p.2) :=
  execution_partition j 1 _ _ _ ((depth_exact j d boundary p.1 p.2).mp h)

theorem all_consumption_unique (j : Job) (d : Nat) (boundary : State) (p : Path)
    (h : p∈search j d boundary) :
    ((p.1.flatMap Event.pins++p.2).map address).Nodup := by
  have nd := (generated_addresses_acyclic j d boundary p.1 p.2 h).1
  exact ((generated_partition j d boundary p h).map address).nodup_iff.mp nd

theorem every_issued_spent_or_retained (j : Job) (d : Nat) (boundary : State) (p : Path)
    (h : p∈search j d boundary) (a : Nat×Nat) :
    ((p.1.flatMap Event.pins).map address).count a+(p.2.map address).count a =
      if a∈(created boundary d p.1).map address then 1 else 0 := by
  have perm:=(generated_partition j d boundary p h).map address
  have nd:=(generated_addresses_acyclic j d boundary p.1 p.2 h).1
  rw [←List.count_append,←List.map_append,←perm.count_eq]
  exact nd.count

-- Exact index into immutable published stock; no default token for a missing ID.
def lookup (pub : Stock) (a : Nat×Nat) : Option (Fin pub.length) :=
  pub.findFinIdx? fun w=>decide (address w=a)

def readWire (pub : Stock) (a : Nat×Nat) : Option Wire :=
  (lookup pub a).map pub.get

theorem lookup_exact (pub : Stock) (w : Wire) (nd : (pub.map address).Nodup)
    (hw : w∈pub) : ∃ i,lookup pub (address w)=some i ∧ pub.get i=w := by
  unfold lookup
  cases h:pub.findFinIdx? (fun z=>decide (address z=address w)) with
  | none=>
    have bad:=(List.findFinIdx?_eq_none_iff.mp h) w hw
    simp at bad
  | some i=>
    refine ⟨i,rfl,?_⟩
    have ha:= (List.findFinIdx?_eq_some_iff.mp h).1
    have hi:pub.get i∈pub:=List.get_mem _ _
    exact List.inj_on_of_nodup_map nd hi hw (of_decide_eq_true ha)

theorem read_wire_exact (pub : Stock) (w : Wire) (nd : (pub.map address).Nodup)
    (hw : w∈pub) : readWire pub (address w)=some w := by
  obtain ⟨i,h1,h2⟩:=lookup_exact pub w nd hw
  rw [readWire,h1]; exact congrArg some h2

theorem read_wire_no_wrong_address (pub : Stock) (a : Nat×Nat) (w : Wire)
    (h : readWire pub a=some w) : w∈pub ∧ address w=a := by
  simp only [readWire,Option.map_eq_some_iff] at h
  obtain ⟨i,h1,rfl⟩:=h
  exact ⟨List.get_mem _ _,of_decide_eq_true (List.findFinIdx?_eq_some_iff.mp h1).1⟩

theorem actual_pins_readback (j : Job) (d : Nat) (boundary : State) (p : Path)
    (h : p∈search j d boundary) (e : Event) (he : e∈p.1) (w : Wire) (hw : w∈e.pins) :
    readWire (created boundary d p.1) (address w)=some w := by
  apply read_wire_exact
  · exact (generated_addresses_acyclic j d boundary p.1 p.2 h).1
  · exact (generated_partition j d boundary p h).mem_iff.mpr
      (List.mem_append_left _ (List.mem_flatMap.mpr ⟨e,he,hw⟩))

theorem actual_terminal_readback (j : Job) (d : Nat) (boundary : State) (p : Path)
    (h : p∈search j d boundary) (w : Wire) (hw : w∈p.2) :
    readWire (created boundary d p.1) (address w)=some w :=
  read_wire_exact _ _ (generated_addresses_acyclic j d boundary p.1 p.2 h).1
    ((generated_partition j d boundary p h).mem_iff.mpr (List.mem_append_right _ hw))

def readMany (pub : Stock) (as : List (Nat×Nat)) : Option Stock :=
  as.mapM (readWire pub)

theorem read_many_exact (pub xs : Stock) (nd : (pub.map address).Nodup)
    (hm : ∀ x∈xs,x∈pub) :
    readMany pub (xs.map address)=some xs := by
  induction xs with
  | nil=>rfl
  | cons w xs ih=>
    simp [readMany,read_wire_exact pub w nd (hm w List.mem_cons_self),
      show (xs.map address).mapM (readWire pub)=some xs from
        ih (fun x hx=>hm x (List.mem_cons_of_mem _ hx))]

theorem normalized_pins_readback (j : Job) (d : Nat) (boundary : State) (p : Path)
    (h : p∈search j d boundary) (evidence : Event→List Nat) (i : Fin p.1.length) :
    readMany (created boundary d p.1)
      (((WireNormalizedSearch.normalize j d boundary p h evidence).rows i).pins.map addressOf) =
      some (p.1.get i).pins := by
  rw [WireNormalizedSearch.normalize_inputs_exact]
  apply read_many_exact _ _ (generated_addresses_acyclic j d boundary p.1 p.2 h).1
  intro w hw
  exact (generated_partition j d boundary p h).mem_iff.mpr
    (List.mem_append_left _ (List.mem_flatMap.mpr ⟨p.1.get i,List.get_mem _ _,hw⟩))

def readLabel (pub : Stock) (a : Nat×Nat) (l : WireCanonical.Label) : Option Wire := do
  let w←readWire pub a
  if tokenCode w.val=l then some w else none

theorem label_readback_exact (pub xs : Stock) (nd : (pub.map address).Nodup)
    (hm : ∀ w∈xs,w∈pub) :
    (xs.map (fun w=>(address w,tokenCode w.val))).mapM (fun p=>readLabel pub p.1 p.2)=some xs := by
  induction xs with
  | nil=>rfl
  | cons w xs ih=>
    rw [List.map_cons,List.mapM_cons]
    have h1 : readLabel pub (address w) (tokenCode w.val)=some w := by
      simp [readLabel,read_wire_exact pub w nd (hm w List.mem_cons_self)]
    rw [h1,ih (fun x hx=>hm x (List.mem_cons_of_mem _ hx))]
    rfl

theorem normalized_terminal_readback (j : Job) (d : Nat) (boundary : State) (p : Path)
    (h : p∈search j d boundary) (evidence : Event→List Nat) :
    (((WireNormalizedSearch.normalize j d boundary p h evidence).terminal.map
      (fun q=>(addressOf q.1,q.2))).mapM (fun q=>readLabel (created boundary d p.1) q.1 q.2))=
      some p.2 := by
  rw [WireNormalizedSearch.normalize_terminal_exact]
  exact label_readback_exact _ _ (generated_addresses_acyclic j d boundary p.1 p.2 h).1
    (fun w hw=>(generated_partition j d boundary p h).mem_iff.mpr (List.mem_append_right _ hw))

-- Concrete bridge from the generated trace's addresses to old indexed
-- WireGraph28 nodes. The real frozen contract is looked up by op key.
def book (pub : Stock) : WireGraph28.Book pub.length := fun i=>(pub.get i).val
def idsFor (pub xs : Stock) : Option (List (Fin pub.length)) :=
  xs.mapM (fun w=>lookup pub (address w))

theorem idsFor_exact (pub xs : Stock) (nd : (pub.map address).Nodup)
    (hm : ∀ w∈xs,w∈pub) :
    ∃ ids,idsFor pub xs=some ids ∧ ids.map (book pub)=tokens xs := by
  induction xs with
  | nil=>exact ⟨[],rfl,rfl⟩
  | cons w xs ih=>
    obtain ⟨i,hi,he⟩:=lookup_exact pub w nd (hm w List.mem_cons_self)
    obtain ⟨is,hs,hv⟩:=ih (fun x hx=>hm x (List.mem_cons_of_mem _ hx))
    exact ⟨i::is,by simp [idsFor,hi,show xs.mapM (fun w=>lookup pub (address w))=some is from hs],
      by change (pub.get i).val::is.map (book pub)=w.val::tokens xs
         rw [he,hv]⟩

def eventNode (j : Job) (pub : Stock) (callId : Nat) (e : Event) : Option (WireGraph28.Node pub.length) := do
  let op←j.lib.find? fun o=>decide (o.key=e.key)
  let ins←idsFor pub e.pins
  let outs←idsFor pub e.issued
  if ins.length=op.need.length then some ⟨callId,ins.zip op.need,outs⟩ else none

-- Operator key and invocation ID are different. Repeating one operator
-- must not be falsely rejected by the old unique-node-key guard.
def allNodesFrom (j : Job) (pub : Stock) : Nat→Trace→Option (WireGraph28.Graph pub.length)
  | _,[]=>some []
  | b,e::es=>do
    let v←eventNode j pub b e
    let vs←allNodesFrom j pub (b+1) es
    some (v::vs)

def allNodes (j : Job) (pub : Stock) (es : Trace) : Option (WireGraph28.Graph pub.length) :=
  allNodesFrom j pub 0 es

def takeMapFrom (pub : Stock) (b : Nat) (es : Trace) (g : WireGraph28.Graph pub.length) : Prop :=
  (g.map WireGraph28.Node.key=List.range' b es.length) ∧
  (∀ (i : Nat) (e : Event) (v : WireGraph28.Node pub.length), es[i]?=some e→g[i]?=some v→
    (WireGraph28.takeIds v).map (book pub)=tokens e.pins ∧ v.give.map (book pub)=tokens e.issued)

def takeMap (pub : Stock) (es : Trace) (g : WireGraph28.Graph pub.length) : Prop :=
  takeMapFrom pub 0 es g

theorem eventNode_exact (j : Job) (pub : Stock) (callId : Nat) (e : Event) (v : WireGraph28.Node pub.length)
    (nd : (pub.map address).Nodup)
    (hp : ∀ w∈e.pins,w∈pub) (ho : ∀ w∈e.issued,w∈pub)
    (h : eventNode j pub callId e=some v) :
    v.key=callId ∧ (WireGraph28.takeIds v).map (book pub)=tokens e.pins ∧
      v.give.map (book pub)=tokens e.issued := by
  obtain ⟨ins,hi,hiv⟩:=idsFor_exact pub e.pins nd hp
  obtain ⟨outs,ho',hov⟩:=idsFor_exact pub e.issued nd ho
  unfold eventNode at h
  cases hf:j.lib.find? (fun o=>decide (o.key=e.key)) with
  | none=>simp [hf] at h
  | some op=>
    rw [hf,hi,ho'] at h
    change (if ins.length=op.need.length then some ⟨callId,ins.zip op.need,outs⟩ else none)=some v at h
    split at h
    · rename_i hl
      injection h with hv
      subst v
      refine ⟨rfl,?_,hov⟩
      change ((ins.zip op.need).map Prod.fst).map (book pub)=tokens e.pins
      rw [List.map_fst_zip (by omega),hiv]
    · contradiction

theorem decoded_graph_from_exact (j : Job) (pub : Stock) (es : Trace) (g : WireGraph28.Graph pub.length)
    (callId : Nat) (nd : (pub.map address).Nodup)
    (hm : ∀ e∈es,(∀ w∈e.pins,w∈pub) ∧ (∀ w∈e.issued,w∈pub))
    (h : allNodesFrom j pub callId es=some g) : takeMapFrom pub callId es g := by
  induction es generalizing g callId with
  | nil=>simp [allNodesFrom] at h; subst g; simp [takeMapFrom]
  | cons e es ih=>
    simp only [allNodesFrom] at h
    cases he:eventNode j pub callId e with
    | none=>simp [he] at h
    | some v=>
      cases ht:allNodesFrom j pub (callId+1) es with
      | none=>simp [he,ht] at h
      | some gs=>
        simp [he,ht] at h
        subst g
        have a:=hm e List.mem_cons_self
        obtain ⟨hk,hp,ho⟩:=eventNode_exact j pub callId e v nd a.1 a.2 he
        obtain ⟨h1,h2⟩:=ih gs (callId+1) (fun q hq=>hm q (List.mem_cons_of_mem _ hq)) ht
        refine ⟨by simp [hk,h1,List.range'_succ],?_⟩
        intro i x y hx hy
        cases i with
        | zero=>simp at hx hy; subst x; subst y; exact ⟨hp,ho⟩
        | succ i=>exact h2 i x y (by simpa using hx) (by simpa using hy)

theorem decoded_graph_exact (j : Job) (pub : Stock) (es : Trace) (g : WireGraph28.Graph pub.length)
    (nd : (pub.map address).Nodup)
    (hm : ∀ e∈es,(∀ w∈e.pins,w∈pub) ∧ (∀ w∈e.issued,w∈pub))
    (h : allNodes j pub es=some g) : takeMap pub es g :=
  decoded_graph_from_exact j pub es g 0 nd hm h

-- Read back the actual frozen operator behind an invocation. Unique keys
-- prevent aliasing two different operator functions at the same key.
theorem actual_event_op_readback (j : Job) (b : Nat) (s : Stock) (p : Step)
    (h : One j b s p) (nd : (j.lib.map Op.key).Nodup) :
    ∃ o∈j.lib,j.lib.find? (fun z=>decide (z.key=p.1.key))=some o ∧
      o.need.length=p.1.pins.length ∧ o.compute (tokens p.1.pins)=some (tokens p.1.issued) := by
  obtain ⟨o,ho,x,xs,t,y,k,hd,hcomp,_,rfl⟩:=h
  refine ⟨o,ho,?_,(draw_length _ _ _ _ hd).symm,?_⟩
  · change j.lib.find? (fun z=>decide (z.key=o.key))=some o
    cases e:j.lib.find? (fun z=>decide (z.key=o.key)) with
    | none=>
      have hsome : (j.lib.find? (fun z=>decide (z.key=o.key))).isSome :=
        List.find?_isSome.mpr ⟨o,ho,by simp⟩
      simp [e] at hsome
    | some u=>
      have hu:=List.mem_of_find?_eq_some e
      have he : u.key=o.key := of_decide_eq_true (List.find?_some (p:=fun z : Op=>decide (z.key=o.key)) e)
      exact congrArg some (List.inj_on_of_nodup_map nd hu ho he)
  · simpa [post,tokens_mint] using hcomp

theorem execution_all_ops_readback (j : Job) (b : Nat) (s : Stock) (es : Trace) (z : Stock)
    (h : Execution j b s es z) (nd : (j.lib.map Op.key).Nodup) :
    ∀ e∈es,∃ o∈j.lib,j.lib.find? (fun u=>decide (u.key=e.key))=some o ∧
      o.need.length=e.pins.length ∧ o.compute (tokens e.pins)=some (tokens e.issued) := by
  induction es generalizing b s with
  | nil=>simp
  | cons e es ih=>
    obtain ⟨t,hstep,hrest⟩:=h
    intro q hq
    rcases List.mem_cons.mp hq with he|hq
    · subst q
      exact actual_event_op_readback j b s (e,t) hstep nd
    · exact ih (b+1) t hrest q hq

theorem generated_decoded_exact (j : Job) (d : Nat) (boundary : State) (p : Path)
    (h : p∈search j d boundary) (g : WireGraph28.Graph (created boundary d p.1).length)
    (hg : allNodes j (created boundary d p.1) p.1=some g) :
    takeMap (created boundary d p.1) p.1 g := by
  apply decoded_graph_exact _ _ _ _ (generated_addresses_acyclic j d boundary p.1 p.2 h).1 _ hg
  intro e he
  constructor
  · intro w hw
    exact (generated_partition j d boundary p h).mem_iff.mpr
      (List.mem_append_left _ (List.mem_flatMap.mpr ⟨e,he,hw⟩))
  · intro w hw
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,he,hw⟩)

-- Exact same original depth search, now actually runs the full clamp and
-- checked arithmetic checker from BridgeClamps138 on the indexed trace.
def traceCheck (j : Job) (d : Nat) (boundary : State) (p : Path)
    (c : BridgeClamps138.Catalog (created boundary d p.1).length)
    (a : BridgeClamps138.ArithmeticCatalog (created boundary d p.1).length) : Bool :=
  let pub:=created boundary d p.1
  decide ((j.lib.map Op.key).Nodup) &&
  match idsFor pub (mint 0 d 0 boundary),allNodes j pub p.1,idsFor pub p.2 with
  | some s,some g,some z=>
    decide (WireGraph28.remain s g=z) &&
    BridgeClamps138.checkedProgram c a (book pub) s g g
  | _,_,_=>false

def checkedSearch (j : Job) (d : Nat) (boundary : State)
    (c : (p : Path)→BridgeClamps138.Catalog (created boundary d p.1).length)
    (a : (p : Path)→BridgeClamps138.ArithmeticCatalog (created boundary d p.1).length) : List Path :=
  (search j d boundary).filter fun p=>traceCheck j d boundary p (c p) (a p)

theorem checked_search_exact (j : Job) (d : Nat) (boundary : State)
    (c : (p : Path)→BridgeClamps138.Catalog (created boundary d p.1).length)
    (a : (p : Path)→BridgeClamps138.ArithmeticCatalog (created boundary d p.1).length) (p : Path) :
    p∈checkedSearch j d boundary c a ↔
      Execution j 1 (mint 0 d 0 boundary) p.1 p.2 ∧ traceCheck j d boundary p (c p) (a p)=true := by
  rw [checkedSearch,List.mem_filter]
  rcases p with ⟨es,z⟩
  rw [depth_exact]

theorem checked_trace_actual_link (j : Job) (d : Nat) (boundary : State) (p : Path)
    (h : p∈search j d boundary)
    (c : BridgeClamps138.Catalog (created boundary d p.1).length)
    (a : BridgeClamps138.ArithmeticCatalog (created boundary d p.1).length)
    (hc : traceCheck j d boundary p c a=true) :
    let pub:=created boundary d p.1
    ∃ s g z,idsFor pub (mint 0 d 0 boundary)=some s ∧ allNodes j pub p.1=some g ∧
      idsFor pub p.2=some z ∧ WireGraph28.remain s g=z ∧ takeMap pub p.1 g ∧
      BridgeClamps138.checkedProgram c a (book pub) s g g=true ∧
      ((p.1.flatMap Event.pins++p.2).map address).Nodup ∧
      ∀ e∈p.1,∃ o∈j.lib,j.lib.find? (fun u=>decide (u.key=e.key))=some o ∧
        o.need.length=e.pins.length ∧ o.compute (tokens e.pins)=some (tokens e.issued) := by
  dsimp only
  unfold traceCheck at hc
  cases hs:idsFor (created boundary d p.1) (mint 0 d 0 boundary) <;>
    cases hg:allNodes j (created boundary d p.1) p.1 <;>
    cases hz:idsFor (created boundary d p.1) p.2 <;>
    simp only [hs,hg,hz,Bool.and_eq_true,decide_eq_true_eq] at hc
  all_goals first | exact False.elim (Bool.false_ne_true hc.2) | skip
  exact ⟨_,_,_,rfl,rfl,rfl,hc.2.1,generated_decoded_exact j d boundary p h _ hg,hc.2.2,
    all_consumption_unique j d boundary p h,
    execution_all_ops_readback j 1 _ _ _ ((depth_exact j d boundary p.1 p.2).mp h) hc.1⟩

end BridgeTraceReplay138
