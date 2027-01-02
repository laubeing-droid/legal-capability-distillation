import TaggedWireInventory
namespace WireGraphExecution
open DepthWires29 WireDepthRank TaggedWireInventory PortMeet26
variable {n : Nat}
abbrev GNode := WireGraph28.Node n
abbrev GGraph := WireGraph28.Graph n
abbrev Book := WireGraph28.Book n

def Local (j : Job) (book : Book (n:=n)) (v : GNode (n:=n)) : Prop :=
  WireGraph28.takeIds v≠[] ∧ v.give.length≤j.fan ∧
  WireGraph28.checked j.scope book v=true ∧
  ∃ o∈j.lib,o.key=v.key ∧ o.need=v.ports.map Prod.snd ∧
    o.compute ((WireGraph28.takeIds v).map book)=some (v.give.map book)

def RankedValid (r : Rank n) (d : Nat) (g : GGraph (n:=n)) : Prop :=
  ∀ v∈g,nodeLevel r v≤d ∧ ∀ i∈v.give,r i=nodeLevel r v

theorem zip_ports (book : Book (n:=n)) (ports : List (Fin n×Port)) :
    List.zipWith Link.mk ((ports.map Prod.fst).map book) (ports.map Prod.snd)=
      ports.map (fun p=>⟨book p.1,p.2⟩) := by
  induction ports with
  | nil=>rfl
  | cons p ps ih=>simp [ih]

theorem ids_append (a b : Inventory n) : ids (a++b)=ids a++ids b := by simp [ids]
theorem wires_append (a b : Inventory n) : wires (a++b)=wires a++wires b := by simp [wires]

/-- Local graph call with true library operation and input order yields
exact old DepthWires step; no new local financial rule is substituted. -/
theorem local_accepted (j : Job) (book : Book (n:=n)) (r : Rank n) (d b : Nat)
    (pub u : Inventory n) (v : GNode (n:=n)) (o : Op)
    (hpub : Valid book r d b pub) (hs : u⊆pub)
    (hu : ids u=WireGraph28.takeIds v) (hf : v.give.length≤j.fan)
    (hv : WireGraph28.checked j.scope book v=true)
    (hkey : o.key=v.key) (hneed : o.need=v.ports.map Prod.snd)
    (hlev : nodeLevel r v≤d) :
    ok j o (wires u) (v.give.map book) (d-nodeLevel r v)=true := by
  have htokens := tokens_exact book r d b pub u hpub hs
  rw [hu] at htokens
  obtain ⟨hlegal,hgrade⟩ := Bool.and_eq_true_iff.mp hv
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq,List.length_map]
  refine ⟨⟨⟨hf,?_⟩,?_⟩,?_⟩
  · apply List.all_eq_true.mpr
    intro w hw
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
    have hi : p.1∈WireGraph28.takeIds v := by
      rw [←hu]
      exact List.mem_map.mpr ⟨p,hp,rfl⟩
    have hr := input_lower_level r v p.1 hi
    have hv := (hpub.2.2 p (hs hp)).2.1
    simp only [decide_eq_true_eq]
    rw [hv]
    omega
  · rw [move,htokens,hkey,hneed]
    unfold WireGraph28.call at hlegal
    unfold WireGraph28.takeIds
    rw [zip_ports]
    exact hlegal
  · apply List.all_eq_true.mpr
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    have h0 := (List.all_eq_true.mp hgrade) i hi
    obtain ⟨q,hq,hgr⟩ := List.any_eq_true.mp h0
    have hqid : q.1∈ids u := by
      rw [hu]
      exact List.mem_map.mpr ⟨q,hq,rfl⟩
    obtain ⟨p,hp,he⟩ := List.mem_map.mp hqid
    refine List.any_eq_true.mpr ⟨p.2,List.mem_map.mpr ⟨p,hp,rfl⟩,?_⟩
    simp only [decide_eq_true_eq] at hgr ⊢
    rw [(hpub.2.2 p (hs hp)).1,he]
    exact hgr.symm

structure TaggedEvent (n : Nat) where
  key : Nat
  pins : Inventory n
  issued : Inventory n

def forget (e : TaggedEvent n) : Event := ⟨e.key,wires e.pins,wires e.issued⟩

def Corresponds : GGraph (n:=n)→List (TaggedEvent n)→Prop
  | [],[]=>True
  | v::vs,e::es=>e.key=v.key ∧ ids e.pins=WireGraph28.takeIds v ∧ ids e.issued=v.give ∧ Corresponds vs es
  | _,_=>False

theorem corresponding_length (g : GGraph (n:=n)) (es : List (TaggedEvent n)) (h : Corresponds g es) :
    es.length=g.length := by
  induction g generalizing es with
  | nil=>cases es <;> simp [Corresponds] at h ⊢
  | cons v vs ih=>
    cases es with
    | nil=>simp [Corresponds] at h
    | cons e es=>simp only [Corresponds] at h; simp [ih es h.2.2.2]

def RecordedIn (pub : Inventory n) (es : List (TaggedEvent n)) : Prop :=
  ∀ e∈es,e.pins⊆pub ∧ e.issued⊆pub

/-- Availability condition is derived from topological publication and
single-use of consumed input IDs. All published IDs, including those
already spent, are retained in the injection table. -/
theorem realizeGraph (j : Job) (book : Book (n:=n)) (r : Rank n) (d b : Nat)
    (pub s : Inventory n) (g : GGraph (n:=n))
    (hpub : Valid book r d b pub) (hs : s⊆pub)
    (ht : WireGraph28.Top (ids pub) g) (hf : Fresh (ids pub) g)
    (hnd : (g.flatMap WireGraph28.takeIds).Nodup)
    (hlocal : ∀ v∈g,Local j book v) (hrank : RankedValid r d g)
    (hlive : ∀ i∈g.flatMap WireGraph28.takeIds,i∈ids pub→i∈ids s) :
    ∃ es : List (TaggedEvent n),∃ z pubFinal : Inventory n,
      Execution j b (wires s) (es.map forget) (wires z) ∧
      Corresponds g es ∧ Valid book r d (b+es.length) pubFinal ∧
      pub⊆pubFinal ∧ z⊆pubFinal ∧ RecordedIn pubFinal es := by
  induction g generalizing b pub s with
  | nil =>
    exact ⟨[],s,pub,rfl,True.intro,by simpa using hpub,fun _ h=>h,hs,by simp [RecordedIn]⟩
  | cons v vs ih =>
    obtain ⟨ht1,ht2⟩ := ht
    have hcons : (WireGraph28.takeIds v ++ vs.flatMap WireGraph28.takeIds).Nodup := hnd
    obtain ⟨hfirst,hrest,hdisjoint⟩ := List.nodup_append.mp hcons
    have hsub : WireGraph28.takeIds v⊆ids s := by
      intro i hi
      exact hlive i (List.mem_flatMap.mpr ⟨v,by simp,hi⟩) (ht1 i hi)
    obtain ⟨u,t,hu,hperm,hdraw⟩ := tagged_draw (WireGraph28.takeIds v) s hfirst hsub
    have hsu : u⊆pub := fun _ hm=>hs (selected_member hperm hm)
    have hst : t⊆pub := fun _ hm=>hs (remaining_member hperm hm)
    obtain ⟨hnempty,hfan,hcheck,o,ho,hkey,hneed,hcompute⟩ := hlocal v (by simp)
    obtain ⟨hlevel,hrout⟩ := hrank v (by simp)
    have hok := local_accepted j book r d b pub u v o hpub hsu hu hfan hcheck hkey hneed hlevel
    have htok := tokens_exact book r d b pub u hpub hsu
    rw [hu] at htok
    have hlen : o.need.length=(WireGraph28.takeIds v).length := by
      simp [hneed,WireGraph28.takeIds]
    rw [←hlen] at hdraw
    let new := mintTagged book b (d-nodeLevel r v) 0 v.give
    let event : TaggedEvent n := ⟨o.key,u,new⟩
    have hwnew : wires new=mint b (d-nodeLevel r v) 0 (v.give.map book) :=
      minted_wires _ _ _ _ _
    have hidnew : ids new=v.give := minted_ids _ _ _ _ _
    have hstep : One j b (wires s) (forget event,wires (new++t)) := by
      have hne : wires u≠[] := by
        intro hw
        have hl : u.length=0 := by simpa [wires] using congrArg List.length hw
        have he := List.length_eq_zero_iff.mp hl
        rw [he] at hu
        exact hnempty hu.symm
      cases hw : wires u with
      | nil=>exact False.elim (hne hw)
      | cons x xs =>
        refine ⟨o,ho,x,xs,wires t,v.give.map book,d-nodeLevel r v,?_,?_,?_,?_⟩
        · simpa [hw] using hdraw
        · rw [←hw,htok]
          exact hcompute
        · simpa [hw] using hok
        · simp [forget,event,post,hwnew,wires_append,hw]
    have hnewValid : Valid book r d (b+1) (new++pub) := by
      obtain ⟨h1,h2⟩ := gives_fresh (ids pub) v vs hf
      exact publish_valid book r d b (nodeLevel r v) pub v.give hpub h1 h2 hrout
    have hpubids : ids (new++pub)=v.give++ids pub := by rw [ids_append,hidnew]
    have hnextsub : new++t⊆new++pub := by
      intro p hp
      rcases List.mem_append.mp hp with hp|hp
      · exact List.mem_append_left _ hp
      · exact List.mem_append_right _ (hst hp)
    have hnextLive : ∀ i∈vs.flatMap WireGraph28.takeIds,i∈ids (new++pub)→i∈ids (new++t) := by
      intro i hi hpub'
      rw [hpubids] at hpub'
      rw [ids_append,hidnew]
      rcases List.mem_append.mp hpub' with hnew|hold
      · exact List.mem_append_left _ hnew
      · have holdS := hlive i (by simp [hi]) hold
        have hn : i∉ids u := by
          rw [hu]
          intro hm
          exact hdisjoint i hm i hi rfl
        exact List.mem_append_right _ (untouched_id hperm i holdS hn)
    obtain ⟨es,z,pubFinal,hx,hcorr,hvalid,hpIncl,hz,hrec⟩ := ih (b+1) (new++pub) (new++t)
      hnewValid hnextsub (by rw [hpubids];exact ht2)
      (by rw [hpubids];exact fresh_tail (ids pub) v vs hf) hrest
      (fun v hv=>hlocal v (by simp [hv])) (fun v hv=>hrank v (by simp [hv])) hnextLive
    refine ⟨event::es,z,pubFinal,?_,?_,?_,?_,hz,?_⟩
    · exact ⟨wires (new++t),hstep,hx⟩
    · exact ⟨hkey,hu,hidnew,hcorr⟩
    · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hvalid
    · exact fun p hp=>hpIncl (List.mem_append_right _ hp)
    · intro e he
      rcases List.mem_cons.mp he with he|he
      · subst e
        exact ⟨fun p hp=>hpIncl (List.mem_append_right _ (hsu hp)),
          fun p hp=>hpIncl (List.mem_append_left _ hp)⟩
      · exact hrec e he

/-- From ANY supplied lawful initial graph and topological order (no
precomputed executable trace), the actual DepthWires search contains
a normalized tagged execution and the published address injection. -/
theorem arbitrary_graph_generated (j : Job) (book : Book (n:=n)) (d : Nat)
    (boundary : List (Fin n)) (g : GGraph (n:=n))
    (ht : WireGraph28.Top boundary g) (hf : Fresh boundary g)
    (hnd : (g.flatMap WireGraph28.takeIds).Nodup)
    (hlocal : ∀ v∈g,Local j book v)
    (hd : ∀ l∈levelTrace (fun _=>0) g,l≤d) :
    ∃ es : List (TaggedEvent n),∃ z pub : Inventory n,
      (es.map forget,wires z)∈search j d (boundary.map book) ∧
      Corresponds g es ∧
      Valid book (finalRank (fun _=>0) g) d (1+es.length) pub ∧
      mintTagged book 0 d 0 boundary⊆pub ∧ z⊆pub ∧ RecordedIn pub es := by
  let r := finalRank (fun _=>0) g
  let init := mintTagged book 0 d 0 boundary
  have hr := computed_rank_valid (fun _=>0) boundary g d ht hf hd
  have hi : ids init=boundary := minted_ids _ _ _ _ _
  have hv : Valid book r d 1 init := initial_valid book r d boundary
    (List.nodup_append.mp hf).1 (initial_rank_zero boundary g hf)
  obtain ⟨es,z,pub,he,hcorr,hpub,hin,hz,hrec⟩ := realizeGraph j book r d 1 init init g
    hv (fun _ h=>h) (by rwa [hi]) (by rwa [hi]) hnd hlocal hr (fun _ _ h=>h)
  refine ⟨es,z,pub,?_,hcorr,hpub,hin,hz,hrec⟩
  apply (depth_exact j d (boundary.map book) _ _).mpr
  have hm := minted_wires book 0 d 0 boundary
  exact hm ▸ he

end WireGraphExecution
