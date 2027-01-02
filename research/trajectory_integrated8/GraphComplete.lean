import GraphGeneration
namespace GraphComplete
open GraphGeneration TypedSharedGraph
variable {D : Nat→Type} {S : List Nat}

theorem inputsOk_bounds (Γ I ids : List Nat) (h : InputsOk Γ I ids) :
    ids.length=I.length ∧ ∀ i∈ids,i<Γ.length := by
  induction I generalizing ids with
  | nil=>cases ids <;> simp [InputsOk] at h ⊢
  | cons t ts ih=>
    cases ids with
    | nil=>simp [InputsOk] at h
    | cons id ids=>
      obtain ⟨h1,h2⟩ := h
      obtain ⟨hl,ha⟩ := ih ids h2
      refine ⟨by simp [hl],?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|hm
      · exact h1.1
      · exact ha i hm

theorem decode_bounded_node (lib : Library D) (S Γ : List Nat) (B : Nat) (c : Code)
    (r : RawNode D S t) (h : decodeNode lib S c=some ⟨t,r⟩)
    (hr : NodeOk Γ r) (hb : Γ.length≤B) : CodeBound lib S B c := by
  cases c with
  | source i =>
    cases hi : S[i]? with
    | none=>simp [decodeNode,hi] at h
    | some u =>
      exact (List.getElem?_eq_some_iff.mp hi).1
  | literal i =>
    cases hi : lib.literals[i]? with
    | none=>simp [decodeNode,hi] at h
    | some v=>exact (List.getElem?_eq_some_iff.mp hi).1
  | operation i ps =>
    cases hi : lib.atoms[i]? with
    | none=>simp [decodeNode,hi] at h
    | some a=>
      have he : (⟨a.output,RawNode.operation (I:=a.input) ps a.op⟩ : (u : Nat) × RawNode D S u)=⟨t,r⟩ := by
        exact Option.some.inj (by simpa [decodeNode,hi] using h)
      have heP := congrArg (fun x : (u : Nat) × RawNode D S u => NodeOk Γ x.2) he
      have hargs : InputsOk Γ a.input ps := Eq.mpr heP hr
      obtain ⟨hl,hh⟩ := inputsOk_bounds Γ a.input ps hargs
      exact ⟨a,hi,hl,fun i hm=>Nat.lt_of_lt_of_le (hh i hm) hb⟩

theorem coded_context_length (lib : Library D) (S : List Nat) (cs : List Code)
    (p : RawPlan D S Γ Δ) (h : Coded lib S cs p) :
    Δ.length=Γ.length+cs.length := by
  induction h with
  | done=>simp
  | step hn hp ih=>simp only [List.length_cons] at ih ⊢;omega

theorem coded_body_bound (lib : Library D) (S : List Nat) (B : Nat) (cs : List Code)
    (p : RawPlan D S Γ Δ) (h : Coded lib S cs p) (hp : PlanOk p)
    (hb : Γ.length+cs.length≤B) :
    ∀ c∈cs,CodeBound lib S B c := by
  induction h with
  | done=>simp
  | step hn ht ih=>
    obtain ⟨h1,h2⟩ := hp
    intro c hc
    rcases List.mem_cons.mp hc with rfl|hm
    · exact decode_bounded_node lib S _ B _ _ hn h1 (by simp at hb;omega)
    · exact ih h2 (by simp at hb ⊢;omega) c hm

/-- No extra address/arity hypotheses are required beyond valid raw
topology, the library code relation and declared size/depth bounds.
Every represented topological graph of the given bounded language is
included; the raw successor addresses imply the generator's global bound. -/
theorem every_bounded_coded_graph (lib : Library D) (S Z O : List Nat) (maxRows limit : Nat)
    (d : Description) (p : RawPlan D S Z Δ) (op : Plan D S Z Δ)
    (ex : H (fun t=>Ref t Δ) O)
    (hsize : d.body.length≤maxRows) (hd : boundedDepth Z limit d.body=true)
    (hp : Coded lib S d.body p)
    (hr : resolvePlan p=some op) (he : resolveInputs Δ O d.exits=some ex) :
    (d,⟨Δ,op,ex⟩)∈generate lib S Z O maxRows limit := by
  have hplan := (resolvePlan_ok p).mp (by simp [hr])
  have hcode := coded_body_bound lib S (Z.length+maxRows) d.body p hp hplan (by omega)
  have hin := (resolveInputs_ok Δ O d.exits).mp (by simp [he])
  obtain ⟨hlen,hx⟩ := inputsOk_bounds Δ O d.exits hin
  have hctx := coded_context_length lib S d.body p hp
  exact all_legal_graphs_generated lib S Z O maxRows limit d p op ex hsize hcode hlen
    (fun i hi=>by have h := hx i hi;omega) hd hp hr he

end GraphComplete
