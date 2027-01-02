import ThirdForest116
namespace ThirdRootChain116
open Route4LinearSccCert116 Route4Kosaraju116 Route4DfsAncestors116 ThirdForest116

theorem direct_oriented (g : Graph n m) (rev : Bool) (e : Fin m) :
    OReach g rev (source g rev e) (target g rev e) := by
  cases rev
  · exact Reach.extend Reach.same ⟨e,Prod.eta _⟩
  · exact Reach.extend Reach.same ⟨e,Prod.eta _⟩

/-- The root itself is an actual seen row; following the stored real parent
edges reaches that root in the chosen orientation and preserves rank. -/
theorem root_chain (g : Graph n m) (adj : Adj n m) (rev : Bool)
    (res : Option (Vector (Fin n) n)) (s : State n m)
    (h : Forest g adj rev res s) (v : Fin n) (hv : s.labels[v].seen=true) :
    s.labels[s.labels[v].root].seen=true ∧
      s.labels[s.labels[v].root].root=s.labels[v].root ∧
      s.labels[s.labels[v].root].rank=s.labels[v].rank ∧
      OReach g rev s.labels[v].root v := by
  have haux : ∀ d : Nat, ∀ v : Fin n, s.labels[v].depth=d→s.labels[v].seen=true→
      s.labels[s.labels[v].root].seen=true ∧
      s.labels[s.labels[v].root].root=s.labels[v].root ∧
      s.labels[s.labels[v].root].rank=s.labels[v].rank ∧ OReach g rev s.labels[v].root v := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih=>
      intro v hd hv
      rcases (h.labels v hv).2 with hr | ⟨e,_,hp⟩
      · have r:=hr.1
        refine ⟨(congrArg (fun u : Fin n=>s.labels[u].seen) r).trans hv,
          congrArg (fun u : Fin n=>s.labels[u].root) r,
          congrArg (fun u : Fin n=>s.labels[u].rank) r,?_⟩
        exact r.symm ▸ oriented_self g rev v
      · let u:=source g rev e
        obtain ⟨ht,hus,hr,hk,he⟩:=hp
        change target g rev e=v at ht
        change s.labels[u].seen=true at hus
        change s.labels[u].root=s.labels[v].root at hr
        change s.labels[u].rank=s.labels[v].rank at hk
        change s.labels[v].depth=s.labels[u].depth+1 at he
        have hlt : s.labels[u].depth<d := by omega
        obtain ⟨hs,hfixed,hRank,hreach⟩ := ih _ hlt u rfl hus
        refine ⟨(congrArg (fun z : Fin n=>s.labels[z].seen) hr.symm).trans hs,
          (congrArg (fun z : Fin n=>s.labels[z].root) hr.symm).trans (hfixed.trans hr),
          (congrArg (fun z : Fin n=>s.labels[z].rank) hr.symm).trans (hRank.trans hk),?_⟩
        have hedge : OReach g rev u v := by
          have q:=direct_oriented g rev e
          change OReach g rev u (target g rev e) at q
          rw [ht] at q
          exact q
        have hh := oriented_trans hreach hedge
        exact hr ▸ hh
  exact haux _ v rfl hv

theorem pending_root (g : Graph n m) (adj : Adj n m) (rev : Bool)
    (res : Option (Vector (Fin n) n)) (s : State n m)
    (h : Forest g adj rev res s) (v r : Fin n) (k d : Nat) (e : Option (Fin m))
    (hm : Task.enter v (some (r,k)) e d∈s.pending) :
    s.labels[r].seen=true ∧ s.labels[r].root=r ∧ s.labels[r].rank=k ∧ OReach g rev r v := by
  obtain ⟨_,f,_,hp⟩:=h.enters v (some (r,k)) e d hm
  let u:=source g rev f
  obtain ⟨ht,hus,hr,hk,_⟩:=hp
  change s.labels[u].root=r at hr
  change s.labels[u].rank=k at hk
  obtain ⟨hs,hfixed,hRank,hreach⟩ := root_chain g adj rev res s h u hus
  refine ⟨(congrArg (fun z : Fin n=>s.labels[z].seen) hr.symm).trans hs,
    (congrArg (fun z : Fin n=>s.labels[z].root) hr.symm).trans (hfixed.trans hr),
    (congrArg (fun z : Fin n=>s.labels[z].rank) hr.symm).trans (hRank.trans hk),?_⟩
  have he:=direct_oriented g rev f
  change OReach g rev u (target g rev f) at he
  rw [ht] at he
  exact hr ▸ oriented_trans hreach he

end ThirdRootChain116
