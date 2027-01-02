import RevisionLive
import GraphPaths
namespace RevisionGraph
open RevisionLive GraphPaths

def liveKeys (ns : List Node) (t : Nat) : List Key :=
  (ns.filter (fun n=>active t n.span)).map Node.key

theorem keys_exact (ns : List Node) (t : Nat) (k : Key) :
    k∈liveKeys ns t ↔ Live ns t k := by
  simp [liveKeys,Live,active_iff,and_assoc,and_left_comm,and_comm]

def definitionCycles (ns : List Node) (es : List Edge) (t : Nat) : List Key :=
  let U := liveKeys ns t
  let G := edgeGraph ns es t [.definition]
  U.filter (cycleSearch G U)

theorem definition_cycle_exact (ns : List Node) (es : List Edge) (t : Nat) (x : Key) :
    x∈definitionCycles ns es t ↔ Closed (edgeGraph ns es t [.definition]) (liveKeys ns t) x := by
  simp only [definitionCycles,List.mem_filter,cycleSearch_exact]
  exact ⟨fun h=>h.2,fun h=>⟨h.1,h⟩⟩

def overDepth (ns : List Node) (es : List Edge) (t threshold : Nat) : Bool :=
  simpleSearch (edgeGraph ns es t [.definition,.condition]) (liveKeys ns t) threshold

theorem overDepth_exact (ns : List Node) (es : List Edge) (t threshold : Nat) :
    overDepth ns es t threshold=true ↔ ∃ p : List Key,
      (∀ x∈p,Live ns t x) ∧ p.Nodup ∧
      Chain (edgeGraph ns es t [.definition,.condition]) p ∧ threshold<p.length := by
  rw [overDepth,simpleSearch_exact]
  constructor
  · rintro ⟨p,hs,hn,hc,hl⟩
    exact ⟨p,fun x hm=>(keys_exact ns t x).mp (hs hm),hn,hc,hl⟩
  · rintro ⟨p,hs,hn,hc,hl⟩
    exact ⟨p,fun x hm=>(keys_exact ns t x).mpr (hs x hm),hn,hc,hl⟩

theorem parallel_edge_same_graph (ns : List Node) (es : List Edge) (t : Nat) (kinds : List Kind)
    (e : Edge) (he : e∈es) :
    edgeGraph ns (es++[e]) t kinds=edgeGraph ns es t kinds := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  rw [edgeGraph_exact,edgeGraph_exact]
  constructor
  · rintro ⟨d,hd,h⟩
    rcases List.mem_append.mp hd with hd|hd
    · exact ⟨d,hd,h⟩
    · have hde : d=e := by simpa using hd
      subst d
      exact ⟨e,he,h⟩
  · rintro ⟨d,hd,h⟩
    exact ⟨d,List.mem_append_left _ hd,h⟩

theorem parallel_edge_same_reports (ns : List Node) (es : List Edge) (t threshold : Nat)
    (e : Edge) (he : e∈es) :
    definitionCycles ns (es++[e]) t=definitionCycles ns es t ∧
    overDepth ns (es++[e]) t threshold=overDepth ns es t threshold := by
  simp only [definitionCycles,overDepth,parallel_edge_same_graph ns es t _ e he]
  exact ⟨True.intro,True.intro⟩

def n1 : Node := ⟨(1,1),⟨0,2⟩,false⟩
def n2 : Node := ⟨(2,1),⟨0,2⟩,false⟩
def edge (a b : Node) (k : Kind) : Edge := ⟨a.key,b.key,k,⟨0,2⟩⟩

theorem self_loop_exact :
    definitionCycles [n1] [edge n1 n1 .definition] 0=[n1.key] ∧
    overDepth [n1] [edge n1 n1 .definition] 0 1=false := by decide +kernel

theorem nondefinition_cycle_not_reported :
    definitionCycles [n1,n2] [edge n1 n2 .condition,edge n2 n1 .condition] 0=[] ∧
    overDepth [n1,n2] [edge n1 n2 .condition,edge n2 n1 .condition] 0 1=true ∧
    overDepth [n1,n2] [edge n1 n2 .condition,edge n2 n1 .condition] 0 2=false := by decide +kernel

theorem duplicate_does_not_deepen :
    overDepth [n1,n2] [edge n1 n2 .definition,edge n1 n2 .definition] 0 2=false := by decide +kernel

end RevisionGraph
