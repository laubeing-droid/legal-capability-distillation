import CostedCatalog101
import TransitionPolicy101
namespace CatalogLink101
open TwoClockIndexCore (Row active)
open TemporalCatalog101 (Catalog retrieve)
open CostedCatalog101 (make)
open TransitionPolicy101 (Version Facts Mode Outcome eligible unique)

def audited (law clause : Nat) (p : Version×Nat) : Bool := p.1.sourceVerified && p.1.signed && decide (p.1.lawId=law ∧ p.1.clauseId=clause)

def toRow (p : Version×Nat) : Row := ⟨p.2,[p.1.lawId,p.1.clauseId],(p.1.effective,p.1.repealed),(0,1),[]⟩

def rows (vs : List Version) (law clause : Nat) : List Row := (vs.zipIdx.filter (audited law clause)).map toRow

structure Prepared where
 payload : Array Version
 tree : Catalog
 buildCost : Nat

def prepare (vs : List Version) (law clause : Nat) : Prepared :=
 let b:=make (rows vs law clause)
 ⟨vs.toArray,b.1,vs.length+b.2⟩

def lookup (p : Prepared) (t : Int) : List Version := ((retrieve p.tree t).1).filterMap (fun r=>p.payload[r.id]?)

def lookupUnique (p : Prepared) (t : Int) : Option Version :=
 match lookup p t with | [v]=>some v | _=>none

private theorem decode_rows (vs : List Version) (ps : List (Version×Nat)) (mem : ∀p∈ps,p∈vs.zipIdx) :
 ps.filterMap (fun p=>vs.toArray[(toRow p).id]?)=ps.map Prod.fst := by
 induction ps with
 | nil=>rfl
 | cons p ps ih=>
    obtain ⟨v,i⟩:=p
    have r : vs[i]?=some v:=List.mk_mem_zipIdx_iff_getElem?.mp (mem (v,i) (by simp))
    have a : vs.toArray[i]?=some v:=by simpa using r
    simp only [List.filterMap_cons,List.map_cons,toRow,a]
    exact congrArg (List.cons v) (ih (fun p hp=>mem p (List.mem_cons_of_mem _ hp)))

private theorem audited_active (p : Version×Nat) (law clause : Nat) (t : Int) :
 (active (toRow p).w1 t && audited law clause p)=eligible p.1 law clause t := by
 simp [active,toRow,audited,eligible,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm]

theorem lookup_eq_filter (vs : List Version) (law clause : Nat) (t : Int) :
 lookup (prepare vs law clause) t=vs.filter (fun v=>eligible v law clause t) := by
 unfold lookup prepare
 dsimp only
 rw [CostedCatalog101.sorted_retrieve_exact]
 unfold rows
 rw [List.filter_map,List.filter_filter,List.filterMap_map]
 simp only [Function.comp_def]
 have e : (fun p : Version×Nat => (fun r=>active r.w1 t) (toRow p) && audited law clause p)=(fun p=>eligible p.1 law clause t):=by funext p;exact audited_active p law clause t
 rw [e]
 have f : ∀p∈vs.zipIdx.filter (fun p=>eligible p.1 law clause t),p∈vs.zipIdx:=fun p hp=>(List.mem_filter.mp hp).1
 -- filterMap directly decodes source position; equality preserves original order even on overlap fallback.
 have d:=decode_rows vs (vs.zipIdx.filter (fun p=>eligible p.1 law clause t)) f
 exact d.trans (by
   change List.map Prod.fst (List.filter ((fun v=>eligible v law clause t) ∘ Prod.fst) vs.zipIdx)=_
   rw [←List.filter_map,List.zipIdx_map_fst])

theorem indexed_unique_exact (vs : List Version) (law clause : Nat) (t : Int) : lookupUnique (prepare vs law clause) t=unique vs law clause t := by
 unfold lookupUnique unique;rw [lookup_eq_filter];rfl

def queryCost (p : Prepared) (t : Int) : Nat := (retrieve p.tree t).2+(retrieve p.tree t).1.length

theorem indexed_cost (vs : List Version) (law clause : Nat) (t : Int)
 (ok : (CostedCatalog101.validate (CostedCatalog101.sort (rows vs law clause)).1).1=true) :
 queryCost (prepare vs law clause) t≤(rows vs law clause).length.log2+2 := by
 have a:=CostedCatalog101.query_after_build_cost (rows vs law clause) t ok
 have b : (retrieve (make (rows vs law clause)).1 t).1.length≤1 := by
   simp [CostedCatalog101.make,ok,retrieve]
   exact CostedCatalog101.tree_at_most_one _ _
 unfold queryCost prepare;dsimp only;omega

theorem overlap_cost (vs : List Version) (law clause : Nat) (t : Int)
 (bad : (CostedCatalog101.validate (CostedCatalog101.sort (rows vs law clause)).1).1=false) :
 queryCost (prepare vs law clause) t=(rows vs law clause).length+(lookup (prepare vs law clause) t).length := by
 have e:=CostedCatalog101.overlap_scan_cost (rows vs law clause) t bad
 have mapEq : (vs.zipIdx.filter (fun p=>eligible p.1 law clause t)).map Prod.fst=vs.filter (fun v=>eligible v law clause t):=by
   change List.map Prod.fst (List.filter ((fun v=>eligible v law clause t) ∘ Prod.fst) vs.zipIdx)=_
   rw [←List.filter_map,List.zipIdx_map_fst]
 have le : ((rows vs law clause).filter (fun r=>active r.w1 t)).length=(vs.filter (fun v=>eligible v law clause t)).length := by
   unfold rows
   rw [List.filter_map,List.filter_filter]
   simp only [Function.comp_def]
   have h : (fun p : Version×Nat=>active (toRow p).w1 t && audited law clause p)=(fun p=>eligible p.1 law clause t):=by funext p;exact audited_active p law clause t
   rw [h,List.length_map]
   simpa using congrArg List.length mapEq
 rw [lookup_eq_filter]
 unfold queryCost prepare;dsimp only
 rw [e]
 exact congrArg (fun x=> (rows vs law clause).length+x) le

end CatalogLink101
