import JointScope

namespace ScopeCases
open LawfulTree ObserveValue LiveChoice RiskValue

def domain : SeriesWatch.Domain :=
  ⟨[0],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩

def plain : SeriesWatch.Source :=
  ⟨fun _ => some ⟨1,7,.leaf ⟨1,[2]⟩⟩,fun _ => none,0⟩

def job (c : Case) (s : SeriesWatch.Source := plain) : Job :=
  let a : FieldGate.Permit := ⟨9,[0,1,9],4⟩
  let v : FrozenOrders.Stamp := ⟨1,2,3,4⟩
  ⟨c,domain,s,a,FrozenOrders.freeze v c a,v⟩

-- A valid zero-question order survives even though every nominal
-- winner would submit late. Changing one cutoff permits the question.
theorem postFilter :
    let j := job exampleCase
    let k := job {exampleCase with time := 2}
    offer j.c 1 = [informed] ∧
    (offer j.c 1).filter (ready j [1,2]) = [] ∧
    selectAll j [1,2] 1 = [.finish 2] ∧
    selectAll k [1,2] 1 = [informed] ∧
    selectAll k [1,3] 1 = [.finish 2] := by
  decide +kernel

theorem readBack :
    let s : SeriesWatch.Source :=
      ⟨fun _ => some ⟨1,7,.test 9 (some 2) (.leaf ⟨2,[1]⟩) (.leaf ⟨0,[2]⟩)⟩,
       fun _ => none,0⟩
    let j := job exampleCase s
    let w := fun _ : Nat => false
    let r := run w (.finish 2)
    TimedLog.test j.d j.s j.c j.a [1] w r = true ∧
    selectAll j [1] 0 = [] ∧
    selectAll (job exampleCase) [1] 0 = [.finish 2] := by
  decide +kernel

-- A second observation unlocks the high-value command only when both
-- bits are true. The other three worlds still require the fallback.
def both : Case :=
  {exampleCase with
    terms := ⟨[1,2],[0,1],[0,1],fun _ => 0,fun _ => 0⟩
    first := [fun _ => false, fun k => k == 0, fun k => k == 1, fun _ => true]
    facts := fun i => if i = 1 then [(0,true),(1,true)] else []
    time := 2}

def second (k l : Nat) : Plan :=
  .ask k (.ask l (.finish 1) (.finish 2)) (.finish 2)

theorem observation :
    let j := job both
    let ts := [0,1,2]
    Plan.finish 2 ∈ selectAll j ts 1 ∧
    worst j.c (.finish 2) = 4 ∧
    ready j ts (second 0 1) = true ∧ ready j ts (second 1 0) = true ∧
    worst j.c (second 0 1) = 11/2 ∧ worst j.c (second 1 0) = 11/2 ∧
    (run (fun _ => true) (second 0 1)).2 = [(0,true),(1,true)] ∧
    (run (fun _ => true) (second 1 0)).2 = [(1,true),(0,true)] := by
  decide +kernel

theorem twoRoutes :
    Fit (job both) [0,1,2] 2 (second 0 1) ∧
    Fit (job both) [0,1,2] 2 (second 1 0) := by
  simp only [← LiveChoice.accepted]
  constructor <;> apply List.mem_filter.mpr <;> constructor
  · apply List.mem_filter.mpr
    exact ⟨(generates _ _ _).mpr (by simp [job,both,second,Safe]),by decide +kernel⟩
  · exact observation.2.2.1
  · apply List.mem_filter.mpr
    exact ⟨(generates _ _ _).mpr (by simp [job,both,second,Safe]),by decide +kernel⟩
  · exact observation.2.2.2.1

theorem optimalPair :
    let winners := selectAll (job both) [0,1,2] 2
    second 0 1 ∈ winners ∧ second 1 0 ∈ winners ∧ second 0 1 ≠ second 1 0 := by
  have upper (q) (ok : Fit (job both) [0,1,2] 2 q) : worst both q ≤ 11/2 := by
    cases q with
    | finish i =>
      have small : Fit (job both) [0,1,2] 1 (.finish i) := ⟨⟨ok.1.1,ok.1.2⟩,ok.2⟩
      exact Rat.le_trans (((exactChoice _ _ _ _).mp observation.1).2 _ small)
        (by decide +kernel)
    | ask k y z =>
      have u := StopPrice.anyDepth both 2 k 2 y z ok.1 both.first List.mem_cons_self
      have eq : StopPrice.upper both 2 k both.first = StopPrice.upper both 2 0 both.first := rfl
      rw [eq] at u
      exact Rat.le_trans u (by decide +kernel)
  refine ⟨(exactChoice _ _ _ _).mpr ⟨twoRoutes.1,?_⟩,
    (exactChoice _ _ _ _).mpr ⟨twoRoutes.2,?_⟩,by decide +kernel⟩
  · intro q ok; rw [observation.2.2.2.2.1]; exact upper q ok
  · intro q ok; rw [observation.2.2.2.2.2.1]; exact upper q ok

theorem required :
    let j := job both
    let ts := [0,1,2]
    selectAll j ts 2 ≠ [] ∧ ∀ p ∈ selectAll j ts 2,
      11/2 ≤ worst j.c p ∧
      ∃ ws ∈ groups j.c, ∃ w ∈ ws, (run w p).2.length = 2 := by
  refine ⟨fun e => (noPlan _ _ _).mp e _ twoRoutes.1,?_⟩
  intro p hp
  obtain ⟨ok,top⟩ := (exactChoice _ _ _ _).mp hp
  have u := top _ twoRoutes.1
  rw [observation.2.2.2.2.1] at u
  refine ⟨u,?_⟩
  have gain : worst both (.finish 2) < worst both p :=
    by
      have h : worst both (.finish 2) < 11/2 := by decide +kernel
      change 11/2 ≤ worst both p at u
      grind
  obtain ⟨ws,h,w,a,g⟩ := ActualDepth.reached _ _ _ _ _ p observation.1 ok gain
  have z := (LawfulTree.replay _ _ _ ok.1.1 w).2.2.1
  exact ⟨ws,h,w,a,by omega⟩

end ScopeCases
