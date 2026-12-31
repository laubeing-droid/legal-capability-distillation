import NetValue
import ScopeCases

namespace TrialCases
open SeriesChoice PulseCost PulseRun RiskValue LawfulTree
open ScopeCases (second)
open Frontier17 (World)

def taskCase : Case :=
  {ScopeCases.both with
    time := 3
    route := fun i w =>
      let u := if i = 1 then 300 else 60
      {ScopeCases.both.route i w with lo := u, hi := u}}

def domain : SeriesWatch.Domain := ⟨[0,1],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩

def initial : SeriesWatch.Source :=
  ⟨fun i => some ⟨1,7,.test (10+i) (some 1) (.leaf ⟨1,[]⟩) (.leaf ⟨0,[]⟩)⟩,
    fun _ => none,0⟩

def tick (t : Nat) (ks : List Nat) (turn : Bool) : Pulse :=
  ⟨⟨t,[],by decide,.stay⟩,⟨1,1,3,ks,[10,11]⟩,[1,2],turn⟩

def feed (restricted : Bool) (w : World) :=
  let x := tick 0 (if restricted then [1] else [0,1]) true
  let y : SeriesWatch.Input := ⟨0,[(10,some (if w 0 then 1 else 0)),
    (11,some (if w 1 then 1 else 0))],by simp,.stay⟩
  [{x with event := y},tick 1 [0,1] true,tick 2 [0,1] true]

def trial (restricted : Bool) (cap : Nat) : Trial :=
  ⟨⟨ScopeCases.job taskCase,domain,initial,feed restricted,cap⟩,[]⟩

def charges (t : Trial) (p : Plan) :=
  taskCase.first.map fun w => price t w (attempt t.task w p)

theorem sameGoal :
    let t := trial false 94
    charges t (.finish 2) = [45,45,45,45] ∧ value t (.finish 2) = 15 ∧
    charges t (second 0 1) = [69,94,69,94] ∧
    charges t (second 1 0) = [69,69,94,94] ∧
    value t (second 0 1) = 77/2 ∧ value t (second 1 0) = 77/2 ∧
    choose t 2 = [second 0 1,second 1 0] := by
  decide +kernel

theorem capacity :
    let t := trial false 93
    let u := trial true 93
    worst taskCase (second 0 1) = 120 ∧
    worst taskCase (second 1 0) = 120 ∧
    choose t 2 = [.finish 2] ∧
    charges u (second 0 1) = [38,38,38,38] ∧
    (attempt u.task (fun _ => true) (second 0 1)).exit = .blocked ∧
    charges u (second 1 0) = [68,68,93,93] ∧
    choose u 2 = [second 1 0] ∧
    value u (second 1 0) = 79/2 := by
  decide +kernel

end TrialCases
