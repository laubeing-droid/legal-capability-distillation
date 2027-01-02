import WitnessedOrigin200
namespace Witnessed200Checks
open ConditionalStageScope ScopedSteps36 WitnessedScopedSteps200 WitnessedOrigin200
def other : Occurrence := ⟨77,logRow 20 1 6⟩
def sameIdOther : Occurrence := {other with eventId:=one.eventId}
def badOne : Occurrence := {one with entry:={one.entry with creds:=[]}}
def lateOne : Occurrence := {one with entry:={one.entry with creds:=[⟨40,2⟩]}}
def earlyOnly : Occurrence := ⟨111,logRow 10 1 8⟩

-- Proven chronology is not a claim of actual legal completion. An event
-- which lacks the required earlier-obtained credential remains rejected.
theorem chronology_not_qualification :
    before [tie] badOne two = true ∧
    (walkChecked rules [tie] start [badOne,two]).isSome = false ∧
    before [tie] lateOne two = true ∧
    (walkChecked rules [tie] start [lateOne,two]).isSome = false ∧
    (walkChecked rules [] start [earlyOnly]).isSome = false := by decide

-- Distinct matters are not forced into a global time ordering, but a stable
-- event identity still cannot be reused for another matter.
theorem independent_tracks_no_global_order :
    (walkChecked rules [] start [one,other]).isSome = true ∧
    (walkChecked rules [] start [one,sameIdOther]).isSome = false := by decide

#eval (ScopedSteps36.accepts rules [one.entry,two.entry],
       (walkChecked rules [] start [one,two]).isSome,
       (walkChecked rules [tie] start [one,two]).isSome,
       (walkChecked rules [tie,antiTie] start [one,two]).isSome)
#eval ((walkChecked rules [] start [one,later]).isSome,
       (walkChecked rules [] start [one,other]).isSome,
       (walkChecked rules [] start [one,sameIdOther]).isSome,
       (walkChecked rules [tie] start [lateOne,two]).isSome)
end Witnessed200Checks
