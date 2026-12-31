import EpochProof

namespace NoGap
open PulseRun EpochProof LawfulTree
open SeriesWatch (Domain Source intake)

-- A sheet can restore an already consumed date and consume it again
-- during a single tick. Compare old tickets at intake as well as after.
def check (d : Domain) (s : Source) (bag : List Ticket) : List Row → Bool
  | [] => true
  | (x,u)::rs =>
    bag.all (fresh d (intake d s x.event) x) &&
    check d (post d s x) (u.toList ++ bag) rs

def During (d : Domain) (s : Source) (bag : List Ticket) (rs : List Row) :=
  ∀ pre x u tail, rs = pre ++ (x,u)::tail →
    ∀ a ∈ tickets pre ++ bag,
      fresh d (intake d (after d s pre) x.event) x a = true

private theorem move (a : Ticket) (x : Pulse) (v : Option Ticket) (xs : List Row) (bag : List Ticket) :
    a ∈ tickets ((x,v)::xs) ++ bag ↔ a ∈ tickets xs ++ (v.toList ++ bag) := by
  cases v <;> simp [tickets] <;> grind

theorem criterion (d : Domain) (s : Source) (bag : List Ticket) (rs : List Row) :
    check d s bag rs = true ↔ During d s bag rs := by
  induction rs generalizing s bag with
  | nil => simp [check,During]
  | cons z rs ih =>
    obtain ⟨x,v⟩ := z
    rw [check,Bool.and_eq_true,List.all_eq_true,ih]
    constructor
    · rintro ⟨now,next⟩ pre y u tail h a m
      cases pre with
      | nil =>
        simp only [List.nil_append,List.cons.injEq,Prod.mk.injEq] at h
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
        exact now a m
      | cons z pre =>
        simp only [List.cons_append,List.cons.injEq] at h
        obtain ⟨rfl,e⟩ := h
        rw [advance]
        exact next pre y u tail e a ((move _ _ _ _ _).mp m)
    · intro h
      refine ⟨fun a m => h [] x v rs rfl a m,?_⟩
      intro pre y u tail eq a m
      have ok := h ((x,v)::pre) y u tail (by rw [eq];rfl) a ((move _ _ _ _ _).mpr m)
      rw [advance] at ok
      exact ok

theorem both (d : Domain) (s : Source) (rs : List Row)
    (good : Good d s [] rs) (pass : check d s [] rs = true)
    (pre tail : List Row) (x : Pulse) (u : Option Ticket)
    (h : rs = pre ++ (x,u)::tail) (a : Ticket) (m : a ∈ tickets pre) :
    let before := (TimedLog.replay d s (events pre)).2.base
    let now := (TimedLog.replay d s (events (pre ++ [(x,u)]))).2.base
    fresh d (intake d before x.event) x a = true ∧ fresh d now x a = true := by
  have start := (criterion d s [] rs).mp pass pre x u tail h a (List.mem_append_left _ m)
  rw [actual] at start
  refine ⟨start,(every d s _ good pre x u tail h).2.2.1 a ?_⟩
  simp only [tickets,List.filterMap_append]
  exact List.mem_append_left _ m

end NoGap
