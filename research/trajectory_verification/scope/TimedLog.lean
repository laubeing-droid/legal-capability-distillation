import FieldGate

namespace TimedLog
open SeriesWatch RiskValue FieldGate PolicyDiary

-- Times are supplied independently in occurrence order. A successful
-- comparison with raw evidence is a separate external requirement.
def frame (a : Permit) (t : Nat) (l : Label) : Input :=
  ⟨t,[cell a l],by simp,.stay⟩

def stamp (a : Permit) : List Nat → List Label → List Input
  | t::ts, l::ls => frame a t l :: stamp a ts ls
  | _, _ => []

theorem online (a : Permit) (ts us : List Nat) (ls rest : List Label)
    (len : ts.length = ls.length) :
    stamp a (ts ++ us) (ls ++ rest) = stamp a ts ls ++ stamp a us rest := by
  induction ts generalizing ls with
  | nil => cases ls <;> simp_all [stamp]
  | cons t ts ih =>
    cases ls with
    | nil => contradiction
    | cons l ls =>
      simp at len
      simp [stamp,ih ls len]

-- Strictly earlier observations precede submission. Each response must
-- also respect its key's minimum latency. Finishing includes route delay.
def schedule (terms : LawfulTree.Terms) (endBy tail : Nat) :
    Nat → List Nat → List Label → Bool
  | start, t::ts, .answer (k,_)::ls =>
    decide (start + terms.delay k ≤ t) && schedule terms endBy tail (t+1) ts ls
  | start, t::_, [.request ..] => decide (start ≤ t ∧ t + tail ≤ endBy)
  | _, _, _ => false

theorem submitted (terms : LawfulTree.Terms) (endBy tail start : Nat) (ts : List Nat)
    (xs : LawfulTree.Log) (i : Nat) (cmd : Order)
    (h : schedule terms endBy tail start ts
      (xs.map Label.answer ++ [.request i cmd]) = true) :
    ∃ t, ts[xs.length]? = some t ∧
      start + LawfulTree.bill terms.delay xs + xs.length ≤ t ∧ t + tail ≤ endBy := by
  induction xs generalizing ts start with
  | nil =>
    cases ts with
    | nil => contradiction
    | cons t ts => simp [schedule] at h; exact ⟨_,rfl,by simpa [LawfulTree.bill] using h⟩
  | cons x xs ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      rcases x with ⟨k,b⟩
      simp only [List.map_cons,List.cons_append,schedule,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨u,eq,lo,hi⟩ := ih _ _ h.2
      exact ⟨u,by simpa using eq,by rw [LawfulTree.bill,List.length_cons]; omega,hi⟩

def frames (c : Case) (a : Permit) (ts : List Nat) (r : Nat × LawfulTree.Log) :=
  stamp a ts (labels c r)

def replay (d : Domain) (s : Source) (fs : List Input) :=
  drive (incremental d) (openAt d s) fs

private theorem direct (fs : List Input) : route (stem fs .stop) [] = some fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change (route (stem fs .stop) []).map (List.cons f) = _
    rw [ih]; rfl

theorem traced (d : Domain) (s : Source) (fs : List Input) :
    matched d s fs := chosen d s _ _ _ (direct fs)

def test (d : Domain) (s : Source) (c : Case) (a : Permit) (ts : List Nat)
    (w : Frontier17.World) (r : Nat × LawfulTree.Log) :=
  let fs := frames c a ts r
  let ns := (replay d s fs).1
  schedule c.terms (s.floor + c.time) (c.route r.1 w).delay s.floor ts (labels c r) &&
    ns.all Note.advanced &&
    decide ((ns.map Note.frame).mapM (decode c a) = some (labels c r))

theorem audited (d : Domain) (s : Source) (c : Case) (a : Permit) (ts : List Nat)
    (w : Frontier17.World) (r : Nat × LawfulTree.Log)
    (ok : test d s c a ts w r = true) :
    let fs := frames c a ts r
    let x := replay d s fs
    matched d s fs ∧ fs.mapM (decode c a) = some (labels c r) ∧
    Bound a fs (labels c r) ∧ x.2.base.facts = applyCells a s.facts (labels c r) ∧
    (∀ n, unchanged a s.facts (replay d s (fs.take n)).2.base.facts) ∧
    (∀ n ∈ x.1, n.advanced = true) ∧
    ∃ t, ts[r.2.length]? = some t ∧
      s.floor + LawfulTree.bill c.terms.delay r.2 + r.2.length ≤ t ∧
      t + (c.route r.1 w).delay ≤ s.floor + c.time := by
  let fs := frames c a ts r
  have m := traced d s fs
  simp only [test,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  have e : (replay d s fs).1.map Note.frame = fs := m.1
  have l : fs.mapM (decode c a) = some (labels c r) := by rw [← e]; exact ok.2
  have b := completeLog _ _ _ _ l
  exact ⟨m,l,b,applied _ _ _ _ _ b ok.1.2,everyPrefix _ _ (openAt d s) _ _ b,
    ok.1.2,submitted _ _ _ _ _ r.2 _ _ ok.1.1⟩

end TimedLog
