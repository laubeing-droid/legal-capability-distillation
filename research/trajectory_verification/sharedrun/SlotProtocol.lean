import ActionBank

namespace SlotProtocol
open ActionBank
open Protocol11 (Key Msg State Service)

-- Each confirm stands for a complete, validated effect transcript.
-- Never expand a timeout or a bare acceptance as an effect.
def block (k : Key) : Mark → List Msg
  | .skip => []
  | .send => [⟨k,true,.dispatch 0⟩]
  | .failed => [⟨k,true,.expire⟩,⟨k,true,.cleared⟩]
  | .success => [⟨k,true,.arrive⟩,⟨k,true,.notice .accepted⟩,⟨k,true,.notice .effective⟩]

def wire (k : Key) (s : Slot) : List Event → List Msg
  | [] => []
  | e::es => block k (decideStep k s e) ++ wire k (next k s e) es

def phase : Mode → Protocol11.Phase
  | .free => .draft
  | .waiting _ => .sent
  | .sealed _ => .effective

def models (s : Slot) (x : State) :=
  x.q = phase s.mode ∧ x.pending = opened s ∧ x.writes = paid s

theorem forward (v : Service) (k : Key) (s : Slot) (x : State) (e : Event)
    (h : models s x) :
    models (next k s e) ((block k (decideStep k s e)).foldl (Protocol11.step v k) x) := by
  obtain ⟨q,p,w⟩ := h
  cases a : decideStep k s e with
  | skip => simpa [block,next,a,models] using And.intro q (And.intro p w)
  | send =>
    have f := ((dispatch k s e).mp a).2.2.2.1
    cases v <;> simp [block,next,models,a,Protocol11.step,Protocol11.enabled,Protocol11.act,
      q,p,w,opened,paid,f,phase]
  | failed =>
    obtain ⟨_,f,_⟩ := ((settle k s e).1.mp a).2.2.2
    simp [block,next,models,a,Protocol11.step,Protocol11.enabled,Protocol11.act,
      Protocol11.report,q,p,w,opened,paid,f,phase]
  | success =>
    obtain ⟨_,f,_⟩ := ((settle k s e).2.mp a).2.2.2
    simp [block,next,models,a,Protocol11.step,Protocol11.enabled,Protocol11.act,
      Protocol11.report,Protocol11.store,q,p,w,opened,paid,f,phase]

theorem iterate (v : Service) (k : Key) (s : Slot) (x : State) (xs : List Event)
    (h : models s x) :
    models (stop k s xs) ((wire k s xs).foldl (Protocol11.step v k) x) := by
  induction xs generalizing s x with
  | nil => exact h
  | cons e es ih =>
    rw [wire,List.foldl_append]
    exact ih _ _ (forward v k s x e h)

theorem correspondence (v : Service) (k : Key) (xs : List Event) :
    let x := Protocol11.run v k (wire k {} xs)
    let s := stop k {} xs
    models s x ∧ x.writes = (picks k .success {} xs).length ∧
    Protocol11.Safe v k x ∧
    (Protocol11.reached .effect x.q = true ↔ (picks k .success {} xs).length = 1) ∧
    (Protocol11.reached .effect x.q = true → (k,.effective) ∈ x.reports) := by
  intro x s
  have m : models s x := iterate v k {} {} xs ⟨rfl,rfl,rfl⟩
  have safe : Protocol11.Safe v k x := Protocol11.singleEffect _ _ _
  have w : x.writes = (picks k .success {} xs).length := by
    have c := (counts k {} xs).2.2
    rw [m.2.2,c]
    exact Nat.zero_add _
  refine ⟨m,w,safe,?_,?_⟩
  · rw [← w,m.2.2,m.1]
    unfold paid
    cases s.mode <;> simp [phase,Protocol11.reached]
  · intro ok
    have seen := (safe.2.2.2 .effect ok).2
    have eq : x.q = .effective := by cases a : x.q <;> simp [Protocol11.reached,a] at ok ⊢
    rwa [eq] at seen

-- A waiting uid originates in the very prefix we replay. Unknown
-- checkpoints cannot introduce a pending call into this implication.
theorem source (k : Key) (s : Slot) (xs : List Event) (u : Nat)
    (h : (stop k s xs).mode = .waiting u) :
    (s.mode = .waiting u ∧ s.gen = (stop k s xs).gen) ∨
    ∃ a ∈ picks k .send s xs, a.serial = u ∧ a.gen = (stop k s xs).gen := by
  induction xs generalizing s with
  | nil => exact .inl ⟨h,rfl⟩
  | cons e es ih =>
    change (stop k (next k s e) es).mode = _ at h
    change (_ ∧ s.gen = (stop k (next k s e) es).gen) ∨
      ∃ a ∈ picks k .send s (e::es), a.serial = u ∧ a.gen = (stop k (next k s e) es).gen
    rw [picks]
    rcases ih _ h with ⟨f,g⟩|⟨a,m,r,t⟩
    · cases z : decideStep k s e with
      | skip => exact .inl (by simpa [next,z] using And.intro f g)
      | send =>
        have key := ((dispatch _ _ _).mp z).2.1
        simp only [next,z,Mode.waiting.injEq] at f g
        exact .inr ⟨e,by simp,f,by rw [key,g];simp [next,z]⟩
      | failed | success => simp [next,z] at f
    · exact .inr ⟨a,by split <;> simp [m],r,t⟩

theorem beforeReceipt (k : Key) (front : List Event) (e : Event)
    (ok : decideStep k (stop k {} front) e = .failed ∨ decideStep k (stop k {} front) e = .success) :
    ∃ a ∈ picks k .send {} front, a.key = e.key ∧ a.gen = e.gen ∧
      (e.op = .clear a.serial ∨ e.op = .confirm a.serial) := by
  have c := settle k (stop k {} front) e
  have v : e.key = k ∧ e.gen = (stop k {} front).gen ∧
      ∃ u, (stop k {} front).mode = .waiting u ∧ (e.op = .clear u ∨ e.op = .confirm u) := by
    rw [c.1,c.2] at ok
    grind
  obtain ⟨ke,ge,u,h,t⟩ := v
  rcases source k {} front u h with ⟨bad,_⟩|⟨a,m,i,g⟩
  · cases bad
  obtain ⟨_,_,_,send⟩ := (locate _ _ _ _ _).mp m
  exact ⟨a,m,((dispatch _ _ _).mp send).1.trans ke.symm,g.trans ge.symm,i.symm ▸ t⟩

end SlotProtocol
