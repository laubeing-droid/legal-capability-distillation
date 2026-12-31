import SlotProtocol
import Scope17

namespace ReceiptGate
open ActionBank SlotProtocol
open Protocol11 (Key Msg State Service)

private theorem extend (v : Service) (k : Key) (x : State) (a b : List Msg) :
    Scope17.ordered v k x (a++b) =
      (Scope17.ordered v k x a && Scope17.ordered v k (a.foldl (Protocol11.step v k) x) b) := by
  induction a generalizing x with
  | nil => rfl
  | cons m ms ih => simp [Scope17.ordered,ih,Bool.and_assoc]

theorem ordered (v : Service) (k : Key) (s : Slot) (x : State) (xs : List Event)
    (h : models s x) :
    Scope17.ordered v k x (wire k s xs) = true ∧
    ∀ m ∈ wire k s xs, m.key = k ∧ m.permit = true := by
  induction xs generalizing x s with
  | nil => simp [wire,Scope17.ordered]
  | cons e es ih =>
    have r := ih _ _ (forward v k s x e h)
    have a : Scope17.ordered v k x (block k (decideStep k s e)) = true := by
      cases z : decideStep k s e with
      | skip | send | failed => simp [block,Scope17.ordered,Scope17.record]
      | success =>
        obtain ⟨_,f,_⟩ := ((settle k s e).2.mp z).2.2.2
        obtain ⟨q,p,w⟩ := h
        simp [block,Scope17.ordered,Scope17.record,Protocol11.step,Protocol11.enabled,
          Protocol11.act,Protocol11.report,Protocol11.store,q,p,w,opened,paid,f,phase]
    rw [wire,extend,a,r.1]
    refine ⟨rfl,?_⟩
    intro m hm
    rcases List.mem_append.mp hm with z|z
    · cases c : decideStep k s e <;> simp [block,c] at z <;> grind
    · exact r.2 _ z

theorem release (v : Service) (k : Key) (xs : List Event) :
    Scope17.release v .effect [k] (wire k {} xs) = true ↔
      (picks k .success {} xs).length = 1 := by
  have ⟨a,h⟩ := ordered v k {} {} xs ⟨rfl,rfl,rfl⟩
  have b : Scope17.closed [k] (wire k {} xs) = true := by
    simpa [Scope17.closed,List.all_eq_true] using h
  simpa [Scope17.release,a,b,Protocol11.batch] using (correspondence v k xs).2.2.2.1

-- The protocol projection alone discards non-applicable rows. Check the
-- entire serial record before certifying the projection. A later echo
-- must reproduce the same key, generation, uid and disposition.
def echoes (pre : List Event) (e : Event) (m : Mark) :=
  (picks e.key m {} pre).any (fun a => decide (a.gen = e.gen ∧ a.op = e.op))

def known (pre : List Event) (e : Event) (m : Mark) :=
  decide (decideStep e.key (stop e.key {} pre) e = m) || (e.valid && echoes pre e m)

def accept (pre : List Event) (e : Event) :=
  match e.op with
  | .clear _ => known pre e .failed
  | .confirm _ => known pre e .success
  | _ => true

def inspect (pre : List Event) : List Event → Bool
  | [] => true
  | e::xs => accept pre e && inspect (pre++[e]) xs

theorem allRows (pre xs : List Event) :
    inspect pre xs = true ↔ ∀ u e v, xs = u ++ e::v → accept (pre++u) e = true := by
  induction xs generalizing pre with
  | nil => simp [inspect]
  | cons a xs ih =>
    rw [inspect,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨h,r⟩ (_|⟨b,u⟩) e v eq
      · obtain ⟨rfl,_⟩ := List.cons.inj eq
        simpa using h
      · obtain ⟨rfl,s⟩ := List.cons.inj eq
        simpa using r u e v s
    · intro h
      exact ⟨by simpa using h [] a xs rfl,fun u e v s =>
        by simpa using h (a::u) e v (by rw [s];rfl)⟩

theorem split (pre xs ys : List Event) :
    inspect pre (xs++ys) = (inspect pre xs && inspect (pre++xs) ys) := by
  induction xs generalizing pre with
  | nil => simp [inspect]
  | cons e es ih => simp [inspect,ih,Bool.and_assoc]

-- Even an accepted duplicate points back to a send in this very prefix.
theorem linked (xs : List Event) (pass : inspect [] xs = true)
    (pre : List Event) (e : Event) (tail : List Event) (eq : xs = pre ++ e::tail)
    (receipt : ∃ u, e.op = .clear u ∨ e.op = .confirm u) :
    e.valid = true ∧ ∃ a ∈ picks e.key .send {} pre, a.key = e.key ∧ a.gen = e.gen ∧
      (e.op = .clear a.serial ∨ e.op = .confirm a.serial) := by
  have r := (allRows _ _).mp pass pre e tail eq
  rw [List.nil_append] at r
  have step : ∃ m, (m = Mark.failed ∨ m = .success) ∧ known pre e m = true := by
    obtain ⟨u,g|g⟩ := receipt
    · exact ⟨_,.inl rfl,by simpa [accept,g] using r⟩
    · exact ⟨_,.inr rfl,by simpa [accept,g] using r⟩
  obtain ⟨m,kind,ok⟩ := step
  simp only [known,echoes,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at ok
  rcases ok with now|⟨auth,a,used,g,t⟩
  · have yes := kind.imp (fun q => now.trans q) (fun q => now.trans q)
    have facts := settle e.key (stop e.key {} pre) e
    exact ⟨by grind,beforeReceipt _ _ _ yes⟩
  · obtain ⟨front,back,f,v⟩ := (locate _ _ _ _ _).mp used
    have ok := kind.imp (fun q => v.trans q) (fun q => v.trans q)
    obtain ⟨b,hit,key,j,op⟩ := beforeReceipt _ _ _ ok
    have z := settle e.key (stop e.key {} front) a
    have k : a.key = e.key := by grind
    refine ⟨auth,b,?_,key.trans k,j.trans g,by rw [← t];exact op⟩
    rw [f,(ActionBank.append _ _ _ _ _).2]
    exact List.mem_append_left _ hit

end ReceiptGate
