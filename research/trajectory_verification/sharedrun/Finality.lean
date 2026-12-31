import RawReply

namespace Finality
open ActionBank DispatchBook BookClosure RawReply
open Protocol11 (Key)

-- First applicable outcome, with a whole intervening interval of
-- ineffective requests (including restarts and expired permissions).
theorem resolution (k : Key) (g uid : Nat) (xs : List Event)
    (endOk : opened (stop k ⟨g,.waiting uid⟩ xs) = 0) :
    ∃ pre e post, xs = pre ++ e::post ∧
      (∀ b ∈ pre, decideStep k ⟨g,.waiting uid⟩ b = .skip) ∧
      e.key = k ∧ e.gen = g ∧ e.valid = true ∧
      (e.op = .clear uid ∨ e.op = .confirm uid) := by
  let s : Slot := ⟨g,.waiting uid⟩
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    cases v : decideStep k s a with
    | skip =>
      have stay : next k s a = s := by simp [next,v]
      change opened (stop k (next k s a) xs) = 0 at endOk
      rw [stay] at endOk
      obtain ⟨pre,e,post,h,ignored,rest⟩ := ih endOk
      exact ⟨a::pre,e,post,by rw [h];rfl,List.forall_mem_cons.mpr ⟨v,ignored⟩,rest⟩
    | send => cases ((dispatch _ _ _).mp v).2.2.2.1
    | failed =>
      obtain ⟨ke,ge,ok,u,z,t⟩ := (settle _ _ _).1.mp v
      have : uid = u := Mode.waiting.inj z
      exact ⟨[],a,xs,rfl,by simp,ke,ge,ok,.inl (by rw [this];exact t)⟩
    | success =>
      obtain ⟨ke,ge,ok,u,z,t⟩ := (settle _ _ _).2.mp v
      have : uid = u := Mode.waiting.inj z
      exact ⟨[],a,xs,rfl,by simp,ke,ge,ok,.inr (by rw [this];exact t)⟩

def HasReply (xs : List Event) (ps : List Proof) (l : Line) :=
  ∃ front a gap e tail, xs = front ++ a::(gap ++ e::tail) ∧ line a = l ∧
    decideStep a.key (stop a.key {} front) a = .send ∧
    (∀ b ∈ gap, decideStep a.key ⟨a.gen,.waiting a.serial⟩ b = .skip) ∧
    ∃ p ∈ ps, p.uid = a.serial ∧ p.key = a.key ∧ p.gen = a.gen ∧
      p.uid < p.received ∧ p.received ≤ e.serial ∧
      ((e.op = .clear a.serial ∧ Evidence p false) ∨
       (e.op = .confirm a.serial ∧ Evidence p true))

theorem noLoss (ks : List Key) (d : Packet) (xs : List Event) (ps : List Proof)
    (ok : clear ks d = some xs) (good : attest xs ps = true) :
    ∀ l ∈ d.statement, HasReply xs ps l := by
  intro l mem
  obtain ⟨f,a,b,eq,send,v⟩ := ((allCalls ks d xs ok).2 l).mp mem
  have inside := (consistent _ _ _ ok).2.2.2.1 a (by rw [eq];simp)
  have result := outcomes ks d xs ok a.key inside
  have last : opened (stop a.key {} xs) = 0 := by
    have t := (balance a.key xs).1
    rw [result.2.1,result.2.2.1] at t
    omega
  have go : next a.key (stop a.key {} f) a = ⟨a.gen,.waiting a.serial⟩ := by
    have generation := ((dispatch _ _ _).mp send).2.1
    simp [next,send,generation]
  rw [eq,(ActionBank.append a.key .send {} f _).1] at last
  change opened (stop a.key (next a.key (stop a.key {} f) a) b) = 0 at last
  rw [go] at last
  obtain ⟨gap,e,tail,h,skip,k,g,_,what⟩ := resolution _ _ _ _ last
  subst b
  have need : req e = true := by rcases what with w|w <;> simp [req,w]
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).2 e
    (by rw [eq];simp)
  simp only [need,Bool.not_true,Bool.false_or,List.any_eq_true,matchProof,
    Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨p,m,⟨pk,pg,hi,lo⟩,r⟩ := h
  refine ⟨f,a,gap,e,tail,eq,v,send,skip,p,m,?_,pk.trans k,pg.trans g,hi,lo,?_⟩
  · rcases what with w|w <;> simp [w] at r <;> exact r.1
  · rcases what with w|w
    · simp [w] at r
      exact .inl ⟨w,sound _ _ r.2⟩
    · simp [w] at r
      exact .inr ⟨w,sound _ _ r.2⟩

-- A protocol success must come from a supplied, independently checked
-- message list; a fabricated status flag or a report of acceptance fails.
theorem effective (ks : List Key) (d : Packet) (xs : List Event) (ps : List Proof)
    (ok : clear ks d = some xs) (good : attest xs ps = true) :
    ∀ k ∈ ks, ∃ p ∈ ps, p.key = k ∧ Evidence p true ∧
      ∃ l ∈ d.statement, l.key = k ∧ l.gen = p.gen ∧ l.serial = p.uid := by
  intro k m
  have hit := (outcomes _ _ _ ok k m).2.2.1
  obtain ⟨e,h⟩ : ∃ e, e ∈ picks k .success {} xs := by
    cases v : picks k .success {} xs with
    | nil => simp [v] at hit
    | cons e _ => exact ⟨e,List.mem_cons_self⟩
  obtain ⟨f,b,eq,s⟩ := (locate _ _ _ _ _).mp h
  obtain ⟨ke,_,_,u,_,z⟩ := (settle _ _ _).2.mp s
  have inspect := (consistent _ _ _ ok).2.2.2.2.1
  obtain ⟨a,used,p,r,id,ak,ag,pk,pg,_,_,q⟩ :=
    RawReply.binding _ _ good inspect f e b eq (by simp [req,z])
  have eff := q.resolve_left (by simp [z])
  have sent : a ∈ picks k .send {} xs := by
    rw [eq,(ActionBank.append _ _ _ _ _).2]
    rw [ke] at used
    exact List.mem_append_left _ used
  have addr := ak.trans ke
  refine ⟨p,r,pk.trans ke,eff.2,line a,?_,addr,ag.trans pg.symm,id⟩
  obtain ⟨pre,post,t,dispatching⟩ := (locate _ _ _ _ _).mp sent
  exact ((allCalls _ _ _ ok).2 _).mpr ⟨pre,a,post,t,by rw [addr];exact dispatching,rfl⟩

end Finality
