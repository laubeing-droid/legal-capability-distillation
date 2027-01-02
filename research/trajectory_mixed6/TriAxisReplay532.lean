import EventReplay
namespace TriAxisReplay532
open EpochSix EventReplay RuleDelta HornTickets

abbrev Accounts := Nat→Int
inductive Action where
 | delta (account : Nat) (amount : Int)
 | set (account : Nat) (amount : Int)
 deriving DecidableEq

def account : Action→Nat
 | .delta i _ | .set i _=>i

def additive : Action→Bool
 | .delta _ _=>true
 | .set _ _=>false

def applyAction (x : Accounts) : Action→Accounts
 | .delta i v=>fun k=>if k=i then x k+v else x k
 | .set i v=>fun k=>if k=i then v else x k

def act (policy : Item→Action) (x : Accounts) (u : Item) : Accounts := applyAction x (policy u)

def conflicts (a b : Action) : Bool := account a == account b &&
 match a,b with
 | .delta _ _, .delta _ _=>false
 | .set _ x,.set _ y=> !(x==y)
 | _,_=>true

theorem independent_actions (a b : Action) (ok : conflicts a b=false) (x : Accounts) :
 applyAction (applyAction x a) b=applyAction (applyAction x b) a := by
 funext k
 cases a <;> cases b <;> simp [conflicts,account,additive,applyAction] at ok ⊢ <;> split <;> split <;> simp_all <;> omega

def earlierB (a b : Item) : Bool := decide (a.info.occ.1≤b.info.occ.1 ∧ a.info.occ.2≤b.info.occ.2 ∧ a.info.occ≠b.info.occ)
def incomparable (a b : Item) : Bool := !earlierB a b && !earlierB b a
private theorem earlierB_false (a b : Item) (h : ¬ earlier a b) : earlierB a b=false := by simpa [earlierB,earlier] using h

def conflictsIn (policy : Item→Action) (xs : List Item) : List (Item×Item) :=
 xs.flatMap fun x=>(xs.filter fun y=>incomparable x y && conflicts (policy x) (policy y)).map fun y=>(x,y)

theorem no_conflicts_independent (p : Item→Action) (xs : List Item) (safe : conflictsIn p xs=[]) : independent (act p) xs := by
 intro a ha b hb h₁ h₂ x
 have hc : conflicts (p a) (p b)=false := by
   cases c:conflicts (p a) (p b) with
   | false=>rfl
   | true=>
     have mem : (a,b)∈conflictsIn p xs := by
       unfold conflictsIn
       apply List.mem_flatMap.mpr
       exact ⟨a,ha,List.mem_map.mpr ⟨b,by simp [hb,incomparable,earlierB_false a b h₁,earlierB_false b a h₂,c],rfl⟩⟩
     rw [safe] at mem; contradiction
 exact independent_actions _ _ hc x

theorem pending_keeps_both (p : Item→Action) (xs : List Item) (a b : Item)
 (ha : a∈xs) (hb : b∈xs) (h₁ : ¬ earlier a b) (h₂ : ¬ earlier b a)
 (conf : conflicts (p a) (p b)=true) : (a,b)∈conflictsIn p xs := by
 unfold conflictsIn
 exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,by simp [hb,incomparable,earlierB_false a b h₁,earlierB_false b a h₂,conf],rfl⟩⟩

inductive Truth where
 | neither | positiveOnly | negativeOnly | both
 deriving DecidableEq,Repr

def truth (q : Query) (docs : List Item) (i : Nat) : Truth :=
 match support q docs i true,support q docs i false with
 | true,true=>.both
 | true,false=>.positiveOnly
 | false,true=>.negativeOnly
 | false,false=>.neither

theorem truth_both (q : Query) (docs : List Item) (i : Nat) : truth q docs i=.both ↔ support q docs i true=true ∧ support q docs i false=true := by
 unfold truth;cases support q docs i true <;> cases support q docs i false <;> simp

theorem late_truth_frozen (q : Query) (xs ys : List Item) (i : Nat)
 (late : ∀ u∈ys,q.acq u.info.actor<u.info.learned ∨ q.asOf<u.info.entered) : truth q (xs++ys) i=truth q xs i := by
 unfold truth; rw [EventReplay.delay q xs ys late]

-- Preserve original evidence bytes and mark withdrawal time; never overwrite an earlier withdrawal.
def withdrawnAt (u : Item) (t : Nat) : Item :=
 {u with info:={u.info with withdrawn:=some (match u.info.withdrawn with | none=>t | some k=>min k t)}}

def withdraw : List Item→Nat→Nat→List Item
 | [],_,_=>[]
 | u::us,0,t=>withdrawnAt u t::us
 | u::us,i+1,t=>u::withdraw us i t

theorem withdrawal_keeps_payload (u : Item) (t : Nat) : (withdrawnAt u t).info.evidence=u.info.evidence ∧ (withdrawnAt u t).claim=u.claim ∧ (withdrawnAt u t).positive=u.positive := by exact ⟨rfl,rfl,rfl⟩

theorem old_cut_unchanged (q : Query) (u : Item) (t : Nat) (old : q.asOf<t) : seen q (withdrawnAt u t)=seen q u := by
 unfold withdrawnAt seen filed
 cases h:u.info.withdrawn with
 | none=>simp [h,old]
 | some k=>simp [h,old,Nat.lt_min]

theorem rollback_before_withdrawal (q : Query) (xs : List Item) (i t : Nat) (old : q.asOf<t) :
 support q (withdraw xs i t)=support q xs := by
 funext j sg
 induction xs generalizing i with
 | nil=>rfl
 | cons a xs ih=>
   cases i with
   | zero=>
     simp only [withdraw,support,List.any_cons,old_cut_unchanged q a t old];rfl
   | succ i=>simp only [withdraw,support,List.any_cons];exact congrArg (fun b=>(seen q a && decide (a.claim=j ∧ a.positive=sg)) || b) (ih i)

variable {n : Nat}
inductive Edit (n : Nat) where
 | evidence (u : Item)
 | withdrawEvidence (position t : Nat)
 | event (u : Item)
 | norm (eff : Time) (authorization : Query→Bool) (newLaw : Build Accounts n)

def edit (d : Docket Accounts n) : Edit n→Docket Accounts n
 | .evidence u=>{d with evidence:=d.evidence++[u]}
 | .withdrawEvidence i t=>{d with evidence:=withdraw d.evidence i t}
 | .event u=>{d with acts:=d.acts++[u]}
 | .norm t auth f=>lawChange d t auth f

structure Live (n : Nat) where
 docket : Docket Accounts n
 query : Query
 cache : Fin n→Bool

def coherent (p : Item→Action) (s : Live n) : Prop := s.cache=run (compile (act p) s.docket s.query).rules

def start (p : Item→Action) (d : Docket Accounts n) (q : Query) : Live n := ⟨d,q,run (compile (act p) d q).rules⟩

def actualAdvance (p : Item→Action) (s : Live n) (u : Edit n) (q : Query) : Live n :=
 let d:=edit s.docket u
 let a:=compile (act p) s.docket s.query
 let b:=compile (act p) d q
 ⟨d,q,run (residual a b s.cache)⟩

theorem advance_coherent (p : Item→Action) (s : Live n) (u : Edit n) (q : Query) (good : coherent p s) :
 coherent p (actualAdvance p s u q) := by
 unfold coherent actualAdvance;dsimp only
 unfold coherent at good
 rw [good,fromOld]

def updates (p : Item→Action) (s : Live n) (xs : List (Edit n×Query)) : Live n := xs.foldl (fun a (u,q)=>actualAdvance p a u q) s

theorem all_edits_incremental (p : Item→Action) (s : Live n) (xs : List (Edit n×Query)) (good : coherent p s) : coherent p (updates p s xs) := by
 induction xs generalizing s with
 | nil=>exact good
 | cons a xs ih=>exact ih _ (advance_coherent p s a.1 a.2 good)

theorem edited_state_replay (p : Item→Action) (s : Live n) (xs : List (Edit n×Query)) (good : coherent p s) :
 let z:=updates p s xs
 z.cache=run (compile (act p) z.docket z.query).rules := all_edits_incremental p s xs good

def replayOrPending (p : Item→Action) (s : Live n) : Option (Fin n→Bool) :=
 if (conflictsIn p (s.docket.acts.filter (filed s.query))).isEmpty then some s.cache else none

theorem pending_no_write (p : Item→Action) (s : Live n)
 (h : conflictsIn p (s.docket.acts.filter (filed s.query))≠[]) : replayOrPending p s=none := by
 simp [replayOrPending,h]

theorem accepted_equals_true_order (p : Item→Action) (s : Live n) (events docs : List Item)
 (good : coherent p s) (safe : conflictsIn p (s.docket.acts.filter (filed s.query))=[])
 (ep : events.Perm (s.docket.acts.filter (filed s.query))) (dp : docs.Perm s.docket.evidence) (seq : ordered events) :
 replayOrPending p s=some (run (s.docket.law s.query (events.foldl (act p) s.docket.initial) (support s.query docs)).rules) := by
 have ind := no_conflicts_independent p _ safe
 have ind' : independent (act p) events := fun a ha b hb x y => ind a (ep.mem_iff.mp ha) b (ep.mem_iff.mp hb) x y
 unfold coherent at good
 simp [replayOrPending,safe,good,history (act p) s.docket s.query events docs ep dp seq ind']

-- Locked outcome columns are keyed by matter, procedure and route, not by practice ranking or new query.
def rendered (p : Item→Action) (vault : Vault) (out : Query→(Fin n→Bool)→Bytes) (s : Live n) : Option Bytes :=
 match vault s.query.matter s.query.proc s.query.route with
 | some b=>some b
 | none=>(replayOrPending p s).map (out s.query)

theorem locked_route (p : Item→Action) (v : Vault) (out : Query→(Fin n→Bool)→Bytes) (s : Live n)
 (xs : List (Edit n×Query)) (b : Bytes)
 (h : v (updates p s xs).query.matter (updates p s xs).query.proc (updates p s xs).query.route=some b) :
 rendered p v out (updates p s xs)=some b := by simp [rendered,h]

theorem unlocked_pending_hidden (p : Item→Action) (v : Vault) (out : Query→(Fin n→Bool)→Bytes) (s : Live n)
 (unlocked : v s.query.matter s.query.proc s.query.route=none)
 (h : conflictsIn p (s.docket.acts.filter (filed s.query))≠[]) : rendered p v out s=none := by
 simp [rendered,unlocked,pending_no_write p s h]

theorem same_action_no_conflict (a : Action) : conflicts a a=false := by cases a <;> simp [conflicts,account]

-- Future authorized law is inapplicable to a query before either occurrence-axis start.
theorem future_norm_frozen (p : Item→Action) (d : Docket Accounts n) (q : Query) (t : Time) (auth : Query→Bool)
 (new : Build Accounts n) (off : auth q=false ∨ q.occ.1<t.1 ∨ q.occ.2<t.2) :
 compile (act p) (edit d (.norm t auth new)) q=compile (act p) d q :=
 excluded (act p) d t auth new q off

end TriAxisReplay532
