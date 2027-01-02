import NestedOutput114
namespace NestedCost114
open TripleFront NestedLayer114 NestedIndex114 NestedSweep114 NestedOutput114

def AllL (P : A → Prop) : Layer A → Prop
  | .empty => True
  | .leaf _ a => P a
  | .fork _ a l r => P a ∧ AllL P l ∧ AllL P r

theorem attach_all (P : A → Prop) (a : A) (t : TripleFront.Tree) (h : P a) :
    AllL P (attach a t) := by induction t <;> simp_all [AllL,attach]

theorem update_all (P : A → Prop) (upd : A → K → A) (t : Layer A) (k : Int×K)
    (h : AllL P t) (ok : ∀ s, P s → P (upd s k.2)) : AllL P (updateL upd t k) := by
  induction t with
  | empty => trivial
  | leaf y s => exact ok s h
  | fork p s l r ihl ihr =>
    obtain ⟨hs,hl,hr⟩ := h
    by_cases e : k.1<p
    · rw [updateL,if_pos e]; exact ⟨ok s hs,ihl hl,hr⟩
    · rw [updateL,if_neg e]; exact ⟨ok s hs,hl,ihr hr⟩

def Bounded : (k : Nat) → Index k → Nat → Prop
  | 0,_,_ => True
  | k+1,t,H => heightL t≤H ∧ AllL (fun s=>Bounded k s H) t

theorem log_mono (m n : Nat) (h : m≤n) : m.log2≤n.log2 := by
  by_cases hm : m=0
  · simp [hm]
  · have hn : n≠0 := by omega
    exact (Nat.le_log2 hn).mpr (Nat.le_trans (Nat.log2_self_le hm) h)

theorem empty_bound (k : Nat) (a : Axes k) (n : Nat)
    (hs : axesSorted k a) (hl : axesLengthLE k a n) :
    Bounded k (emptyIndex k a) (n.log2+2) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    obtain ⟨s,st⟩ := hs
    obtain ⟨l,lt⟩ := hl
    have h := (buildInitial_spec a.1 s).2.2.2
    refine ⟨?_,attach_all _ _ _ (ih a.2 st lt)⟩
    rw [emptyIndex,attach_height]
    have b := log_mono a.1.length n l
    omega

theorem update_bound (k : Nat) (t : Index k) (p : Key k) (H : Nat)
    (h : Bounded k t H) : Bounded k (updateN k t p) H := by
  induction k with
  | zero => trivial
  | succ k ih =>
    exact ⟨by simpa [updateN,NestedLayer114.update_height] using h.1,
      update_all _ _ _ _ h.2 (fun s hs => ih s p.2 hs)⟩

-- Meter actual outer branch comparisons, node visits, and root-summary
-- lookup; a combined unit count conservatively charges these primitives.
def rootMeter (meter : A → K → Nat) : Layer A → K → Nat
  | .empty,_ => 1
  | .leaf _ s,q | .fork _ s _ _,q => 1+meter s q

def queryMeterL (meter : A → K → Nat) : Layer A → Int → K → Nat
  | .empty,_,_ => 1
  | .leaf v s,q,z => 2+if q≤v then meter s z else 0
  | .fork p _ l r,q,z =>
    if q<p then 3+queryMeterL meter l q z+rootMeter meter r z
    else 2+queryMeterL meter r q z

def updateMeterL (meter : A → K → Nat) : Layer A → Int×K → Nat
  | .empty,_ => 1
  | .leaf _ s,k => 2+meter s k.2
  | .fork p s l r,k =>
    3+meter s k.2+(if k.1<p then updateMeterL meter l k else updateMeterL meter r k)

theorem root_meter_bound (meter : A → K → Nat) (R : Nat) (t : Layer A) (q : K)
    (h : AllL (fun s=>∀ z,meter s z≤R) t) : rootMeter meter t q≤R+1 := by
  cases t with
  | empty => simp [rootMeter]
  | leaf v a => have e := h q; simp [rootMeter]; omega
  | fork p a l r => have e := h.1 q; simp [rootMeter]; omega

theorem query_layer_meter_bound (meter : A → K → Nat) (R : Nat) (t : Layer A)
    (q : Int) (z : K) (h : AllL (fun s=>∀ b,meter s b≤R) t) :
    queryMeterL meter t q z ≤ heightL t*(R+4)+1 := by
  induction t with
  | empty => simp [queryMeterL,heightL]
  | leaf v a =>
    have e := h z
    by_cases eq : q≤v <;> simp [queryMeterL,heightL,eq] <;> omega
  | fork p a l r ihl ihr =>
    obtain ⟨ha,hl,hr⟩ := h
    have cl := ihl hl
    have cr := ihr hr
    have cm := root_meter_bound meter R r z hr
    have ml := Nat.mul_le_mul_right (R+4) (Nat.le_max_left (heightL l) (heightL r))
    have mr := Nat.mul_le_mul_right (R+4) (Nat.le_max_right (heightL l) (heightL r))
    by_cases e : q<p <;> simp [queryMeterL,heightL,e,Nat.add_mul] <;> omega

theorem update_layer_meter_bound (meter : A → K → Nat) (R : Nat) (t : Layer A)
    (k : Int×K) (h : AllL (fun s=>∀ b,meter s b≤R) t) :
    updateMeterL meter t k ≤ heightL t*(R+4)+1 := by
  induction t with
  | empty => simp [updateMeterL,heightL]
  | leaf v a => have e := h k.2; simp [updateMeterL,heightL]; omega
  | fork p a l r ihl ihr =>
    obtain ⟨ha,hl,hr⟩ := h
    have cl := ihl hl
    have cr := ihr hr
    have e0 := ha k.2
    have ml := Nat.mul_le_mul_right (R+4) (Nat.le_max_left (heightL l) (heightL r))
    have mr := Nat.mul_le_mul_right (R+4) (Nat.le_max_right (heightL l) (heightL r))
    by_cases e : k.1<p <;> simp [updateMeterL,heightL,e,Nat.add_mul] <;> omega

theorem all_imp (P Q : A → Prop) (t : Layer A) (h : AllL P t) (imp : ∀ a, P a → Q a) :
    AllL Q t := by
  induction t with
  | empty => trivial
  | leaf v a => exact imp a h
  | fork p a l r ihl ihr => exact ⟨imp a h.1,ihl h.2.1,ihr h.2.2⟩

def queryMeter : (k : Nat) → Index k → Key k → Nat
  | 0,_,_ => 1
  | k+1,t,p => queryMeterL (queryMeter k) t p.1 p.2

def updateMeter : (k : Nat) → Index k → Key k → Nat
  | 0,_,_ => 1
  | k+1,t,p => updateMeterL (updateMeter k) t p

def R (k H : Nat) : Nat :=
  match k with
  | 0 => 1
  | k+1 => (H+1)*(R k H+4)

theorem query_meter_bound (k : Nat) (t : Index k) (p : Key k) (H : Nat) (h : Bounded k t H) :
    queryMeter k t p ≤ R k H := by
  induction k with
  | zero => simp [queryMeter,R]
  | succ k ih =>
    have a := all_imp (fun s=>Bounded k s H) (fun s=>∀ z,queryMeter k s z≤R k H) t h.2
      (fun s hs z=>ih s z hs)
    have b := query_layer_meter_bound (queryMeter k) (R k H) t p.1 p.2 a
    have c := Nat.mul_le_mul_right (R k H+4) h.1
    simp only [queryMeter,R,Nat.add_mul]; omega

theorem update_meter_bound (k : Nat) (t : Index k) (p : Key k) (H : Nat) (h : Bounded k t H) :
    updateMeter k t p ≤ R k H := by
  induction k with
  | zero => simp [updateMeter,R]
  | succ k ih =>
    have a := all_imp (fun s=>Bounded k s H) (fun s=>∀ z,updateMeter k s z≤R k H) t h.2
      (fun s hs z=>ih s z hs)
    have b := update_layer_meter_bound (updateMeter k) (R k H) t p a
    have c := Nat.mul_le_mul_right (R k H+4) h.1
    simp only [updateMeter,R,Nat.add_mul]; omega

theorem power_budget (k H : Nat) : R k H≤(1+4*k)*(H+1)^k := by
  induction k with
  | zero => simp [R]
  | succ k ih =>
    have hp := Nat.one_le_pow k (H+1) (by omega)
    have h4 : 4≤4*(H+1)^k := by
      have z := Nat.mul_le_mul_left 4 hp; simpa using z
    have hs : R k H+4≤(1+4*(k+1))*(H+1)^k := by
      simp only [Nat.mul_add,Nat.mul_one,Nat.add_mul] at *; omega
    calc
      R (k+1) H = (H+1)*(R k H+4) := rfl
      _ ≤ (H+1)*((1+4*(k+1))*(H+1)^k) := Nat.mul_le_mul_left _ hs
      _ = (1+4*(k+1))*(H+1)^(k+1) := by
        rw [Nat.pow_succ]; ac_rfl

def sweepMeter (k : Nat) (t : Index k) : List (Key (k+1)) → Nat
  | [] => 0
  | p::ps =>
    1+queryMeter k t p.2+updateMeter k t p.2+sweepMeter k (updateN k t p.2) ps

theorem sweep_cost_bound (k : Nat) (t : Index k) (ps : List (Key (k+1))) (H : Nat)
    (h : Bounded k t H) :
    sweepMeter k t ps ≤ ps.length*(1+2*R k H) := by
  induction ps generalizing t with
  | nil => simp [sweepMeter]
  | cons p ps ih =>
    have q := query_meter_bound k t p.2 H h
    have u := update_meter_bound k t p.2 H h
    have e := ih (updateN k t p.2) (update_bound k t p.2 H h)
    simp [sweepMeter,Nat.add_mul]; omega
end NestedCost114
