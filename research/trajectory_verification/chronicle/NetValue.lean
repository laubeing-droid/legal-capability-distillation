import SeriesChoice

namespace NetValue
open PulseRun PulseCost SeriesChoice LawfulTree RiskValue
open Inquiry15 (total)
open Frontier17 (World)

def overhead (t : Trial) (w : World) (p : Plan) :=
  let h := t.task
  let r := attempt h w p
  PathCharge.overhead (inside h r (run w p).1) + extra h r + auditFee t r

def penalty (t : Trial) (p : Plan) (ws : List World) :=
  total ws (fun w => (overhead t w p : Rat)) * (ws.length : Rat)⁻¹

theorem one (t : Trial) (p : Plan) (w : World) (ok : row t w (attempt t.task w p) = true) :
    let c := t.task.job.c
    let a := run w p
    price t w (attempt t.task w p) =
      Choice20.charge (c.route a.1 w) + bill c.terms.fee a.2 + overhead t w p ∧
    revenue t w p = income c a.1 w - (bill c.terms.fee a.2 : Rat) - (overhead t w p : Rat) := by
  obtain ⟨e,log,_⟩ := SeriesChoice.replay t p w ok
  let r := attempt t.task w p
  have fee : price t w r =
      Choice20.charge (t.task.job.c.route (run w p).1 w) +
      bill t.task.job.c.terms.fee (run w p).2 + overhead t w p := by
    simp only [price,cost,r,e,PathCharge.parts,log,overhead,Nat.add_assoc]
  refine ⟨fee,?_⟩
  unfold r at fee
  simp only [revenue,e,fee,income]
  simp only [Rat.natCast_add]
  grind

private theorem split (ws : List World) (f g k u : World → Rat)
    (h : ∀ w ∈ ws, f w = g w - k w - u w) :
    total ws f = total ws g - total ws k - total ws u := by
  induction ws with
  | nil => simp [total]; decide +kernel
  | cons w ws ih =>
    have a := h w List.mem_cons_self
    have b := ih (fun y m => h y (List.mem_cons_of_mem _ m))
    simp only [total,a,b]
    grind

theorem group (t : Trial) (p : Plan) (ws : List World)
    (h : ∀ w ∈ ws, row t w (attempt t.task w p) = true) :
    mean t p ws = score t.task.job.c p ws - penalty t p ws := by
  rw [mean,accounting,penalty]
  have e := split ws (fun w => revenue t w p) (fun w => income t.task.job.c (run w p).1 w)
    (fun w => (bill t.task.job.c.terms.fee (run w p).2 : Rat)) (fun w => (overhead t w p : Rat))
    (fun w m => (one t p w (h w m)).2)
  rw [e]
  grind

private theorem nonneg (t : Trial) (p : Plan) (ws : List World) :
    0 ≤ total ws (fun w => (overhead t w p : Rat)) := by
  induction ws with
  | nil => exact Rat.le_refl
  | cons w ws ih =>
    rw [total]
    have a : (0 : Rat) ≤ (overhead t w p : Rat) := Rat.natCast_nonneg
    grind

-- Taking minima independently need not select the same group. Use
-- bounds on EVERY group surcharge, not one preferred group's price.
theorem bounds (t : Trial) (n : Nat) (p : Plan) (h : Fit t n p)
    (l u : Rat) (cuts : ∀ ws ∈ groups t.task.job.c,
      l ≤ penalty t p ws ∧ penalty t p ws ≤ u) :
    worst t.task.job.c p - u ≤ value t p ∧
    value t p ≤ worst t.task.job.c p - l := by
  have a := h.2
  simp only [audit,Bool.and_eq_true,List.all_eq_true] at a
  obtain ⟨old,ws,m,z⟩ := floorSpec (score t.task.job.c p) t.task.job.c.first t.task.job.c.others
  obtain ⟨new,vs,b,y⟩ := floorSpec (mean t p) t.task.job.c.first t.task.job.c.others
  unfold value worst
  constructor
  · rw [y,group _ _ _ (a.2 vs b)]
    have := (cuts _ b).2
    have r := old vs b
    grind
  · rw [z]
    have r := new ws m
    rw [group _ _ _ (a.2 ws m)] at r
    have := (cuts _ m).1
    grind

theorem ceiling (t : Trial) (n : Nat) (p : Plan) (h : Fit t n p) :
    value t p ≤ worst t.task.job.c p := by
  have a := h.2
  simp only [audit,Bool.and_eq_true,List.all_eq_true] at a
  obtain ⟨_,ws,m,z⟩ := floorSpec (score t.task.job.c p) t.task.job.c.first t.task.job.c.others
  have r := (floorSpec (mean t p) t.task.job.c.first t.task.job.c.others).1 ws m
  have positive := Rat.inv_pos.mpr (Rat.natCast_pos.mpr (List.length_pos_iff.mpr (h.1.2 ws m).1))
  have lo : 0 ≤ penalty t p ws :=
    Rat.mul_nonneg (nonneg t p ws) (Rat.le_of_lt positive)
  rw [group _ _ _ (a.2 ws m)] at r
  unfold worst value
  rw [z]
  grind

end NetValue
