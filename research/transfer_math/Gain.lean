import Flow

namespace Gain
open Flow SystemProof Program LegalAnonymizer.Spec.DistillationBound
variable {X Z I O K : Type} [DecidableEq I]

/-- A strict retry is impossible for two inputs both in the current box.
    The old observation must have fallen outside it. -/
theorem stale (r : Instance I) (g : gate r 1) : ¬ inside r r.old := by
  intro old
  have bound : difference r r.focus ≤ radius r false r.focus :=
    enclose false r.ops _ _ r.width old r.focus
  have fresh : inside r r.proposed := g.2.2.1.2.1
  have nonneg : 0 ≤ radius r true r.focus :=
    Int.le_trans (iabs_nonneg _) (enclose true r.ops _ _ r.width fresh r.focus)
  have strict : upper r + r.price < lower r := g.2.2.2.1
  unfold upper lower at strict
  omega

/-- The price used by the existing gate includes the desired charge and
    a two-sided allowance for sensing and extraction. The conclusion is
    uniform over hidden states still compatible with the observed prefix. -/
theorem teacherGain (p : Job X Z I O K) (h : Inputs p) {s : X → Prop}
    (hs : Reach p s) (f : funds p s) (g : gate (net p s) 1) (fee : Nat)
    (escrow : (fee : Int) +
      2 * (p.blur s (net p s).focus + p.fit.error (p.encode s) (net p s).focus)
      ≤ ((net p s).price : Int)) (x : X) (hx : s x) :
    iabs (score p s (net p s).focus - teacher p x (net p s).focus) + fee <
      iabs (read (cached (net p s) (net p s).focus) - teacher p x (net p s).focus) := by
  let r := net p s
  let i := r.focus
  have left := (p.fit.sound i).1 (p.raw x) (p.encode s)
  have right := (p.fit.sound i).1 (p.encode s) (p.raw x)
  rw [(p.fit.cost i).sym] at right
  have delta := h.sensing s hs x hx i
  dsimp only at left right
  have sensor : iabs (teacher p x i - p.fit.teacher (p.encode s) i) ≤ p.blur s i := by
    apply (iabs_le_iff _ _).mpr
    unfold teacher
    omega
  have center : iabs (teacher p x i - read (target r i)) ≤
      p.blur s i + p.fit.error (p.encode s) i :=
    distillation_pointwise_triangle _ _ _ _ _ sensor (Compiler.precision p.fit (p.encode s) i)
  have old : difference r i ≤
      iabs (read (cached r i) - teacher p x i) + iabs (teacher p x i - read (target r i)) :=
    iabs_triangle (read (cached r i)) (teacher p x i) (read (target r i))
  have actual := calibrated p h hs f x hx i
  rw [iabs_sub_comm] at actual
  change iabs (score p s i - teacher p x i) ≤
    p.blur s i + p.fit.error (p.encode s) i + deviation r i at actual
  have pass : gate r 1 := g
  have selected : deviation r i = radius r false i := by
    simp only [deviation,choose,if_pos pass]
  rw [selected] at actual
  have fresh : inside r r.proposed := pass.2.2.1.2.1
  have nonneg : 0 ≤ radius r true i :=
    Int.le_trans (iabs_nonneg _) (enclose true r.ops _ _ r.width fresh i)
  have strict : radius r false i + radius r true i + (r.price : Int) <
      difference r i - radius r true i := pass.2.2.2.1
  change (fee : Int) + 2 * (p.blur s i + p.fit.error (p.encode s) i) ≤ (r.price : Int) at escrow
  change iabs (score p s i - teacher p x i) + fee < iabs (read (cached r i) - teacher p x i)
  omega

end Gain
