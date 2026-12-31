import FailureA
import LearnedA
import ResourceA

namespace ClosureA
open DynamicA LearnedA

-- Finish the conditional proof with a non-vacuous environment. Both providers are
-- allowed on all legal windows. This proof covers any advice, including adversarial advice.
theorem liveState {s : Cursor} (h : Reach newJob both (beginAt newJob 1) s) :
    newJob.first ≤ s.pos ∧ s.limit = newJob.ceiling ∧ s.blocked = [] := by
  induction h with
  | root => exact ⟨Nat.le_refl _,rfl,rfl⟩
  | @extend t r _ law _ _ got _ ok ih =>
    have step := advances law ok
    have er : (⟨r.echo,readPages r.echo⟩ : Answer) = r := Option.some.inj got
    have body : r.body = .pages (List.range' r.echo.start r.echo.count) :=
      congrArg Answer.body er.symm
    simp only [accept,body] at step ⊢
    exact ⟨Nat.le_trans ih.1 step.2.1,ih.2⟩

theorem live : Service newJob both (beginAt newJob 1) := by
  constructor
  · intro s reach lt
    obtain ⟨lo,lim,bl⟩ := liveState reach
    refine ⟨cap newJob 1 8 1,List.mem_cons_self,?_⟩
    simp [both,serve,cap,bl,fits,lim,newJob] at *
    omega
  · intro s _ _ c m h
    have f : allowed (both.view s.past) c = true := by
      simp only [fits,decide_eq_true_eq] at h
      exact decide_eq_true ⟨m,h.1⟩
    exact ⟨f,⟨bind newJob s c,readPages (bind newJob s c)⟩,rfl,f,rfl,decide_eq_true rfl⟩

theorem uniform (adv : Advice) :
    (read both adv).finish = .complete ∧
    (read both adv).pieces = List.range' newJob.first (newJob.stop - newJob.first) := by
  have h := progress newJob both adv live 6 _ .root (by decide) (by decide)
  exact ⟨h,coverage _ _ _ _ _ h⟩

-- Train on a second finite archival path with a legitimate failed first request.
-- The learned key changes after failure. Alternative providers still compete.
def seedView (xs : Past) : View :=
  if xs.isEmpty then ⟨[cap oldJob 4 1 4],[4]⟩ else ⟨[cap oldJob 8 2 4],[8]⟩

def archiveFail := serve seedView fun u => if u.cap.tool = 4 then .retry 2 else readPages u
def seed2 : Sample :=
  ⟨oldJob,archiveFail,plain,1,5,run oldJob archiveFail plain 5 (beginAt oldJob 1)⟩
def bank := train [seed,seed2]
def adapted := advisor bank

def rivalsView (xs : Past) : View :=
  if xs.isEmpty then ⟨[cap newJob 4 9 5],[4]⟩
  else ⟨[cap newJob 1 10 1,cap newJob 8 (10+xs.length) 4],[1,8]⟩

def rivals := serve rivalsView fun u => if u.cap.tool = 4 then .retry 2 else readPages u
def trainingCalls := seed.trail.calls + seed2.trail.calls

theorem learnedReplan :
    good seed = true ∧ good seed2 = true ∧
    bank.depth = 1 ∧ bank.rows = [([false],4),([true],8)] ∧
    (read rivals learned).calls = 6 ∧ (read rivals plain).calls = 6 ∧
    issued (read rivals adapted) = [(4,9,7,5),(8,11,7,2),(8,12,9,2),(8,13,11,1)] ∧
    (read rivals adapted).calls = 4 ∧ (read rivals adapted).finish = .complete ∧
    (read rivals plain).finish = .complete ∧
    (read rivals plain).pieces = (read rivals adapted).pieces ∧
    trainingCalls = 5 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Forward calls, including both acquisition runs, for repeated independent copies
-- of the frozen comparison. All audits read the retained record without a new dispatch.
theorem callThreshold (n : Nat) :
    trainingCalls + n * (read rivals adapted).calls < n * (read rivals plain).calls ↔
    3 ≤ n := by
  change 5 + n * 4 < n * 6 ↔ 3 ≤ n
  omega

-- The comparison here has no prior judgement of success. The only inputs are the
-- selected history, current catalogue and receipts, target interval and budgets.
theorem operationalWitness :
    let z := read rivals adapted
    let y := read rivals plain
    audit newJob rivals adapted 6 (beginAt newJob 1) z = true ∧
    audit newJob rivals plain 6 (beginAt newJob 1) y = true ∧
    z.finish = .complete ∧ y.finish = .complete ∧
    z.pieces = List.range' newJob.first (newJob.stop - newJob.first) ∧
    y.pieces = z.pieces ∧ trainingCalls + 3*z.calls < 3*y.calls := by
  have done : (read rivals adapted).finish = .complete := rfl
  exact ⟨rfl,rfl,done,rfl,coverage _ _ _ _ _ done,rfl,(callThreshold 3).mpr (Nat.le_refl _)⟩

-- Verify all six sessions, including holds and faults, independently of artifact release.
def receipt (p : ResourceA.Prepared) (z : ResourceA.Session) :=
  FailureA.review p z.environment z.fuel
    (ResourceA.sys.initTaskStateOf ResourceA.inp) [] (ResourceA.transact p z).1

def verdicts (p : ResourceA.Prepared) := ResourceA.suite.map (receipt p)

def expected : List (Option FailureA.Stop) :=
  [some .goal,some .commit,some .lost,some .envelope,some .uncovered,some .exhausted]

theorem allOutcomes :
    verdicts ResourceA.candidate = expected ∧ verdicts ResourceA.baselinePolicy = expected :=
  ⟨rfl,rfl⟩

theorem budgetAudit (z : ResourceA.Session) (j : RunA.Journal) :
    (FailureA.review ResourceA.candidate z.environment z.fuel
      (ResourceA.sys.initTaskStateOf ResourceA.inp) [] j).isSome = true ↔
    (ResourceA.transact ResourceA.candidate z).1 = j :=
  FailureA.reviewTask z.environment (sys := ResourceA.sys) (inp := ResourceA.inp)
    (d := ResourceA.fromArchive) ResourceA.sameObjective.1 z.fuel j

theorem compared :
    verdicts ResourceA.candidate = verdicts ResourceA.baselinePolicy ∧
    (∃ art, ResourceA.output ResourceA.empty ResourceA.later = some art ∧
      ResourceA.output ResourceA.fromArchive ResourceA.later = some art ∧
      ResourceA.sys.domainStatutoryCheck19 ResourceA.inp art = true) ∧
    (∃ seedCost hot cold, ResourceA.work (ResourceA.logOf ResourceA.empty ResourceA.history) =
       some seedCost ∧ ResourceA.total ResourceA.candidate ResourceA.suite = some hot ∧
       ResourceA.total ResourceA.baselinePolicy ResourceA.suite = some cold ∧
       seedCost + hot < cold) ∧
    ResourceA.firstBuild.calls + ((ResourceA.measured ResourceA.candidate).map
      ResourceA.Report.calls).sum >
        ((ResourceA.measured ResourceA.baselinePolicy).map ResourceA.Report.calls).sum := by
  obtain ⟨art,save,_,_,more⟩ := ResourceA.nonemptySaving
  exact ⟨allOutcomes.1.trans allOutcomes.2.symm,art,save,more⟩

end ClosureA
