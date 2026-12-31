# 联合入口独立反审

逐件核对的 Lean 源码 SHA256 如下。

| 模块 | 摘要 |
| --- | --- |
| ActualDepth | fbc8a6abbcb1992078e08576831d56545f9cb538241f0db6af82b603ede0bb69 |
| JointScope | 3b94a6159b1e020d9885cef62c569cca53330729cabb53b8f1560f90fea63014 |
| TimedLog | f304d3f48534b138946c323b98ed68273fc0fd698891a125fe20c76ade32def0 |

## 检验结果

1. **深度与收益。** reached 要求同一工作、同一时序、浅层已有可交付最优项，且深层可交付项严格提高最坏组分数。若所有登记世界都没有多问，则以合法终点截短后保留这些世界的整条问答记录、动作、得分和核验结果，违反浅层最优性。此证明没有把未到达分支当作实际收益。反向命题失败。第一例用同一 [1,3,4]，在真实列入的全真行上确实多问一次，重复读取相同键，路径仍可交付，但分数从 9 降为 17/2。两计划的组均值差来自全真行多付一次询问费用。
2. **逐项延时与观测。** 第二例中两组时刻均能解码，末时刻 4 满足总下界，时钟事件也一致。时刻 1 首答后门槛更新为 2，第二次询问还需 1 单位，故时刻 2 太早。只有改成 3 才通过。submitted 给出必要的总时间约束，不能拿它替代 schedule 的逐项校验。ClockClaim 只比较同一标签序列按两个等长时刻表驱动的监视结果，未使另一时刻表自动符合业务时限。
3. **时刻表长度。** stamp 在任一侧耗尽时截断。测试拒绝缺少请求时刻的 [1,3]，接受 [1,3,4,99,0]，其中仅取前三项。以此为按分支取用的备用时刻表可成立。若声称已经逐项认证整份原始到件记录，还需要独立的长度及事件来源核对。online 的拼接前提也要求前段等长。
4. **域外与联合结论。** 第三例在短行上截断前后相同，长行命令和问答均改变。unchanged 只适用于所给行实走长度不超过限额，preserve 还要所有声明组的所有行重放一致。joint 的域外延伸仅承诺给出相同已读答复的世界仍重放该命令与问答。合法性、得分、路径执行及审计在登记组内核验。共同使用已选计划、同一任务和同一行终局，未发现将不同运行拼为一次通过。实际时间来源、候选之外的日志真实性、外部执行及成本实测仍需单列证据。

## 独立重放

仅用公开模型构件作数学例。模块及其依赖就绪后，下面的命令以本文路径为第一参数。Lean 4.30.0 经标准输入核验三个匿名例，退出码 0，无诊断。

    sed -n '/^```lean$/,/^```$/{/^```/d;p;}' "$1" | lean -j2 --stdin

```lean
import JointScope
open SeriesWatch LiveChoice ObserveValue

example :
    let c := {exampleCase with time := 5, budget := 2}
    let d : Domain := ⟨[0],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => none,fun _ => none,0⟩
    let a : FieldGate.Permit := ⟨9,[0,9],4⟩
    let v : FrozenOrders.Stamp := ⟨7,5,3,1⟩
    let j : Job := ⟨c,d,s,a,FrozenOrders.freeze v c a,v⟩
    let times := [1,3,4]
    let q : LawfulTree.Plan := .ask 0 (.ask 0 (.finish 1) (.finish 1)) (.finish 0)
    let w : Frontier17.World := fun _ => true
    let u : Frontier17.World := fun _ => false
    informed ∈ selectAll j times 1 ∧
    q ∈ candidates j times 2 ∧
    (LawfulTree.run w q).2 = [(0,true),(0,true)] ∧
    (LawfulTree.run u q).2 = [(0,false)] ∧
    RiskValue.worst c q = 17 / 2 ∧ RiskValue.worst c informed = 9 := by
  dsimp only
  refine ⟨?_,?_,rfl,rfl,?_⟩
  · decide +kernel
  · simp only [LiveChoice.candidates,RiskValue.pool,List.mem_filter,LawfulTree.generates,LawfulTree.Safe]
    refine ⟨⟨?_,?_⟩,?_⟩ <;> decide +kernel
  · decide +kernel

example :
    let c := {exampleCase with time := 5, budget := 2}
    let d : Domain := ⟨[0],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => none,fun _ => none,0⟩
    let a : FieldGate.Permit := ⟨9,[0,9],4⟩
    let w : Frontier17.World := fun _ => true
    let q : LawfulTree.Plan := .ask 0 (.ask 0 (.finish 1) (.finish 1)) (.finish 0)
    let r := LawfulTree.run w q
    let testAt := fun ts => TimedLog.test d s c a ts w r
    let build := fun ts => TimedLog.frames c a ts r
    let decoded := fun ts => (build ts).mapM (FieldGate.decode c a)
    let ls := PolicyDiary.labels c r
    LawfulTree.bill c.terms.delay r.2 + r.2.length = 4 ∧
    decoded [1,2,4] = some ls ∧ decoded [1,3,4] = some ls ∧
    ClockCells.fits d s s.floor (JointScope.paired a [1,2,4] [1,3,4] ls) = true ∧
    testAt [1,2,4] = false ∧ testAt [1,3,4] = true ∧
    testAt [1,3,4,99,0] = true ∧ (build [1,3,4,99,0]).length = 3 ∧
    testAt [1,3] = false ∧ (build [1,3]).length = 2 := by
  decide +kernel

example :
    let p : LawfulTree.Plan := .ask 0 (.ask 1 (.finish 1) (.finish 2)) (.finish 0)
    let q := ActualDepth.trim 2 1 p
    let w : Frontier17.World := fun _ => false
    let u : Frontier17.World := fun _ => true
    LawfulTree.run w p = LawfulTree.run w q ∧
    LawfulTree.run u p = (1,[(0,true),(1,true)]) ∧
    LawfulTree.run u q = (2,[(0,true)]) := by
  decide +kernel
```
