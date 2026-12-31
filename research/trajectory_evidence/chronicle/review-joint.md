# 完整前缀续验与联合入口反审

实读 CarryProof.lean（SHA256 c9dc39bf43d1b06a345a0ddbc7aa7fe3b32917f73b051e12a8c6a2fcdf64bc51）、TemporalClosure.lean（9df4a6ed6653c32b22d3b6ea7819233a9b547c48cfaf4e978ac464c55be2fec8），对照 PulseCost.attempt、SeriesChoice.row 及 audit。以下均为公开定义内构造的合成事件。

## 一张过期的票

第一例在时刻 1 铸票，原截止为 1。时刻 3 当前许可已延至 8。用真实一拍前缀从空袋续验和用完整输入从空袋重放都得到 stale。若在续段入口丢弃旧票或把旧票截止改为 8，直接扫描后缀可以到达发单。把同一伪造做在前缀报告里，直接传给 join 也会发单，连单独的 row 都会通过。真实前缀产生的结果则无法通过 row 和 audit。

原因在于 join 对 short 报告按事件还原监视器，但询问分支和持票袋依赖报告中原有的票。它不会单独证明传入报告的铸发过程。resume 明确要求左边就是本次 scan 的结果，两侧使用同一初始袋。它给出拼接等式而非任意袋的合法性。connected 要求登记行、入选计划、从空袋计算的原前缀以及等于完整给定流的拼接。joint 引用的 row 来自 attempt，从固定起点空袋重算。上述攻击不满足这些前提。实际入口不能把来历不明的缓存报告当作独立凭据。

## 终局之后的补录

第二例把时刻 2 的撤权事件放在时刻 3 的发单之后。按给定到达顺序，实际只使用前两帧，该计划确实入选。补录到原时间顺序后，撤权在无新提问的中间拍触发 stale。拼接后缀不能改写已经停止的结果。由此只能证明对给定流的后缀不敏感，不能据此认定发布前相关事件都已送达。迟到补录若要追溯生效，需要从受影响时点之前按新流重新验收。

另把一帧时间为 99、没有任何消息的回执加入 prior。它若作为当前事件会被 EventTrack.clear 拒绝。作为独立历史提供时，只要键没有冲突且容量仍足够，audit 可通过。prior 在本合同中承担已用键的记录及计费，未被当作当前执行链逐帧重放。不能从键无重复推出历史来源可信、完整或早于当前输入。

## 其他外界前提

* 输入流、世界登记、授权、收件顺序和时钟版本均须从可信来源给定。固定函数 feed 可以依赖世界，未证明它的产生过程不预知未来，也未证明实体回执有效。已核的是扫描器按已消费前缀工作。
* 联合定理将外部监视器和内部命令日志按时刻、答复、计划和登记行接合。两者允许分别给出初态与规则域。若业务要求同一实体系统，应另证两边来源和映射一致。统一费用判据依赖规定的计数单位，未证明运行时、硬件成本或外部履约。
* 复用三个接口时须分别保留原选项和登记行、完整前缀来源、时钟与回执记录。未发现明确前提内的反例。

## 复验

模块路径和依赖就绪后，第一参数取本文路径。已用 Lean 4.30.0 经标准输入重放两例，退出码 0，无诊断。

    sed -n '/^```lean$/,/^```$/{/^```/d;p;}' "$1" | lean -j2 --stdin

```lean
import CarryProof

open CurrentRead PulseRun SeriesWatch ObserveValue

example :
    let c := {exampleCase with time := 7, limit := 2, first := [fun _ => true]}
    let d : Domain := ⟨[0],by decide,5,3,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => some ⟨1,8,.leaf ⟨1,[]⟩⟩,fun _ => none,0⟩
    let a : Permit := ⟨7,1,1,[0],[]⟩
    let x : Pulse := ⟨⟨1,[],by simp,.stay⟩,a,[1],true⟩
    let z : Pulse := ⟨⟨3,[],by simp,.stay⟩,{a with last := 8},[1],true⟩
    let gate : FieldGate.Permit := ⟨9,[0,9],8⟩
    let v : FrozenOrders.Stamp := ⟨7,2,1,1⟩
    let j : LiveChoice.Job := ⟨c,d,s,gate,FrozenOrders.freeze v c gate,v⟩
    let task : PulseCost.Task := ⟨j,d,s,fun _ => [x,z],5000⟩
    let t : SeriesChoice.Trial := ⟨task,[]⟩
    let w : Frontier17.World := fun _ => true
    let beginAt := scan d c.terms s informed [] [x]
    let rewriteRows := beginAt.rows.map fun u => (u.1,u.2.map fun q => {q with expiry := 8})
    let forged := {beginAt with rows := rewriteRows}
    let resumeAt := fun r => CarryProof.join d c.terms s informed [] r [z]
    let actual := PulseCost.attempt task w informed
    let later := scan d c.terms (post d s x) (.finish 1)
    beginAt.exit = .short ∧
    (later beginAt.reads [z]).exit = .stale ∧
    (later [] [z]).exit = .issue 1 ∧ (later forged.reads [z]).exit = .issue 1 ∧
    (resumeAt beginAt).exit = .stale ∧ actual.exit = .stale ∧
    (resumeAt forged).exit = .issue 1 ∧
    SeriesChoice.row t w (resumeAt forged) = true ∧
    SeriesChoice.row t w actual = false ∧ SeriesChoice.audit t informed = false := by
  decide +kernel

example :
    let c := {exampleCase with time := 7, limit := 2, first := [fun _ => true]}
    let d : Domain := ⟨[0],by decide,5,3,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => some ⟨1,8,.leaf ⟨1,[]⟩⟩,fun _ => none,0⟩
    let a : Permit := ⟨7,1,8,[0],[]⟩
    let x : Pulse := ⟨⟨1,[],by simp,.stay⟩,a,[],true⟩
    let z : Pulse := ⟨⟨3,[],by simp,.stay⟩,{a with last := 8},[1],true⟩
    let gate : FieldGate.Permit := ⟨9,[0,9],8⟩
    let v : FrozenOrders.Stamp := ⟨7,2,1,1⟩
    let j : LiveChoice.Job := ⟨c,d,s,gate,FrozenOrders.freeze v c gate,v⟩
    let revoke : Pulse := ⟨⟨2,[],by simp,.stay⟩,{a with slots := []},[],false⟩
    let pre := scan d c.terms s informed [] [x]
    let runAt := CarryProof.join d c.terms s informed [] pre
    let raw := scan d c.terms s informed []
    let task : PulseCost.Task := ⟨j,d,s,fun _ => [x,z,revoke],5000⟩
    let t : SeriesChoice.Trial := ⟨task,[]⟩
    let ordered := {t with task := {task with feed := fun _ => [x,revoke,z]}}
    let alleged : Input := ⟨99,[],by simp,.byReceipt ⟨5,3,0,1,2⟩ []⟩
    let changed := {t with prior := [alleged]}
    (runAt [z,revoke]).exit = .issue 1 ∧ (runAt [z,revoke]).rows.length = 2 ∧
    (raw [x,z,revoke]).exit = .issue 1 ∧
    (runAt [revoke,z]).exit = .stale ∧ (raw [x,revoke,z]).exit = .stale ∧
    (CarryProof.join d c.terms s informed [] (raw [x,revoke]) [z]).exit = .stale ∧
    SeriesChoice.audit t informed = true ∧
    SeriesChoice.audit ordered informed = false ∧
    EventTrack.clear d s alleged = false ∧
    SeriesChoice.audit changed informed = true ∧
    informed ∈ SeriesChoice.choose t 1 := by
  dsimp only
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_⟩ <;> decide +kernel
```
