# 独立反审　观察的价值上界与实际可选集合

对照 `ValueCeiling`、`StopPrice`、`LiveChoice` 及其导入的 `LawfulTree`、`RiskValue`、`TimedLog`、`FieldGate` 和 `FrozenOrders`。以下七组均为匿名合成例。运行选择器时登记规则表为空，便于单独检验时间、风险、跨世界和授权约束。各算例没有声称外部服务实际履行或真实案件有同样收益。

## 哪些方向成立

1. `unseen` 依赖结构安全。同一个合法计划遇到所有获准且在线的键值都一致的两个世界，不能根据未观察位或组号换命令。`terminalGate` 只能在同一个世界上剥离提问开销。`gross` 的归纳同时划分计分组与所有组展开的资格清单，在资格侧的同类世界必须共用一个可行命令。计分重复行按重数进入总额。
2. `anyDepth` 用某一非空组的均值压住全组最差均值，仅扣首问费用。额外问题、风险和实际日程仍会降低可行值。不同组求界时可以各自乐观，`stop=true` 只排除严格更好的提问策略。`keepStop` 另需零问原最优资格。`retain` 另需零问实际可选集合中的赢家。后两项都没有排除并列。
3. `exactChoice` 在同一冻结任务、同一给定时刻序列及深度内，对 `Allowed` 和 `ready` 取交集再择优。`legacy` 需至少一名原赢家通过 `ready`，否则直接过滤原赢家可能产生假空集。`depth` 的比较要保留这些相同条件。预算时间统一受绝对截止与实际帧节奏约束，收入公式扣路由收费和提问费用，不会另按等待时间扣收入。`noPlan` 的量词只及给定输入下的计划类。

## 七个攻击点及计算结果

1. 只取当前组会把上界从 4 抬到 10。两个世界的授权观察相同，动作 0 在另一组不可行。完整资格清单只剩动作 2。**还须留意 `high` 的初值**。空尾直接返回 `f base`，即使资格清单非空也参与最大值。用动作 0 作初值会再次得到 10。进一步将未列入授权表的编号 42 定为 100，`stop` 从真变假，合法赢家仍只有 2。此松弛不破坏上界方向，却可能令停止证书失效，且读取登记域外值。若要把叶值解释为资格内最大值，应另保初值来自所有世界均过门的登记终止命令。此要求并未写进 `gross`。
2. 两组都允许所有编号，收益偏好却相反。两组各自的问后乐观均值都是 9，任何可见键都不能区分两组。两个偏科动作的最差均值均为 0，深度 1 唯一赢家仍是收益 4 的动作 2。组别不能作为免费的可观察输入。
3. 时点表固定为 1、2，起点为 0。时间预算 1 时，名义赢家 `informed` 无法在答后提交，重新择优得到 2。预算改为 2 才选 `informed`。风险限额改为 0 后，该计划 `ready` 仍真，组风险 1 使其落选，替代方案收益 6。三个任务的目录校验都可通过。目录没有封存时间预算和风险上限。
4. 真分支的路线再耗一拍时，名义收入仍为 9，但在时点 2 提交的真分支无法按时完成。保留假分支的动作 0，真分支改为 2，才是赢家。时点改成 1、3 只剩直接终止，单时点 3 时连终止都超时。不能把放宽搜索深度误用到改动时刻表的比较上。
5. 直接终止 0 在真世界不合格，但名义收益 10，`ready` 和 `stop` 都为真。完整组仍选 `informed`。若漏掉真世界，就会选 0。目录保持一致也不能认证样本覆盖或把 `stop` 变为现任计划的合格证。
6. 获准在线的键 0 缺少写入许可。名义问后上界为 9，实际可交付的赢家只有 2。观察键准入、帧写入和方案准入各自承担不同条件。
7. 首问收费等于 6 时，`stop` 通过，直接终止和提问同得 4。同一目录下，把唯一组改为空，`ready` 甚至可在空日程上空真，最终选择器仍拒绝全部计划。不能把空组解释成零风险通过。

## 复核

本次读取的源文件 SHA-256 如下。

* `ValueCeiling.lean`　`71b6ead7f01f75fd578e7894fc3feae2d46c6ec5704400b06a92f78c44ecaaa7`
* `StopPrice.lean`　`f46560f7cd8635cd7f06aa152c5e005eacae42edc381e63d386af38e15d0fbef`
* `LiveChoice.lean`　`6394d61f55828fc85765e3ad1bea4ff80587143331edb492148ccdf40cb41b91`

在相同导入路径下，提取唯一 Lean 块正文含末尾换行，交 Lean 4.30.0 `lean -j2 --stdin` 独立回放，退出码 0，无诊断。

```lean
import LiveChoice
open ValueCeiling StopPrice RiskValue LawfulTree LiveChoice ObserveValue
open SeriesWatch FrozenOrders FieldGate

example :
    let c := {hidden with first := [fun _ => false], others := [[fun k => k == 1]]}
    let x := {c with route := fun i w =>
      if i = 42 then {c.route i w with lo := 100, hi := 100} else c.route i w}
    eligible c c.first = [0,2] ∧ eligible c (rows c) = [2] ∧
    splitMax c 2 (keys c.terms) c.first c.first = 10 ∧
    ceiling c 2 c.first = 4 ∧ ceiling c 0 c.first = 10 ∧
    ceiling x 42 x.first = 100 ∧ stop x 2 (.finish 2) = true ∧
    stop x 42 (.finish 2) = false ∧ offer x 1 = [.finish 2] := by
  decide +kernel

example :
    let c := {hidden with
      first := [fun _ => false]
      others := [[fun k => k == 1]]
      facts := fun _ => []
      damage := fun _ _ => 0
      route := fun i w =>
        let v := if i = 2 then 4 else if (i == 1) = w 1 then 10 else 0
        {hidden.route i w with lo := v, hi := v}}
    (groups c).map (upper c 2 0) = [9,9] ∧
    stop c 2 (.finish 2) = false ∧
    worst c (.finish 0) = 0 ∧ worst c (.finish 1) = 0 ∧
    offer c 1 = [.finish 2] := by
  decide +kernel

example :
    let d : Domain := ⟨[],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => none,fun _ => none,0⟩
    let a : Permit := ⟨9,[0,9],3⟩
    let v : Stamp := ⟨1,2,3,4⟩
    let m := freeze v exampleCase a
    let j := fun c => (⟨c,d,s,a,m,v⟩ : Job)
    let c := {exampleCase with time := 2}
    let t := {c with limit := 0}
    let ts := [1,2]
    offer exampleCase 1 = [informed] ∧
    ready (j exampleCase) ts informed = false ∧
    selectAll (j exampleCase) ts 1 = [.finish 2] ∧
    pinned m v c a = true ∧ selectAll (j c) ts 1 = [informed] ∧
    pinned m v t a = true ∧ ready (j t) ts informed = true ∧
    risk t informed t.first = 1 ∧ selectAll (j t) ts 1 = [.ask 0 (.finish 2) (.finish 0)] ∧
    worst t (.ask 0 (.finish 2) (.finish 0)) = 6 := by
  decide +kernel

example :
    let d : Domain := ⟨[],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => none,fun _ => none,0⟩
    let a : Permit := ⟨9,[0,9],3⟩
    let v : Stamp := ⟨1,2,3,4⟩
    let c := {exampleCase with time := 2, route := fun i w =>
      {exampleCase.route i w with delay := if i = 1 then 1 else 0}}
    let j : Job := ⟨c,d,s,a,freeze v c a,v⟩
    let test := fun w => TimedLog.test d s c a [1,2] w (LawfulTree.run w informed)
    offer c 1 = [informed] ∧
    test (fun _ => false) = true ∧ test (fun _ => true) = false ∧
    worst c informed = 9 ∧ selectAll j [1,2] 1 = [.ask 0 (.finish 2) (.finish 0)] ∧
    selectAll j [1,3] 1 = [.finish 2] ∧ selectAll j [3] 1 = [] := by
  decide +kernel

example :
    let d : Domain := ⟨[],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => none,fun _ => none,0⟩
    let a : Permit := ⟨9,[0,9],2⟩
    let v : Stamp := ⟨1,2,3,4⟩
    let c := {exampleCase with time := 2}
    let t := {c with first := [fun _ => false]}
    let j := fun b => (⟨b,d,s,a,freeze v c a,v⟩ : Job)
    let p := Plan.finish 0
    ready (j c) [1,2] p = true ∧ worst c p = 10 ∧ stop c 2 p = true ∧
    gate c p (fun _ => true) = false ∧ selectAll (j c) [1,2] 1 = [informed] ∧
    selectAll (j t) [1,2] 1 = [p] ∧ gate t p (fun _ => true) = false := by
  decide +kernel

example :
    let d : Domain := ⟨[],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => none,fun _ => none,0⟩
    let a : Permit := ⟨9,[9],2⟩
    let v : Stamp := ⟨1,2,3,4⟩
    let c := {exampleCase with time := 2}
    let j : Job := ⟨c,d,s,a,freeze v c a,v⟩
    keys c.terms = [0] ∧ upper c 2 0 c.first = 9 ∧ offer c 1 = [informed] ∧
    ready j [1,2] informed = false ∧ selectAll j [1,2] 1 = [.finish 2] := by
  decide +kernel

example :
    let d : Domain := ⟨[],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => none,fun _ => none,0⟩
    let a : Permit := ⟨9,[0,9],2⟩
    let v : Stamp := ⟨1,2,3,4⟩
    let c := {exampleCase with
      terms := {exampleCase.terms with fee := fun _ => 6}
      time := 2
      budget := 6}
    let j := fun b => (⟨b,d,s,a,freeze v c a,v⟩ : Job)
    let e := {c with first := []}
    stop c 2 (.finish 2) = true ∧ selectAll (j c) [1,2] 1 = [.finish 2,informed] ∧
    ready (j e) [] informed = true ∧ selectAll (j e) [1,2] 1 = [] := by
  decide +kernel
```
