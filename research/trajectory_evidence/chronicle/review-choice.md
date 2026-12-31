# 独立反审　同一计划、分组罚项和外部输入

核读 `SeriesChoice`、`NetValue` 和直接调用的监视、计费与筛选函数。下列两组均为合成反例，不涉实际案件或工具部署。

## 一　不同组不能偷换计划，单组均值不能抵销逐行限额

第一例没有可观察键。两个世界 L、H 只在第 42 位不同，计划只能固定选一个终点。第一组为 [L,L,H]，第二组为 [H]。动作 0 毛收益为 10、12，动作 1 为 8、14。无问费与路线收费。L 在第一拍提交，H 要先经历一次没有行动机会的时点，第二拍才提交。每拍外部账 1、许可与订单材料 3、登记核验 1，内部提交再计 2。总价分别为 7、12。

| 同一计划 | L 净值 | H 净值 | 第一组均值 | 第二组均值 | 最差组 |
|---|---:|---:|---:|---:|---:|
| 终止 0 | 3 | 0 | 2 | 0 | 0 |
| 终止 1 | 1 | 2 | 4/3 | 2 | 4/3 |

* 名义赢家为 0，完整交付选择为 1。只留第一组选 0，单列 L 与 H 分别选 0、1。若允许读取隐藏世界编号再换计划，会得到最差组净值 2。没有授权观察能实现那种逐世界切换。`optimum` 比较同一棵树在全部组中的表现，保留重复行的重数。
* 动作 0 的名义最差分为 32/3。其对应组罚项为 26/3，两者相减得到 2，可实际最差净值是 0。直接减最大罚项 12 得到 -4/3，也不等于 0。`NetValue.group` 先在通过核验的同组内扣款，`bounds` 才将各组罚项上下界转成净值区间。不能对不同组分别取极值再拼成等式。
* 总价限额从 12 减至 11，两个计划都出局。第一组平均成本虽低于 11，H 的费用仍超限。该限额作用于每条实际路径，既不汇总为整批预算，也不能用低价行补贴超限行。

## 二　登记域内全过仍无法证明外部输入取自正确来源

第二例有且只有一次可问键 0 的机会，世界 L、B 中键 0 和键 42 恰好都相等。一个固定外部输入函数从键 0 填入事实 7，另一个函数从键 42 填入相同位置。两者在原有两行的提问、放行与净值均相同，计划本身只读取门控后的槽位 0。选择器无法凭这些行鉴别外部函数的依赖。这里也验证了即使净值为负，给定集合中唯一的合格赢家仍会入选。若允许放弃，须另有合格的停止选项或明确的放行条件。

新增 H 行令键 0 为假、键 42 为真。使用替代来源时，扫描得到提交 1 的提议，交付日记核验成功且费额不超限。实际读出的键 0 为真，与 H 不符，`agrees` 和 `row` 均拒绝。原目录保持不变，加入 H 后替代来源下无可选计划，按键 0 提供输入仍可选。提议、日记与收益函数本身都不能替代完整资格核验。

`replay`、`one` 和 `group` 都要求相应行通过，`bounds` 还要求给定计划合格。结论只覆盖冻结任务与输入表。外部输入必须在比较前独立固定，来源认证、是否夹带隐藏信息、未登记世界是否覆盖及现实输入的取得权限都不能从这些证明中推出。两例没有假定扫描程序可以直接读取隐藏位。

## 复验

* `SeriesChoice.lean` SHA-256　`f8a6d8d211845d7801da4bfd5cd55c1f9f75a1dba619120eb170152d61cb717e`
* `NetValue.lean` SHA-256　`8a6fdc9a5f9f6071ea83679853d2eda11a0f4da27ae8c317d5c18d9ac1a2da33`

提取下方唯一 Lean 代码块正文含末尾换行，在同一导入路径用 Lean 4.30.0 `lean -j2 --stdin` 重放，两例退出 0 且无诊断。

```lean
import NetValue
open SeriesWatch PulseRun PulseCost SeriesChoice NetValue

example :
    let d : Domain := ⟨[],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => none,fun _ => none,0⟩
    let l := fun _ : Nat => false
    let h := fun k : Nat => k == 42
    let c := {ObserveValue.exampleCase with
      terms := ⟨[0,1],[],[],fun _ => 0,fun _ => 0⟩
      facts := fun _ => []
      first := [l,l,h]
      others := [[h]]
      time := 2
      damage := fun _ _ => 0
      route := fun i w =>
        let v := if i = 0 then (if w 42 then 12 else 10) else (if w 42 then 14 else 8)
        ⟨[i],true,v,v,0,0,0,[],[]⟩}
    let a : FieldGate.Permit := ⟨9,[9],2⟩
    let v : FrozenOrders.Stamp := ⟨1,2,3,4⟩
    let j := fun b => (⟨b,d,s,a,FrozenOrders.freeze v c a,v⟩ : LiveChoice.Job)
    let x := fun n turn => (⟨⟨n,[],by decide,.stay⟩,⟨2,3,3,[],[]⟩,[0,1],turn⟩ : Pulse)
    let feed := fun w : Frontier17.World =>
      if w 42 then [x 1 false,x 2 true] else [x 1 true]
    let plan := fun b k => (⟨⟨j b,d,s,feed,k⟩,[]⟩ : Trial)
    let t := plan c 12
    let p := LawfulTree.Plan.finish 0
    let q := LawfulTree.Plan.finish 1
    let fees := fun w => price t w (attempt t.task w p)
    RiskValue.offer c 0 = [p] ∧
    [l,h].map fees = [7,12] ∧
    penalty t p c.first = 26/3 ∧ penalty t p [h] = 12 ∧
    RiskValue.worst c p = 32/3 ∧ mean t p c.first = 2 ∧ mean t p [h] = 0 ∧
    value t p = 0 ∧ value t q = 4/3 ∧
    choose t 0 = [q] ∧ choose (plan {c with others := []} 12) 0 = [p] ∧
    choose (plan {c with first := [l], others := []} 12) 0 = [p] ∧
    choose (plan {c with first := [h], others := []} 12) 0 = [q] ∧
    choose (plan c 11) 0 = [] := by
  decide +kernel

example :
    let d : Domain := ⟨[0],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let di := {d with ids := [], separate := by decide}
    let s : Source := ⟨fun _ => some ⟨1,7,.test 7 (some 1)
      (.leaf ⟨1,[]⟩) (.leaf ⟨0,[]⟩)⟩,fun _ => none,0⟩
    let l := fun _ : Nat => false
    let b := fun k : Nat => k == 0 || k == 42
    let h := fun k : Nat => k == 42
    let e := ObserveValue.exampleCase
    let c := {e with first := [l,b], time := 2, terms := {e.terms with ids := [0,1]}}
    let a : FieldGate.Permit := ⟨9,[0,9],2⟩
    let v : FrozenOrders.Stamp := ⟨1,2,3,4⟩
    let j := fun g => (⟨g,di,s,a,FrozenOrders.freeze v c a,v⟩ : LiveChoice.Job)
    let x := fun f => (⟨f,⟨1,2,3,[0],[7]⟩,[0,1],true⟩ : Pulse)
    let feed := fun k (w : Frontier17.World) =>
      [x ⟨1,[(7,some (if w k then 1 else 0))],by simp,.stay⟩,x ⟨2,[],by simp,.stay⟩]
    let trial := fun g k => (⟨⟨j g,d,s,feed k,100⟩,[]⟩ : Trial)
    let p := ObserveValue.informed
    let t := trial c 42
    let u := trial c 0
    let more := {c with first := [l,b,h]}
    let r := attempt t.task h p
    choose t 1 = [p] ∧ choose u 1 = [p] ∧ value t p = value u p ∧
    value t p < 0 ∧ r.exit = .issue 1 ∧ price t h r ≤ 100 ∧ journal t.task.job h r 1 = true ∧
    r.log = [(0,true)] ∧ agrees h r = false ∧ row t h r = false ∧
    (attempt u.task h p).exit = .issue 0 ∧
    choose (trial more 42) 1 = [] ∧ choose (trial more 0) 1 = [p] := by
  decide +kernel
```
