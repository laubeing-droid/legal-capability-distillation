# 独立反审 · 相同规模与相同计数都可能掩盖差异

按 [RouteCharge](../../trajectory_verification/slotindex/RouteCharge.lean) 的 `sample 1` 逐笔核对合并阶段。门槛 11 条，容量 11 槽，右表为空。下面三个合并输入均由旧要约 `firstTry` 只改序号或有效位构造。前两例只调换同一批记录的顺序。第三例只核合并，未交付业务。

| 原始左表，星号表示有效位为假 | 排他水位 | 两两探测 | 旧报价 | 直址报价 | 合并结果 |
|---|---:|---:|---:|---:|---|
| 9，9*，0 至 8 | 10 | 2 | 15 | 50 | 拒绝 |
| 0 至 8，9，9* | 10 | 110 | 132 | 77 | 拒绝 |
| 0 至 10 | 11 | 121 | 253 | 112 | 生成完整表 |

前两例旧价为左表追加 11，加两两探测和同号附加检查。后者分别为 2 和 11。新价先收选择、长度、启动及建表保留，共 $2(1+11)+2\cdot10=44$，再按首个冲突前及冲突当行每条 3 计。旧、新运行均停止于各自首个冲突。`RouteCharge.interval` 需要原表成功，不能用于这些拒绝项。

## 数组及更新

第三例旧价含 11 追加、121 探测、11 同号、55 次首见查找和 55 排序核对。直址收 $24+22+33+33=112$，依次为选择和启动、建表保留、逐行处理、冻结查洞及输出。

Lean 4.30.0 的本地 Linux 头文件 `include/lean/lean.h` 第 935–949 行中，`lean_array_fset` 经 `lean_array_uset` 检查独占，非独占时请求复制。`SlotTable.fill` 生成的 C 在递归处把数组交给 `put` 再取回，未在循环内保存历史表。若改变使用方式，保留每次写入前的数组快照，则不能沿用原固定写入单价。假设每个空槽首次写入都另收整表 $N$ 次读和 $N$ 次写，第三例多付 $2\cdot11^2=242$，合计 354。持续保留快照的空间还须另付。下面只对指定报价和它缺少跨规模统一上界作证，未声称原实现实际发生过复制，也没有从源码推断实测内存。

## 许可状态

同一任务在切点 2 把许可槽从 `[0,1]` 改成 `[0,2]`，其他时点和版本不动。切点 1、2、3 的判决依次为真、假、真。中间检查到了票据核验并失败，但 [LivePrice](../../trajectory_verification/slotindex/LivePrice.lean) 记录的旧、新工作计数都和原先通过时一样。按相同版本、相邻端点或计数复用判决都会遗漏中间变化。在没有其他连续有效性证据时，不能跳过中间检查。

```lean
import RouteCharge
import LivePrice
open BatchCases RouteCharge BookClosure IndexedGate

private def word (n : Nat) :=
  (List.range n).map (fun i => {firstTry with serial := i})
private def d (n : Nat) (ys : List ActionBank.Event) : Packet := ⟨n,ys,[],[],0⟩
private def plan : Plan := ⟨11,11,true⟩
private def retained (n : Nat) : Price :=
  {sample 1 with slots := {(sample 1).slots with store := fun _ => 1+2*n}}

example :
    let u := {firstTry with serial := 9}
    let v := {u with valid := false}
    let a := d 10 (u::v::word 9)
    let b := d 10 (word 9 ++ [u,v])
    route plan a = .indexed ∧ route plan b = .indexed ∧
    merge plan a = none ∧ merge plan b = none ∧
    PairBill.audit a.left = (false,2) ∧ PairBill.audit b.left = (false,110) ∧
    ordinary (sample 1) a = 15 ∧ selected (sample 1) plan a = 50 ∧
    ordinary (sample 1) b = 132 ∧ selected (sample 1) plan b = 77 := by
  decide +kernel

example :
    let a := d 11 (word 11)
    route plan a = .indexed ∧ merge plan a = some (word 11) ∧
    ordinary (sample 1) a = 253 ∧ selected (sample 1) plan a = 112 ∧
    selected (retained 11) plan a = 354 := by
  decide +kernel

example (b : Nat) : ¬ ∀ n, SlotMeter.Capped (retained n).slots b := by
  intro h
  have v : 1+1+(1+2*b) ≤ b := (h b firstTry).1
  omega

example :
    let w : Frontier17.World := fun _ => true
    let t := {business with currentPermit := fun n =>
      {(business.currentPermit n) with slots := if n = 2 then [0,2] else [0,1]}}
    [1,2,3].map (LiveOnce.live t w) = [true,false,true] ∧
    LiveOnce.live business w 2 = true ∧
    LivePrice.readings t w 2 true = LivePrice.readings business w 2 true ∧
    LivePrice.after t w 2 true = .tickets false := by
  decide +kernel
```
