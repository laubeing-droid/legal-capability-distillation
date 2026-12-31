# 归并、排号与发单的独立反审

| 核对源码 | SHA256 |
|---|---|
| WorkUnion.lean | 080cb85bd91bd98585d6cba4d94182c6fd3218fbf65b209344b174e1020a1233 |
| EventOrder.lean | 0d47dbbc991a47ef5edc871c68790f05a7af19ecce69271ed63bc10adb2e8d23 |
| ActionBank.lean | 78a28a7be0247f2b3c6f2410801c2cf982d3e0aade692e7e8639a2a857b6f9ed |

## 攻击结果

1. **缺号、重号与到达顺序。** 记录 0 发单，1 超时，2 确认。副本按 [2,0] 和 [0,1] 到达。相同的 0 去重一次，重复项的开销为 2。按归并首见顺序执行会错过确认，停在等待。close 排成 [0,1,2] 后，槽封存于确认序号 2。交换副本不改变已关闭前缀。少 1、含有右端点以外的号，或同号改了 worker 都会被拒。Worker 是记录的一部分，副本转交时若把它改成当前录入人，便不能按原件重复报送。首发的截止 0 只约束该次发送，另一个 worker 于 2 确认仍可成功。
2. **补录改写旧号。** 旧表 [发单,超时] 和新表 [发单,确认无效,下一代发单] 各自连续。把序号 1 从超时改成明确清除，两个版本相互冲突。保留旧状态只追补新号 2 会漏掉下一代发送。两张表联合关闭失败，不能只因右端点从 2 增到 3 就套用 resume。若号 1 保持原样，追加后与全量重放一致。
3. **清除语义不能由投票决定。** 在 0 发单、1 清除、2 下一代发单之后，3 才来上一代确认，4 到新确认。顺序完整，但只有 4 被记为成功。把 1 的有效标志改为假，下一代发单失效，旧确认反而在 3 生效。若旧确认实际表明已经履约，那么清除事件所承诺的确定无效和不再执行就没有成立。模型没有从一组互相矛盾的外部声明判定哪一个是真的。

## 适用界

核对了 WorkUnion.merge 的同号整件一致性、EventOrder.criterion 的准确区间、stable 的交集一致性、ActionBank.decideStep 的键与代次检查。以上未击穿其明示前提。balance 只在同一完整命令键、同一有序执行中限制被认可的成功次数。它允许在确定清除后换代再发。序号、水位、身份、授权、实际时钟以及清除真实性需要独立来源。排序只重建给定序号的规范运行，不能追认已经乱序发出的外部操作。重复报告的逻辑费用与排序、校验、存储的物理开销分开。当前归并对输入逐对检查冲突，关闭还要构造 List.range last，水位本身的规模也影响成本。

## 复验

以下三项是公开构件上的匿名小例。已从单一代码块用 Lean 4.30.0 标准输入重放，退出码 0，无诊断。初稿直接规约排序停在库函数的定义边界，终版先核归并输出，再使用库内归并排序与分割等式化简。模块路径就绪后，第一参数为本文路径。

    sed -n '/^```lean$/,/^```$/{/^```/d;p;}' "$1" | lean -j2 --stdin

```lean
import EventOrder

open ActionBank

example :
    let k : Protocol11.Key := ⟨2,9,3,1,88⟩
    let a : Event := ⟨0,7,k,0,.offer k 0 6,true,2⟩
    let b : Event := ⟨1,7,k,0,.timeout,true,3⟩
    let c : Event := ⟨2,8,k,0,.confirm 0,true,5⟩
    let replica := {a with worker := 8}
    WorkUnion.merge Event.serial [c,a] [a,b] = some [c,a,b] ∧
    EventOrder.close 3 [c,a] [a,b] = some [a,b,c] ∧
    EventOrder.close 3 [a,b] [c,a] = some [a,b,c] ∧
    WorkUnion.bill Event.overhead (WorkUnion.repeated Event.serial [c,a,a,b]) = 2 ∧
    EventOrder.close 3 [c,a] [a] = none ∧
    EventOrder.close 2 [c,a] [b] = none ∧
    EventOrder.close 3 [c,a] [replica,b] = none ∧
    decideStep k (stop k {} [a,b]) c = .success ∧
    stop k {} [c,a,b] = ⟨0,.waiting 0⟩ ∧
    stop k {} [a,b,c] = ⟨0,.sealed 2⟩ ∧
    picks k .success {} [c,a,b] = [] ∧ picks k .success {} [a,b,c] = [c] := by
  intro k a b c replica
  have u : WorkUnion.merge Event.serial [c,a] [a,b] = some [c,a,b] := by decide +kernel
  have v : WorkUnion.merge Event.serial [a,b] [c,a] = some [a,b,c] := by decide +kernel
  have g : WorkUnion.merge Event.serial [c,a] [a] = some [c,a] := by decide +kernel
  have j : WorkUnion.merge Event.serial [c,a] [b] = some [c,a,b] := by decide +kernel
  have r : WorkUnion.merge Event.serial [c,a] [replica,b] = none := by decide +kernel
  simp [EventOrder.close,u,v,g,j,r,a,b,c,List.mergeSort,List.MergeSort.Internal.splitInTwo,
    List.splitAt_eq,EventOrder.le]
  decide +kernel

example :
    let k : Protocol11.Key := ⟨2,9,3,1,88⟩
    let a : Event := ⟨0,7,k,0,.offer k 0 6,true,2⟩
    let b : Event := ⟨1,7,k,0,.timeout,true,3⟩
    let replacement := {b with op := .clear 0}
    let c : Event := ⟨2,8,k,1,.offer k 2 6,true,5⟩
    let prior := stop k {} [a,b]
    EventOrder.close 2 [b] [a] = some [a,b] ∧
    EventOrder.close 3 [c,a] [replacement] = some [a,replacement,c] ∧
    EventOrder.close 3 [a,b] [replacement,c] = none ∧
    stop k prior [c] = ⟨0,.waiting 0⟩ ∧
    stop k {} [a,replacement,c] = ⟨1,.waiting 2⟩ ∧
    picks k .send prior [c] = [] ∧
    picks k .send {} [a,replacement,c] = [a,c] ∧
    EventOrder.close 3 [c] [a,b] = some [a,b,c] ∧
    stop k prior [c] = stop k {} [a,b,c] := by
  intro k a b replacement c prior
  have u : WorkUnion.merge Event.serial [b] [a] = some [b,a] := by decide +kernel
  have v : WorkUnion.merge Event.serial [c,a] [replacement] = some [c,a,replacement] := by
    decide +kernel
  have g : WorkUnion.merge Event.serial [a,b] [replacement,c] = none := by decide +kernel
  have j : WorkUnion.merge Event.serial [c] [a,b] = some [c,a,b] := by decide +kernel
  simp [EventOrder.close,u,v,g,j,replacement,a,b,c,List.mergeSort,
    List.MergeSort.Internal.splitInTwo,List.splitAt_eq,EventOrder.le]
  decide +kernel

example :
    let k : Protocol11.Key := ⟨2,9,3,1,88⟩
    let a : Event := ⟨0,7,k,0,.offer k 0 6,true,2⟩
    let b : Event := ⟨1,7,k,0,.clear 0,true,3⟩
    let c : Event := ⟨2,8,k,1,.offer k 2 6,true,5⟩
    let late : Event := ⟨3,9,k,0,.confirm 0,true,2⟩
    let ok : Event := ⟨4,9,k,1,.confirm 2,true,2⟩
    let xs := [a,b,c,late,ok]
    EventOrder.close 5 [late,a,ok] [c,b] = some xs ∧
    picks k .failed {} xs = [b] ∧
    picks k .skip {} xs = [late] ∧
    picks k .send {} xs = [a,c] ∧ picks k .success {} xs = [ok] ∧
    stop k {} xs = ⟨1,.sealed 4⟩ ∧
    stop k {} [a,{b with valid := false},c,late,ok] = ⟨0,.sealed 3⟩ := by
  intro k a b c late ok xs
  have u : WorkUnion.merge Event.serial [late,a,ok] [c,b] = some [late,a,ok,c,b] := by
    decide +kernel
  simp [EventOrder.close,u,xs,late,ok,a,b,c,List.mergeSort,List.MergeSort.Internal.splitInTwo,
    List.splitAt_eq,EventOrder.le]
  decide +kernel
```
