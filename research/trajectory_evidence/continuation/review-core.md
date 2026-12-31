# 独立反审　固定表上的最优排除与现实限制

复核 `CoreRepair` 和调用的 `Core20`，重点为删减单调性、费用排序、保留方案及拒绝成本。三个独立合成反例均以 Lean 4.30 本地复验，未计入命名声明。文中“排除”只对不可变证据底册上的假设计算而言，不能据此删改真实证据或规避披露。

## 逐行失配为何在本域足够

`transversal` 要求可行性对约束删减向下封闭。若留下的约束仍不相容，旧 `deletion` 可抽取一个仍然完整存在的极小核，反驳已击中全部极小核。反向则用向下封闭排除任何完整保留的冲突核。这个论证等价化了目标，不要求先枚举所有核。

`dominance` 抓住了逐行法的关键。任取可行排除 D，其余约束由表中某行 w 同时满足。这行的失配清单 B 必在 D 内。原键无重复，且两者保留底册顺序，因此 B 是 D 的子序列。固定的单键保护禁令和非负可加费用保证 B 仍合法、价格不升。遇到零费用并列时，第二排序项长度确保最优 D 不能比对应的 B 更长。`allPlans` 所以能保留所有按费用再按大小排序的最优方案。此结论针对这个指定顺序，不同时保证所有包含极小方案、全部等价证据路径或所有仅比费用的并列方案。

## 独立反例的含义

1. **联动禁令会破坏缩减。** 第一例有两行，分别给出排除 [1] 和 [3]。若外部还要求键 1、2 必须一起保留或一起排除，原胜者 [1] 失格。仅过滤逐行提案将剩 [3]，成本 7。但 [1,2] 也满足联动规则且恢复相容，成本 2，未在提案中出现。不能把固定单键锁定理直接外推到成组授权或关联材料。
2. **排除方案唯一不等于事态唯一。** 第二例背景行互不重复，70 和 71 都产生最优的同一排除清单 [2]。两条见证都应保留，不可将方案清单重复两次当成两项新增能力。再将背景改为只含 72 的新版本，原排除清单会失效。若假设移除某份材料也改变可行背景或读取函数，就需重建依赖或另证域间不变量。
3. **零矩阵格不等于零工作。** 空背景表和四个必保键使 `solve` 返回不可行，极小核为空。四次删键试算向求解器送入的键总数为 6，矩阵布尔格却是 0。`failureCost` 的口径是矩阵格数。输入检查、锁定筛选、集合删改、调用与日志长度、空表处理、候选构造和单格取证代价仍须另计。一般求解器的成本也不能由显式背景表的工作量推出。

## 独立输入

```lean
import CoreRepair

open Core20 CoreRepair in
example :
    let p : Problem :=
      ⟨⟨[40,41],fun w j => if w = 40 then j != 1 else j != 3⟩,
       [1,2,3],fun _ => false,fun j => if j = 3 then 7 else 1⟩
    let linked := fun d : Keys => decide (1 ∈ d ↔ 2 ∈ d)
    let chosen := (options p).map Bid.discarded
    chosen = [[1],[3]] ∧ (leaders (options p)).map Bid.discarded = [[1]] ∧
    linked [1] = false ∧ linked [3] = true ∧ linked [1,2] = true ∧
    sat p.t (remain p.ids [1,2]) = true ∧
    price p [1,2] < price p [3] ∧ [1,2] ∉ chosen := by
  decide +kernel

open Core20 CoreRepair in
example :
    let p : Problem :=
      ⟨⟨[70,71,72],fun w j => if w < 72 then j != 2 else j != 1⟩,
       [1,2],fun _ => false,fun j => if j = 1 then 2 else 1⟩
    let top := leaders (options p)
    let left := remain p.ids [2]
    p.t.rows.Nodup ∧ top.map Bid.row = [70,71] ∧
    top.map Bid.discarded = [[2],[2]] ∧ answers p.t left = [70,71] ∧
    sat p.t left = true ∧ sat {p.t with rows := [72]} left = false := by
  decide +kernel

open Core20 CoreRepair in
example :
    let p : Problem := ⟨⟨[],fun _ _ => true⟩,[4,5,6,7],fun _ => true,fun _ => 5⟩
    let r := obstruction p
    (match solve p with
     | .impossible q => decide (q.kept = [] ∧ q.log.length = 4)
     | _ => false) = true ∧
    Core20.volume r.log = 6 ∧ matrixWork p r = 0 := by
  decide +kernel
```
