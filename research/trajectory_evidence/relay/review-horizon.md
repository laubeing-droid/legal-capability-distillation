# 同一截点的返回值与核验费用

在 `BatchCases.business` 登记的第 4 行末尾追加 96 条可见序号为 9 的输入，截点为 8。两次分组检查的布尔值相同，未投影时的访问数不同。下例直接计算原始、追加、投影后三组读数。

```lean
import Horizon
import GroupBill

open BatchCases (business)
open GroupBill (meter)
open GroupReuse (guard)
open Horizon (restrict)

example :
    let extra := List.replicate 96 (9, TrialCases.tick 9 [] false)
    let u := {business with inputs := fun w => business.inputs w ++
      (if w 0 && w 1 then extra else [])}
    restrict u 8 = restrict business 8 ∧
    guard business 8 = true ∧ guard u 8 = true ∧ guard (restrict u 8) 8 = true ∧
    meter business 8 = (true,4,12) ∧ meter u 8 = (true,4,108) ∧
    meter (restrict u 8) 8 = (true,4,12) := by
  intro extra u
  constructor
  · have h : (extra.filter (fun z => decide (z.1 ≤ 8))) = [] := by decide +kernel
    have q : (fun w => (u.inputs w).filter (fun z => decide (z.1 ≤ 8))) =
        (fun w => (business.inputs w).filter (fun z => decide (z.1 ≤ 8))) := by
      funext w
      simp only [u,List.filter_append]
      split <;> simp [h]
    unfold restrict
    rw [q]
  · decide +kernel
```

对任意行，筛至 8 时后加部分全空，其他字段未改，故两份输入在该截点的 `restrict` 相同。由 `Horizon.insensitive`，固定同一包、凭证、规则、费率及登记位置时，放行或拒绝的结果相同。上述匿名例核投影相等、守卫与计量读数。该定理没有使未投影的输入变短，也没有免除物理投影、验证来源或传输的费用。
