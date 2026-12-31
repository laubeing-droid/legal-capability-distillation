# 独立核账与失败接续反例

## 切点和边界

* `CutScan.step` 的第二分量也对失败位置计数。若位置 1 失败，返回值为 `(false,2)`。把 2 当作已通过上界，下一次相同询问竟会返回真。正式入口从零开始，`run` 只在成功后接续，故本例立即拒绝。跨快照或拿失败记录恢复仍须另证 `Ready`。
* `FrontGate.execute` 按冻结坐标找登记行。`FrontResult.joint` 为通过的输入给出登记域内的见证及其读点和实际派发条件。见证限于给定材料，标签本身不能鉴别外部输入的真伪。两组费率不改变业务预算。
* `FrontRates.guarded` 的费用上界需要对所有行和位置统一有界。原算例的费率为已付额加位置，任选上界 $b$，取重试行和位置 $b$ 即得到 $5+b$。故不能直接用该全域假设推断原算例的费用上界。实际访问的有限位置仍可逐笔核算。`strictFamily` 使用的是另一组固定单价。

## 失败也要计费

沿用原算例和 `prices 3`。声明的收件、外部核验和付款为 $12+120+9=141$，共同附加费 115，两侧另付 4 和 6。进入分支前账面数为 260 和 262。独立账单遭改动时，保留声明额不能证明结算真实。

| 输入变化 | 旧费 | 新费 | 判决及差异 |
|---|---:|---:|---|
| 标签版本加一 | 260 | 262 | 两侧都在定位时拒绝 |
| 末行序号改为 8，首行键也错误 | 261 | 264 | 旧侧查首键即停。新侧先查两行序号，在第二行拒绝 |
| 仅末行序号改为 8 | 379 | 264 | 旧侧经过两个键、6 个和 9 个位置，分别收位置费 45 和 72，随后对账失败。新侧提前拒绝 |
| 原包通过，新侧每次位置检查另加 3 | 357 | 357 | 六个位置多付 18，正好抵消原节省额 |
| 原包通过，新侧每次位置检查另加 4 | 357 | 363 | 仍能取得同样结果，净节省消失 |

这里核对的是 `ScanCost.meter` 的条件账面数。运行器是否合并访问、真实留存开销、声明费用能否覆盖所有其他工作，均需独立核实。

```lean
import FrontRates
open BatchCases DispatchBook TaskBridge BookClosure ScanCost FrontResult

example :
    let q : CutScan.Query Nat := ⟨fun _ => true,fun x => x+1,fun i => i != 1⟩
    CutScan.step q 0 1 = (false,2) ∧
    CutScan.run q 2 [1] = true ∧ CutScan.baseline q [1] = false ∧
    CutScan.run q 0 [1,1] = false := by
  decide +kernel

example (b : Nat) :
    ¬ ∀ l i, (prices 3).after.query l i ≤ b := by
  intro bound
  have h : 5 + b ≤ b := bound (line retry) b
  omega

example :
    let s := EndWitness.tag business 0 3 packet
    let mismatch := {s with version := s.version + 1}
    let bad := {line firstTry with serial := 8}
    let late := {packet with statement := [line retry,bad]}
    let early := {packet with statement := [{line retry with key := j},bad]}
    let p := prices 3
    let bump := fun rate => {p with after := {p.after with
      query := fun l i => p.after.query l i + rate}}
    let pay := fun fast quote ticket d => meter fast quote ticket business 0 3 d proofs tariff
    pay false p mismatch packet = (none,260) ∧
    pay true p mismatch packet = (none,262) ∧
    pay false p s early = (none,261) ∧ pay true p s early = (none,264) ∧
    pay false p s late = (none,379) ∧ pay true p s late = (none,264) ∧
    pay false p s packet = (some events,357) ∧
    pay true (bump 3) s packet = (some events,357) ∧
    pay true (bump 4) s packet = (some events,363) := by
  have h : closed packet = some events := BatchCases.trace.1
  have a : ∀ ls, closed {packet with statement := ls} = some events := fun _ => h
  simp only [meter,ScanCost.locate,h,a]
  decide +kernel
```
