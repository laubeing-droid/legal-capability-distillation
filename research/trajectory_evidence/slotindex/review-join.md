# 独立对照 · 同一序号发生了什么

[原合并](../../trajectory_verification/sharedrun/WorkUnion.lean)对两表拼接后的每对记录核同号一致性。通过后按首次出现保留，[原顺序检查](../../trajectory_verification/sharedrun/EventOrder.lean)再按序号排序并对比外给区间。[独立程序](check_join.py)用 Python 标准库分别执行上述过程和直址过程。后者先拒绝水位超过总条数的输入，再开空槽、按序号独占一个位置、比较已占槽的完整事件，最后按顺序取出每个槽，缺项拒绝。第三项检查取事件集合及序号集合，要求两个集合大小相等且序号恰好覆盖外给区间。

## 小域与复算

使用 [BatchCases](../../trajectory_verification/sharedrun/BatchCases.lean) 的两个要约和六次单字段变动。字母对应完整记录，不能按序号还原其余内容。

| 八进制位 | 事件 |
|---|---|
| 0 | `firstTry` |
| 1 | `other` |
| 2 | `firstTry` 的序号改为 2 |
| 3 | `firstTry` 的业务键改为 `j` |
| 4 | `firstTry` 业务键中的版本 `seq` 改为 3 |
| 5 | `firstTry` 的有效位改为假 |
| 6 | `firstTry` 要约所持授权键改为 `j`，事件业务键仍为 `k` |
| 7 | `firstTry` 的事件开销从 1 改为 2 |

从外到内依次枚举长度 $m=0,1,2,3$，整数 $n=0,\ldots,8^m-1$，左表长度 $k=0,\ldots,m$ 和独立排他水位 $N=0,\ldots,4$。整数写成恰好 $m$ 位八进制串，高位在前含前导零。前 $k$ 项归左，其余归右。输出为五列十进制整数 $m,n,k,N,c$，ASCII 逗号分隔，每行以 LF 结束，无表头。先比较完整有序事件列或拒绝值。拒绝编码 $c=0$，成功从 1 起按输出顺序逐项乘 10 再加字母编号加 1。成功空表编码为 1。

`python3 -IB check_join.py | sha256sum` 的输入为 11,285 行、132,786 字节，SHA256 为 `7788fea17b456b656e532bb849c0c7bbe55eb91596b11fe2e3a5d3ec167ed4d3`。

| 长度 | 规范表生成 | 拒绝 |
|---:|---:|---:|
| 0 | 1 | 4 |
| 1 | 12 | 68 |
| 2 | 54 | 906 |
| 3 | 312 | 9,928 |
| 合计 | 379 | 10,906 |

长度 3 可手算。只含序号 0 时，三个位置必须全同，有 6 选。含序号 0 和 1 且二者皆出现时有 $6(2^3-2)=36$ 选。序号 0、1、2 皆出现时有 $6\cdot 3!=36$ 选。每串只有一个水位可过，乘四种切分即 312。全部通过项中，234 份含逆序，186 份有重复事件，66 份左右共享同一事件，三项可重叠。重复材料与不同切分不作为独立业务样本。

## 击穿条件

* 两份来件为 `0` 和 `5`，水位 1。优先第一份或最后一份都会让有效位相反的两个版本中有一个被选中。原判断在两种来件顺序下均拒绝。更换开销同样会造成冲突。
* `2 | 10` 在水位 3 下输出 1123。`2 | 00` 保持总条数且最大序号仍为 2，但序号 1 缺失，应拒绝。仅检查最大序号和条数无法发现这个空槽。
* 两边一致修改授权键后，合并仍可成功，原派发与结算检查会拒绝该要约。两边一致把开销加 1 时，原派发检查仍可通过，合同小计从 9 变为 10。若希望识别这种共同篡改，必须另核独立来源、允许的价格和证据身份。直址、两两比较和外给水位都不能认证这些外部信息。

下面两个匿名例使用旧定义。第二例的两表为一次要约连同成功报告、以及该要约的一个副本。其小计包含三个收件位置、四单位报价和两项事件开销，未运行完整业务入口。

```lean
import FrontRates
open BatchCases ActionBank DispatchBook BookClosure

example :
    let moved := {firstTry with key := j}
    let revised := {firstTry with key := {k with seq := 3}}
    let revoked := {firstTry with valid := false}
    let swapped := {firstTry with op := .offer j 9 4}
    let repriced := {firstTry with overhead := 2}
    [moved,revised,revoked,swapped,repriced].all (fun e =>
      (WorkUnion.merge Event.serial [firstTry] [e]).isNone &&
      (WorkUnion.merge Event.serial [e] [firstTry]).isNone &&
      (WorkUnion.merge Event.serial [firstTry,e] []).isNone) = true := by
  decide +kernel

example :
    let ack := reply k 1 0 0
    let trial := fun e => (⟨2,[e,ack],[e],[line firstTry],0⟩ : Packet)
    let bad := {firstTry with op := .offer j 9 4}
    let fee := {firstTry with overhead := 2}
    clear [k] (trial firstTry) = some [firstTry,ack] ∧
    closed (trial bad) = some [bad,ack] ∧ clear [k] (trial bad) = none ∧
    clear [k] (trial fee) = some [fee,ack] ∧
    total (trial firstTry) [firstTry,ack] = 9 ∧ total (trial fee) [fee,ack] = 10 := by
  intro ack trial bad fee
  have a : closed (trial firstTry) = some [firstTry,ack] :=
    BatchCases.ordered _ _ (by decide +kernel) (by decide +kernel)
  have b : closed (trial bad) = some [bad,ack] :=
    BatchCases.ordered _ _ (by decide +kernel) (by decide +kernel)
  have c : closed (trial fee) = some [fee,ack] :=
    BatchCases.ordered _ _ (by decide +kernel) (by decide +kernel)
  simp only [clear,a,b,c]
  decide +kernel
```
