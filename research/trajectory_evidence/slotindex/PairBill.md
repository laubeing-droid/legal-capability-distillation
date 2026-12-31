# 原合并的比较次数与价格基准

[WorkUnion.valid](../../trajectory_verification/sharedrun/WorkUnion.lean#L187) 在两份日志拼接后先按原顺序对每个位置调用一遍内层 `List.all`，检查同序号的事件是否同文。内层仍从第一项开始，包括自身和已经比过的反向项。出现冲突时内外两层都停。全部通过才调用 [takeNew](../../trajectory_verification/sharedrun/WorkUnion.lean#L12) 和 [EventOrder.close](../../trajectory_verification/sharedrun/EventOrder.lean#L11) 中的排序及连续性检查。

[PairBill.walk](../../trajectory_verification/slotindex/PairBill.lean#L8) 和 `dual` 实算这两层短路。失败的那一对也收费。令 $M$ 为拼接长度。

* [exact](../../trajectory_verification/slotindex/PairBill.lean#L39) 从列表归纳得到与 `valid` 同一判决，探测数至多 $M^2$，校验通过时恰为 $M^2$。由 [closed](../../trajectory_verification/slotindex/PairBill.lean#L77)，原合并成功必付足这一项。没有要求每一对都做载荷全比较。
* [weighted](../../trajectory_verification/slotindex/PairBill.lean#L66) 将有序对实际费率 $k+p(x,y)$ 分成每对底价和已访问对的附加费。可据重复序号、位宽及内容比较另计费。若价格还依赖位置或访问前史，同文副本可能有不同单价，应将额外开销据实汇总在剩余费中。
* [strict](../../trajectory_verification/slotindex/PairBill.lean#L93) 用保守下界判净省。旧侧每对底价至少一单位，在已通过原合并的域内，若另从新算法推出全部差异费用至多 $aM+b$，则 $M>a+b$ 已足够。单价归一、范围及上界必须单独成立。[repeated](../../trajectory_verification/slotindex/PairBill.lean#L111) 给出任意正长度的可合并族，独立水位 1，序号 0 的同一事件重复。这里只保证合并成功，整案授权和结算需另验。

[反例](../../trajectory_verification/slotindex/PairBill.lean#L127)沿用原八事件算例。完整两表共有 12 项，比较 144 对。第一项的副本仅换工作者号并紧跟原件时，2 对即拒绝。下表为给定单价下的费用翻转，费用单位只作数学对照。

| 输入 | 旧比较费 | 旧其余费用 | 对照报价 | 结果 |
|---|---:|---:|---:|---|
| 首对之后立即冲突 | 2 | 10 | 20 | 旧侧低 8 |
| 完整两表 | 144 | 30 | 110 | 对照低 64 |
| 同一完整输入，另收 70 保管费 | 144 | 30 | 180 | 旧侧低 6 |

表中 110 和 180 是两种假定的总报价，未从新算法推算。旧其余费用须含拼接、同号比全文、已见序号的线性查找、首次出现列表、归并排序、期末序列建立与比较、额外内存和释放等各分支实际工作。两边都要计入见证、更新或重建、拒绝和回退，只有相同工作同价时可在差额中抵消。若只知旧比较下界，不能据此判定旧侧便宜。校验未过时按短路实际探测求值，不能套用满额。

## 复核旧代码

在已编译的 Lean 4.30.0 目录，可按下列命令复核生成 C 及指定输入。只计算旧调度，未做机器性能测试。

~~~bash
export LEAN_PATH="$PWD"
"$LEAN_BIN" -j2 -c /dev/stdout WorkUnion.lean | sha256sum
"$LEAN_BIN" -j2 -c /dev/stdout WorkUnion.lean | sed -n '496,525p;535,566p;595,616p'
"$LEAN_BIN" -j2 --stdin <<'LEAN'
import PairBill
open PairBill BatchCases
#eval audit (packet.left++packet.right)
#eval dual (fun x y => if x.serial = y.serial then 1 else 0) (packet.left++packet.right)
#eval audit (firstTry::{firstTry with worker:=99}::packet.left)
#eval audit (packet.left++[{firstTry with worker:=99}])
#eval audit (packet.left++[{echo with worker:=99}])
LEAN
~~~

旧模块生成 C 共 32,426 字节，SHA256 为 `99ead5d1f8a42eae75d98a6b08887944c02d95664f2f9b5c28b5e6b9927f1ea1`。第 543 和 565 行分别调用内、外层 `List.all`。两序号不相同时，内层直接放过这一对。五项求值依次为通过 144 对、其中同序号 20 对、拒绝 2 对、拒绝 9 对、拒绝 72 对。最后两项均是原八项后追加一个冲突副本，冲突序号不同导致短路代价不同。
