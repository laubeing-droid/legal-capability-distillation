# 回执的旧语义及反例

直接以旧 `ActionBank`、`ReceiptGate` 和 `BatchCases` 的定义计算。下列均为合成反例，不推断实物真实性。

* 两段连续历史都合法并落在第 1 代、序号 4 封存，末次发送与确认完全相同。第一段曾清除 0，第二段曾清除 1。迟到的第 0 代清除 0 仅在第一段可复用。只留末槽、末次成功或按代记录「已清除」会错判。
* 原包后迟到的真回声可换接收工人及记账额。旧逻辑匹配的是有效位、完整键、代、回执种类及原发送号。改旧代、改键内版本、跨键、改清除为确认、无效回声均不可通行。这里不核外部签名或实际费用。
* 伪回执即使字面相同也不能为后件背书。传入坏前缀时，单验后缀可过而全验失败。验整件必须从空历史开始，或另证前缀已通过。

```lean
import SlotJoint

open ActionBank BatchCases ReceiptGate

example :
    let tail := [fire k 3 8 1 5, reply k 4 1 3]
    let a := [firstTry, other, {revoke with serial := 2}] ++ tail
    let b := [{firstTry with valid := false}, other, ⟨2,2,k,0,.clear 1,true,1⟩] ++ tail
    let late := [{revoke with serial := 5}]
    inspect [] a = true ∧ inspect [] b = true ∧
    stop k {} a = ⟨1,.sealed 4⟩ ∧ stop k {} b = stop k {} a ∧
    inspect [] (a ++ late) = true ∧ inspect [] (b ++ late) = false := by
  decide +kernel

example :
    inspect events [{revoke with serial := 8, worker := 7, overhead := 9}] = true ∧
    inspect events [reply k 8 1 5] = true ∧
    inspect events [reply k 8 0 5] = false ∧
    inspect events [reply {k with seq := 3} 8 1 5] = false ∧
    inspect events [reply j 8 1 5] = false ∧
    inspect events [reply k 8 0 0] = false ∧
    inspect events [{echo with serial := 8, valid := false}] = false ∧
    inspect events [⟨8,8,k,1,.clear 5,true,1⟩] = false := by
  decide +kernel

example :
    let fake := [reply k 0 0 0]
    let tail := [other, reply k 2 0 1]
    inspect fake [reply k 1 0 0] = false ∧
    inspect fake tail = true ∧ inspect [] (fake ++ tail) = false := by
  decide +kernel
```

独立参照 `check_echo.py` 每遇回执从头按该键重放，取实际生效的标记记录。以原包前 0、1、4、6、7、8 项为前缀，在每个前缀后枚举长度 0 至 3 的八进制字，首位在前保留前导零。按 `letter` 中的顺序逐项附加连续序号。CSV 四列依次为前缀长度、字长、该字十进制编号、从空前缀验整件的通过位。3,510 行中 194 行通过，其中全为 k 的 1,554 行含空件，通过 68 行，含 j 的 1,956 行通过 126 行。仅比较这一关，不据此判定整包放行。
