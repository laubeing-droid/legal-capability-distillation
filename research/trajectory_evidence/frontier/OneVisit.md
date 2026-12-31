# 在同一次前向核验中取出判决与记录费

[旧入口](../../trajectory_verification/sharedrun/TaskBridge.lean#L92)先合并收件并核授权。通过后，`verify` 检查派发簿、反向原消息库存，再取 `visit ps xs` 的真假。只有它为真才求 `cost`，里面的 `shared` 又需要同一对参数的记录费。[新入口](../../trajectory_verification/frontier/OneVisit.lean#L20)把首次结果保留到该分支结束，直接从同一对值取费。它不跨请求复用结果，不跳过反向核对。

[finish_eq](../../trajectory_verification/frontier/OneVisit.lean#L27)对任意输入精确保持原分支的返回值，包括全表、拒绝与预算判断。输入未变时，合同只收一次前向记录费，原业务限额仍为 272 的算例不会因此放宽。以下单独比较在这个分支上执行核验所需的工作。

## 能省哪一遍

[ledger](../../trajectory_verification/frontier/OneVisit.lean#L78)核对两种显式调度。每次 `scan` 都返回真假、记录费并更新执行计数及报价。设旧首遍、旧第二遍、新单遍的本次执行报价依次为 $A,B,C$，新方案为本次请求另付 $H$，包括缓存、读取、保管及一切额外开销。即使早退也收实际发生的 $H$。原簿、原消息库存、业务与账单等共同工作不在下表重复加总，两边都须保留。若这些工作收费不同，须另加各自差额。

| 首个出口 | 原前向遍数 | 新前向遍数 | 原执行费 | 新执行费 |
|---|---:|---:|---:|---:|
| 簿或库存不通过 | 0 | 0 | 0 | $H$ |
| 前向核验不通过 | 1 | 1 | $A$ | $H+C$ |
| 前向通过，含最终超预算 | 2 | 1 | $A+B$ | $H+C$ |

旧验证通过，才会少一次前向遍历。此时在其余费用相同的条件下，严格节省当且仅当 $H+C<A+B$。该比较同时允许原第二遍热缓存价更低。报价是外部输入。单遍每个事件行检查一次是否要证据，出现失败仍遍历余行。[bound](../../trajectory_verification/frontier/OneVisit.lean#L39)由旧 `exactSeek` 归纳得到，若 $R$ 行需要证据，完整单遍的前向记录费至多为 $R\sum_p(1+|p.\mathrm{msgs}|)$。另计遍历事件表、反向库存、每个原始证明的实际复核、整数位宽与内存开销。新入口额外沿用原遍历的一个返回对，计费整数并非固定字长。

[stress](../../trajectory_verification/frontier/OneVisit.lean#L100)沿用同一八事件输入，第一遍报价按八个位置加前向记录费 16 取 24，另给第二遍 22，新单遍 25。共享另付 3 时从 46 降到 28，另付 22 时升至 47。把业务限额降至 271，两者都拒绝，但仍为两遍与一遍。只保留第一份原消息时，反向库存通过，前向失败。此时前向记录费 6，执行费从 14 升到 18。把证明列重复一遍，库存先拒绝，两边均未做前向遍历，新方案仍付 3。报价均为合成单位，未更改原合约的调用费。

## 本地核对编译器输出

在包含旧模块与本批模块的干净编译目录中，用 Lean 4.30.0 Linux x86_64，版本提交 `d024af099ca4bf2c86f649261ebf59565dc8c622`。下面命令只读源码并将生成的 C 文本送到标准输出。对逐个模块的 C 输出重复取摘要和查看条件分支。

~~~bash
export LEAN_PATH="$PWD"
for m in TaskBridge CheckCost OneVisit
do
  "$LEAN_BIN" -j2 -c /dev/stdout "$m.lean" | sha256sum
done
"$LEAN_BIN" -j2 -c /dev/stdout TaskBridge.lean | sed -n '989,1095p'
"$LEAN_BIN" -j2 -c /dev/stdout CheckCost.lean | sed -n -e '399,510p' -e '738,900p'
"$LEAN_BIN" -j2 -c /dev/stdout OneVisit.lean | sed -n '30,179p'
~~~

| 模块 | C 字节数 | SHA256 |
|---|---:|---|
| TaskBridge | 39,297 | `fbd33c54229f373ae303d8b1db4d8c8521dcf099ecdd5c5c8d6054ddcfcc5f0f` |
| CheckCost | 29,251 | `0a6d2aabb399c417f68bb17348adce38421f8f58a18bea4fbfdb91b71a7c61dc` |
| OneVisit | 19,345 | `521b9743ad1aa49c8d2c4fa99671662aba9d5fed02b23572140de617c6df0cde` |

旧 `TaskBridge` 的 C 第 1053 行调用 `verify`，其真分支第 1076 行调用 `cost`，经第 996 行进入 `shared`。`CheckCost` 的第 881 行是 `onceOnly` 为真时的前向调用，第 744 行是 `shared` 里的第二次调用。第 848、867 行属于另一种模式，本处不走。第 437 与 459 行分支都递归检余行。新 `OneVisit` 的 C 第 150 行只调一次，第 151 行取真假，通过才取另一字段用于结算。此处检查的是指定版本的 C 输出。若下游优化已经跨函数消除共同表达式，就不能沿用原两遍的执行报价。没有对机器指令、实际内存或运行时间作保证。
