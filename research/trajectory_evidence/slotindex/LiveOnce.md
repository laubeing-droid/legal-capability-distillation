# 在一次授权检查内共享计算

[原 `live`](../../trajectory_verification/sharedrun/TaskBridge.lean#L63) 中，外层、`tested` 及 `aged` 分别生成同一登记行的报告。长度检查另取一次当前输入。命令日志先用于核准再用于定价，观察记录先用于定价再用于判断当前权限。原 [`keep`](../../trajectory_verification/sharedrun/WeaveRead.lean#L138) 还会为通过完整性检查的每个组内行重复筛选当前输入。

[新入口](../../trajectory_verification/slotindex/LiveOnce.lean#L75)保留同一登记行的输入和报告。[行核验](../../trajectory_verification/slotindex/LiveOnce.lean#L55)先查回执、历史间隙与回答，再用命令重放结果查日程、解码、写入隔离和价格。观察重放产生的记录用于计价，其末状态在实际发送时间重新查票。两个重放的来源不同，不能合成一次。组内每个登记位置仍独立查旧签发记录并核当前行，只共享该行的当前输入。没有把同值的情形合并，也没有跨轮保留已通过标记。

`LiveOnce.effect` 证明任意后续分支都收到按原定义得到的报告与重放状态，整个判断仍受原检查约束。`tested_eq`、`identical` 分别覆盖封账时核验和每次发送位置核验。[停点对照](../../trajectory_verification/slotindex/LivePrice.lean#L37)另用原独立检查重组退出阶段，证明阶段及通过位一致。停点区分当前组失败、行未放行、命令核证失败、超预算、长度失败、封账通过、时钟或许可拒绝、逐票核验结果。停点没有细分同一阶段内的每个拒绝原因。

## 成本口径

计数按源程序及下列 Lean 4.30 生成 C 的调用边界定义。用 $u$ 表示实际进入检查的组内行数，$v$ 表示其中继续进行当前费用核验的行数。[组扫描归纳](../../trajectory_verification/slotindex/LivePrice.lean#L86)得 $v\le u\le v+1$，且 $u$ 不超过所有组的总行数。用 $F$ 标记完整发送检查，封账时为零。$J,P,L,A$ 依次标记是否已进入命令日志、价格、长度和当前票核验。计到失败所在阶段为止，进入即计一次。

| 计量对象 | 原流程 | 共享后 |
|---|---:|---:|
| 当前输入筛选，含组内各行 | $u+v+1+F+A+L$ | $u+1$ |
| 选定行单独扫描 | $1+F+A$ | $1$ |
| 选定行命令重放 | $J+P$ | $J$ |
| 选定行观察重放 | $P+A$ | $P$ |

[成功条件](../../trajectory_verification/slotindex/LivePrice.lean#L190)给出任意放行的完整调用在此模型下的计数。若各组共有 $m$ 个登记位置，旧四项为 $(2m+4,3,2,2)$，新四项为 $(m+1,1,1,1)$。例中 $m=4$，时点 2 放行，次数从 $(12,3,2,2)$ 降到 $(5,1,1,1)$。对空输入，组检查提前失败，只从 $(3,2,0,0)$ 降到 $(2,1,0,0)$。[反例](../../trajectory_verification/slotindex/LivePrice.lean#L227)另保留同一任务把许可时期改为 2 时的时钟阶段拒绝，及去掉全部许可槽后逐票检查失败。

[费用等式](../../trajectory_verification/slotindex/LivePrice.lean#L163)按四种操作独立定价。两侧其余费用差小于被删调用总价时才严格节省。按输入 1、扫描 3、两种重放各 2 的合成单价，完整例的四项费用为 29 和 12。额外保管等新增 17 单位就恰好持平。空输入的四项费用为 9 和 5，新增 5 单位则更贵。跨行、冷热或不同实现单价不同时，选取各类共同的基准价，两侧其余费用中各加实际逐次差额。可以取零基准以免产生负差额。

组内旧签发核验、当前行扫描、各自的重放和其他工作仍须计费。每次输入筛选还会读取整列候选材料。新侧可能延长输入表、报告、命令记录与新源状态的存活期，必须核存储、分配和释放开销。没有证明实际峰值下降。本次共享仅限固定输入的纯计算，实际读取须有同一版本的可靠快照。若读取有副作用、两次观察必须独立取证或后端已经消除这些重复，不可套用本节收益。审计用的 `readings` 会重跑检查，若实际调用也要单计。

## 复核调用边界

在含本批及原批模块的完整编译目录执行。用同一命令把末端的 `sha256sum` 换成 `nl -ba` 即可核原行号。没有把 C 控制流检查计入 Lean 的编译器正确性证明。

~~~bash
export LEAN_PATH="$PWD"
for m in TaskBridge WeaveRead SeriesChoice PulseCost TimedLog LiveOnce
do
  "$LEAN_BIN" -j2 -c /dev/stdout "$m.lean" | sha256sum
done
~~~

| 模块 | C 中的核对行 | SHA256 |
|---|---|---|
| TaskBridge | 389、427、550、552、588、592、705 | `fbd33c54229f373ae303d8b1db4d8c8521dcf099ecdd5c5c8d6054ddcfcc5f0f` |
| WeaveRead | 1070、1129、1172、1174、1185 | `242305ddf2aadc1463a01f870e64ee51b46c3a4c2344505d7ba3018c2c85f984` |
| SeriesChoice | 213、229、324 | `6af2ea946480e60931cd4d3ab802fd1fbf65be73d7ef3fe6f2744cea964684ff` |
| PulseCost | 67、68、82、113 | `488a9a8209966712c28e9ec02f47d8b5f432d7d8e6551e5006f87a386788a98c` |
| TimedLog | 685、687 | `36ba0cefe697a7fc882b1fe4622d0fbcc29ee4e021f337f88c141238a9abb5b8` |
| LiveOnce | 155、170、173、187、1196、1221、1309、1312、1313、1328 | `78b337244d6e3d600ca9f624c338f59dbc8562e3d95a6c93f84fe800799c6eee` |
