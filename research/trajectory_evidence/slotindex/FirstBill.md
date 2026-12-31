# 首见查找与排序的费用边界

[旧 takeNew](../../trajectory_verification/sharedrun/WorkUnion.lean#L12) 按输入顺序查一份链表。每个新序号放到表头，重复命中不会移动原位置。若新旧两侧先核同一对副本，旧侧 [valid](PairBill.md) 失败时尚未生成首见表。若首见表已构造、最后才发现缺号，则必须支付已经发生的查找及排序工作。

[FirstBill.position](../../trajectory_verification/slotindex/FirstBill.lean#L15) 证明未命中时访问整个已见表，命中时访问到首次匹配的位置为止。[count](../../trajectory_verification/slotindex/FirstBill.lean#L42) 从任意初始表归纳，证明保留的事件逐项等于旧输出，另把未命中和命中分账。[pass](../../trajectory_verification/slotindex/FirstBill.lean#L82) 保留前置短路，合并拒绝时不计首见查找。

两表共 $M$ 个位置，首见数为 $D$。首次插入的查询比较数恰为 $D(D-1)/2$。每次重复至少比较 1 次，至多比较 $D$ 次。若通过原 [EventOrder.close](../../trajectory_verification/sharedrun/EventOrder.lean#L11)，则 $D$ 等于独立水位 $N$。[closed](../../trajectory_verification/slotindex/FirstBill.lean#L95) 给出的首见和重复合计比较数 $J$ 满足

$$
N(N-1)/2 + (M-N) \le J \le N(N-1)/2 + (M-N)N.
$$

[checks](../../trajectory_verification/slotindex/FirstBill.lean#L127) 保留反例。序号串 011 与 010 的首见表相同，查找次数分别为 2 和 3。旧八事件批次共有 12 个位置，右侧重复序号 6、5、3、7 分别比较 2、3、5、1 次。首次查找 28 次，命中 11 次，加上先前 144 对，单位底价合计 **183**。该数尚未计入同号载荷比对、其他工作、排序和核验。若原剩余报价已含查找费，应先扣除重复项。

## 官方排序实现

本地 Lean 4.30.0 Linux x86_64，提交 `d024af099ca4bf2c86f649261ebf59565dc8c622`。官方库 `src/lean/Init/Data/List/Sort/Impl.lean` 的 SHA256 为 `f1ba5c4ed09dc4464191d3ae5bfca70bd2bd6238da078634a096b506aa050e94`。第 143–160 行实现交替正反向递归，第 240 行库定理 `List.MergeSort.Internal.mergeSort_eq_mergeSortTR₂` 供编译器改写。旧 `EventOrder.lean` 生成的 C 第 265 行先合并，失败立即退出。第 294 行调用 `mergeSortTR₂`，第 299 行构造水位序列。该文件 13,945 字节，SHA256 为 `e65973521e88d8418a53ff73340bf49feb84eb6d27effb1d554e1eca91f1dfb3`。

以下是据该版源码推导的比较次数上界，库等价定理只保证结果。长度 $d\ge 2$ 的节点拆成向上和向下取整的两半，`mergeTR` 每比较一次就消耗一项，一侧耗尽即停止，故至多 $d-1$ 次。令 $H$ 为满足 $2^H\ge D$ 的最小非负整数。每层子表总长度至多 $D$，最多 $H$ 层，非空时共有 $D-1$ 个分拆节点。故总排序比较次数至多 $DH-(D-1)$，空表取 0。批次 $D=8$ 时上界为 17。切分、反转、拼接与长度检查另计，排序的列表位置工作为 $O(D(1+H))$。最后映射序号、建水位序列与逐项比对另需 $O(D+N)$ 个位置，外给巨大水位会增加旧侧拒绝开销。上述额外工作应计在 [charge](../../trajectory_verification/slotindex/FirstBill.lean#L115) 的剩余费用中。峰值存储、释放、位宽与物理设备耗时未由比较数推定。

在旧、新模块齐全的构建目录复核

~~~bash
export LEAN_PATH="$PWD"
"$LEAN_BIN" -j2 -c /dev/stdout EventOrder.lean | sha256sum
"$LEAN_BIN" -j2 -c /dev/stdout EventOrder.lean | sed -n '265,301p'
"$LEAN_BIN" -j2 --stdin <<'LEAN'
import FirstBill
open BatchCases FirstBill
#eval let z := scan [] (packet.left ++ packet.right)
      (z.kept.map ActionBank.Event.serial,z.miss,z.hit)
#eval charge 1 1 0 packet.left packet.right
#check List.MergeSort.Internal.mergeSort_eq_mergeSortTR₂
LEAN
~~~
