# G 线冻结候选代码、数学原件与 A 线统一验证接力清单

> [!IMPORTANT]
> **【G 线冻结候选代码与数学原件｜远端 Lean 4.30.0 CI 状态：`not_run`（`CI_NOT_RUN`），按原样冻结移交 A 线统一编译排错与形式化核验】**
> - **第一波已过 CI 基座（`8` 份 `*19.lean` 模块，`1,064` 项唯一声明）**：在 `d356bbe8446b526dbf9839ac4f46c52cf271b9c1`（GitHub Actions Run `52882715040` / Job `163715123649`）上已通过官方 `lean-4.30.0-linux`、`leanchecker --fresh UnifiedAudit` 与 `audit.py --live`（零 `sorryAx`、零自定义公理、零错误、零警告），全程 **0 字节改动冻结**（五态：`pass`）。
> - **第二波冻结增量候选（`6` 份 `*20.lean` 源码 + `6` 份配套 `*20.md` 数学规格书 + `14` 模块 `check.sh` / `audit.py`）**：合计 **`92` 条新增顶层公开 `theorem`**（另含 **`268` 条 `private theorem` 辅助引理**，共 **`360` 条新增定理证明草稿**、**`366` 项公开顶层声明**、**`19,532` 行纯 LF Lean 源码**）。已按战略分工指令即刻停止 G 线编码、修复与 CI，**原样冻结（五态：`not_run / CI_NOT_RUN`）**，连同独立静态反审定位的全部未修编译器/战术行号清单完整移交 A 线统一编译验证。
> - **外部物理与法源边界（`EXT-1..EXT-5`）**：全部保留为未实例化 `: Prop` 显式前提（五态：`unknown`）；文件内构造性见证统一显式标注 `.syntheticModelWitness`（零 `.engineeringEmpirical` 伪造，零教师复制顶替真实法律任务，零与 A 线既有四项轨迹/泛化/区间交集/基础摊销方向重复）。

---

## 一、三方分母重计与冻结包完整性总账

1. **声明与定理分母三方对账**：
   - 基线分支既有声明（`114` 份基线 `.lean`）：**`637`** 项（`pass`）；
   - 第一波冻结模块新增公开定理（`8` 份 `*19.lean`）：**`427`** 项（`pass`，累计 `637 + 427 =` **`1,064`** 项）；
   - 第二波冻结候选模块新增公开顶层 `theorem`（`6` 份 `*20.lean`）：`14`（`Transport20`）`+ 12`（`TeacherSufficiency20`）`+ 22`（`AttentionDAG20`）`+ 15`（`TransformerStackDAG20`）`+ 18`（`GeneralizationCost20`）`+ 11`（`Closure20`）`=` **`92`** 项（`not_run / CI_NOT_RUN`）；若合并编译通过，全库公开审计声明总数为 `1,064 + 92 =` **`1,156`** 项。
2. **文件、字节与纯 LF 行数总账（冻结移交包共 `32` 份文件，全部 `CR = 0`）**：
   - `transfer_unified/` 目录内共 **`30`** 份文件：`8` 份冻结 `*19.lean`（`1,375,634 B`, `29,571` 行）+ `7` 份冻结 `*19.md`（`321,266 B`, `1,721` 行）+ `6` 份新增候选 `*20.lean`（**`953,421 B`**, **`19,532` 行**）+ `6` 份配套 `*20.md`（**`164,876 B`**, **`1,104` 行**）+ `check.sh`（`1,063 B`, `16` 行）+ `audit.py`（`7,624 B`, `164` 行）+ `SHA256SUMS`（`2,385 B`, `29` 行，校验目录内全部 `29` 份交付文件）；
   - 外层配套 `2` 份工具/工作流文件：`workflows/unified-proof.yml`（`2,402 B`, `53` 行）与零本地 Lean 静态预检脚本 `static_preflight.py`（`87,911 B`, `1,666` 行，只读复跑 `14/14` 模块 `EXIT 0`、`Errors: 0 | Warnings: 4`）。
3. **目标 Lean 仓库 17 文件入库白名单提示**：
   - A 线合入 Lean 分支编译时，仅入库 **`17` 份白名单文件**：`UnifiedAudit/` 下 `14` 份 `.lean`（`8` 份 `*19.lean` + `6` 份 `*20.lean`）、仓库根 `check.sh`、`audit.py` 与 `.github/workflows/unified-proof.yml`；配套 `*.md`、`SHA256SUMS` 与 `static_preflight.py` 仅作数学规格与交接核验依据，不入 `UnifiedAudit/` 编译目录。

---

## 二、逐文件精确字节数、行数、五态状态与 SHA-256 冻结清单

### 2.1 第二波新增冻结候选模块与配套数学规格书（`6` 对 `.lean/.md`，`not_run / CI_NOT_RUN`）

| 相对路径 | 字节数 (Bytes) | 纯 LF 行数 | 公开声明数（公开 `theorem` / 私有 `theorem`） | 五态状态 | 完整 SHA-256 |
|---|---:|---:|---:|---|---|
| `transfer_unified/Transport20.lean` | `81,797` | `1,603` | `43` (`14` / `16`) | `not_run` (`CI_NOT_RUN`) | `a6803bb2212fec00b8f971e4c7eaee4c64878e01d613da2864f65d6e634c4eed` |
| `transfer_unified/Transport20.md` | `24,453` | `136` | `43/43` 行号对齐 | 候选数学规格书 | `6759315fa251f980752120e78d11efd11df43c256c5ee1d86fd848567c19b020` |
| `transfer_unified/TeacherSufficiency20.lean` | `87,165` | `1,805` | `47` (`12` / `48`) | `not_run` (`CI_NOT_RUN`) | `927dac3c0b0e77ec660575d1818b295d5583784f68d08658b7bb166e36c000cc` |
| `transfer_unified/TeacherSufficiency20.md` | `41,417` | `290` | `47/47` 行号对齐 | 候选数学规格书 | `b430e3b7f2125fe6054a61720fd5d0c4e256cbfcd14b73f9005929f70863b511` |
| `transfer_unified/AttentionDAG20.lean` | `315,836` | `6,593` | `102` (`22` / `95`) | `not_run` (`CI_NOT_RUN`) | `c4c5b9001b00c2fbe05b9565c2e89899178367593dc41255bede71a0351fc854` |
| `transfer_unified/AttentionDAG20.md` | `26,065` | `148` | `102/102` 行号对齐 | 候选数学规格书 | `8a40bf082d1229360ad337c64d02aa301de37dd875de8d91f0f912aa4b1e0fcb` |
| `transfer_unified/TransformerStackDAG20.lean` | `241,730` | `5,067` | `73` (`15` / `70`) | `not_run` (`CI_NOT_RUN`) | `8575a569a69fd2ba4fd20c77ae082900d67331bb9573ad29b964815489d677fb` |
| `transfer_unified/TransformerStackDAG20.md` | `16,715` | `146` | `73/73` 行号对齐 | 候选数学规格书 | `0e626c5ba4579f328e4563bb9a7eb9cec96ad8977f455e52078005ebe0c126b5` |
| `transfer_unified/GeneralizationCost20.lean` | `106,061` | `2,137` | `51` (`18` / `13`) | `not_run` (`CI_NOT_RUN`) | `93147550a586971908b116e8f9819175daef65a1dba4c2169114a23eb11489fe` |
| `transfer_unified/GeneralizationCost20.md` | `30,301` | `243` | `51/51` 行号对齐 | 候选数学规格书 | `7d02f29ac442ff266696bbc72391cfbe78360cb501e47a96f785c9ba56c3ea17` |
| `transfer_unified/Closure20.lean` | `120,832` | `2,327` | `50` (`11` / `26`) | `not_run` (`CI_NOT_RUN`) | `fc2bdb95857087199ef416cf7d71ede9e9f37bc1950ac7ed15f7f110c9421ae5` |
| `transfer_unified/Closure20.md` | `25,925` | `141` | `50/50` 行号对齐 | 候选数学规格书 | `fbadee7093a2094c6f375c4726f1e38d4dd6a7010328d5606bc9f18ca242521e` |

### 2.2 第一波 0 字节冻结基座（`d356bbe` / Run `52882715040` `pass`）与 14 模块校验脚本

| 相对路径 | 字节数 (Bytes) | 纯 LF 行数 | 五态状态 | 完整 SHA-256 |
|---|---:|---:|---|---|
| `transfer_unified/Spine19.lean` | `150,145` | `3,843` | `pass`（`d356bbe` 已过 CI，0 字节冻结） | `8149e133477f25a16b3f9a4a47c67f8ae55bac4d648dd63ac1e78fd09b58ecd4` |
| `transfer_unified/GroupA19.lean` | `110,628` | `2,310` | `pass`（`d356bbe` 已过 CI，0 字节冻结） | `29bc0d320f9732a420bf083aa0f057cba10462636a653f2e2ca68d9bae6bda4e` |
| `transfer_unified/GroupB19.lean` | `150,488` | `3,209` | `pass`（`d356bbe` 已过 CI，0 字节冻结） | `afe9d4d7e871230e71db3c5f099b2fd980a622c99b4780b2d06bb556333d7281` |
| `transfer_unified/GroupC19.lean` | `132,375` | `2,895` | `pass`（`d356bbe` 已过 CI，0 字节冻结） | `a281e566a4f5e9b7d46e56ca01278c0284141e7cf62de811ac17b9436cc6bdd9` |
| `transfer_unified/GroupD19.lean` | `196,624` | `4,239` | `pass`（`d356bbe` 已过 CI，0 字节冻结） | `834f1f59f49d5cf8910849719e13d63fe2bb3da3b5c1b6b98e10e772daf67820` |
| `transfer_unified/GroupE19.lean` | `194,653` | `4,069` | `pass`（`d356bbe` 已过 CI，0 字节冻结） | `65b83774775880c4ce8f3b770266bb8ed4c04a2c36810fbffece95f0eca24f50` |
| `transfer_unified/GroupF19.lean` | `136,040` | `2,961` | `pass`（`d356bbe` 已过 CI，0 字节冻结） | `748f5b597a5017891e2c94d01aa0b8e77e7ce5a8e87d581daa767642bbd4c180` |
| `transfer_unified/Closure19.lean` | `304,681` | `6,045` | `pass`（`d356bbe` 已过 CI，0 字节冻结） | `87aaedfe76b31ebf1477788bb03da9d0829263bdb4f2e55060a20d4a63d32b58` |
| `transfer_unified/Spine19.md` | `17,700` | `94` | `pass`（第一波规格书） | `10d1b2203617f6d1e406769015623fa3078654b4600ccb137da9be59e1f413c4` |
| `transfer_unified/GroupA19.md` | `50,346` | `229` | `pass`（第一波规格书） | `f89c77aebee8db34ae58f526bfd9ebb2b02cadb15f92286ac972e24951ea1b4b` |
| `transfer_unified/GroupB19.md` | `67,711` | `431` | `pass`（第一波规格书） | `e9d2e3f36956b477d9f51c6d9cae7baa6f992877f478ac429f1810c630d056d5` |
| `transfer_unified/GroupC19.md` | `35,421` | `210` | `pass`（第一波规格书） | `cf085eef3e8f8d9d37c057a0bf11748e8c1b28ddaaf10bf0350d4b8b0f09af74` |
| `transfer_unified/GroupD19.md` | `46,502` | `229` | `pass`（第一波规格书） | `748d5e4249462914ffa67602cf323c3d0e0685b0bb3aa7aecfcb9cf5ea4a3fdc` |
| `transfer_unified/GroupE19.md` | `47,581` | `314` | `pass`（第一波规格书） | `8dfcfd7f27cff5d89956a040c9802ec20586feee1b32c396a9fbe78a5ad179aa` |
| `transfer_unified/GroupF_Closure19.md` | `56,005` | `214` | `pass`（第一波规格书） | `eb3145f63eea019ff9ca2fe85674d3e90684caf5affaa11d111e88efa1981fb9` |
| `transfer_unified/check.sh` | `1,063` | `16` | `not_run`（升级为 14 模块顺序编译 + `leanchecker --fresh`） | `c5bec4defccd340bdd2511c81790fd72077bb2204a1f99f3ae876605efaf3cdb` |
| `transfer_unified/audit.py` | `7,624` | `164` | `not_run`（升级为 14 模块零警告与三标准公理门禁） | `268a1dcb5ca3f0a8f4eaeebfbe45c34770a42e8d1fa529b58d7ffdb7a5dd5dad` |
| `workflows/unified-proof.yml` | `2,402` | `53` | `pass`（已验证 CI 工作流） | `2ccf4b702a3fae6b11b889a3d9fd4634d27312928a657f507f34d8141060bebb` |
| `static_preflight.py` | `87,911` | `1,666` | `pass`（15 门静态预检器，`SELF_TEST_OK`） | `a35cad9345fc98d4f88b0c0ab316bd5a62637d215e35fbada01b99210d61aa0e` |
| `transfer_unified/SHA256SUMS` | `2,385` | `29` | `pass`（`sha256sum -c` 标准清单） | `ab1dd5b278e60d02c8ba38fde2af920faa7011dcfa92264ca2e0b91f56eb88f3` |

---

## 三、逐模块“已机证 / 冻结候选草稿（`CI_NOT_RUN`）/ 外部未证前提（`EXT-1..5`）”三层证据边界表

| 模块 | 层 I：已过远端 Lean 4.30.0 CI 基座（`pass`） | 层 II：第二波冻结候选定理与数学推导（`not_run / CI_NOT_RUN`，待 A 线编译核验） | 层 III：必须由外部真实系统/法源提供的未证前提（`unknown` / `: Prop`） |
|---|---|---|---|
| `Spine19` .. `Closure19` (`8` 模块) | `1,064` 项声明（含 `427` 条新增公开定理）：受控图 `MultiDAG19`、单调不动点/因果非预知/修复有界六性、四桶守恒、双裕度非完美教师桥与定金合成见证（Run `52882715040`）。 | 0 字节改动冻结，作为全部 `*20.lean` 的唯一底层依赖。 | `Closure19.ExternalReceiptTransportObligations19` 仅绑定 `(matterId, matterVersion, runId)` 与游标布尔位，未绑定 `(dispatchUid, actionCode, paramDigest)` 与提交时点实时撤回状态。 |
| `Transport20` (`14` 公开定理) | 复用 `Closure19.runBoundSystem19`、`GroupF19.processIncomingReceipt19`、`GroupA19.TrueTaskSpec19`。 | ① 操作级回执校验器 `verifyOperationBoundReceipt20_accepted_iff` (`L127`, `↔`) 与旧契约盲区定理 `externalReceiptTransport19_blind_to_operation20` (`L258`)；② 同游标跨操作碰撞反例 (`L606`)；③ 规范守卫学生严格超越犯错教师定理与批次见证 (`L1018`, `L1134`, `16 > 12` 且 `2,536 < 8,192`)；④ 信息守恒（至少 $2^N - 2^r$ 原始文档不可恢复）与有界法律商任务零超额损失分离定理 (`L1424`, `L1528`)。 | `EXT-4` 基础层：真实物理网关密码学验签及通道回执真实性（封装为未实例化 `: Prop` `StrictOperationBoundTransport20`，`L709`）。 |
| `TeacherSufficiency20` (`12` 公开定理) | 复用 `Spine19` `MultiDAG19`/`affineDot`/`Delta.nearest`、`GroupB19.finiteInjectionBound19`、`Controlled.Program.act`。 | ① 白盒词表读出子空间精确切片零残差与 $(V - u_{\mathrm{act}})D$ MAC 消除证明 (`L182`, `L224`, `L373`)；② $O(mnr)$ 低秩分解证书在 $[-M,M]^n$ 上的精确充要极值界 (`L704`, `L781` `↔`)；③ $< V^S$ 黑盒多项式查询不可辨识硬下界 (`L1189`)；④ 任意秩 $r < m$ 无界整数矩阵 $(A,B)$ 的 Siegel 鸽笼核引理 (`L1430`) 与满秩正交任务不可压缩硬下界 $\Delta_{\mathrm{lr}} \ge \Delta \cdot M$ (`L1554`)。 | `EXT-1/EXT-2`：真实开放法律大模型权重文件向 `OpenTextTransformerSpec20` 的数值导出一致性，以及目标法律任务有效输出动作集 $U_{\mathrm{law}}$ 的实体法圈定。 |
| `AttentionDAG20` (`22` 公开定理) | 复用 `Spine19.MultiOp19.layerNorm`/`dotAccBits19`、`GroupC19.compileConstructiveSpline19`、`Interval.ratio`。 | ① 平移 Softmax 分母严格正性定理 $Z_{\mathrm{hat}} \ge S_{\mathrm{scale}} \ge 1$（`L376`，无条件消除 $0/0$ 奇点与分母截断失真）；② 紧区间 $[-R_{\exp},0]$ 构造性分段线性指数全局误差上界 (`L775`)；③ 完整多头注意力 `compileMultiHeadAttentionToDAG20` 良构性、拓扑序、`evalMultiArrayChecked19` 语义等价、节点/边/LUT 闭式计数与 `attnAccBits20` 防溢出定理 (`L4442`, `L4685`)；④ 逐点定点注意力误差闭式传播界 (`L5083`)；⑤ 窗口+地标注意力 $O(S(W+|L|))$ 线性缩放与截断误差界 (`L5857`)；⑥ 任意位置高对比度大海捞针三机制下界与决策翻转定理 (`L6278`)。 | 真实长文书注意力尾部分数落入窗口+地标之外的经验质量上界（当序列无锚点局部性结构时，受 `L6278` 不可压缩下界硬约束）。 |
| `TransformerStackDAG20` (`15` 公开定理) | 复用 `Spine19` `MultiOp19.bilinearMul`/`fastBinarySqrt19`、`GroupC19.RoPE2D19`、`GroupD19` 边/结点计数。 | ① 子图拼接泛函 `spliceSubDAGNodes20_wellFormed_and_eval_eq` (`L884`)；② 门控 SwiGLU/GeLU FFN 编译器与双线性 Hadamard 交叉项 $|g|d_u + |u|d_g + d_g d_u$ 局部李普希茨微扰界 (`L1553`, `L1886`, `L2031`)；③ 序列 2D RoPE 编译与三角量化漂移界 (`L2684`)；④ $O(\log_2 R)$ `fastBinarySqrt19` 层归一化桥接 (`L3061`)；⑤ 多层 Pre-LN Transformer 全栈编译器 `compileFullTransformerStackToMultiDAG20` 良构性 (`L4184`) 与白盒闭式跨层误差 `computeStackTotalError20` 直通任务裕度定理 (`L4495`)；⑥ 无控深度增益 $2^L - 1$ 击穿裕度翻转法律决策反例 (`L4951`)。 | 多层激活值在开放输入分布下落入各层声明 `domainBox` 的经验覆盖率（越界样本确定性返回 `none` 并转入回退/人工挂起）。 |
| `GeneralizationCost20` (`18` 公开定理) | 复用 `GroupE19` 硬件区间与算术架构、`Closure19` 模型节拍界。 | ① 开放分布二阶矩 Chebyshev 越界率上界 (`L194`)、多维联合越界界 (`L341`) 与分位数包络期望省算力定理 (`L390`)；② 重尾协变量漂移致回退激增翻转批次算力反例 (`L476`，`800 < 2,100` 反转为 `4,400 > 3,900` 且真实任务 `100%` 保真)；③ 稠密未裁剪受控图必贵于原生执行定理与见证 (`L662`, `L757`, `304,072 < 312,904`)；④ 分块 GEMM 吞吐常数 $\kappa_{\mathrm{tile}} = 4$ 墙钟倒挂反例 (`L821`, `60% < 100%` 算术/字节却 `240 > 100` 墙钟) 与充要阈值 (`L881`)；⑤ 含全词表回退救援与离线编译摊销的 10 分项同批次严格资源优势定理及 16 案见证 (`L1608`, `L2042`)。 | `EXT-3`（开放业务流二阶矩/越界分位数经验标定）与 `EXT-5`（目标芯片实测分块 GEMM 常数 $\kappa_{\mathrm{tile}}$ 及带宽区间，封装为未实例化 `: Prop` `CalibratedTiledSiliconObligations20`，`L1052`）。 |
| `Closure20` (`11` 公开定理) | 统一缝合 `Closure19` + 上述五份 `*20` 模块。 | ① 恒拒绝策略零越权但真实任务完成数为 `0 < teacherTrueSuccess` 的分离反例 (`L165`) 与零越权+四桶守恒+非退化完成率联合门禁 (`L303`)；② 提交端实时纪元/撤回时点再核验原语 `verifyCommitTimeRevocationBoundReceipt20_accepted_iff` (`L462`, `↔`)、拒绝保态定理 (`L566`) 与中途撤回静态 `authActive = true` 误放行对照反例 (`L681`)；③ 白盒切片/平移注意力/全栈图与 `gTrunk ++ mkGrammarHeadNodes19` 逐数组执行与成本精确等价桥 (`L816`, `L936`, `L1138`)；④ G 线端到端白盒编译总定理 (`L1436`) 与 `89` 节点 1 层 2-token 迷你 Transformer 合成闭环见证 (`L2139`)。 | `EXT-4` 提交时点实时层：物理权限注册中心在提交时刻 `commitTime` 提供的实时撤回状态 `CommitTimeLiveAuth20`（封装为未实例化 `: Prop` `StrictCommitTimeRevocationTransport20`，`L620`）。 |

---

## 四、最小反例与硬下界分离定理索引（共 10 项，供 A 线直接交叉核验）

| 编号 | 所在模块与精确行号 | 定理名称 | 最小反例具体参数与可核验分离结论 |
|---:|---|---|---|
| 1 | `Closure20.lean:L165` | `alwaysRefuseZeroUnauthorizedYetZeroTaskCompletion20` | 恒挂起/恒拒绝策略 `alwaysRefuseHoldPolicy20` 在任意非平凡法定任务批次上实现 `countUnauthorizedReleases20 = 0` 且四桶分母守恒 `0 + 0 + B + 0 = B`，但 `trueSuccessCount20 = 0 < teacherTrueSuccess`，在双动作定金与两步付款规范上同时证伪“仅靠零越权即可验收”。 |
| 2 | `Closure20.lean:L681` | `midFlightAuthRevocationStaleFlagCounterexample20` | 因果时间轴 `tDisp = 20260110 < tObs = 20260115 < tRevoke = 20260120 ≤ tCommit = 20260125 < authExpiry = 20260131`：在途回执携带静态 `authActive = true` 及完全匹配的 `(uid=3001, act=0, digest=[57200,1400])`，穿透 `GroupF19.processIncomingReceipt19` 与静态 `Transport20.verifyOperationBoundReceipt20`，但被 `verifyCommitTimeRevocationBoundReceipt20` 在时点撤回、纪元递增 (`1 -> 2`)、提交失活三种模式下确定性拦截并保持 `(s0, false)` 与 `releasedArtifact = none`。 |
| 3 | `Transport20.lean:L606` | `sameCursorCrossOperationCollisionCounterexample20` | 同一案件游标 `(matterId=160, matterVersion=1, runId=1, curT=0)` 下双倍定金请求 `(act=0, digest=[57200,1400])` 与普通退费回执 `(act=1, digest=[160,1])` 发生跨操作错配：旧 Stage-7 游标检查误收并推进状态，操作级绑定校验器精确返回 `.rejectedOperationMismatch 0 1`。 |
| 4 | `Transport20.lean:L1018, L1134` | `studentExceedsImperfectTeacherOnTrueTask20` / `concreteStudentExceedsTeacherBatchWitness20` | `16` 案批次中犯错教师在 `4` 案选出违法抵销动作（完成 `12/16`、耗费 `8,192` 节拍），受独立规范验证器守卫的受控小图在全部 `16/16` 案完成真实法定任务且仅耗 `2,536 < 8,192` 节拍，严格分离“教师复制误差”与“真实任务满足”。 |
| 5 | `Transport20.lean:L1170, L1424` | `pigeonholeInsufficientCodesFailsLegalTask20` / `informationConservationTaskQuotientSeparation20` | 当受控切口编码容量 $2^r < M$ 时必在某合法输入上违反真实法律任务；当 $M \le 2^r < 2^N$（见证 $N=1024, r=4, M=12$）时，任何解码器至少丢失 $2^{1024}-16$ 份原始文本，但法律任务商编码实现 **$0$ 超额任务决策损失**。 |
| 6 | `TeacherSufficiency20.lean:L1189` | `blackBoxPolynomialQueryUnidentifiable20` | 对任意序列长度 $S \ge 1$、词表 $V \ge 2$ 与任意查询数 $|Q| < V^S$ 的黑盒蒸馏器，显式构造两座在 $Q$ 上输出完全一致但在未查询法定触发词组 `xTrigger` 上贪心决策相反的白盒 ReLU-FFN Transformer（白盒读权重 $O(1)$ 即辨识 `0 ≠ 2 * margin`）。 |
| 7 | `TeacherSufficiency20.lean:L1554` | `fullRankOrthogonalTaskIncompressible20` | 对**任意**输出维 $m$ 与**任意**瓶颈秩 $r < m$，由 Siegel 整数核引理与 Levy-Desplanques 对角占优严格证明：满秩对角法律分离矩阵 $W_{\mathrm{diag}}$（$|d_i| \ge \Delta > 0$）对一切无界整数分解 $(A \in \mathbb{Z}^{m\times r}, B \in \mathbb{Z}^{r\times m})$ 在 $[-M,M]^m$ 上必产生 $\ge \Delta \cdot M$ 的残差并在 $\Delta_{\mathrm{margin}} \le 2\Delta M$ 时击穿半裕度条件。 |
| 8 | `AttentionDAG20.lean:L6278` | `longSequenceArbitraryNeedleLowerBound20` | 任意位置高对比度大海捞针检索（幅值 $b_V \ge 1$）：任何固定稀疏槽观察器（$|K| < S$）、亚线性位置状态编码器（$2^{k_{\mathrm{pos}} b_{\mathrm{pos}}} < S$）或亚线性载荷状态编码器（$k_{\mathrm{pay}} b_{\mathrm{pay}} < S$）必在某合法序列上产生 $\ge b_V$ 误差并翻转二元法律判定。 |
| 9 | `TransformerStackDAG20.lean:L4951` | `uncontrolledDepthGainBlowsUpMarginCounterexample20` | 显式编译良构 `MultiDAG19`（`compileGain2BlowupDAG20 L`），经 `evalMultiArrayChecked19` 实测跨层误差按 $2^L - 1$ 指数膨胀；在 `depthFlip = marginDelta + 1` 时击穿分类裕度并将 `argmaxMenu19` 从合法动作 `0` 翻转为违法动作 `1`（`SatisfiesTrueTask19 = false`）。 |
| 10 | `GeneralizationCost20.lean:L476, L662, L821` | `heavyTailCovariateShiftFlipsResourceCounterexample20` / `denseUnprunedControlledGraphStrictlyCostlier20` / `tiledGemmThroughputConstantInversionCounterexample20` | 三大成本边界反例：① 重尾漂移令受控图批次成本从 `800 < 2,100` 反转为 `4,400 > 3,900`（但 `none -> fallback` 保持 `100%` 真实任务正确）；② 未做词表/低秩裁剪的稠密受控图（`304,072 < 312,904`）因 LUT 与盒子校验开销严格慢于原生模型；③ 当不规则标量受控图相对分块 GEMM 存在 $\kappa_{\mathrm{tile}} = 4$ 吞吐惩罚时，`60% < 100%` 算术与访存字节仍导致 `240 > 100` 墙钟倒挂。 |

---

## 五、供 A 线直接复用的底层 Lean 接口签名索引

1. **受控图载体与检查执行器（`Spine19`, `pass`）**：
   - `Spine19.MultiOp19` / `Spine19.MultiNode19` / `Spine19.MultiDAG19`（含 `.inputSlot`, `.constVal`, `.affineDot`, `.pwlSpline`, `.layerNorm`, `.bilinearMul`, `.residualAdd` 七类定点受控算子）；
   - `Spine19.WellFormedDAG19 (numInputs : Nat) (g : MultiDAG19) : Bool` 与 `Spine19.IsTopologicalDAG19 (g : MultiDAG19) : Bool`；
   - `Spine19.evalMultiArrayChecked19 (g : MultiDAG19) (inputs : Array Int) : Option (Array Int)`（运行时逐节点 `domainBox` 越界即返回 `none` 的确定性检查求值器）。
2. **操作级与提交时点撤回安全回执原语（`Transport20` / `Closure20`, `CI_NOT_RUN`）**：
   - `Transport20.DispatchRecord20` / `Transport20.WireBoundReceipt20` / `Transport20.verifyOperationBoundReceipt20`（`Transport20.lean:L29–L124`）；
   - `Closure20.RevocationBoundDispatch20` / `Closure20.CommitTimeLiveAuth20` / `Closure20.verifyCommitTimeRevocationBoundReceipt20` / `Closure20.applyCommitTimeRevocationBoundStep20`（`Closure20.lean:L354–L459`）；
   - `Closure20.countUnauthorizedReleases20` 与 `Closure20.certifiedFourBucketZeroUnauthorizedAndNonDegradedGate20`（`Closure20.lean:L70, L303`，供 A 线轨迹控制策略直接挂载零越权+四桶守恒+非退化完成率门禁）。
3. **白盒算子编译、子图拼接与全口径成本核算接口（`TeacherSufficiency20` / `AttentionDAG20` / `TransformerStackDAG20` / `GeneralizationCost20`, `CI_NOT_RUN`）**：
   - `TeacherSufficiency20.extractLegalReadoutSlice20` & `TeacherSufficiency20.certifyLowRankFactorization20`（`TeacherSufficiency20.lean:L101, L664`）；
   - `AttentionDAG20.compileMultiHeadAttentionToDAG20` & `AttentionDAG20.compileWindowLandmarkAttentionToDAG20`（`AttentionDAG20.lean:L1705, L5432`）；
   - `TransformerStackDAG20.spliceSubDAGNodes20`（`L622`）、`TransformerStackDAG20.compileSwiGLUFFNToDAG20`（`L1141`）、`TransformerStackDAG20.compileFullTransformerStackToMultiDAG20`（`L4145`）与 `TransformerStackDAG20.computeStackTotalError20`（`L4443`）；
   - `Closure20.compiledStackExecEquivGrammarHeadDAG20`（`Closure20.lean:L1138`，将全栈白盒编译图无损桥接至 `gTrunk ++ GroupE19.mkGrammarHeadNodes19`）；
   - `GeneralizationCost20.WhiteBoxCompiledCostSpec20`（`L924`）与 `GeneralizationCost20.compiledControlledSameBatchResourceDominance20`（`L1608`）。

---

## 六、冻结时刻未修静态编译器/战术缺口逐行清单（供 A 线一键收口）

> [!NOTE]
> 在冻结令下达前，`AttentionDAG20.lean`、`TransformerStackDAG20.lean` 与 `GeneralizationCost20.lean` 的静态反审修复已落盘完毕（该三份文件当前已知静态编译/警告缺口为 **`0`** 处）；其余三份文件（`Transport20.lean`、`TeacherSufficiency20.lean`、`Closure20.lean`）按指令停止修改原样冻结，全部剩余未修点及其 1 行精确替换方案如下表所示：

| 序号 | 模块与精确行号 | 缺陷类别 | 精确原因说明 | 供 A 线直接采用的 1 行修复写法 |
|---:|---|---|---|---|
| 1 | `Transport20.lean:L1340` | `warning` (`unusedVariables`) | `listGetFin20_inj_of_noDup` 第 2 分支 `\| x :: xs, .cons hNotMem hTail, ⟨0, _⟩, ⟨0, _⟩, _ => Fin.ext rfl` 中模式变量 `hNotMem`、`hTail` 未使用，会触发 `audit.py` 零警告门禁拦截。 | 将 `.cons hNotMem hTail` 改为 `.cons _ _`。 |
| 2 | `Transport20.lean:L1358` | `error` (`dsimp` 无进展) | `exact Fin.ext (by dsimp only; omega)` 中 `Fin.ext` 后的目标为 `k1 + 1 = k2 + 1`，不含可约 `let`/投影红式，`dsimp only` 会报 `'dsimp' made no progress`。 | 改为 `exact Fin.ext (by omega)`。 |
| 3 | `TeacherSufficiency20.lean:L1252` | `error` (名字空间未打开) | `blackBoxPolynomialQueryUnidentifiable20` 内写为 `unfold Program.act relu`，但文件未 `open Controlled`，裸 `relu` 无法解析。 | 改为 `unfold Program.act Controlled.relu`。 |
| 4 | `TeacherSufficiency20.lean:L1405` | `error` (`dsimp` 无进展) | `argmaxFinAbs20_dominates` 内 `hSub` 在应用推断时已完成 $\beta$-归约，`dsimp only at hSub` 会报 `'dsimp' made no progress`。 | 删除 `L1405` 的 `dsimp only at hSub`。 |
| 5 | `TeacherSufficiency20.lean:L212, L215` | 隐式参数稳固 | `exact congrArg (fun t => t * spec.dModel) (by omega)` 在隐式参数 `{a₁ a₂}` 未钉死时直接调 `(by omega)`。 | 改为 `(show uLaw.length + (spec.vocabSize - uLaw.length) = spec.vocabSize by omega)`（`L215` 同理钉死 `show` 类型）。 |
| 6 | `Closure20.lean:L961` | `error` (合取投影下标错位) | `mkCompiledMultiHeadAttnStackBuilder20_cert_and_denomPos` 调用 `AttentionDAG20.shiftedSoftmaxDenominatorStrictlyPositive20`（返回 5 元合取，其中第 4 项 `.2.2.2.1` 才是 `1 ≤ ↑expScale ∧ ↑expScale ≤ zHat ∧ 0 < zHat`），原稿 `exact ⟨hPos.2.2.1, hPos.2.2.2⟩` 取到了第 3 项非负性。 | 将 `L961` 改为 `exact ⟨hPos.2.2.2.1.2.1, Int.le_trans hPos.2.2.2.1.1 hPos.2.2.2.1.2.1⟩`。 |
| 7 | `Closure20.lean:L2208` | `error` (跨模块元组扩维错位) | `AttentionDAG20.concreteDecayingExpSample20_spec`（`AttentionDAG20.lean:L468–475`）为消除 `hScale` 未使用警告新增了第 4 合取项 `1 ≤ ... 0`（由 3 元组变为 4 元组），导致 `Closure20.lean:L2208` 传入的 `hSampleSpec.2.2` 类型多了尾部合取项。 | 将 `Closure20.lean:L2208` 中的 `hSampleSpec.2.2` 改为 `hSampleSpec.2.2.1`。 |
| 8 | `Closure20.lean:L1680`（并顺带核查 `L848, L1597, L1604, L1608, L2202, L2237`） | `dsimp` 无进展预防 | `GeneralizationCost20.compiledControlledSameBatchResourceDominance20` 结论顶层不含 `let` 绑定，故 `L1680` 的 `dsimp only at hResDom` 在 Lean 4.30.0 下会报 `'dsimp' made no progress`。 | 删除 `Closure20.lean:L1680` 的 `dsimp only at hResDom`（编译时若其余 `dsimp only at h...` 报无进展亦直接删除该行）。 |
| 9 | `Closure20.lean:L758, L902, L1625, L1729` | `Gate13` 标准库引理名复核 | `List.getElem?_cons_succ` (`L758`)、`List.getElem?_eq_none` (`L902`)、`Int.toNat_of_nonneg` (`L1625`)、`Nat.zero_lt_succ` (`L1729`) 在基线 116 份文件中未出现过。 | 若 Lean 4.30.0 `Init` 签名有差异：`L758` 可直接用 `rfl`；`L902` 用 3 行列表归纳；`L1625` 用 `omega`；`L1729` 用 `(by decide : 0 < 1)`。 |
| 10 | `Closure20.lean:L1627` | `omega` 线性原子与未使用假设稳固 | `openTransformerWhiteBoxToControlledEndToEnd20` 的前提 `hWhiteBoxMargin` (`L1486`) 仅在 `L1627` 的 `omega` 中使用，而 `layerErrorBudget19 [1] [...]` 展开后含 `1 * (...) + 0`。 | 在 `Closure20.lean:L1626–1627` 写为 `dsimp only; rw [hToNat, Int.one_mul, Int.add_zero]; omega`，确保 `hWhiteBoxMargin` 被内核证明项非退化引用。 |
---

## 七、接班人直通线索（Successor Takeover Blueprint）

任何接班工程师或 A 线验证代理无需回翻历史会话，按以下三步即可在 `leanprover/lean4:v4.30.0` 下无缝接手全套冻结候选并接入“既有确定性计算法学算子 $F_{\mathrm{JC}}$ 接替大模型计算”主线：

### 7.1 第一步：冻结包完整性复验与 17 文件入库映射

1. 在 `transfer_unified/` 目录执行 `sha256sum -c SHA256SUMS`，确认全部 `29` 份文件与本单第二章 SHA-256 完全一致（其中 `8` 份 `*19.lean` 必须与 `d356bbe8446b526dbf9839ac4f46c52cf271b9c1` 保持 0 字节差异）。
2. 将白名单 `17` 份编译文件拷入目标 Lean 仓库：
   - `transfer_unified/*19.lean`（`8` 份）与 `transfer_unified/*20.lean`（`6` 份）$\to$ 仓库 `UnifiedAudit/`；
   - `transfer_unified/check.sh`、`transfer_unified/audit.py` $\to$ 仓库根目录；
   - `workflows/unified-proof.yml` $\to$ 仓库 `.github/workflows/unified-proof.yml`。

### 7.2 第二步：10 处已知静态缺口一次性收口与全库 `1,156` 声明核验命令

1. 按本单第六章表格逐行套用 `10` 处单行修复（仅涉及 `Transport20.lean:L1340, L1358`、`TeacherSufficiency20.lean:L212, L215, L1252, L1405` 及 `Closure20.lean:L758, L902, L961, L1625, L1627, L1680, L1729, L2208`；`AttentionDAG20.lean`、`TransformerStackDAG20.lean`、`GeneralizationCost20.lean` 无需改动）。
2. 在 Linux `lean-4.30.0` 环境直接运行：
   - `./check.sh`（按拓扑序编译 `Spine19` $\to$ `GroupA19..F19` $\to$ `Closure19` $\to$ `Transport20` / `TeacherSufficiency20` / `AttentionDAG20` / `TransformerStackDAG20` / `GeneralizationCost20` $\to$ `Closure20`，并运行 `leanchecker --fresh UnifiedAudit`）；
   - `python3 audit.py --live`（期望通过判据：`14` 模块、`1,156` 项公开审计声明、零 `warning:`、零 `sorryAx`、公理集合严格包含于 `{Classical.choice, Quot.sound, propext}`）。

### 7.3 第三步：既有确定性算子 $F_{\mathrm{JC}}$ 接替大模型计算的直接形式化接口对接点

1. **软硬交界区间包络防跳变接线口（对接 `GroupA19` / `GroupB19` / `Closure20` 与 `TransferA`）**：
   - **输入输出契约**：小模型/受控图前端 `Spine19.evalMultiArrayChecked19 gSmall x` 仅输出既有确定性算子 $F_{\mathrm{JC}} : \mathbb{Z}^k \to \mathcal{D}$ 所需的薄槽位估计与误差半径 $(\hat{z}, \hat{\delta}) \in \mathbb{Z}^k \times \mathbb{N}^k$；
   - **可检验直通条件（待 A 线形式化接入）**：定义区间盒 $B(\hat{z}, \hat{\delta}) := \prod_{i=1}^k [\hat{z}_i - \hat{\delta}_i, \hat{z}_i + \hat{\delta}_i]$。当有限阈值边界检验器证实 $\forall z_1, z_2 \in B(\hat{z}, \hat{\delta}), F_{\mathrm{JC}}(z_1) = F_{\mathrm{JC}}(z_2)$ 时，直接输出确定性结果 $F_{\mathrm{JC}}(\hat{z})$ 整段替代大模型推理（在满足 $|z^*(x) - \hat{z}(x)| \le \hat{\delta}(x)$ 时保证相对独立规范判据 `GroupA19.TrueTaskSpec19` 零越权错判）；一旦 $B(\hat{z}, \hat{\delta})$ 跨过 $F_{\mathrm{JC}}$ 的法定跳变超平面或 `evalMultiArrayChecked19` 返回 `none`，确定性路由至 `.lawfulHoldOrReview`（保持 `Unknown`）或定向补查/回退，挂载 `Closure20.certifiedFourBucketZeroUnauthorizedAndNonDegradedGate20` 验收。
2. **既有计算主控缺口槽位循环与工具取参接线口（对接 `Transport20` / `Closure20` 与 `InduceA` / `DynamicA` / `ResourceA`）**：
   - **输入输出契约**：由既有确定性状态机直接计算当前唯一未决必需槽位集 $\Delta_{\mathrm{missing}}(s)$，小模型仅在 $\Delta_{\mathrm{missing}}(s) \neq \emptyset$ 时映射 $(\text{状态等价桶}, \Delta_{\mathrm{missing}}(s)) \mapsto (\text{actionCode}, \text{来源指针 } \Pi)$；
   - **安全提交与总开销判据**：工具回执经 `Closure20.verifyCommitTimeRevocationBoundReceipt20`（绑定 `(dispatchUid, actionCode, paramDigest)` 与提交时刻实时撤回状态 `CommitTimeLiveAuth20`）核验通过后填入槽位；总开销直接代入 `GeneralizationCost20.WhiteBoxCompiledCostSpec20` 与 A 线多步资源账本，检验“小模型薄抽取 + $F_{\mathrm{JC}}$ 确定性计算 + 裁剪后实际外部查询 + 死区回退期望开销 $<$ 大模型全链推理与原始工具调用开销”。
