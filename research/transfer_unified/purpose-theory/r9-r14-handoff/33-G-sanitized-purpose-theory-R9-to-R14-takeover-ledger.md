# G 线公开脱敏候选数学原件交接总账（R9–R14 新增批次 + R7–R8 已交基线对齐）

> **状态与公开合规声明**：**【公开脱敏交接总账｜G 线单人核对生成，零私有案号/例数、零本地路径、零账号状态；本账所列数学原件全部处于候选理论状态（`CI_NOT_RUN` / `NOT_FORMALIZED_IN_LEAN` / `MEASUREMENT_NOT_RUN`），不含任何本地实务地图扩写草稿，可直接随 `27-R9..32-R14` 放入公开候选接力分支供 A 线独立审计与 Lean 4.30.0 机证】**

---

## 1. 固定权威基线与严密去重边界（绝不重证既有成果、绝不复造跨法域结构）

1. **三仓只读固定基线（全部定理均锚定于既有真实代码/文档行号与契约之上）**：
   - `laubeing-droid/juris-calculus` @ `df3fa396df9fb5acd1cb1d037fa745df496544aa`：`compiler_core/application.py`（`ApplicationV4` 唯一正式求值脊柱）、`compiler_core/applicable_law.py`（返回 `CANDIDATE` 预筛选）、`docs/contracts/RULE_PACKS.md`（签名规则包唯一锁死法域与准据法配置）、`addons/us/adapter.py`（显式声明为历史兼容壳而非完整美国法推理器）、`addons/hk/adapter.py`（三语桥接与阻断器）。
   - `laubeing-droid/legal-math-modeling` @ `806f60d020e53120e5c47ceae3738b72d0e0cd1f`：`paper/sections/08_category_rosetta.tex`（同分支观测保持组合，全流水线范畴等价仍为未证猜想）、`theory/jurisdiction_guard.py`、`data/category_rosetta/claim_mapping.csv`。
   - `laubeing-droid/legal-math-theory-foundations` @ `13122648796be3bdfd8a61f1c8dc534f5538aa2a`：`error-maps/{cn,us,hk}`（CN 649 / US 940 / HK 208 实务错法与工程控制表）及公开结题记录 `issues/23#issuecomment-8096315177`（`T23`）。
2. **与 A 线已过 CI 基线及既有 `T23` 成果的去重声明**：
   - A 线已在独立分支通过远端 CI 核验 `1,383` 项声明（含 Wave-1 `1,064` 项、Wave-2 统一审计至 `1,312` 项及 `R3/R4` 新增 `71` 项，提交 `41268adf9343fd9dbd1d59ec0b38d4b2505874bc`），并正在接续核验公开脱敏 `R7/R8`（接力提交 `8e8b5be83d3879926410a1917e366605104a9359`）。
   - 本批次 `R9–R14` **零重写** `R1–R8` 已覆盖的单规则包静态 DAG 合成、盒恒值代理槽收缩与单调撤销寄存器；对 `T23` 已完成的“已知丰富依赖五元组下的 28 项快照差量重算（含 4 项同值异源）”**仅作既有前置引用，绝不重复证明**，在 `R13-2` 中专门解决 `T23` 尚未覆盖的**“不预塞路由时如何从可访问结构化轨迹抽取并核验丰富依赖完备性，以及分离固定历史回放与现行法新排他例外”**。

---

## 2. 公开脱敏候选数学原件逐件字节与 SHA-256 核对清单（纯 LF `CR=0`，零卫生违规）

### 2.1 前一批已交公开接力基线（供交叉引用，原件字节未动）

| 序号 | 公开脱敏原件文件名 | 字节数 | 行数 | SHA-256 | 当前接力状态 |
|---|---|---:|---:|---|---|
| R7 | `25-R7-sanitized-rectification-of-R1-to-R4-and-coupled-proxy-inference.md` | `35,632` | `167` | `089099ba351e3d1b6fa48b5ff388dfc8275cd2ace88fdb6956171603016f8234` | 已在 `8e8b5be8` 移交 A 线；剩余边界前提已在 `31-R13 §4` 补齐 |
| R8 | `26-R8-sanitized-conservation-splicing-and-zero-llm-inner-loop-physics.md` | `24,147` | `131` | `486d94306bb72925f8c28f87bd3dc262f007e736853312e7b86fe400cde09f3f` | 已在 `8e8b5be8` 移交 A 线；`R8-3` 回退协方差反例已在 `31-R13 §1` 彻底修复 |

### 2.2 本批新增完成公开脱敏原件（R9–R14 共 6 份，随时可移交 A 线）

| 序号 | 公开脱敏原件文件名 | 字节数 | 行数 | SHA-256 | 核心新增定理、反例及对接的 `juris-calculus` 断点 |
|---|---|---:|---:|---|---|
| **R9** | `27-R9-session-rulepack-freeze-version-routing-and-nonmonotonic-cone-delta.md` | `42,292` | `206` | `5c3ff203e0da38dd5a7d8384864396a52d5133c0145578a50be1bc26cbfa3e02` | **定理 R9-1**（签名规则包不变下的多锚点时际版本子请求分解与 $\lceil\log_2 k\rceil$ 单调链二分时钟辨识，修复 `_select_rules` 单一 `decision_time` 断面与大模型跨版本串法）；**定理 R9-2**（对手反证撤回事实下的支持度受影响锥 `SC-DRed` 非单调增量重算 + 满足方向性论辩语义的上游祖先锥 `mapping_incomplete` 隔离，含 `stable` 语义奇环全局坍缩反例 `R9-C2b`）；**定理 R9-3**（`Undercut` vs `Rebut+Priority` vs `Fact-Downgrade` 双探针完备双射辨识） |
| **R10** | `28-R10-cross-document-epistemic-lattice-and-error-map-invariant-transfer.md` | `38,622` | `178` | `91cc7c9c07cd92d0856ade599abe57b9e63446d6da521e7e1fd0aa671eae05b7` | **定理 R10-1**（跨文档四态认知准入壁垒 $\times$ 局部修订覆盖偏序归约 + 五值缺项无损投射 + 逐文档分治注意力 $m/\gamma$ 倍降阶）；**定理 R10-2**（跨图 L0 结构机制复用判据 + 同法域零教师轨迹未见新任务子类型增量事实键 $\Delta\mathcal{K}$ 风险上界）；**定理 R10-3**（裁量合规集值投影 + `jc-business-root/1` 超 20 项争议账单免枚举 $2^W$ 世界的 $<P$ 截断稀疏卷积精确有理数守恒 DP 与 $\mathbb{Q}[x]/(x^P)$ 双路径互验） |
| **R11** | `29-R11-small-model-stateful-tool-parameter-repair-and-6axis-receipt-closure.md` | `37,307` | `186` | `2c322493b7832a2fc61cd1a988a24e7b90cac3937f7873a0163d418d1060c501` | **定理 R11-1**（外部工具逐子项八态回执自动机：杜绝 `ReceiptIssued` 冒充 `Accepted` 与批量整批重放）；**定理 R11-2**（对接 `MissingFactRequirementV4` 的检索完备性门禁 `ScopeCompletenessGate` + 独立参数坐标切片消除修复）；**定理 R11-3**（对接 `SemanticResultV4` 六轴 124 终态的四分域不可伪造 `TrueDone` 审计） |
| **R12** | `30-R12-hierarchical-truncation-retyping-and-chronological-offset-semigroup.md` | `23,670` | `137` | `134ab15993ad65986b603ea063b8652e102e004fa0fdd9f2b6d0910fb3d23353` | **定理 R12-1**（强行法超限部分无效的“截断—余量重定性本金守恒”分裂算子 `TruncateAndRetype` + 条件门控封顶 vs 保护性保留下限双探针单射辨识，解决定金超 $20\%$ 单纯截断吞本金与低工资误套 12 年封顶）；**定理 R12-2**（多期部分清偿“费用—利息—本金”非交换分段仿射冲抵半群、迟延履行日万分之 $1.75$ 与一般利息正交双轨，以及大模型“期末总减”严格虚增利息闭式偏差 $\lambda\Delta t_2\max(0, a_1 - \lambda\Delta t_1 P_0)$） |
| **R13** | `31-R13-rectification-of-R7-to-R11-conditional-tail-cost-and-trajectory-dependency-extraction.md` | `35,161` | `166` | `5b8cfbd137189790a71ec9f6e691fba5328aec11a85696fb6ebfc473734d18f4` | **【反审全面闭环专卷】** **定理 R13-1**（彻底修复 `R8-3` 困难案回退逆向选择协方差反例与 `R11-3` 上界冒充必要条件反例，确立 $\mathbb{E}[\mathbf{1}_{F^c}(R_{\mathrm{T}}-R_{\mathrm{main}})] > \mathbb{E}[\mathbf{1}_F(R_{\mathrm{main}}+R_{\mathrm{fb}}^{\mathrm{inc}}-R_{\mathrm{T}})]$ 充要恒等式、柯西—施瓦茨充分包络与并行关键路径挂钟时延）；**定理 R13-2**（与 `T23` 去重：从可观测 `(Val, Ground)` 抽取潜伏负排他门与同值异源外参依赖的完备性证书 + `FrozenReplay` vs `CurrentLawReEval` 双通道分流）；**定理 R13-3**（修复 `R11-2` 耦合参数误删真值漏洞：区分边际证伪与子立方体 Nogood 消去 + 修复 `R11-1` 超时对账所需服务端幂等/读写线性化充要前提）；**第 4 节**（固化 `R7/R8/R10` 全部显式类型前提） |
| **R14** | `32-R14-multiparty-liability-network-statutory-calendar-and-doc-anchor-verification.md` | `30,310` | `170` | `0a5315edd19ca7bf9b74e5f049937e1d33f4cc6a318ca8a428f2899a37d599d8` | **定理 R14-1**（多主体连带/按份/一般保证补充责任分层单次满足容量流网络 $\sum x_i \le P$ 与企业族冲突/承继图线性命题化接地）；**定理 R14-2**（挂载 `SemanticResultV4.temporal_result_refs` 的法定期间代数：证明美式停表累加 `Stop-Clock Tolling` 与中国《民法典》第 194 条“末六月窗口激活 + 消除日起满六月重置”在早段与末段的双向严格偏差 + 调休补班周末零误延）；**定理 R14-3**（文书起草只读句柄同态渲染与大小写/分项合计/角色反转/模板残留 $O(|D|)$ 完备拦截） |

---

## 3. 反审意见吸收对照与 A 线形式化优先级建议（防踩坑指南）

1. **资源与回退成本类定理形式化**：A 线请**直接以 `31-R13` 定理 `R13-1` 为准**（不要形式化 `26-R8` 中隐含独立假设的 $\rho + p_{\mathrm{fb}} < 1$ 作为一般充要式，也不要把 `29-R11` 中带最坏上界 $\overline{C}_{\mathrm{fb}}^{\max}$ 的不等式标为 `iff`，该上界仅标为 `Sufficient` 引理）。所有硬件数字均显式标注为参数化理论复杂度算例，不作实机测速结论。
2. **工具参数修复与回执状态机形式化**：A 线请按 **`31-R13` 定理 `R13-3`** 将 `29-R11` 的参数消去算子建为两构造子归纳类型 `Cert.MarginalBad j v | Cert.CoupledNogood C tuple_C`，并将服务端 `(S1) AtomicIdempotencyKey \lor (S2) QuiescentLinearizableRead` 作为 `R11-1` 零重复写定理的显式前提假设。
3. **截断稀疏卷积守恒 DP（`R10-3`）与非单调 Horn 受影响锥（`R9-2`）形式化**：均是纯有限离散代数/有理数定理，极其适合直接在 Lean 4.30.0 无 `sorry` 机证：
   - `R9-2` 步骤 2 种子集请采用正文证明中给出的完备入边形式 $S_{\mathrm{seed}} = (\mathrm{Cone}^+(\Delta^-) \cap F_{t+1}) \cup \{h_r : r \in \mathcal{R}_{\mathrm{fired},t},\ h_r \in \mathrm{Cone}^+(\Delta^-),\ B_r \subseteq C_{\mathrm{core}}\} \cup \Delta^+$（天然覆盖 `R9-C2a` 双路径冗余）；
   - `R10-3` 请显式携带前提 `∀ j, r_j > 0`（正整数增量单调性）与分母有理数运算类型 `Rat`，可与既有 `ExactExpressionV5` 及 `Closure20` 无缝衔接。
4. **R12 与 R14 前置自我反审边界补强（供 A 线直接纳入 Lean 前提签名，防止过强形式化）**：
   - **`R12-1`（定金/强行法截断—重定性）**：双倍返还系数 $k=2$ 仅在“收受定金方根本违约”分支激活；若给付定金方违约，系数为 $k=0$，此时 `TruncateAndRetype` 精确给出 $0\cdot v_{\mathrm{prim}} + 1\cdot v_{\mathrm{res}} = \max(0, v - U)$（买方仅没收法定 $20\%$ 上限内定金，超额预付部分仍依法退还，同样严格优于单纯没收全部 $v$！）；主合同 $20\%$ 上限在奇分金额上须显式绑定向下/四舍五入取整规则；`B5-039` 高工资 12 年封顶仅适用于 2008 年后高工资段，跨 2008 年旧工龄段依过渡条款与地域口径分算。
   - **`R12-2`（逐笔时点先息后本冲抵）**：单笔中途还款偏差闭式在**允许中途超付**的一般情形下须写为截断上界形式 $D_{\mathrm{naive}} - D_{\mathrm{exact}} = \lambda \Delta t_2 \min\bigl(P_0,\ \max(0, a_1 - \lambda \Delta t_1 P_0)\bigr)$（防止 $a_1 > P_0 + \lambda\Delta t_1 P_0$ 时本金减成负数）；若债务人同时负有多笔独立主债务，须先走《民法典》第 560 条多债抵充序（到期优先 $\to$ 缺乏担保优先 $\to$ 负担较重优先 $\to$ 到期先后 $\to$ 按比例）定位目标债项，再在该债项内走第 561 条“费用 $\to$ 利息 $\to$ 主债务”瀑布。
   - **`R14-1`（多主体分层清偿与企业冲突图）**：外部债权人单次满足上限 $\sum_i x_i \le P$ 与连带债务人清偿后**内部追偿份额分配**属于前后两个独立法律阶段，不得混同；企业族利益冲突图闭包命中仅触发**强制拦截自动接案并转人工合伙人/伦理审查**（审查书面知情同意豁免与隔离墙有效性），绝不自动判定豁免有效。
   - **`R14-2`（法定期间与末六月窗口重置中止）**：公历加减 6 个月算子 $\oplus_{6\mathrm{m}}(b)$（如月底无对应日取该月最后一日）天数在 $[181, 184]$ 间浮动且不满足严格结合律，Lean 形式化应将 $\oplus_{6\mathrm{m}}$ 抽象为满足 $\forall b,\ 181 \le \oplus_{6\mathrm{m}}(b) - b \le 184$ 的单调日历函数（只要障碍起点 $a > T_0 - 181$，仍有 $\oplus_{6\mathrm{m}}(b) - (T_0 + b - a) \ge 181 - (T_0 - a) > 0$ 严格成立！）；若多个中止障碍区间在最后六个月内重叠并存，原因消除日取并集右端点 $\max_r b_r$ 而非逐个叠加。
   - **`R14-3`（文书句柄渲染与一致性门禁）**：Aho–Corasick 黑名单扫描仅保证已知模板占位符与历史黑名单零残留；对未知新编造实体名的完备阻断依赖于**生成端封闭句柄语法掩码（禁止自由文本区输出裸数值与未注册主体名）**与后验扫描的联合使用。
5. **未验证与外部法源边界声明**：所有候选原件中的具体法条效果均须在实际运行时通过 `VerifiedRulePackV4` 已核签名快照与 `SourceServiceV4` 准入，任何未核实外部费率、未公布未来年度节假日表、未经实机测量的参数化硬件复杂度估计或存在个案实质裁量的比较（如从旧兼从轻不可比情形）一律保留 `MISSING / PENDING_LEGAL_JUDGMENT / UNKNOWN / MEASUREMENT_NOT_RUN`，绝不硬编码进数学内核。
