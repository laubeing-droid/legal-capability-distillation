# 候选数学原件 R11（公开脱敏版）：工具回执多态幂等恢复自动机、基于 JC 六轴诊断切片消除的小模型参数指数—线性修复与真实完成—全成本总门禁定理

> **状态与公开合规声明**：**【公开脱敏候选数学原件｜G 线单人推导，全合成数值（零私有案号/例数、零本地路径、零账号状态），未编写 `.lean`、未运行 CI（`CI_NOT_RUN` / `NOT_FORMALIZED_IN_LEAN`），可直接放入公开候选仓供 A 线独立审计与机证】**
> - **固定基线核对锚点**：
>   1. `laubeing-droid/juris-calculus` @ `df3fa396df9fb5acd1cb1d037fa745df496544aa`：`README.md`（六轴终态分类器 `6,720 -> 124` 可达终态、MCP 4 工具接口）、`compiler_core/application.py`（`_RETRYABLE_CODES` 第 `254–264` 行、`SemanticResultV4` 第 `999–1068` 行、`MissingFactRequirementV4` 第 `3185–3196` 行、独立回放校验 `BackendRouterV4.replay` 与 `IndependentCheckerV4.check` 第 `3353–3363` 行）。
>   2. `laubeing-droid/legal-math-theory-foundations` @ `13122648796be3bdfd8a61f1c8dc534f5538aa2a`：`error-maps/cn/{01_覆盖账.md,03_工程控制表.md,04_两轮合并账.md}`（文书六态 `C-B3-六态`、部分完成 `R-013/036`、重复提交幂等键 `R-041`、失败恢复禁重放已生效副作用 `R-024/051`、检索未命中禁当不存在 `C-B7-搜索未命中`、首查词面未命中转语义检索记录）、`error-maps/us/03_工程控制表.md`（`C-B3-efile` 回执 $\ne$ 入卷、`accepted` 后禁重试改走 `amend`）、`error-maps/hk/03_工程控制表.md`（`E5` 八态机：`receipt != accepted != sealed`）。
> - **唯一目的与去重声明**：已交 `20-R2` 与 `25-R7 (R7-4)` 仅解决了“授权撤销后的单调禁重入寄存器”与“独立单槽格式重试预算”；本文攻克尚未覆盖的三项小模型工具调用核心难题——**(1) 外部有副作用/多阶段工具回执（提交回执 vs 正式受理、超时未知态、批量部分成功）的零重发幂等恢复**、**(2) 多参数耦合工具在词面未命中/分页截断/量纲错位下的指数到线性约束修复**，以及 **(3) 对接 JC 六轴 124 终态的“真实完成”不可伪造审计与全生命周期物理总耗费严格占优充要判据**。

---

## 1. 缺口 GAP-R11.1：工具回执八态格、模糊超时“先查后补”与批量部分失败幂等恢复自动机

### 1.1 现有证据（既有内核已支持能力 vs 精确断点）

1. **既有内核已支持**：
   - `juris-calculus@df3fa396` `compiler_core/application.py` 已在内核内部严格区分可重试瞬态故障 `_RETRYABLE_CODES`（如 `BACKEND_TIMEOUT`、`STORAGE_IO`）与不可重试语义阻断（`ADMISSION_BLOCKED`、`MISSING_REQUIRED_FACT`），并用 `RunIdentityV4` + `replay_policy_ref` 保证内核自身确定性可回放。
2. **精确断点（小模型驱动外部法律/政务/检索/归档工具时的三类实务灾难）**：
   对照 `cn/03_工程控制表.md`（`C-B3-六态` + `状态机通用控制`）、`us/03_工程控制表.md`（`C-B3-efile`）与 `hk/03_工程控制表.md`（`E5`）：
   - **灾难 A（把传输回执冒充业务完成）**：外部工具返回 HTTP 200 `{code: "SUBMITTED_RECEIPT", id: "TX-1"}`（仅表示电子材料已上传收执，尚未经立案/登记审核 `ACCEPTED` 或 `EFFECTIVE`）。小模型看到成功状态码即宣布“已完成立案/已具备执行力”，100% 触发 `C-B3-六态` / `E5` 翻车。
   - **灾难 B（超时未知态盲目重试导致重复提交/双重扣费，或已受理后违规撤回重交）**：有副作用工具 `mut_submit` 发生网络超时 `TIMEOUT_AMBIGUOUS` 时，远端可能已落库也可能未落库；小模型无脑重发新请求会导致重复立案/重复扣款（`R-041`）；反之，当状态已达 `ACCEPTED` 后发现字段笔误，小模型若再次调用 `mut_submit` 或直接 `raw_overwrite` 而非走法定更正/补充动作 `mut_amend`（`C-ARCH-更正` / `e-file accepted 后走 amend`），直接构成程序违法。
   - **灾难 C（批量多主体/多分期调用的部分成功坍缩）**：对 $B$ 个独立子项（如 5 名共同被告送达或 5 期分期款项核验 `R-013`）发起批处理，返回 3 项 `ACCEPTED`、1 项 `TIMEOUT_AMBIGUOUS`、1 项 `REJECTED_PARAM`。小模型整批重放会污染已成功的 3 项，整批放弃则丢失进度。

### 1.2 候选数学：逐子项八态回执偏序自动机与零重发有限步收敛定理

#### 形式化回执状态偏序与三类分离算子
对批处理中的每个独立业务子项 $b \in \{1,\dots,B\}$（绑定唯一确定性幂等键 $\kappa_b := \mathrm{Hash}(\mathrm{case\_id}, \mathrm{action\_kind}, b, \mathrm{version\_seq})$），定义八态回执有向状态集：
$$\mathcal{Q}_{\mathrm{rec}} := \bigl\{\underbrace{\mathsf{Draft}}_{0},\ \underbrace{\mathsf{AmbiguousSent}}_{1},\ \underbrace{\mathsf{ReceiptIssued}}_{2},\ \underbrace{\mathsf{RejectedFixable}}_{3},\ \underbrace{\mathsf{Accepted}}_{4},\ \underbrace{\mathsf{Effective}}_{5},\ \underbrace{\mathsf{AmendedSuper}}_{6},\ \underbrace{\mathsf{HardBlocked}}_{7}\bigr\}.$$
将外部工具原语严格划分为三类互不混用的类型签名：
1. **只读状态对账探针** $\mathsf{Probe}(\kappa_b) : \text{无远端写副作用}$，查询幂等键 $\kappa_b$ 在远端的真实落库状态 $\in \{\mathsf{NotFound}, \mathsf{ReceiptIssued}, \mathsf{RejectedFixable}(e), \mathsf{Accepted}, \mathsf{Effective}, \mathsf{ProbeTimeout}\}$；
2. **前置幂等提交算子** $\mathsf{Submit}(\kappa_b, \theta_b)$：**仅允许**在确认态 $q_b \in \{\mathsf{Draft}, \mathsf{RejectedFixable}\}$ 下调用（其中从 $\mathsf{RejectedFixable}$ 修复参数为 $\theta'_b$ 时递增幂等子序号 $\kappa'_b$ 并链接 `replaces = \kappa_b`）；**严禁**在 $q_b \in \{\mathsf{AmbiguousSent}, \mathsf{ReceiptIssued}, \mathsf{Accepted}, \mathsf{Effective}\}$ 下调用！
3. **受理后法定变更/补正算子** $\mathsf{Amend}(\kappa_b^{\mathrm{parent}}, \Delta\theta_b)$：**仅允许**在 $q_b \in \{\mathsf{Accepted}, \mathsf{Effective}\}$ 且发现需更正差异 $\Delta\theta_b \ne \varnothing$（且通过人工/特别授权门禁 `C-B8-不可逆`）时调用，原记录转入历史留痕态 $\mathsf{AmendedSuper}$，新补正单独立建键演进。

定义确定性控制器 $\mathsf{Ctrl}_{\mathrm{rec}}$ 对子项向量 $(q_1,\dots,q_B)$ 的单步调度律：
- 对每个 $b \in \{1,\dots,B\}$ **独立按自身状态路由**（绝不整批重放已处 $\{2, 4, 5\}$ 的子项）：
  - 若 $q_b = \mathsf{AmbiguousSent}$（由上一次 $\mathsf{Submit}$ 超时转入）：强制只调用只读对账 $\mathsf{Probe}(\kappa_b)$；仅当 $\mathsf{Probe}(\kappa_b) = \mathsf{NotFound}$ 时才回退至 $\mathsf{Draft}$ 允许重交同一 $\kappa_b$；若返回 $\mathsf{ReceiptIssued}/\mathsf{Accepted}$ 则直接前推状态，零重发写操作！
  - 若 $q_b = \mathsf{ReceiptIssued}$ 且任务目标里程碑 $q_{\mathrm{goal}} \in \{\mathsf{Accepted}, \mathsf{Effective}\}$：禁止谎报完成，转入异步等待/轮询预算或诚实挂起 `PENDING_EXTERNAL_ACCEPTANCE`；
  - 若 $q_b = \mathsf{RejectedFixable}(e_b)$：转交第 2 节诊断参数修复器更新 $\theta_b \mapsto \theta'_b$；若参数可行域已空则转入 $\mathsf{HardBlocked}$。

---

#### 定理 R11-1（零重复副作用、零跳态伪完成与分项有界收敛定理）

**定理陈述**：
设每个子项 $b \in \{1,\dots,B\}$ 的传输超时率不超过 $p_{\mathrm{to}} \in [0, 1)$，参数可修驳回次数不超过有限域上界 $R_{\max}$，只读探针最大重试上限为 $K_{\mathrm{probe}}$。则在任意网络丢包、超时与部分子项驳回序列下，受控自动机 $\mathsf{Ctrl}_{\mathrm{rec}}$ 恒满足：
1. **（严格零重复生效副作用不变量）** 对任意子项 $b$，在远端尚未返回明确 $\mathsf{NotFound}$ 或 $\mathsf{RejectedFixable}$ 之前，针对同一业务意图发起的非幂等重复生效写操作次数**恒等于 $0$**；对已达 $\ge \mathsf{Accepted}$ 的子项，被违规覆盖或随同失败兄弟子项一并重放的概率**恒等于 $0$**。
2. **（严格零回执冒充受理伪完成）** 设目标里程碑为 $q_{\mathrm{goal}} = \mathsf{Accepted}$（或 $\mathsf{Effective}$）。控制器仅在 $\forall b \in \{1,\dots,B\},\ q_b \ge q_{\mathrm{goal}}$ 时置业务达成标志；任何停留在 $\mathsf{ReceiptIssued}$ 的子项被误报为业务完成的概率**恒等于 $0$**。
3. **（分项解耦相对整批重试的调用耗费严格节省）** 设单次子项操作基础失败（超时或需修参）概率为 $\eta \in (0, 1)$。在 $B$ 个独立子项批处理中：
   - 朴素整批全量重放策略（只要任一子项未过就重交全部 $B$ 项）不仅破坏幂等安全，且期望子项写调用总次数高达 $\frac{B}{(1 - \eta)^B}$（随批大小 $B$ **指数爆炸**！）；
   - 分项受控自动机 $\mathsf{Ctrl}_{\mathrm{rec}}$ 在无超时无驳回主路径上零额外探针开销，在一般 $\eta$ 下期望总调用次数（含超时后的只读 $\mathsf{Probe}$ 对账）仅为**关于 $B$ 的严格线性函数**：
     $$\mathbb{E}\bigl[N_{\mathrm{calls}}(\mathsf{Ctrl}_{\mathrm{rec}})\bigr] \le B \cdot \frac{1 + p_{\mathrm{to}}/(1 - p_{\mathrm{to}})}{1 - \eta_{\mathrm{param}}} = O(B).$$

**证明**：  
(1) 对子项 $b$ 的写操作调用序列做归纳：第 1 次调用 $\mathsf{Submit}(\kappa_b, \theta_b)$ 时远端无记录。若调用返回明确 $\mathsf{Accepted}/\mathsf{ReceiptIssued}$，状态升至 $\ge 2$，写入口关闭（后续若有变更仅可走显式绑定父键的 $\mathsf{Amend}$）；若调用发生传输超时，状态唯一转入 $\mathsf{AmbiguousSent}$，在此状态下控制律只允许调用无副作用的 $\mathsf{Probe}(\kappa_b)$。只有当 $\mathsf{Probe}(\kappa_b)$ 明确证实远端未落库（$\mathsf{NotFound}$）时才允许重交原幂等键 $\kappa_b$；若远端已落库，$\mathsf{Probe}$ 直接同步为 $\ge 2$，绝不发生二次独立生效提交。各子项状态寄存在积空间 $\mathcal{Q}_{\mathrm{rec}}^B$ 中分量正交更新，$q_{b'} \ge 4$ 的分量无重交转移边。  
(2) 完成谓词显式定义为 $\bigwedge_{b=1}^B (q_b \ge 4)$（或 $\ge 5$），而 $\mathsf{ReceiptIssued} = 2 < 4$，故伪完成率为 $0$。  
(3) 整批重放每轮全过概率仅为 $(1-\eta)^B$，期望轮数 $(1-\eta)^{-B}$，每次耗 $B$ 个子项操作。而分项自动机中 $B$ 个子项演化独立解耦：单次提交尝试若超时（概率 $p_{\mathrm{to}}$），期望经 $\frac{1}{1-p_{\mathrm{to}}}$ 次轻量只读 $\mathsf{Probe}$ 解析出真实结果；若因参数被驳回（概率 $\eta_{\mathrm{param}}$），至多进入下一参数修复步，由期望线性性对 $b=1,\dots,B$ 求和即得 $O(B)$ 线性上界。 $\blacksquare$

### 1.3 最小独立反例（R11-C1：$B=5$ 期分期履行核验与电子提交中的超时重发事故）

- **合成反例设置**：$B = 5$ 个子任务，单子项一次通过率 $1 - \eta = 0.8$（其中 $p_{\mathrm{to}} = 0.1$ 传输超时但远端实际已落库，$\eta_{\mathrm{param}} = 0.1$ 参数格式驳回）。
- **朴素小模型循环翻车**：第 1 轮中子项 $1,2,3$ 返回 `ReceiptIssued`（仅收执未受理）、子项 $4$ 超时（远端已落库）、子项 $5$ 参数驳回。朴素小模型要么在第 1 轮把子项 $1,2,3$ 的 `ReceiptIssued` 当“已立案生效”提前报喜，要么整批重发 $1\sim 5$ 导致子项 $1\sim 4$ 全部产生重复案号（且整批一次全过概率仅 $0.8^5 = 0.32768$，期望耗费 $5 / 0.32768 \approx \mathbf{15.26}$ 次写操作！）。
- **$\mathsf{Ctrl}_{\mathrm{rec}}$ 精确表现**：子项 $1,2,3$ 驻留 `ReceiptIssued` 等候正式 `Accepted`，子项 $4$ 调 1 次只读 `Probe` 同步回已落库收执（**零重复提交**），仅对子项 $5$ 局部修参重交，总写操作仅 $5 + 1 = \mathbf{6}$ 次，重复副作用 $= 0$。

### 1.4 验证验收与 A 线接口
- **可否证验收指标（FAC-R11.1）**：在注入 $20\%$ 随机响应超时、$30\%$“仅收执未受理”回执及 $B=10$ 批量部分驳回的混沌测试台上，重复生效写操作数 $= 0$、`ReceiptIssued` 冒充 `Accepted` 误报率 $= 0$，总调用耗费相对整批重试下降 $> 3\times$。
- **对接 JC 与 A 线接口**：封装为围绕 JC MCP 工具与外部检索/电子送达接口的确定性回执护栏 `ReceiptProgressionGuard`；A 线可在 `ReceiptAutomaton21.lean` 中对 8 态转换关系做不变式归纳机证。

---

## 2. 缺口 GAP-R11.2：对接 JC `MissingFactRequirementV4` 的小模型工具路由、分页完备性门禁与诊断切片消除参数修复

### 2.1 现有证据（既有内核已支持能力 vs 精确断点）

1. **既有内核已支持**：
   - `juris-calculus@df3fa396` `compiler_core/application.py`（第 `3185–3209` 行）在缺少必需前提事实时，已精准返回类型化缺件清单 `MissingFactRequirementV4(fact_key, rule_refs, conclusion_refs, ("typed-v4-fact-value",), ("signed-source-snapshot",), priority)` 以及明确的 `decision_reason_codes`。
2. **精确断点（小模型选工具与填参数的三大高频死结）**：
   - **死结 A（盲目选工具与词面首查未命中死循环）**：如 `error-maps/cn/04_两轮合并账.md` 实测检索记录所示，词面法规工具 `search_regulation("民事诉讼法 最新修正")` 首查返回 `0` 条命中，必须切换到语义法规工具或按修订年份窗口工具才能命中 `民诉法(2023修正)第171条`；同理，算顺延届满日必须调**含国务院调休上班周末表的法定节假日工具**（`B4-002`：调休上班的周六周日**不顺延**！），算借贷上限必须调**按合同成立日查表的 LPR 工具**（`B5-017`）。小模型常调错通用聊天/词面搜索或在首次返回空集后用完全相同的参数原地死循环重试。
   - **死结 B（分页/时间窗截断导致“未搜到当不存在”实质错判）**：工具返回第 1 页 `{hits: [...], has_more: true, next_cursor: "p2"}` 或默认仅查近 1 年窗口，小模型看到第 1 页无目标记录即断言“不存在该授权/不存在违约记录”（违反 `C-B7-搜索未命中`：**“把未命中当不存在 → 拦截，改为 UNKNOWN”**）。
   - **死结 C（多维参数耦合猜错时的指数级盲试耗费）**：设工具 $T$ 含 $d$ 个离散关键控制参数 $\theta = (\theta_1,\dots,\theta_d) \in \Omega_1 \times \dots \times \Omega_d$（例如 $\theta_1 \in$ 锚点时钟类型、$\theta_2 \in$ 金额单位 `元/万元/分`、$\theta_3 \in$ 期间日历口径 `自然日/工作日/末日顺延`、$\theta_4 \in$ 法源效力层级过滤），每维大小 $|\Omega_j| \le B$。若小模型在收到错误回执后做无状态自由重采样，参数组合空间规模为 $B^d$，极易重复生成已失败过的参数或耗尽重试预算！

### 2.2 候选数学：类型驱动工具链路由、检索完备性证书门禁与坐标切片消除的指数—线性修复定理

#### 构造 1：由 `MissingFactRequirementV4` 驱动的最小代价工具链与检索完备性门禁
1. **类型签名工具链绑定**：为每个已注册 `fact_key` 类别预编译有序工具提供者链 $\mathcal{L}_{\mathrm{tool}}(k) = (T_{k,1}, T_{k,2}, \dots, T_{k,r_k})$（按单次物理成本 $c(T_{k,1}) \le \dots \le c(T_{k,r_k})$ 升序排列：例如 `精确结构化专表查询 -> 分页游标扫全查询 -> 语义向量法规/卷宗检索`）。小模型**不自由猜测工具名**，仅在当前激活工具 $T_{k,m}$ 的受限语法参数空间内填充参数；当 $T_{k,m}$ 在完备参数下仍返回空集时，自动升级到链上下一工具 $T_{k,m+1}$。
2. **检索完备性证书门禁（`ScopeCompletenessGate`，根治 `C-B7-搜索未命中`）**：任何检索/名录工具 $T$ 返回 `0` 条目标命中时，**当且仅当**回执同时附带两项可机验完备性条件：
   $$\mathrm{Cert}_{\mathrm{exh}}(r_{\mathrm{tool}}, x) := \bigl(r_{\mathrm{tool}}.\mathrm{has\_more} = \mathsf{False}\bigr) \;\land\; \bigl(r_{\mathrm{tool}}.\mathrm{queried\_scope} \supseteq \mathrm{RequiredScope}(k, x)\bigr) \;\land\; \bigl(m = r_k\text{ 或 } T_{k,m}\text{ 为权威唯一登记库}\bigr),$$
   才允许将该槽位准入为正式否定事实 $\mathsf{ExplicitNeg}$；只要 `has_more == True`（分页未扫完且预算用尽）或查询时间窗/库范围窄于法定要求范围 $\mathrm{RequiredScope}(k, x)$，确定性门禁强制将结果锁死为 $\mathsf{DocSilent} / \mathsf{FactUnknown}$（触发 `MISSING_REQUIRED_FACT` 补证，**绝对禁止输出 `ExplicitNeg`**！）。

#### 构造 2：基于结构化错误掩码的坐标切片消除参数修复算子（`SliceElimRepair`）
设工具 $T$ 的受限参数域为积集 $\Omega^{(0)} = \Omega_1^{(0)} \times \dots \times \Omega_d^{(0)}$（$|\Omega_j^{(0)}| = B_j \ge 1$），且设存在满足工具前置契约与案件上下文不变量的真参数 $\theta^\star = (\theta_1^\star, \dots, \theta_d^\star) \in \Omega^{(0)}$。
在第 $t \ge 1$ 步，小模型在当前存活域 $\Omega^{(t-1)} = \Omega_1^{(t-1)} \times \dots \times \Omega_d^{(t-1)}$ 的语法掩码（FSM Constrained Decoding）下输出候选参数 $\theta^{(t)} = (\theta_1^{(t)}, \dots, \theta_d^{(t)}) \in \Omega^{(t-1)}$。
若工具前置校验器或服务端返回**带字段定位的结构化诊断回执** $\mathrm{Diag}(\theta^{(t)}) = (J_{\mathrm{bad}}^{(t)}, \mathcal{V}^{(t)})$，其中非空集合 $J_{\mathrm{bad}}^{(t)} \subseteq \{1,\dots,d\}$ 指出至少一个违规参数坐标 $j \in J_{\mathrm{bad}}^{(t)}$（例如 `unit_mismatch on arg 2`、`invalid_clock_anchor on arg 1`、`date_range_inverted`），且证实当前取值 $\theta_j^{(t)} \ne \theta_j^\star$，则确定性收缩存活参数域：
$$\forall j \in J_{\mathrm{bad}}^{(t)},\quad \Omega_j^{(t)} := \Omega_j^{(t-1)} \setminus \bigl\{\theta_j^{(t)}\bigr\}; \qquad \forall j \notin J_{\mathrm{bad}}^{(t)},\quad \Omega_j^{(t)} := \Omega_j^{(t-1)},$$
并将收缩后的新语法掩码 $\Omega^{(t)}$ 用于第 $t+1$ 次小模型解码（对确定性可由案件元数据唯一推算的坐标，若 $|\Omega_j^{(t)}| = 1$ 则零词元直接填入唯一存活值，无需小模型再猜！）。

---

#### 定理 R11-2（分页截断零假阴性定理与参数修复从指数 $B^d$ 到线性 $\sum (B_j - 1)$ 压缩定理）

**定理陈述**：
1. **（检索未命中零妄断保证）** 在 `ScopeCompletenessGate` 下，任何因分页截断（`has_more = True`）、词面首查未穷尽备选语义工具或时间窗收缩导致的检索零命中，被误判为正式否定事实 $\mathsf{ExplicitNeg}$ 的概率**恒等于 $0$**。
2. **（坐标切片消除的确定性有限步修复上界与严格成功放大）** 设真参数 $\theta^\star \in \Omega^{(0)}$，且每次未命中 $\theta^{(t)} \ne \theta^\star$ 时结构化诊断器均能定位至少一个错误坐标（$\varnothing \ne J_{\mathrm{bad}}^{(t)} \subseteq \{j : \theta_j^{(t)} \ne \theta_j^\star\}$）：
   - **（零重复死循环与线性最坏步数）** 对任意小模型采样分布（哪怕小模型先验严重偏向错误默认值！），`SliceElimRepair` **绝不重复提交任何已被证实错误的坐标值**，且必在至多
     $$T_{\mathrm{repair}} \le \sum_{j=1}^d \bigl(B_j - 1\bigr) \le d\,(B_{\max} - 1)$$
     次工具尝试内 **$100\%$ 精确收敛到 $\theta^\star$**！（作为对比：若无坐标定位仅做整元组黑盒排除，最坏需 $\prod_{j=1}^d B_j - 1 = B_{\max}^d - 1$ 步；若做无状态小模型独立重采样且单次猜中率为 $p_0 = \prod_{j=1}^d p_{0,j}$，即使重试 $K$ 次仍有 $(1 - p_0)^K$ 的正失败率！）
   - **（期望修复步数的精确闭合上界）** 若小模型在每个坐标 $j$ 上将真值 $\theta_j^\star$ 排在先验第 $r_j \in \{1,\dots,B_j\}$ 位，则无掩码贪心解码在 $K$ 次重试中**永远卡死在第 1 位错误值**（成功率 $= 0\%$ when $\exists j, r_j > 1$），而 `SliceElimRepair` 在贪心确定性解码下的精确修复步数恰为 $\max\text{ 到 }\sum$ 之间的确定性量：
     $$\max_{1 \le j \le d} (r_j - 1) \;\le\; T_{\mathrm{greedy}} \;\le\; \sum_{j=1}^d (r_j - 1) \qquad\text{（若诊断器每次同时报出全部错误坐标 } J_{\mathrm{bad}}^{(t)} = \{j : \theta_j^{(t)} \ne \theta_j^\star\}\text{，则精确达到下界 } T_{\mathrm{greedy}} = \max_{1 \le j \le d}(r_j - 1) \le B_{\max} - 1\text{！）}.$$

**证明**：  
1. **第 1 款证明**：若真实世界中目标记录存在于全量权威库 $\mathrm{RequiredScope}(k, x)$ 的第 2 页或另一时间段，则单页/窄窗查询返回的回执必有 `has_more = True` 或 `queried_scope \not\supseteq RequiredScope`，故 $\mathrm{Cert}_{\mathrm{exh}} = \mathsf{False}$，门禁只允许输出 $\mathsf{DocSilent}/\mathsf{FactUnknown}$，绝不进入 $\mathsf{ExplicitNeg}$。  
2. **第 2 款证明**：定义李雅普诺夫势函数 $\Phi(t) := \sum_{j=1}^d \bigl(|\Omega_j^{(t)}| - 1\bigr) \ge 0$。初值 $\Phi(0) = \sum_{j=1}^d (B_j - 1)$。因每次诊断满足 $J_{\mathrm{bad}}^{(t)} \subseteq \{j : \theta_j^{(t)} \ne \theta_j^\star\}$，真分量 $\theta_j^\star$ 永远不会被从 $\Omega_j^{(t)}$ 中删去（$\forall t \ge 0,\ \theta^\star \in \Omega^{(t)}$，故每个 $|\Omega_j^{(t)}| \ge 1$）。只要第 $t$ 步尚未命中 $\theta^\star$，必有 $|J_{\mathrm{bad}}^{(t)}| \ge 1$，且对每个 $j \in J_{\mathrm{bad}}^{(t)}$ 删去当前存活元 $\theta_j^{(t)} \in \Omega_j^{(t-1)}$ 使 $|\Omega_j^{(t)}| = |\Omega_j^{(t-1)}| - 1$，从而
   $$\Phi(t) = \Phi(t-1) - |J_{\mathrm{bad}}^{(t)}| \le \Phi(t-1) - 1.$$
   由于 $\Phi(t) \ge 0$ 单调严格递减整数，至多经 $\Phi(0) = \sum_{j=1}^d (B_j - 1)$ 次未命中后必达 $\Phi(t) = 0 \implies \Omega^{(t)} = \{\theta^\star\}$ 唯一锁定真参数！特别地，当全字段并行校验器每次返回全部错误坐标 $J_{\mathrm{bad}}^{(t)} = \{j : \theta_j^{(t)} \ne \theta_j^\star\}$ 且采用确定性先验排序解码时，坐标 $j$ 在前 $r_j - 1$ 步逐一剔除排在 $\theta_j^\star$ 之前的 $r_j - 1$ 个高先验干扰项，第 $r_j$ 次起恒锁定 $\theta_j^\star$，故全局在第 $1 + \max_j (r_j - 1)$ 次调用时所有坐标同时命中 $\theta^\star$（即修复重试次数精确为 $\max_j (r_j - 1)$）！ $\blacksquare$

### 2.3 最小独立反例（R11-C2：4 维参数工具上贪心小模型 0% 成功 vs 全字段切片修复 2 步 100% 命中）

- **合成反例设置**：调用利息与期间复合计算工具 $T$，含 $d = 4$ 个离散控制参数（锚点时钟 $B_1 = 4$、金额单位 $B_2 = 3$、日历顺延模式 $B_3 = 3$、LPR 期次品种 $B_4 = 2$，总组合数 $4 \times 3 \times 3 \times 2 = \mathbf{72}$ 种）。设小模型贪心解码（`temperature = 0`）在三个坐标上带有常见默认偏置：将锚点时钟排在第 $r_1 = 2$ 位（首选起诉日而非合同成立日）、金额单位排在第 $r_2 = 3$ 位（首选元、万元后才是分）、日历模式排在第 $r_3 = 2$ 位，品种排在第 $r_4 = 1$ 位。
- **对比结果**：
  1. **无掩码贪心重试**：每次重试面对同一提示词或泛泛报错，永远输出同一个第 1 顺位错误元组，$K = 10$ 次重试成功率 $= \mathbf{0\%}$；随机高温采样单次命中率仅 $\sim 1/72 \approx 1.4\%$；
  2. **`SliceElimRepair`（配全字段前置契约校验）**：第 1 次失败同时排除坐标 $1,2,3$ 的错误首选值，第 2 次失败排除坐标 $2$ 的次选值，第 $1 + \max(1, 2, 1, 0) = \mathbf{3}$ 次调用（仅 $2$ 次极短增量解码修复！）即 **100% 确定性锁定真参数 $\theta^\star$**！

### 2.4 验证验收与 A 线接口
- **可否证验收指标（FAC-R11.2）**：在 $d=4, \prod B_j \ge 64$ 的法律工具参数基准上，`SliceElimRepair` 重复提交同一失败参数分量的比率 $= 0\%$，在 $\le \sum(B_j - 1)$ 预算内收敛率 $= 100\%$；在分页截断检索测试中 `ExplicitNeg` 假阴性妄断率 $= 0\%$。
- **对接 JC 与 A 线接口**：直接消费 `SemanticResultV4.missing_facts`（`MissingFactRequirementV4`）驱动工具链与语法掩码更新；A 线可在 `ToolParamSliceRepair21.lean` 中机证李雅普诺夫势函数 $\Phi(t)$ 严格递减定理与并行诊断 $\max_j(r_j - 1)$ 精确步数界。

---

## 3. 缺口 GAP-R11.3：对接 JC 六轴 124 终态的“真实完成”不可伪造审计与全生命周期物理总耗费占优总定理

### 3.1 现有证据（既有内核已支持能力 vs 精确断点）

1. **既有内核已支持**：
   - `juris-calculus@df3fa396` `compiler_core/application.py` 的 `SemanticResultV4`（第 `999–1068` 行）输出闭合六轴终态向量：
     $$\sigma_{\mathrm{JC}}(r) := \bigl(\mathrm{execution\_status},\ \mathrm{decision\_status},\ \mathrm{review\_state.status},\ \mathrm{completeness\_state},\ \mathrm{interruption\_state},\ \mathrm{certificate\_kind}\bigr)$$
     （在 `6,720` 种语法笛卡尔组合中精确收束为 `124` 种合法可达终态），并由 `IndependentCheckerV4` 与 `AuditBundleStoreV4.verify_run`（第 `2878` 行）做端到端密封校验。
2. **精确断点**：
   - 在评估“计算法学 + 小模型是否真正接替了教师大模型并降低总成本”时，若评测脚本只看“程序没抛异常（`transport == success`）”或只统计“在未拒答子集上的准确率”，就会把大量的 `MISSING_REQUIRED_FACT`（由小模型漏抽或分页截断引起）、`REVIEW_ONLY_RESULT`（由无关槽位未隔离引起）、`PARTIAL`（由 `v5_mapping_incomplete` 或 `BUSINESS_PARTIAL_SCENARIOS` 引起）乃至停在 `ReceiptIssued` 的半截工具调用**混算进成功或从分母中剔除**！同时，若漏计工具重试、分页扫描、内核校验或回退大模型耗费，就会得出虚假的“省算力”结论。

### 3.2 候选数学：六轴终态四分真值审计矩阵与全生命周期物理总耗费严格占优充要定理

#### 定义 1：基于独立客观案情四划分与 JC 六轴终态的不可伪造“真实完成”判据 $\mathsf{TrueDone}$
将同法域测试分布 $\mathcal{P}_X$ 按**客观真实案卷与权威库可获得信息**（独立于任何模型能力！）唯一划分为四类互斥案件域 $\mathcal{X} = \mathcal{X}_{\mathrm{solv}} \sqcup \mathcal{X}_{\mathrm{miss}} \sqcup \mathcal{X}_{\mathrm{conf}} \sqcup \mathcal{X}_{\mathrm{disc}}$：
1. **客观完备可解域 $\mathcal{X}_{\mathrm{solv}}$**（权威卷宗+可访问工具足以唯一推出确定性规范结论 $y^\star(x)$ 且目标外部动作里程碑为 $q_{\mathrm{goal}}$）：  
   **当且仅当**满足以下全部四项硬条件时，记真实完成 $\mathsf{TrueDone}(x) = 1$（否则一律记 $\mathsf{TrueDone}(x) = 0$，**任何拒答、降级或回执未达标均记为未完成 $0$**！）：
   $$\sigma_{\mathrm{JC}}(r) = \bigl(\mathsf{COMPLETED},\ \mathsf{ACCEPTED\_FORMAL\_RESULT},\ \mathsf{not\_required},\ \mathsf{COMPLETE},\ \bot,\ \mathsf{FORMAL\_VERIFIED}\bigr)$$
   $$\land\quad \mathrm{SemanticClaims}(r) = y^\star(x) \quad\land\quad \forall b \in [1..B],\ q_b \ge q_{\mathrm{goal}} \quad\land\quad \mathrm{IndependentChecker}=\mathsf{PASS}.$$
2. **客观真缺件域 $\mathcal{X}_{\mathrm{miss}}$**（真实世界确无必需证据 $\mathcal{K}_{\mathrm{absent}}(x) \ne \varnothing$）：  
   **当且仅当** $\mathrm{decision\_status} = \mathsf{MISSING\_REQUIRED\_FACT}$ 且返回的缺失键集合满足核验完备覆盖 $\mathrm{missing\_keys}(r) = \mathcal{K}_{\mathrm{absent}}(x)$ 时记 $\mathsf{TrueDone}(x) = 1$（若输出 `ACCEPTED_FORMAL_RESULT` 则记为**凭空捏造重度缺陷** $\mathsf{FabErr}(x) = 1$）。
3. **客观法条/论辩真冲突域 $\mathcal{X}_{\mathrm{conf}}$**：**当且仅当**输出 `CONFLICT_CERTIFICATE` + `CONFLICT_VERIFIED` 并精确锚定冲突攻击边时记 $\mathsf{TrueDone}(x) = 1$。
4. **法定裁量/商业条件域 $\mathcal{X}_{\mathrm{disc}}$**：**当且仅当**输出核验法定区间 $[L(z^\star(x)), U(z^\star(x))]$ + 裁量要素清单（或 `HYPOTHETICAL_RESULT` 精确有理数守恒分布 `EXACT_FINITE_SCENARIOS / exact_truncated_convolution_v2`）且未伪造唯一点值预测时记 $\mathsf{TrueDone}(x) = 1$。

---

#### 定理 R11-3（真实完成率超越有瑕教师且全生命周期物理总耗费严格降低的充要总桥定理）

**定理陈述**：
对单次案件处理全链路，记**真实物理总耗费向量**（可按硬件标定权重折算为统一焦耳能耗、GPU 等效秒或真实货币总成本 $C_{\mathrm{total}} \in \mathbb{R}_{>0}$）为六项非负物理实测分量之和：
$$C_{\mathrm{total}}(\widehat{S}; x) := \underbrace{C_{\mathrm{sm\text{-}extract}}(x)}_{\substack{\text{小模型逐文档分治抽取}\\(\text{含注意力 FLOPs + KV HBM})}} + \underbrace{C_{\mathrm{tool\text{-}exec}}(x)}_{\substack{\text{工具链调用 + 只读对账}\\+\text{分页扫描 RTT/API}}} + \underbrace{C_{\mathrm{param\text{-}repair}}(x)}_{\substack{\text{切片消除增量解码}\\(\le \sum(B_j-1)\text{ 次短解码})}} + \underbrace{C_{\mathrm{JC\text{-}kernel}}(x)}_{\substack{\text{多时钟拆包 + SC-DRed + AAF}\\+\text{截断守恒 DP + 独立 Checker}}} + \underbrace{C_{\mathrm{audit\text{-}io}}(x)}_{\text{密封审计包存储校验}} + \underbrace{\mathbf{1}_{\mathrm{fb}}(x)\cdot C_{\mathrm{fb}}(x)}_{\substack{\text{仅在受控门禁显式挂起时}\\\text{触发的局部教师/人工兜底}}}.$$
设独立教师大模型端到端处理期望总成本为 $\overline{C}_{\mathrm{teacher}} := \mathbb{E}[C_{\mathrm{teacher}}(x)]$，其在上述四分真值审计下的期望真实完成率为 $\mathrm{Acc}_{\mathrm{teacher}} := \mathbb{E}[\mathsf{TrueDone}(T_{\mathrm{LLM}}(x))]$（其中教师因跨版本串法 `R9-1`、多文书双版叠算/调解升格 `R10-1`、裁量题输出唯一单点/商事对账 Jensen 偏差 `R10-3` 或工具回执跳态误判 `R11-1` 产生的固有结构性失误率合计记为 $\delta_{\mathrm{struct}}^{\mathrm{T}} \ge 0$）。

设接入 `R7–R11` 全套确定性算子桥的受控学生系统为 $\widehat{S}$，其前端小模型+工具修复后的残余未对齐槽位错误率为 $\varepsilon_{\mathrm{front}}$，在有解案上触发兜底回退的概率为 $q_{\mathrm{fb}}$（单次回退代价 $\le \overline{C}_{\mathrm{fb}}$）。则：
1. **（自主真实完成率严格不劣于、并在结构易错域严格超越教师的条件）**  
   因确定性内核 + `R9–R11` 结构算子将跨版本串法、双版叠算、裁量单点违规、Jensen 拐点偏差与回执跳态五类结构性错误精确清零，学生系统的无回退自主真实完成率满足
   $$\mathrm{Acc}_{\mathrm{auto}}(\widehat{S}) \ge 1 - \varepsilon_{\mathrm{front}} - q_{\mathrm{fb}};$$
   只要前端槽位+参数修复残余失误与假挂起之和满足
   $$\varepsilon_{\mathrm{front}} + q_{\mathrm{fb}} < \delta_{\mathrm{struct}}^{\mathrm{T}},$$
   受控学生系统**即便完全不调用教师回退（$\mathbf{1}_{\mathrm{fb}} \equiv 0$）**，其独立真实完成率已**严格高于教师大模型**（$\mathrm{Acc}_{\mathrm{auto}}(\widehat{S}) > \mathrm{Acc}_{\mathrm{teacher}}$）！
2. **（全生命周期物理总耗费严格下降的充分必要不等式）**  
   期望真实总耗费满足 $\mathbb{E}[C_{\mathrm{total}}(\widehat{S})] < \overline{C}_{\mathrm{teacher}}$ **当且仅当**：
   $$\overline{C}_{\mathrm{sm\text{-}extract}} + \overline{C}_{\mathrm{tool\text{-}exec}} + \overline{C}_{\mathrm{param\text{-}repair}} + \overline{C}_{\mathrm{JC\text{-}kernel}} + \overline{C}_{\mathrm{audit\text{-}io}} + q_{\mathrm{fb}}\cdot \overline{C}_{\mathrm{fb}} \;<\; \overline{C}_{\mathrm{teacher}}.$$
   特别地，定义单案基础替代净节余 $\Delta C_{\mathrm{base}} := \overline{C}_{\mathrm{teacher}} - \bigl(\overline{C}_{\mathrm{sm\text{-}extract}} + \overline{C}_{\mathrm{tool\text{-}base}} + \overline{C}_{\mathrm{JC\text{-}kernel}} + \overline{C}_{\mathrm{audit\text{-}io}}\bigr)$。当 $\Delta C_{\mathrm{base}} > 0$（由 `R8-3` 零大模型长思维链解码与 `R10-1` 逐文档注意力 $m$ 倍降阶保证），系统实现**真实总资源净节省**的显式充要运行走廊为：
   $$q_{\mathrm{fb}}\cdot \overline{C}_{\mathrm{fb}} + c_{\mathrm{step}}\cdot \mathbb{E}[T_{\mathrm{repair}}] \;<\; \Delta C_{\mathrm{base}},$$
   其中由定理 `R11-2` 知 $\mathbb{E}[T_{\mathrm{repair}}] \le \sum_{j=1}^d (B_j - 1)$ 有确定性线性封顶，由定理 `R7-2` 与 `R8-2` 知结构守恒去重算子消除了共形死区连坐导致的 $q_{\mathrm{fb}} \to 1$ 回退风暴！反之，若任务极短使 $\Delta C_{\mathrm{base}} \le 0$ 或回退率越界 $q_{\mathrm{fb}} \ge \Delta C_{\mathrm{base}} / \overline{C}_{\mathrm{fb}}$，上式反向成立，审计门禁必须诚实判定“该配置不省资源”，绝不允许用漏计 `Checker`、`Audit I/O`、重试或回退成本的虚假账单冒充降本！

**证明**：  
(1) 在四分域 $\mathcal{X}_{\mathrm{solv}} \sqcup \mathcal{X}_{\mathrm{miss}} \sqcup \mathcal{X}_{\mathrm{conf}} \sqcup \mathcal{X}_{\mathrm{disc}}$ 上，教师在发生任一结构性错误事件 $E_{\mathrm{struct}}^{\mathrm{T}}$（概率 $\delta_{\mathrm{struct}}^{\mathrm{T}}$）时均有 $\mathsf{TrueDone}(T_{\mathrm{LLM}}(x)) = 0$，故 $\mathrm{Acc}_{\mathrm{teacher}} \le 1 - \delta_{\mathrm{struct}}^{\mathrm{T}}$。对学生系统 $\widehat{S}$，由定理 `R9-1`、`R9-2`、`R10-1`、`R10-3`、`R11-1`、`R11-2` 知，当抽取前端与修复后工具回执提供的准入五值状态等于客观案卷状态（概率 $\ge 1 - \varepsilon_{\mathrm{front}}$）且未被误挂起回退（概率 $\ge 1 - q_{\mathrm{fb}}$）时，确定性内核+独立 `Checker` 在全部四类域上均精确输出唯一符合 $\mathsf{TrueDone}(x) = 1$ 的六轴终态与语义载荷。由联合界立得 $\mathrm{Acc}_{\mathrm{auto}}(\widehat{S}) \ge 1 - \varepsilon_{\mathrm{front}} - q_{\mathrm{fb}}$；当 $\varepsilon_{\mathrm{front}} + q_{\mathrm{fb}} < \delta_{\mathrm{struct}}^{\mathrm{T}}$ 时严格大于 $1 - \delta_{\mathrm{struct}}^{\mathrm{T}} \ge \mathrm{Acc}_{\mathrm{teacher}}$。  
(2) 由期望线性性对 $C_{\mathrm{total}}(\widehat{S}; x)$ 的六个可测非负分量逐项取期望，并将工具耗费拆为基础调用 $\overline{C}_{\mathrm{tool\text{-}base}}$ 与修复增量 $c_{\mathrm{step}}\mathbb{E}[T_{\mathrm{repair}}]$，移项即得充要等价不等式。 $\blacksquare$

### 3.3 最小独立反例（R11-C3：虚假“98% 准确率”账单在六轴全成本门禁下现原形 vs 结构替代真实双赢）

- **合成反例设置**：设基准含 $100$ 件客观可解多文书对账与期限核验案（$\mathcal{X}_{\mathrm{solv}}$），单案教师大模型全长推理平均耗费 $\overline{C}_{\mathrm{teacher}} = 100$ 成本单位，但因 12 件跨版本串法/双版叠算/均值代入导致教师真实完成率 $\mathrm{Acc}_{\mathrm{teacher}} = 88\%$（$\delta_{\mathrm{struct}}^{\mathrm{T}} = 12\%$）。
  - **伪降本包装基线（共形宽死区 + 拒答剔除评测）**：小模型抽取成本 $10$，但在 $60\%$ 案件上触发死区拒答（转整案回退教师 $0.60 \times 100 = 60$，另有盲目工具重试 $35$），仅在未拒答的 $40$ 件中答对 $39$ 件。若按违规口径算“覆盖子集准确率 $= 39/40 = 97.5\%$、小模型单次仅耗 $10$”，看似大胜；一旦过定理 `R11-3` 审计：自主真实完成率仅 $\mathbf{39\%} \ll 88\%$，计入重试与回退后的真实全成本为 $10 + 35 + 60 = \mathbf{105} > 100$（**既未完成任务又倒贴算力**，直接判定不通过！）。
  - **`R7–R11` 结构算子接替系统**：逐文档小模型抽取成本 $6$（`R10-1` 分治降阶），工具基础+切片线性修复成本 $4 + 2 = 6$（`R11-2`），JC 内核（多时钟+`SC-DRed`+截断守恒 DP+独立 `Checker`+审计落盘）成本 $3$，有解案回退率 $q_{\mathrm{fb}} = 3\%$（回退成本 $3$）。全口径物理总成本 $= 6 + 6 + 3 + 3 = \mathbf{18} < 100$（**真实总资源净降 $82\%$**），且无回退自主真实完成率达 $\mathbf{94\%} > 88\%$（接局部兜底后达 $97\%$），在独立正确性与全生命周期总资源两项硬指标上同时严格胜出！

### 3.4 验证验收与 A 线接口
- **可否证验收指标（FAC-R11.3）**：所有候选替代实验报表强制绑定 `SemanticResultV4` 六轴终态与上述六项物理耗费计数器，凡将 `MISSING_REQUIRED_FACT`/`REVIEW_ONLY_RESULT`/`ReceiptIssued` 计入 $\mathcal{X}_{\mathrm{solv}}$ 完成分子或漏计 `Checker`/`Audit`/`Repair`/`Fallback` 任一分量的报表一律机审驳回。
- **对接 JC 与 A 线接口**：直接建立在 `EvaluationEnvelopeV4`（`result` + `certificate` + `bundle_index`）之上，零侵入现有内核；A 线可在 `TrueCompletionCostGate21.lean` 中将其与已过 CI 的 `GeneralizationCost20` / `Closure20`（`e21cfbd5`）无缝对接，形成从可观测轨迹辨识到六轴终态成本封账的完整机证闭环。
