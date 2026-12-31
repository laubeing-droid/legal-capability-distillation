# 候选数学原件 R15（公开脱敏版）：面向脱敏卷宗的内核语义保持同态不变量（含日期平移与金额缩放刚性不可能定理）及前置程序门短路—信息价值最优停时定理

> **状态与公开合规声明**：**【公开脱敏候选数学原件｜G 线单人推导，全合成数值（零私有案号/例数、零本地路径、零账号状态），未编写 `.lean`、未运行 CI、未做实机硬件测速（`CI_NOT_RUN` / `NOT_FORMALIZED_IN_LEAN` / `MEASUREMENT_NOT_RUN`），可直接放入公开候选仓供 A 线独立审计与机证】**
> - **固定基线核对锚点**：
>   1. `laubeing-droid/juris-calculus` @ `df3fa396df9fb5acd1cb1d037fa745df496544aa`：`compiler_core/application.py`（`ApplicationV4._select_rules` 施行区间不等式、`FactAdmissionServiceV4` 闭合命题键、`ExactExpressionV5` 精确算术、`SemanticResultV4` 六轴终态）。
>   2. `laubeing-droid/legal-math-theory-foundations` @ `13122648796be3bdfd8a61f1c8dc534f5538aa2a`：`error-maps/cn/{01_覆盖账.md,03_工程控制表.md}`（`C-B6-身份ID` 校验位与同名不同号、`B4-002` 国办调休节假日表、`B5-017` LPR 历史期次表、`B5-055` 诉讼费分段累进算式、`B5-039` 社平工资三倍封顶、`C-B3-前置/管辖` 程序前置拦截、`C-B8-成本` 诉讼/鉴定成本与风险权衡披露）及公开结题记录 `issues/23#issuecomment-8096315177`（`T38` 固定有限世界自适应查询树基线，本文严格不重证该有限夹具）。
> - **唯一目的与去重声明**：解决真实法律工作流中两项尚未在 `R1–R14` 覆盖的关键数学难题——**(1) 当案卷材料先经隐私脱敏变换再送入“小模型抽取 + `ApplicationV4` 正式推理”时，哪些脱敏变换会静默篡改法律结论（证明医疗/通用 NLP 常用的“统一随机平移日期”与“统一比例缩放金额”在计算法学下具有刚性不可能性！），以及如何构造 100% 保持内核语义同构的最小脱敏商同态**；**(2) 在开放世界多步取证/鉴定工具链上，如何严格分离“不可用经济代价跳过的法定前置程序门短路序”与“受争议标的额约束的经济信息价值（EVOI）停时边界”**。

---

## 1. 缺口 GAP-R15.1：脱敏变换与 `ApplicationV4` 推理可交换的充要同态条件及“日期平移/金额缩放”刚性不可能定理

### 1.1 现有证据（既有工程控制要求 vs 脱敏—推理级联断点）

1. **既有证据**：
   - 在合规法律 AI 流程中，原始多文书卷宗 $\mathcal{M}$ 在进入外层小模型抽取前常经过脱敏器 $\mathcal{A}_K : \mathcal{M} \to \widetilde{\mathcal{M}}$ 处理；同时下游确定性管道（`R8-2` 流水号六元组去重、`R9-1` 多时钟版本路由、`R10-1` 跨文书修订覆盖、`R12-1/2` 封顶截断与分段冲抵、`R14-1` 企业冲突/承继图、`R14-2` 调休周末期间顺延、`C-B6-身份ID` 证件校验位、`B5-055` 分段累进诉讼费）依赖严格的代数与关系谓词。
2. **精确断点（通用 NLP 脱敏器直接导致计算法学实质错判的三大机制）**：
   - **机制 1（非单射掩码坍缩与跨文书无状态重命名断裂）**：把甲公司、乙公司均替换为无编号 `[某公司]`（非单射：$A \ne B \implies \tilde{A} = \tilde{B}$），导致 `R14-1` 误判原被告混同或利益冲突自环、`R8-2` 误判收付款同户冲销；反之，若逐篇文档各自从 `当事人1` 重新编号（非函数：同一主体在主合同叫 `甲方1`、在补充协议叫 `公司1`），则直接打断 `R10-1` 跨文书修订偏序与 `R8-2` 同户流水守恒！
   - **机制 2（HIPAA 式“统一随机日期平移 $t \mapsto t + \Delta$”静默推翻法律结论）**：医疗与通用文本脱敏广泛采用“全卷日期统一加减常数天 $\Delta \ne 0$”以保留事件间隔 $t_2 - t_1$。然而中国法规则包中的施行切点 $t^\star$（如 `2026-03-01` 新仲裁法、`2020-08-20` LPR 改革）、每月 LPR 报价期次表（`B5-017`）与国务院年度节假日/调休补班表 $\omega_{\mathrm{work}}(t)$（`B4-002`）**均锚定在绝对公历坐标上，不具备平移不变性**！平移 $+10$ 天即可把旧法有效利息变成新法超限无效，或把落在调休上班周六的合法上诉改成顺延至周一导致误判未逾期！
   - **机制 3（统一乘数缩放金额 $v \mapsto \alpha v$ 击穿非齐次分段累进与固定法定阈值）**：统一乘以常数 $\alpha \ne 1$ 虽保持齐次线性比例（如定金 $20\%$ 上限 $\alpha D \le 0.20 (\alpha M)$），但彻底击穿**非齐次分段常数阈值**（如 `B5-055` 财产案件受理费 1 万/10 万/20 万/50 万/100 万分段累进率、级别管辖标的门槛、`B5-039` 当地社平工资三倍固定常数线）！

### 1.2 候选数学：类型化商同态精确交换定理与日期/金额刚性不可能性定理

#### 形式化定义：内核语义可逆共轭交换律
设多文书归约 + 内核求值复合算子为 $\Psi_{\mathcal{P}} := \mathrm{ApplicationV4}(\mathcal{P}, \cdot) \circ \mathcal{R}_{\mathrm{doc}}$，其输出包含规范判定状态、数值结论、期间届满日及绑定到主体/凭证标识符的结构化证明图。称带会话密钥 $K$ 的卷宗脱敏算子族 $\mathcal{A}_K = (\pi_{\mathrm{id},K},\ \phi_{\mathrm{date},K},\ \phi_{\mathrm{amt},K})$（分别作用于标称身份/账号/流水号空间 $\mathcal{I}$、离散公历日期轴 $\mathbb{Z}_{\mathrm{date}}$ 与最小币值金额轴 $\mathbb{Z}_{\ge 0}$）对规则包族 $\mathfrak{P}$ 是**内核语义精确保持同态（Kernel-Semantics-Preserving Homomorphism）**，当且仅当存在仅依赖密钥 $K$ 的逆重标定映射 $\mathcal{D}_K^{-1}$，使得对一切规则包 $\mathcal{P} \in \mathfrak{P}$ 与一切合法卷宗 $\mathcal{M}$：
$$\mathcal{D}_K^{-1}\Bigl(\Psi_{\mathcal{P}}\bigl(\mathcal{A}_K(\mathcal{M})\bigr)\Bigr) = \Psi_{\mathcal{P}}(\mathcal{M}).$$

---

#### 定理 R15-1（标称标识符全卷双射充分性、日期平移/金额缩放刚性不可能定理与句柄分裂零泄露架构）

**定理陈述**：
设中国法规则包族 $\mathfrak{P}_{\mathsf{CN}}$ 至少包含：(a) 一条带有限施行切点 $t^\star \in \mathbb{Z}_{\mathrm{date}}$ 的时际规则或至少一个非周期调休节假日表 $\omega_{\mathrm{work}}$；(b) 一条带非零有限常数阈值 $\tau > 0$ 的封顶/管辖/分段累进规则（如 $\Phi_\tau(v) = \mathbf{1}[v \le \tau]$ 或分段斜率变化点 $\tau$）。则：

1. **（日期与金额的绝对刚性不可能性定理——严禁对进入内核的日期与金额做平移或缩放）**  
   对任意满足上述最小现实条件的规则包族 $\mathfrak{P}_{\mathsf{CN}}$，若 $\mathcal{A}_K$ 对 $\mathfrak{P}_{\mathsf{CN}}$ 是内核语义精确保持同态（其中规范布尔/状态判定分量在 $\mathcal{D}_K^{-1}$ 下必须恒等不变），则其日期变换与金额变换**唯一退化为恒等映射**：
   $$\forall t \in \mathbb{Z}_{\mathrm{date}},\quad \phi_{\mathrm{date},K}(t) = t; \qquad \forall v \in \mathbb{Z}_{\ge 0},\quad \phi_{\mathrm{amt},K}(v) = v!$$
   换言之，**任何非恒等日期平移 $\phi_{\mathrm{date}}(t) = t + \Delta\ (\Delta \ne 0)$（乃至任意非恒等双射）与任何非恒等金额缩放/单调变换 $\phi_{\mathrm{amt}}(v) \ne v$，都必在至少一个合法卷宗上使 `ApplicationV4` 产出相反的布尔/六轴法律裁决**！
2. **（标称标识符的全卷格式保持双射同态充要定理）**  
   当 $\phi_{\mathrm{date},K} = \mathrm{id}$、$\phi_{\mathrm{amt},K} = \mathrm{id}$（对于内嵌出生日期/行政区划码的身份证号，先将其拆解为“受控年龄/管辖属性槽 + 纯标称身份句柄”两个正交分量！）时，$\mathcal{A}_K$ 保持 `R8–R14` 全部跨文书修订归约（`R10-1`）、流水号六元组守恒去重（`R8-2`）、企业族冲突/承继图闭包（`R14-1`）及格式校验位门禁（`C-B6-身份ID`）的**充分必要条件**是：标称映射 $\pi_{\mathrm{id},K} : \mathcal{I} \to \mathcal{I}_{\mathrm{pseudo}}$ 在**整卷会话域 $\mathcal{M}$ 内（跨全部 $m$ 份文档统一密钥 $K$）是按实体类别与校验位同余类分层的严格双射（Type- & Checksum-Preserving Session Bijection）**：
   $$\forall u, v \in \mathcal{I}(\mathcal{M}),\quad \bigl(\pi_{\mathrm{id},K}(u) = \pi_{\mathrm{id},K}(v) \iff u = v\bigr) \;\land\; \bigl(\mathrm{Type}(u) = \mathrm{Type}(\pi_{\mathrm{id},K}(u))\bigr) \;\land\; \bigl(\mathrm{ValidCheckDigit}(u) \iff \mathrm{ValidCheckDigit}(\pi_{\mathrm{id},K}(u))\bigr).$$
3. **（云端不可信小模型抽取场景下的“本地正则预封存句柄分裂”局部不变走廊）**  
   若连精确日期与精确金额亦禁止暴露给远端不可信小模型（仅允许在本地受控 `ApplicationV4` 内核可见）：
   - **完全精确通道（句柄分裂协议 `SplitHandleExtract`）**：本地确定性词法扫描器先将全文日期字面量与金额字面量提取存入本地密钥表 $K_{\mathrm{lit}}$，在送往远端小模型的文本中替换为类型化顺序句柄 `@DATE_1, @AMT_1`；小模型仅抽取语义角色绑定（如 `contract_formation_date := @DATE_1`, `paid_deposit := @AMT_2`），返回本地后由 `FactAdmissionServiceV4` 解引用还原真值送入 `ApplicationV4`，实现**远端零日期/零金额数值暴露且本地求值 100% 精确无损**！
   - **若必须在脱敏文本上直接运行日期/金额规则的局部充要安全胞腔**：非恒等扰动 $(\tilde{t}, \tilde{v})$ 不改变特定案件裁决的充要条件是 $(\tilde{t}, \tilde{v})$ 与原值 $(t, v)$ 落在由当前激活规则包全体施行切点、LPR 期次边界、节假日连续工作/休假同态块及全体金额分段阈值共同切割出的**同一个局部常数等价胞腔（Cell）**且保持全部内部差值与求和守恒方程。

**证明**：  
1. **第 1 款证明**：  
   - *日期刚性*：设存在 $t_1 \ne t_2$ 使 $\phi_{\mathrm{date}}(t_1) = t_2$。无损设 $t_1 < t_2$（若 $t_1 > t_2$ 对称取切点 $t^\star = t_1$）。在含施行切点 $t^\star = t_2$ 的规则包 $\mathcal{P}_{t_2}$（规则在 $t < t_2$ 输出 $0$，在 $t \ge t_2$ 输出 $1$）下，取单事实卷宗 $t_{\mathrm{act}} = t_1 < t_2$：原卷真值 $\Psi_{\mathcal{P}_{t_2}}(\mathcal{M}) = 0$，而脱敏后日期变为 $\phi_{\mathrm{date}}(t_1) = t_2 \ge t_2$，输出 $\Psi_{\mathcal{P}_{t_2}}(\mathcal{A}_K(\mathcal{M})) = 1 \ne 0$！由于布尔裁决状态 `0/1`（如 `Valid` vs `Invalid`）与标识符重命名无关，$\mathcal{D}_K^{-1}$ 无法在不预知原真值的情况下翻转布尔结论，矛盾！故必有 $\forall t,\ \phi_{\mathrm{date}}(t) = t$。  
   - *金额刚性*：设存在 $v_1 \ne v_2$ 使 $\phi_{\mathrm{amt}}(v_1) = v_2$。若 $v_1 < v_2$，取阈值 $\tau = v_1 \ge 0$ 的封顶/门槛判据 $\mathbf{1}[v \le v_1]$，原卷 $\mathbf{1}[v_1 \le v_1] = 1$，脱敏后 $\mathbf{1}[v_2 \le v_1] = 0 \ne 1$；若 $v_1 > v_2 \ge 0$，取阈值 $\tau = v_2$ 的判据 $\mathbf{1}[v \le v_2]$，原卷 $\mathbf{1}[v_1 \le v_2] = 0$，脱敏后 $\mathbf{1}[v_2 \le v_2] = 1 \ne 0$！故必有 $\forall v \in \mathbb{Z}_{\ge 0},\ \phi_{\mathrm{amt}}(v) = v$。  
2. **第 2 款证明**：`R8-2`、`R10-1`、`R14-1` 与 `ApplicationV4` 对标称标识符 $u \in \mathcal{I}$ 执行且仅执行三类运算：相等性测试 $u \stackrel{?}{=} v$、实体类型校验 $\mathrm{Type}(u)$ 与校验位合法性测试 $\mathrm{ValidCheckDigit}(u)$。必要性：若非单射（$\exists u \ne v, \pi(u)=\pi(v)$），在 $u$ 为原告、$v$ 为被告的卷宗上触发虚假主体混同/冲突自环；若跨文书不一致（非单值函数），同一补充协议 `amends_tx_id` 失配打断 `R10-1`；若破坏校验位真值，`C-B6-身份ID` 门禁翻转。充分性：在保持类型与校验位真值的全卷双射 $\pi_{\mathrm{id},K}$ 下，一切关系图与等价类划分同构（$\mathcal{G}(\mathcal{A}_K(\mathcal{M})) \cong_{\pi_{\mathrm{id},K}} \mathcal{G}(\mathcal{M})$），输出中的标识符引用经逆双射 $\pi_{\mathrm{id},K}^{-1}$ 还原后逐位相等。  
3. **第 3 款证明**：句柄分裂协议中语义槽位映射与字面量解引用复合恒等：$\mathrm{Deref}_{K_{\mathrm{lit}}}(\texttt{@LIT\_r}) \equiv \mathrm{lit}_r$，故进入 `ApplicationV4` 的输入字节与未脱敏本地直抽完全相同。 $\blacksquare$

### 1.3 最小独立反例（R15-C1：日期整体平移 $+7$ 天与金额缩放 $0.5\times$ 双双推翻中国法真实裁决）

- **合成反例设置**：
  1. **日期平移翻车**：某借贷合同成立于 `2020-08-15`（当时适用旧 24% 司法保护上限），约定年利率 $18\%$（合法有效）；送达一审判决后第 15 日原末日落在某年调休补班周六（`B4-002`，不顺延，次周一提交即逾期）。脱敏器将全卷日期统一平移 $+7$ 天后，合同成立日变成 `2020-08-22`（越过 `2020-08-20` 四倍 LPR $15.4\%$ 新规切点！），内核将合法的 $18\%$ 利息错误截断为 $15.4\%$，同时上诉末日移出调休周六产生虚假有效期！
  2. **金额缩放翻车**：某财产纠纷标的额 $100$ 万元，按 `B5-055` 阶梯累进真实案件受理费为 $13,800$ 元（占比 $1.38\%$）。脱敏器将全卷金额统一乘以 $0.1$ 缩为 $10$ 万元，算出受理费 $2,300$ 元，逆乘 $10$ 还原得 $\mathbf{23,000}$ 元 $\ne 13,800$ 元（误差高达 $+66.7\%$）！而定理 `R15-1` 句柄分裂协议在远端零暴露下精确算出 $13,800$ 元。

### 1.4 验证验收与 A 线接口
- **可否证验收指标（FAC-R15.1）**：在跨新旧法切点、调休补班日、诉讼费五段累进及双主体同日流水的复合卷宗集上，全卷校验位保持双射 + 句柄分裂协议的 `DeAnon(Eval(Anon(M))) == Eval(M)` 精确同构率 $= 100\%$，远端文本中真实姓名/证件号/精确金额/精确日期裸露率 $= 0\%$。
- **对接 JC 与 A 线接口**：直接作为脱敏工作区与 `FactAdmissionServiceV4` 之间的前置同态适配器契约；A 线可在 `AnonymizationHomomorphism21.lean` 中机证定理 `R15-1` 的刚性恒等引理与关系图双射同构定理。

---

## 2. 缺口 GAP-R15.2：法定前置程序门优先短路序与受标的额约束的证据调查信息价值（EVOI）最优停时定理

### 2.1 现有证据（既有公开基线与实务断点）

1. **既有证据与去重**：
   - 公开记录 `T38` 已在 8 世界固定布尔表上验证了确定性最小代价完备决策树优于全查全部槽位。
   - `R4` 与 `R7-5` 给出了在**必须求出精确唯一定值（直至盒内恒值或查尽全部缺失槽）**前提下的区间收缩查询循环。
2. **精确断点**：
   - 对照 `error-maps/cn/03_工程控制表.md`（`C-B3-前置/管辖` 程序一票否决拦截 vs `C-B8-成本`：“诉讼费/鉴定/保全/执行不能：建议未列成本与风险 $\to$ 提示”）：在真实法律代理与取证工具链中，存在两类性质截然不同的外部查询/取证动作：
     1. **一票否决前置程序/适格/除斥门查询** $\mathcal{Q}_{\mathrm{gate}}$（如工商主体是否已注销无承继人 `C-B1-公司态`、是否存在有效仲裁协议排除法院主管 `C-B3-仲裁协议`、除斥期间是否已届满 `C-B4-时效`）：只要其中任一门输出阻断值 `0`，整个实体给付请求直接归零/驳回，**后续一切高昂的实体金额对账与司法鉴定查询全部作废**！小模型常在未查低成本工商/管辖门之前，先发起了高耗时高成本的长账单核验或鉴定申请！
     2. **高成本实体辅助查明动作** $\mathcal{Q}_{\mathrm{econ}}$（如针对某一附带瑕疵分项申请专项司法鉴定，鉴定费 $c_q = 15,000$ 元，而该附带分项的最大可能争议差额仅为 $\Delta V_{\max} = 8,000$ 元！）：只顾“消除一切 `Unknown`”的机械完备查询器会不计代价发起鉴定，造成**取证费用倒挂于最大胜诉增益**的严重代理失职（违反 `C-B8-成本`）！

### 2.2 候选数学：前置否决门比率排序短路定理与净信息价值（Net-EVOI）停时包络定理

#### 定理 R15-2（串行否决门 Smith 比率最优短路序与受标的约束的诚实区间停时准则）

**定理陈述**：
1. **（一票否决前置门与实体查询的最优短路排序律）**  
   设某诉请的成立逻辑具有合取门控结构 $Y(x) = \bigl(\prod_{i=1}^g G_i(x)\bigr) \cdot M(x)$，其中 $G_1,\dots,G_g \in \{0, 1\}$ 为相互独立的法定前置适格/主管/期间门（任一 $G_i = 0$ 即确定性驳回/拦截 $Y = 0$），$M(x)$ 为实体金额计算子图（总查明期望代价 $C_M > 0$，仅在 $\prod_{i=1}^g G_i = 1$ 时有意义）。设查询第 $i$ 个前置门 $G_i$ 的物理/工具成本为 $c_i > 0$，其先验拦截（$G_i = 0$）概率为 $q_i := \Pr[G_i = 0] \in (0, 1)$。  
   则在**一切**保证无漏检前置门的串行查询排列 $\pi \in S_g$（且仅在全部 $G_i = 1$ 后才执行实体计算 $M$）中，使端到端期望总查询耗费
   $$\mathbb{E}\bigl[C(\pi)\bigr] = \sum_{k=1}^g c_{\pi(k)} \prod_{r=1}^{k-1} (1 - q_{\pi(r)}) + C_M \prod_{i=1}^g (1 - q_i)$$
   **全局最小**的**充分必要条件**是按**单位成本拦截率（Kill-Rate per Unit Cost）非增序**执行短路查询：
   $$\frac{q_{\pi(1)}}{c_{\pi(1)}} \;\ge\; \frac{q_{\pi(2)}}{c_{\pi(2)}} \;\ge\; \dots \;\ge\; \frac{q_{\pi(g)}}{c_{\pi(g)}},$$
   且将全部满足 $\frac{q_i}{c_i} > 0$ 的前置否决门置于任何不可短路的正成本实体子图 $M$ 之前（只要 $c_i < q_i C_M$，前置查 $G_i$ 比先算 $M$ 严格省耗 $\Delta = q_i C_M - c_i > 0$）！
2. **（经济调查动作的净信息价值停时边界与 `COST_BOUNDED_INTERVAL` 诚实交付定理）**  
   在前置法定门全部通过（$\prod_{i=1}^g G_i = 1$）后，设当前知识状态 $\mathcal{I}_t$ 下剩余未决实体槽位诱导的合法给付区间为确定性紧区间 $[\underline{V}(\mathcal{I}_t),\ \overline{V}(\mathcal{I}_t)]$（区间跨度 $\Delta V_t := \overline{V}(\mathcal{I}_t) - \underline{V}(\mathcal{I}_t) \ge 0$）。对任一可选商业/鉴定取证动作 $q \in \mathcal{Q}_{\mathrm{econ}}$（真实取证成本为 $c_{\mathrm{inv}}(q) > 0$，且该动作**不属**法院强制依职权必查的资格/合规门 $\mathcal{Q}_{\mathrm{gate}}$）：
   - 观测 $O_q$ 所能带来的**完美信息最大可能决策净增益上界**严格受控于当前区间跨度：
     $$\mathrm{EVOI}(q \mid \mathcal{I}_t) := \mathbb{E}_{O_q \mid \mathcal{I}_t}\Bigl[\max_{a \in \mathcal{A}} \mathbb{E}[U(a, V) \mid \mathcal{I}_t, O_q]\Bigr] - \max_{a \in \mathcal{A}} \mathbb{E}[U(a, V) \mid \mathcal{I}_t] \;\le\; L_U \cdot \Delta V_t,$$
     其中 $L_U > 0$ 为委托人收益函数对给付金额的利普希茨常数（风险中性净回收下 $L_U = 1$）。
   - 因此，当剩余一切可选经济取证动作均满足**成本倒挂判据**
     $$\forall q \in \mathcal{Q}_{\mathrm{econ}}(\mathcal{I}_t),\quad c_{\mathrm{inv}}(q) \;>\; L_U \cdot \Delta V_t$$
     时，**任何继续调取子集 $\varnothing \ne S \subseteq \mathcal{Q}_{\mathrm{econ}}$ 的策略，其包含取证成本在内的委托人期望净收益均严格劣于立即停止取证**！此时系统的唯一合规最优输出为：停止自动发起高成本取证，返回密封确定性区间 $[\underline{V}(\mathcal{I}_t), \overline{V}(\mathcal{I}_t)]$ + 成本倒挂披露清单 `{(q, c_inv(q), max_gain <= L_U * \Delta V_t)}` + 决策状态 `REVIEW_ONLY_RESULT`（交委托人知情自决 `C-B8-成本`，**既不盲目烧钱鉴定，也不伪造单点 `ACCEPTED_FORMAL_RESULT`**）！

**证明**：  
1. **第 1 款证明（邻项交换论证）**：任取排列 $\pi$ 中相邻两项 $u = \pi(k),\ v = \pi(k+1)$，记前缀存活概率为 $P_{k-1} := \prod_{r=1}^{k-1}(1 - q_{\pi(r)}) > 0$。交换 $u, v$ 仅改变第 $k$ 与第 $k+1$ 项的期望耗费，后缀存活积 $P_{k-1}(1-q_u)(1-q_v)$ 及 $C_M$ 项完全不变！交换前后的局部期望差为：
   $$\mathbb{E}[C(\pi)] - \mathbb{E}[C(\pi_{u \leftrightarrow v})] = P_{k-1}\Bigl[\bigl(c_u + (1 - q_u)c_v\bigr) - \bigl(c_v + (1 - q_v)c_u\bigr)\Bigr] = P_{k-1}\bigl(q_v c_u - q_u c_v\bigr) = P_{k-1} c_u c_v \left(\frac{q_v}{c_v} - \frac{q_u}{c_u}\right).$$
   故 $\mathbb{E}[C(\pi)] \le \mathbb{E}[C(\pi_{u \leftrightarrow v})] \iff \frac{q_u}{c_u} \ge \frac{q_v}{c_v}$。由有限全序置换群冒泡可达性，该比率非增序为全局最优的充要条件。同理，对比“先查 $G_i$（通过才算 $M$）”耗费 $c_i + (1-q_i)C_M$ 与“先算 $M$ 再查 $G_i$”耗费 $C_M + c_i$，前者严格省 $q_i C_M > 0$（即便与“不算 $G_i$ 盲算 $M$”相比，不仅避免违法漏检，当 $c_i < q_i C_M$ 时连纯算力亦更省）。  
2. **第 2 款证明**：对任意可能全知真值 $V^\star \in [\underline{V}(\mathcal{I}_t), \overline{V}(\mathcal{I}_t)]$ 及当前锚点行动 $a_0 \in \arg\max_a \mathbb{E}[U(a, V) \mid \mathcal{I}_t]$，对任意行动 $a$ 与后验实现，因 $V, V' \in [\underline{V}, \overline{V}] \implies |V - V'| \le \Delta V_t$，利普希茨性给出全完美信息价值上界 $\mathrm{EVPI}(\mathcal{I}_t) \le L_U \Delta V_t$。对任意非空后续自适应取证策略 $\tau$（首步必调用某个 $q_1 \in \mathcal{Q}_{\mathrm{econ}}$，累计期望取证费 $\mathbb{E}[C_{\mathrm{inv}}(\tau)] \ge c_{\mathrm{inv}}(q_1) > L_U \Delta V_t$），由信息单调性 $\mathrm{EVOI}(\tau \mid \mathcal{I}_t) \le \mathrm{EVPI}(\mathcal{I}_t) \le L_U \Delta V_t < \mathbb{E}[C_{\mathrm{inv}}(\tau)]$，故净期望收益 $\mathbb{E}[\text{Net}(\tau)] = \max_a \mathbb{E}[U] + \mathrm{EVOI}(\tau) - \mathbb{E}[C_{\mathrm{inv}}(\tau)] < \max_a \mathbb{E}[U]$ 严格亏损！ $\blacksquare$

### 2.3 最小独立反例（R15-C2：先跑 20 页对账后才发现有仲裁条款白烧算力 & 为 5,000 元争议差额自动触发 12,000 元鉴定费）

- **合成反例设置**：
  1. **逆序查询白烧耗费**：前置仲裁条款核查 $G_1$ 仅需 $c_1 = 1$ 成本单位（商事合同含有效仲裁条款排除法院管辖率 $q_1 = 0.25$），而 20 页多期货款明细抽取对账 $M$ 耗费 $C_M = 40$ 单位。先跑对账再查管辖耗费 $40 + 1 = \mathbf{41}$；按定理 `R15-2(1)` 先短路查 $G_1$ 期望耗费仅 $1 + 0.75 \times 40 = \mathbf{31}$（净省 $24.4\%$ 真实算力，且零管辖错误）。
  2. **鉴定费倒挂**：主债务 $100,000$ 元已无争议核定，唯有一项次要维修折旧槽位未决，使总区间落在 $[100000, 105000]$ 元（$\Delta V_t = 5,000$ 元），而申请第三方工程造价鉴定需预交不退鉴定费 $c_{\mathrm{inv}} = 12,000$ 元 $> 5,000$ 元。机械消盲循环发起鉴定使当事人净期望至少倒亏 $7,000$ 元；定理 `R15-2(2)` 自动停在区间 $[100000, 105000]$ 并显式提示鉴定成本倒挂，完全契合 `C-B8-成本`。

### 2.4 验证验收与 A 线接口
- **可否证验收指标（FAC-R15.2）**：在多门控管辖/适格+长账单工作流基准上，Smith 比率短路调度器在保持结果 $100\%$ 等价的前提下降低无效实体抽取耗费；在成本倒挂合成案例上，超额经济取证误触发率 $= 0\%$，同时法定必查前置门 $\mathcal{Q}_{\mathrm{gate}}$ 跳过率 $= 0\%$。
- **对接 JC 与 A 线接口**：直接作为 `MissingFactRequirementV4.priority`（`application.py` 第 `3194` 行预留的整数优先级字段！）的数学定价公式 `priority(k) := ceil(scale * q_k / c_k)` 与外层工具预算停时护栏；A 线可在 `PreGateSmithAndEVOI21.lean` 中机证邻项交换引理与 `EVPI <= L_U * \Delta V_t` 停时不等式。
