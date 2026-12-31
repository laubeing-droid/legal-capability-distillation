# 候选数学原件 R20（公开脱敏版）：空中加油多级收敛漏斗（Drogue-Funnel）捕获盆放大定理、未见业务“动态算子软管桥接 + 结构类推借算 + 四分最小缺口诊断”与文书正向扩散—逆编译回验沙漏闭环

> **状态与公开合规声明**：**【公开脱敏候选数学原件｜G 线单人推导，全合成数值（零私有案号/地名/例数、零本地路径、零账号状态），未编写 `.lean`、未运行 CI、未做实机硬件测速（`CI_NOT_RUN` / `NOT_FORMALIZED_IN_LEAN` / `MEASUREMENT_NOT_RUN`），可直接放入公开候选仓供 A 线独立审计与机证】**
> - **核心理论定位（统一沙漏架构，绝不另造五个割裂新引擎）**：
>   将“小模型不确定但具包容性的泛化能力”与“既有确定性计算法学底座（`Juris Calculus` `ApplicationV4` + `Legal Harness` + `Skill/Playbook` + `个人表达` 构件池 + 第七层 `换法.py` 拒换门）”的耦合机制，统一抽象为**空中加油双锥沙漏（Drogue-Hourglass）代数系统**，一次性在数学上打通五块替代大模型的核心能力：
>   1. **多源互锁收敛漏斗 $\nabla_{\mathrm{fact}}$（看卷还原案情）**：证明为何单级一步抽取漏斗在小模型上必撞壁失速，而“多级文丘里导流 + 跨文档时空/主体/金额守恒交集核”能指数放大容错捕获半径并自动暴露漏页与矛盾；
>   2. **目的逆向展开与动态桥接/类推解题核 $\mathcal{B}_{\mathrm{solve}}$（从办案目的反推可行路径 + 未见情形主动搭桥/结构类推 + 四分最小缺口诊断）**：让小模型在从未被单独硬编码的新业务上，通过“提议算子接线软管 + 借用同构骨架剥离差异前提 + 确定性机械锁扣验收”吃掉大模型的泛化解题能力，遇真不可解时精确输出 `缺事实 | 缺法源 | 缺算子 | 缺工具` 四分最小缺口与反例，彻底终结整案盲目回退；
>   3. **正向文书扩散喷嘴 $\Delta_{\mathrm{doc}}$ + 逆编译回验漏斗 $\nabla_{\mathrm{decompile}}$（文书生成与反向验算 + 多工具冲突恢复闭环）**：证明“生成后逆向重抽异或校验”对诉请—理由—法条—金额—证据目录矛盾的完备检出条件。

---

## 1. 缺口 GAP-R20.1：空中加油多级收敛漏斗（Cascaded Drogue-Funnel）捕获盆放大与跨文书多源互锁自对中定理（看卷还原案情）

### 1.1 物理几何直觉的形式化：捕获盆（Capture Basin）、机械锁扣（Valve Latch）与分水岭越界（Basin Crossover）

设某法律办案任务在既有确定性内核 `ApplicationV4` 入口处的**零容差精确事实关系图**为 $G^\star \in \mathcal{G}_{\mathrm{valid}} \subseteq \mathcal{G}_{\mathrm{raw}}$（包含跨数十份合同、微信、回单、发票、生效文书归一化后的主体等价类、事件时间偏序、资金流水有向边及页码锚点）。
- 小模型在读取长杂乱原始卷宗 $x$ 时，给出的是带有噪声与歧义的**不确定泛化提议（Noisy Probe）** $\widehat{U}(x) \in \mathcal{U}_{\mathrm{noisy}}$（与真值存在汉明/编辑扰动距离 $d(\widehat{U}(x), \iota(G^\star)) \le \varepsilon$）。
- 定义**带机械锁扣的确定性漏斗算子**为一个偏函数 $\mathcal{F}_{\mathrm{funnel}} : \mathcal{U}_{\mathrm{noisy}} \to \mathcal{G}_{\mathrm{valid}} \sqcup \{\mathsf{LATCH\_REJECT}(\delta)\}$，其中确定性约束集 $\mathcal{G}_{\mathrm{valid}}$（实体类型相容、时间因果无环、同笔流水守恒、页码引用存在）充当**漏斗刚性锥壁与底部阀门锁扣**：
  - $G^\star$ 的**容错捕获盆（Capture Basin）**定义为一切能被漏斗壁面确定性导流回正到真值 $G^\star$ 的带噪提议集合：
    $$\mathcal{B}_{\mathrm{cap}}(G^\star; \mathcal{F}_{\mathrm{funnel}}) := \bigl\{u \in \mathcal{U}_{\mathrm{noisy}} \;\big|\; \mathcal{F}_{\mathrm{funnel}}(u) = G^\star\bigr\},$$
    其**安全捕获半径**为 $R_{\mathrm{cap}}(G^\star) := \sup\bigl\{r \ge 0 : B_d(\iota(G^\star), r) \subseteq \mathcal{B}_{\mathrm{cap}}(G^\star)\bigr\}$；
  - **致命分水岭越界事件（Basin Crossover / Silent Mis-Latch）**：$u \in \mathcal{B}_{\mathrm{cap}}(G')$（某 $G' \in \mathcal{G}_{\mathrm{valid}} \setminus \{G^\star\}$），即噪声跨过相邻合法状态的分水岭脊线被误锁进另一个自洽但错误的案情图；
  - **安全失速退回事件（Fail-Closed Stall）**：$\mathcal{F}_{\mathrm{funnel}}(u) = \mathsf{LATCH\_REJECT}(\delta)$，机械锁扣拒绝打开油阀并返回精确几何偏差向量 $\delta$（漏页、孤立无回单金额或日期矛盾）驱动定向翻页/补查工具。

---

#### 定理 R20-1（多源交叉互锁纠偏半径放大定理与多级文丘里级联漏斗相对单级大漏斗的指数降错定理）

**定理陈述**：
1. **（看卷还原案情：跨文档多源冗余互锁消噪与矛盾/漏页自动显影）**  
   设卷宗中同一底层法律事件 $e^\star$（真值元组 $g^\star \in \mathcal{V}_1 \times \dots \times \mathcal{V}_s$，如 `(付款主体, 收款主体, 精确金额, 发生日)`）在 $m \ge 2$ 份异质材料（如合同条款 $d_1$、微信催款确认 $d_2$、银行回单 $d_3$、发票/收据 $d_4$）中留有局部投影观测。小模型从每份材料 $d_j$ 独立抽出容量为 $k$ 的**包容性候选集（Top-$k$ Inclusive Set）** $\widehat{S}_j(x) \subseteq \Pi_j(\mathcal{G}_{\mathrm{raw}})$（单文档真值包含率 $\Pr[\Pi_j(g^\star) \in \widehat{S}_j(x)] \ge 1 - \eta_j$，单文档伪候选跨源偶然同时满足全局守恒与交叉一致性谓词 $\Psi_{\mathrm{cons}}$ 的碰撞率 $\le \rho < 1$）。定义**跨源互锁漏斗核**：
   $$\mathcal{K}_{\mathrm{lock}}\bigl(\widehat{S}_{1:m}\bigr) := \Bigl\{g \in \mathcal{G}_{\mathrm{valid}} \;\Big|\; \Psi_{\mathrm{cons}}(g) = 1 \;\land\; \forall j \in \{1,\dots,m\},\ \Pi_j(g) \in \widehat{S}_j(x)\Bigr\}.$$
   则：
   - **（单页看歪自动机械回正）** 当 $|\mathcal{K}_{\mathrm{lock}}| = 1$ 时，尽管小模型在每一份单文档上都有 $k - 1$ 个模糊干扰项（单页 Top-1 准确率甚至可低于 $50\%$！），交集守恒核仍以概率 $\ge 1 - \sum_{j=1}^m \eta_j - (k^m - 1)\rho_{\mathrm{joint}}$（对独立伪项碰撞 $\le 1 - \sum_{j=1}^m \eta_j - K_{\mathrm{cand}}\rho^{m-1}$）**唯一锁定精确真值 $g^\star$**；
   - **（矛盾与漏页确定性分流）** 若某材料缺页使附件引用悬空（$\exists \mathrm{ref\_page}(p) \notin \mathrm{Pages}(\mathcal{M})$），锁扣直接输出 `MISSING_PAGE_FAULT(p)`；若两份权威正本在全部 $k$ 候选中交集为空（$\mathcal{K}_{\mathrm{lock}} = \varnothing$），锁扣不强行猜数，直接定位最小冲突文档对 $\{d_a, d_b\}$（满足 $\mathcal{K}_{\mathrm{lock}}(\{d_a, d_b\}) = \varnothing$）输出 `CROSS_DOC_CONTRADICTION(d_a, d_b)`！
2. **（为什么单级一步大漏斗必败，而 $L$-级文丘里级联漏斗能用极小模型接住宽泛化）**  
   设将原始非结构化输入 $x$ 编译为 $D$ 维闭合内核状态 $z^\star \in \{0,1\}^D$：
   - **单级一步漏斗**（让小模型一次性直接生成完整 $D$ 维结构）：只要 $D$ 维中任意一维发生跨分水岭偏移，整次锁扣失败或误锁，无条件单步捕获成功率随维数指数衰减为 $(1 - \varepsilon_1)^D$；
   - **$L$-级级联导流漏斗** $\mathcal{F}^{(L)} = \mathcal{F}_L \circ \dots \circ \mathcal{F}_1$（第 1 级：单句词法/字面量锚定 $\to$ 第 2 级：54 项微原语短分类 $\to$ 第 3 级：单文档四态局部实体绑定 $\to$ 第 4 级：跨文档守恒图交集归中 $\to$ 第 5 级：闭合规则包输入投影），其中每一级 $\ell$ 在维度块 $D_\ell = D / L$ 上先由确定性局部不变量校验器 $\mathcal{V}_\ell$ 纠偏/拦截（局部可纠半径 $r_\ell \ge 1$，将单块残余越界率从 $\varepsilon_1$ 压低至二阶小量 $O(\varepsilon_1^{r_\ell + 1})$，未过锁扣者仅重抽该 $D/L$ 局部微块而不重跑全局！）。则在相同基础噪声率 $\varepsilon_1 < 1/2$ 下，级联漏斗的静默分水岭越界率从 $O(D \varepsilon_1)$ 严格降阶至 **$O\bigl(D \cdot \varepsilon_1^{r_{\min} + 1}\bigr)$**（当 $r_{\min} \ge 1$ 时实现平方级以上误差压制），且局部重试期望总耗费仅为 $O(D)$ 而非单级重抽的指数爆炸 $O\bigl(D (1-\varepsilon_1)^{-D}\bigr)$！

**证明**：  
(1) 真值 $g^\star$ 满足全局守恒 $\Psi_{\mathrm{cons}}(g^\star)=1$；当事件 $\bigcap_{j=1}^m \{\Pi_j(g^\star) \in \widehat{S}_j\}$ 发生（联合界概率 $\ge 1 - \sum_{j=1}^m \eta_j$）且无伪合法图 $g' \ne g^\star$ 同时落入全部 $m$ 个候选集时，必有 $\mathcal{K}_{\mathrm{lock}} = \{g^\star\}$。当 $\mathcal{K}_{\mathrm{lock}} = \varnothing$ 时，有限超图极小不可满足核（MUS）必在 $O(m^2)$ 次成对/贪心剥离内定位冲突源文档子集。  
(2) 在第 $\ell$ 级局部校验码距离 $\ge 2 r_\ell + 1$ 的确定性约束下，发生静默跨盆误锁需同块内至少 $r_\ell + 1$ 个独立抽取位同时出错，由二项尾界受控于 $\binom{D/L}{r_\ell+1}\varepsilon_1^{r_\ell+1}$；对 $L$ 级求和立得全局静默越界上界，分块独立重试期望次数由线性可加性为 $\sum_{\ell=1}^L (1 - p_{\mathrm{stall},\ell})^{-1} = O(L)$。 $\blacksquare$

---

## 2. 缺口 GAP-R20.2：泛化能力的另外四种用法统一形式化——目的逆推选择空间、动态算子软管桥接、结构类推借算与未见难题四分最小缺口诊断

### 2.1 杜绝“遇新案全回退大模型”与“为每种组合硬编码新引擎”的双重死胡同
既有底座已拥有大批经过验证的原子计算资产 $\mathcal{O}_{\mathrm{lib}} = \{\Phi_1, \dots, \Phi_M\}$（`ApplicationV4` 规则推理、`ExactExpressionV5` 定点算术、`jc-business-root/1` 多世界守恒估值、`R12` 先息后本瀑布、`R14` 多主体容量流与法定日历、`R19` 54 原语转换器）。每个现有模块 $\Phi_m$ 均携带显式**确定性类型与不变量契约签名**：
$$\mathrm{Sig}(\Phi_m) := \bigl(\mathcal{I}_m^{\mathrm{type}},\ \mathcal{O}_m^{\mathrm{type}},\ \mathrm{Juris}_m,\ \mathrm{Dim}_m,\ \mathrm{PreInv}_m,\ \mathrm{PostInv}_m\bigr)$$
（分别锁定输入/输出模式、所属签名法域、物理/货币量纲、前置准入层级壁垒与后置守恒不变量）。

### 2.2 候选数学：四种非抽取泛化模式的“小模型提议 + 确定性锁扣验收”统一代数

1. **模式一：从办案自然目的反推可行路径空间（Goal-to-Path Choice-Space Synthesis）**  
   委托人输入商业/生活目的谓词 $G_{\mathrm{user}}$（如“3 个月内最大化实际到手现金且不触发核心账户反担保冻结”，而非指定法条）。小模型仅将自然语言目的映射为既有程序动作图 $\mathcal{A}_{\mathrm{proc}} = \{\mathsf{Litigate},\ \mathsf{PrePreserve},\ \mathsf{Arbitrate},\ \mathsf{PaymentOrder},\ \mathsf{SettleInstallment},\ \mathsf{EnforceOrBankruptcy}\}$ 上的**目标效用约束锥** $\mathcal{U}_{\mathrm{goal}} = (T_{\max}, C_{\mathrm{upfront}}^{\max}, \mathrm{RiskTol})$；确定性引擎对每条满足前置门 `PreInv` 的合法路径 $p \in \mathcal{A}_{\mathrm{proc}}^\ast$ 并列算出精确四元组 $\bigl([\underline{V}_p, \overline{V}_p],\ T_p,\ C_p,\ \Delta\mathcal{K}_{\mathrm{miss}}(p)\bigr)$，输出**帕累托非劣可行路径前沿（Pareto Choice Frontier）**供人决策（不替人单选！）。

2. **模式二：未预设接口模块间的动态语义桥接（Dynamic Typed Operator Docking）**  
   当新业务需要串联两个从未预写胶水代码的现成算子 $\Phi_a, \Phi_b \in \mathcal{O}_{\mathrm{lib}}$（即 $\mathcal{O}_a^{\mathrm{type}} \ne \mathcal{I}_b^{\mathrm{type}}$）时，小模型识别其业务语义联系，从有限纯代数投影/重标定原语集 $\mathcal{W}_{\mathrm{adapt}}$（字段对齐、单位定点换算、同法域子集过滤、守恒余量承接）中**提议一个候选接线态射** $\hat{\omega} : \mathcal{O}_a^{\mathrm{type}} \to \mathcal{I}_b^{\mathrm{type}}$。  
   **确定性桥接锁扣谓词** $\mathsf{Latch}_{\mathrm{dock}}(\Phi_a, \hat{\omega}, \Phi_b) = 1$ **当且仅当**同时通过四项静态+性质检验：
   $$\bigl(\mathrm{Juris}_a = \mathrm{Juris}_b\bigr) \;\land\; \bigl(\mathrm{Dim}(\hat{\omega}(\mathcal{O}_a)) = \mathcal{I}_b^{\mathrm{dim}}\bigr) \;\land\; \bigl(\mathrm{PostInv}_a \implies_{\hat{\omega}} \mathrm{PreInv}_b\bigr) \;\land\; \bigl(\mathrm{MassConserved}(\hat{\omega}) = 1\bigr).$$

3. **模式三：陌生法律问题的结构类推借算与差异前提强制剥离（Structural Analogy with Explicit Premise Isolation）**  
   当遇到签名规则包中无直接现成规则的新型纠纷 $Q_{\mathrm{new}}$ 时，小模型在已解任务库中检索结构同构源任务 $Q_{\mathrm{src}}$（对应已验算子图 $G_{\mathrm{src}} \in \mathcal{O}_{\mathrm{lib}}^\ast$），提议**槽位同构重命名映射** $\hat{\iota} : \mathrm{Slots}(Q_{\mathrm{new}}) \xrightarrow{\sim} \mathrm{Slots}(Q_{\mathrm{src}})$ 并标出源与目标在适用范围上的**差异法律条件集** $\Delta P_{\mathrm{analogy}}(Q_{\mathrm{src}} \leadsto Q_{\mathrm{new}}) \ne \varnothing$（例如：借用“分期付款买卖欠付达五分之一解除算子 $G_{\mathrm{sale634}}$”处理“商标独占许可分期使用费解除”，差异前提为 `analogy.ip_license_may_apply_sale_art634`）。  
   **反幻觉类推铁律**：确定性内核**严禁**像大模型那样把类推结果冒充 `ACCEPTED_FORMAL_RESULT`！内核在借用 $G_{\mathrm{src}} \circ \hat{\iota}$ 精确算出数值的同时，**强制将 $\Delta P_{\mathrm{analogy}}$ 注入 `FactAttestationV4(assumption_state="CALLER_ASSUMED")`**，自动输出严格双世界对照账单：
   - 分支 A（若受案法院认可准用 $Q_{\mathrm{src}}$ 规则 $\Delta P_{\mathrm{analogy}} = \mathsf{True}$）：精确结果 $G_{\mathrm{src}}(\hat{\iota}(z))$；
   - 分支 B（若受案法院认定不适用准用 $\Delta P_{\mathrm{analogy}} = \mathsf{False}$）：退回一般违约基准算子结果 $G_{\mathrm{general}}(z)$！

4. **模式四：仍不可解时的四分正交最小缺口诊断器（4-Way Minimal Gap Diagnosis，拒绝盲目全案回退）**  
   当自适应探索在有限步预算 $B_{\mathrm{exp}}$ 内未能形成通过锁扣的完整路径时，确定性阻塞分类器将失败点唯一归因至四类最小缺口之一（仅对最小缺口单元发起针对性动作，**绝不整案交回大模型重头自由生成**）：
   - **`GAP_FACT`（缺案件事实/证据矛盾）**：算子链已闭合，唯槽位 $k \in \mathcal{K}_{\mathrm{frontier}}$ 为 `DocSilent / Disputed` $\implies$ 输出最小补证清单或触发定向工具查询（回退大模型零助益，严禁回退！）；
   - **`GAP_AUTHORITY`（缺法律/入库口径准用依据）**：类推分水岭前提 $\Delta P_{\mathrm{analogy}}$ 未决且无已签规则 $\implies$ 仅针对 $\Delta P_{\mathrm{analogy}}$ 触发官方案例库/法规只读检索并走 `R18-5` 侧车预警；
   - **`GAP_OPERATOR`（缺局部计算子函数）**：前后端类型签名 $(\mathcal{I}_{\mathrm{sub}}, \mathcal{O}_{\mathrm{sub}})$ 明确但 $\mathcal{O}_{\mathrm{lib}}$ 内无匹配算子 $\implies$ 提取该**极小未覆盖子图规格 + 2 组域内边界测试输入**（即便局部呼叫一次教师模型/人工，也仅求解该子规格并送入 `R18-5` 离线摊销飞轮）；
   - **`GAP_TOOL`（缺外部数据源/接口回执未决）**：所需外部核验（如异地不动产查档/鉴定）无在线接口或处 `AmbiguousSent` $\implies$ 输出精确线下调查令/申请书草案与挂起锚点。

---

#### 定理 R20-2（动态桥接零串法零灭失定理、结构类推双分支真值覆盖定理与局部缺口回退相对整案回退的严格降耗定理）

**定理陈述**：
1. **（动态软管桥接的健全性）** 对小模型提议的任意未预编程算子拼接 $\Phi_b \circ \hat{\omega} \circ \Phi_a$，只要通过确定性锁扣 $\mathsf{Latch}_{\mathrm{dock}}(\Phi_a, \hat{\omega}, \Phi_b) = 1$，复合算子必严格保持法域隔离、量纲一致性、认知准入壁垒（绝不把 $\Phi_a$ 的假设/争议输出当成 $\Phi_b$ 的正式已证输入！）与资金本金质量守恒；任何违反上述四项之一的幻觉拼接被锁扣静态拒绝的概率**恒等于 $1$**。
2. **（结构类推借算的零越权妄断与双分支完备包络）** 在模式三下，任何依赖未签包类推前提 $\Delta P_{\mathrm{analogy}} \ne \varnothing$ 的推理获得伪造 `FORMAL_VERIFIED` 证书的概率**恒等于 $0$**；且当目标问题在司法裁量上确实落入“准用 $G_{\mathrm{src}}$”或“适用一般法母规则 $G_{\mathrm{general}}$”二者之一（且 $\hat{\iota}$ 通过量纲与守恒锁扣校验）时，独立真值 $100\%$ 被包含在借用现成算子零新编码算出的双分支对 $\{G_{\mathrm{src}}(\hat{\iota}(z)),\ G_{\mathrm{general}}(z)\}$ 中。
3. **（四分最小缺口拦截对“逆向选择回退税”的釜底抽薪效应）** 设在未见新组合分布上，传统管道将全部阻塞案件（比例 $p_{\mathrm{unseen}} = p_{\mathrm{fact}} + p_{\mathrm{auth}} + p_{\mathrm{op}} + p_{\mathrm{tool}}$）整案回退给高成本教师大模型（困难案条件回退全耗费为 $\mathbb{E}[R_{\mathrm{T}} \mid \mathrm{Unseen}]$）。在四分缺口诊断下：`GAP_FACT` 与 `GAP_TOOL` 触发教师回退次数**精确降为 $0$**，`GAP_AUTHORITY` 仅耗一次只读检索 $C_{\mathrm{search}} \ll R_{\mathrm{T}}$，`GAP_OPERATOR` 仅对极小子规格调用局部抽取/辅助 $R_{\mathrm{sub}} \ll R_{\mathrm{T}}$，从而使 `R13-1` 中的条件增量回退项从 $p_{\mathrm{unseen}}\mathbb{E}[R_{\mathrm{T}} \mid \mathrm{Unseen}]$ 严格压降至
   $$p_{\mathrm{auth}} C_{\mathrm{search}} + p_{\mathrm{op}}\,\mathbb{E}\bigl[R_{\mathrm{sub}} \mid \mathrm{GAP\_OPERATOR}\bigr] \;\ll\; p_{\mathrm{unseen}}\,\mathbb{E}\bigl[R_{\mathrm{T}} \mid \mathrm{Unseen}\bigr]!$$

**证明**：  
(1) 由 $\mathrm{PostInv}_a \implies_{\hat{\omega}} \mathrm{PreInv}_b$ 的霍尔三元组（Hoare Triple）传递性：若输入 $z$ 满足 $\mathrm{PreInv}_a(z)$，则 $\Phi_a(z)$ 满足 $\mathrm{PostInv}_a$，经保持不变量与守恒律的 $\hat{\omega}$ 映射后必满足 $\mathrm{PreInv}_b(\hat{\omega}(\Phi_a(z)))$，故 $\Phi_b$ 在其核验定义域内运行并输出满足 $\mathrm{PostInv}_b$ 的结果。  
(2) 因 $\Delta P_{\mathrm{analogy}}$ 显式标为 `CALLER_ASSUMED`，由 `ApplicationV4._evaluate` 第 `3147–3179` 行知 `certificate_kind == NONE` 且 `decision_status == HYPOTHETICAL_RESULT`；二值前提 $\Delta P_{\mathrm{analogy}} \in \{\mathsf{True}, \mathsf{False}\}$ 的完备情况讨论直接由 `{分支 A, 分支 B}` 穷尽。  
(3) 对互斥事件划分 $\mathrm{Unseen} = E_{\mathrm{fact}} \sqcup E_{\mathrm{auth}} \sqcup E_{\mathrm{op}} \sqcup E_{\mathrm{tool}}$ 逐项比较非负条件期望，前两项与第四项大模型调用量为 $0$，第三项子问题上下文长度与输出长度严格短于整案全卷，故不等式严格成立。 $\blacksquare$

---

## 3. 缺口 GAP-R20.3：正向扩散喷嘴 + 反向逆编译验算漏斗（Round-Trip Decompilation Audit）闭环定理（文书生成与反向验算）

### 3.1 超越 `R14-3` 字面句柄替换：对完整自然语言法律文书的语义逆编译异或校验
`R14-3` 解决了受锁数字/主体名不抄错；但正如最新审视所指出，实用法律文书（起诉状、代理词、法律意见书及配套证据目录）还包含**由小模型结合 `个人表达` 构件池展开的完整法律论证段落、请求与理由对应关系、证据目录证明对象映射及反面例外排除叙述**。小模型在自由展开论证段时，可能发生**“主文诉请写了三项，事实与理由段只论证了两项”、“正文引用的证据序号与证据目录的证明对象错位”、“前段承认未催告，后段却主张催告期满解除”**等深层逻辑自相矛盾！

### 3.2 候选数学：正向生成 $\Delta_{\mathrm{doc}}$ 与反向看卷漏斗 $\nabla_{\mathrm{fact}}$ 的共轭逆编译不动点门禁

无需另建任何新文书验算引擎，**直接复用第 1 节已有的“看卷还原案情漏斗 $\nabla_{\mathrm{fact}}$”对刚生成的文书草稿 $D$ 做一次逆向盲读（Blind Round-Trip Decompilation）**！
设内核密封目标规格为五元组：
$$\mathcal{S}^\star := \bigl(\mathcal{P}_{\mathrm{roles}}^\star,\ \mathcal{C}_{\mathrm{claims}}^\star,\ \mathcal{G}_{\mathrm{facts}}^\star,\ \mathcal{L}_{\mathrm{cites}}^\star,\ \mathcal{E}_{\mathrm{exhibits}}^\star\bigr)$$
（分别为：当事人诉讼地位表、主文诉请分项与备选关系图、支撑各诉请的已准入核心事实集与认知层级、主文母法引文 vs 说理入库案例/纪要引文集合、证据目录 `(证据号 -> 来源文件哈希, 证明事项命题集)`）。

定义**逆编译回验算子** $\mathsf{RoundTripVerify}(D, \mathcal{S}^\star)$：
1. 在**完全屏蔽原内核规格 $\mathcal{S}^\star$** 的盲态下，将生成文书正文与所附证据目录 $D$ 送入第 1 节看卷抽取漏斗 $\nabla_{\mathrm{fact}}$（配 `R19-2` 54 原语扫描），独立逆向解析出文书实际表达的规格 $\widehat{\mathcal{S}}(D) = \bigl(\widehat{\mathcal{P}}, \widehat{\mathcal{C}}, \widehat{\mathcal{G}}, \widehat{\mathcal{L}}, \widehat{\mathcal{E}}\bigr)$；
2. 计算五维对称差（异或残差向量）与内部支撑完备性：
   - **诉请—金额—地位零漂移**：$\widehat{\mathcal{P}} = \mathcal{P}_{\mathrm{roles}}^\star \;\land\; \widehat{\mathcal{C}} = \mathcal{C}_{\mathrm{claims}}^\star$；
   - **诉请—理由—证据目录三角闭合（Triangular Grounding Closure）**：对每一项主文诉请 $c \in \widehat{\mathcal{C}}$，文书理由段实际陈述的支撑事实集 $\widehat{\mathcal{G}}(c)$ 必须覆盖内核获胜论据的前提集 $P^+(A_c^\star)$，且其中每一项需证事实 $f \in P^+(A_c^\star)$ 在所附证据目录 $\widehat{\mathcal{E}}$ 中均有至少一项存在且证明对象包含 $f$ 的真实入卷证据锚点（$\forall f \in P^+(A_c^\star),\ \exists e \in \widehat{\mathcal{E}},\ f \in \mathrm{Proves}(e) \land \mathrm{Hash}(e) \in \mathrm{EvidenceManifestV4}$）；
   - **全文自洽无矛盾与零越级陈述**：逆编译出的文书事实集内部无互斥冲突（$\widehat{\mathcal{G}} \cap \mathrm{Mutex}(\widehat{\mathcal{G}}) = \varnothing$），且未将任何内核标为 `HYPOTHETICAL / DISPUTED / DocSilent` 的待核事项在正文中写成“已有确凿证据证明的既定查明事实”；
   - **法源引用双轨合规**：主文请求/结论依照段 $\widehat{\mathcal{L}}_{\mathrm{holding}} \subseteq \mathcal{R}_{\mathrm{formal}}$（零纪要/零入库案例越位），说理段引用的法条与案例编号 $\widehat{\mathcal{L}}_{\mathrm{reason}} \subseteq \mathcal{L}_{\mathrm{cites}}^\star$（零编造法条号或虚构入库案例号！）。

---

#### 定理 R20-3（逆编译不动点门禁对五类深层文书缺陷的完备检出定理与单段局部重写收敛）

**定理陈述**：
设盲态逆编译漏斗 $\nabla_{\mathrm{fact}}$ 在受控文书规范句式上的命题解析忠实（即文书字面写出的主张、数字、法条号与证据编号均被原样抽入 $\widehat{\mathcal{S}}(D)$）。则：
1. **（五类文书实质事故零漏放）** 任何包含 (i) 诉请漏项或备选写反为累加、(ii) 诉请缺少理由段要件论证、(iii) 理由段主张事实与证据目录脱节或序号错配、(iv) 前后段落事实自相矛盾或把待补假设吹成确凿铁证、(v) 编造法条/案例号或把会议纪要塞进主文直接裁判依据栏的生成文书 $D$，均必使 $\mathsf{RoundTripVerify}(D, \mathcal{S}^\star)$ 产出非空结构化差异集合 $\Delta_{\mathrm{xor}}(D, \mathcal{S}^\star) \ne \varnothing$ 并被 $100\%$ 拦截！
2. **（局部段落定向修补代替全文重生成）** 因差异集 $\Delta_{\mathrm{xor}}$ 精确绑定到缺失要件 $f$ 或冲突段落索引 $p_{\mathrm{bad}}$，修复循环仅需对出问题的单个自然段重新调用受限展开喷嘴（保留其余已过检段落不变），在复用既有 `个人表达` 风格构件的同时避免了整篇长文重解码的算力浪费与新引入漂移。

**证明**：  
在解析忠实前提下，上述五类缺陷分别直接等价于：(i) $\widehat{\mathcal{C}} \ne \mathcal{C}_{\mathrm{claims}}^\star$；(ii) $P^+(A_c^\star) \setminus \widehat{\mathcal{G}}(c) \ne \varnothing$；(iii) $\exists f \in P^+(A_c^\star),\ \{e \in \widehat{\mathcal{E}} : f \in \mathrm{Proves}(e)\} = \varnothing$；(iv) $\widehat{\mathcal{G}}$ 含互斥对或违反 $\mathcal{T}_{\mathrm{ep}}$ 层级上界；(v) $\widehat{\mathcal{L}}_{\mathrm{holding}} \setminus \mathcal{R}_{\mathrm{formal}} \ne \varnothing \lor \widehat{\mathcal{L}}_{\mathrm{reason}} \setminus \mathcal{L}_{\mathrm{cites}}^\star \ne \varnothing$。五项合取为真当且仅当五处集合差全为空集 $\varnothing$。分段独立性保证未触及段在单段替换下逆编译输出不变。 $\blacksquare$

### 3.3 最小独立反例（R20-C1：金额全对但代理词漏论证“催告后满合理期限”且证据目录把催告函证成对象写错）

- **合成反例设置**：分期买卖解除案，内核已核定欠付金额达总价 $1/5$ 且卷内证 3 为《催告函及签收回执》。`R14-3` 句柄渲染保证了全文金额数字与大写分毫不差；但小模型在展开代理词正文时只顾渲染“欠款超五分之一”，**漏写了“经催告后在合理期限内仍未支付”这一法定并列构成要件**，且在所附证据目录中把证 3 的证明目的误抄成“证明合同成立”。
  - **仅查数字/字面一致性的传统校验器**：金额全对、无黑名单残留，错误放行一份当庭会被对方抓要件缺失打穿的残次代理词！
  - **定理 `R20-3` 逆编译回验漏斗**：盲读代理词与证据目录后发现 $f_{\mathrm{cure\_expired}} \in P^+(A_{\mathrm{art634}}^\star) \setminus \widehat{\mathcal{G}}(D)$ 且证据目录中无任何证据指向 $f_{\mathrm{cure\_expired}}$，当场输出精确差异单 `{missing_argued_element: "cure_period_expired", unlinked_exhibit: "Exhibit_3"}`，1 次单段微修补即达成诉请—理由—证据目录三角严丝合缝！
