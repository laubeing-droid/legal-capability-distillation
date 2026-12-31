# 候选数学原件 R10（公开脱敏版）：跨文档四态/五值认知偏序归约、错法地图 L0 结构不变量引导的同域未见任务泛化与截断守恒区间估值定理

> **状态与公开合规声明**：**【公开脱敏候选数学原件｜G 线单人推导，全合成数值（零私有案号/例数、零本地路径、零账号状态），未编写 `.lean`、未运行 CI（`CI_NOT_RUN` / `NOT_FORMALIZED_IN_LEAN`），可直接放入公开候选仓供 A 线独立审计与机证】**
> - **固定基线核对锚点**：
>   1. `laubeing-droid/juris-calculus` @ `df3fa396df9fb5acd1cb1d037fa745df496544aa`：`compiler_core/application.py`（`ApplicationV4._facts` 第 `812–920` 行、`_evaluate` 第 `3147–3209` 行、`_business_task_row` 第 `2611–2772` 行）、`addons/{cn,hk,us}/adapter.py`、`docs/contracts/RULE_PACKS.md`。
>   2. `laubeing-droid/legal-math-modeling` @ `806f60d020e53120e5c47ceae3738b72d0e0cd1f`：`paper/sections/08_category_rosetta.tex`、`data/category_rosetta/claim_mapping.csv`、`theory/jurisdiction_guard.py`、`proofs/engineering_proof_artifacts/cross_jurisdiction/no_functor_finite_checker.py`。
>   3. `laubeing-droid/legal-math-theory-foundations` @ `13122648796be3bdfd8a61f1c8dc534f5538aa2a`：`error-maps/cn/{01_覆盖账.md,03_工程控制表.md}`（649 条：四态区分 `C-B2-四态`、五值缺项 `C-B7-五值`、裁量禁唯一值 `C-B8-裁量`）、`error-maps/us/{01_覆盖账.md,03_工程控制表.md,05_旧题集映射与A轴.md,07_特有触发索引.md}`、`error-maps/hk/{03_工程控制表.md,04_香港特有触发索引.md,05_跨境程序对照.md}`。
> - **唯一目的与去重声明**：解决成熟大模型在**多份冲突/修订案卷文书上的事实抽取归约**、**零历史轨迹的同法域未见新任务子类型（如跨案由/跨流程节点）受控泛化**，以及**裁量区间与大规模争议项（$W > 20$）商业本金守恒估值不爆预算**三大未覆盖缺口；与 `R1–R9` 及 A 线已证 `1,312` 项声明完全正交。

---

## 1. 缺口 GAP-R10.1：多文书认知四态/五值偏序归约与修订覆盖无重计抽取（`EpistemicDocLattice`）

### 1.1 现有证据（既有内核已支持能力 vs 精确断点）

1. **既有内核已支持**：
   - `juris-calculus@df3fa396` `compiler_core/application.py`（`ApplicationV4._facts`，第 `812–920` 行）已要求每项事实输入具备 `FactCandidateV4` 与 `FactAttestationV4`（含 `assumption_state` 与 `dispute_state`），并在 `FACT_NOT_FORMAL` 时拒绝伪造正式准入收据。
2. **精确断点**：
   - **断点 A（内核入口之前的跨文书归约空白）**：`ApplicationV4` 假定调用方已将整卷 $m$ 份原始材料归约为单一候选值；但真实案件卷宗同时混有起诉状/答辩状（当事人主张）、调解/和解沟通记录（让步陈述）、未签署讨论稿、已签署主合同、补充协议一（修订部分条款并保留其余条款）、生效裁判文书（已查明事实）。对照 `error-maps/cn/01_覆盖账.md` 与 `03_工程控制表.md`（`C-B2-四态`：主张 $\ne$ 材料记载 $\ne$ 查明事实 $\ne$ 法律结论；`C-B2-自认`：调解让步不得当自认；`C-B7-五值`：明确否定 / 尚未发生 / 不适用 / 材料未载 / 事实未知五值禁压成单一布尔；以及 `us/05_旧题集映射与A轴.md` 中主协议与 `Amendment No. 1` 双版阈值叠算、同案号下动议与法院命令混同），小模型端到端通读多文书时高频犯三类致命错误：(i) 把单方主张或调解让步当查明事实喂给内核；(ii) 把原合同条款与已被补充协议修改的旧数字相加或混选；(iii) 把“检索未提及（材料未载）”填成 `0` 或 `False`，诱发内核错误激发否定规则！
   - **断点 B（全请求连坐降级）**：在 `application.py` 第 `873–877` 与 `3147–3180` 行，`facts.review` 是请求级全局布尔值——只要卷宗中**某一个无关附带槽位**存在跨文书争议（`DISPUTED`），整次 `evaluate` 在进入规则筛选后直接全部退化为 `REVIEW_ONLY_RESULT`，连完全无争议的独立请求一并丧失 `ACCEPTED_FORMAL_RESULT` 证书！

### 1.2 候选数学：认知层级壁垒 × 文书修订偏序归约算子与逐文档分治注意力降阶定理

#### 可获取输入与代数结构
设案件材料包为 $\mathcal{M} = \{d_1, \dots, d_m\}$。小模型仅对**单份文档** $d_j$ 独立执行局部结构化抽取（无需跨文档长上下文推理），产出带溯源标签的局部提及四元组集合：
$$\mathcal{E}(d_j) \subseteq \mathcal{S} \times \bigl(\mathcal{Z}_s \sqcup \{\mathsf{ExplicitNeg}, \mathsf{NotYet}\}\bigr) \times \mathcal{T}_{\mathrm{ep}} \times \mathcal{I}_{\mathrm{ver}},$$
其中：
1. **认知层级全序集（带不可跨越准入壁垒）**：
   $$\mathcal{T}_{\mathrm{ep}} := \bigl\{\underbrace{\mathsf{SettlementOffer}}_{0} \prec_{\mathrm{ep}} \underbrace{\mathsf{PartyClaim}}_{1} \prec_{\mathrm{ep}} \underbrace{\mathsf{UnverifiedCopy}}_{2} \;\big|\; \underbrace{\mathsf{AuthInstrument}}_{3} \prec_{\mathrm{ep}} \underbrace{\mathsf{EffectiveFinding}}_{4}\bigr\},$$
   竖线“$|$”为**正式事实准入壁垒**（$\eta_{\min} := 3$）：层级 $\le 2$ 的任何有限多重集累加都**绝不跨越壁垒**升格为 $\ge 3$（精确实现 `C-B2-四态`、`C-B2-自认`、`C-B2-电子数据`）。其中 $\eta = 0$（调解/和解让步）在实体责任槽位上定义为**硬零权屏蔽态**（仅在费用/程序豁免专有槽位可读）。
2. **同事务文书修订严格偏序（Supersession DAG）** $\prec_{\mathrm{sup}}$：由文书显式元数据 `(tx_id, doc_role, exec_date, amends_doc_id, amended_slot_set)` 确定性生成：
   - 对未签署草稿 $d_{\mathrm{draft}}$ 与同 `tx_id` 已签署正本 $d_{\mathrm{exec}}$：在全部槽位上 $d_{\mathrm{draft}} \prec_{\mathrm{sup}, s} d_{\mathrm{exec}}$；
   - 对已签署主协议 $d_0$ 与已签署补充协议 $d_1$（声明修改槽位子集 $S_{\mathrm{mod}} \subseteq \mathcal{S}$）：**当且仅当** $s \in S_{\mathrm{mod}}$ 时 $d_0 \prec_{\mathrm{sup}, s} d_1$；对未修改保留槽位 $s \notin S_{\mathrm{mod}}$，$d_1$ 无覆盖提及，$d_0$ 保持极大元！（杜绝“有补充协议就整份废除原协议保留条款”与“新旧条款叠算”双向错误！）
   - 对生效裁判/裁决确认文书（$\eta = 4$）：在已裁定槽位上严格支配当事人私文书（$\eta = 3$）。
3. **五值完备输出格** $\mathcal{V}_5(s) := \mathcal{Z}_s \sqcup \{\mathsf{ExplicitNeg}, \mathsf{NotYet}, \mathsf{NotApplicable}, \mathsf{DocSilent}, \mathsf{FactUnknown}, \mathsf{Disputed}\}$，其中前置范围门 $\chi_{\mathrm{app}}(s, x) = 0$ 时直接置 $\mathsf{NotApplicable}$（不触发缺件补证）。

定义槽位 $s$ 的**确定性跨文书认知归约算子** $\mathcal{R}_{\mathrm{doc}}(\mathcal{M}, s)$：
1. 若前置适用门 $\chi_{\mathrm{app}}(s, x) = 0$，返回 $\mathsf{NotApplicable}$；
2. 抽取壁垒之上（$\eta \ge 3$）对槽位 $s$ 的提及子集 $\mathcal{E}_{\ge 3}(s)$，取关于组合严格偏序 $(d, \eta) \prec_s (d', \eta') :\iff (\eta < \eta') \lor (\eta = \eta' \land d \prec_{\mathrm{sup}, s} d')$ 的**极大元集** $\mathcal{M}^\star(s) := \mathrm{Max}_{\prec_s}\bigl(\mathcal{E}_{\ge 3}(s)\bigr)$，并收集该极大元集上的去重取值集合 $V^\star(s) := \{v(e) : e \in \mathcal{M}^\star(s)\}$：
   - 若 $|V^\star(s)| = 1$（设为 $\{v^\star\}$）：
     * $v^\star \in \mathcal{Z}_s \implies$ 准入正式事实 `(s, v^\star)`；
     * $v^\star = \mathsf{ExplicitNeg} \implies$ 准入正式否定事实 `(s, False)`（**仅此时允许激发否定前提规则**）；
     * $v^\star = \mathsf{NotYet} \implies$ 置程序前置未成就状态（拦截早产执行/起诉 `C-B3-生效` / `B8-行动过早`，但不否定底层实体权利）；
   - 若 $|V^\star(s)| \ge 2$（两份同级未覆盖有效文书真实冲突）：返回 $\mathsf{Disputed}(V^\star(s))$（局部标 `dispute_state = "DISPUTED"`）；
   - 若 $|V^\star(s)| = 0$：若存在 $\eta \in \{1, 2\}$ 的单方主张或未核验复印件提及，返回 $\mathsf{FactUnknown}$（需补原件/质证 `C-B2-电子数据`）；若全卷 $\eta \ge 1$ 均无提及，返回 $\mathsf{DocSilent}$（材料未载，转 `MISSING_REQUIRED_FACT`，**严禁赋 `0` 或 `False`**！）。

---

#### 定理 R10-1（跨文书零越级、零双版叠算、局部争议隔离与逐文档注意力 $m$ 倍降阶定理）

**定理陈述**：
1. **（五类实务翻车零发生充要保证）** 当且仅当单文档抽取器对文书类型标签 $(\eta, \mathrm{amends\_doc\_id}, S_{\mathrm{mod}})$ 识别无误时，确定性归约算子 $\mathcal{R}_{\mathrm{doc}}$ 在任意多文书卷宗 $\mathcal{M}$ 上恒满足：
   - **零主张/和解升格**：任意数量 $k \ge 1$ 的当事人诉状主张（$\eta=1$）、未核验截图（$\eta=2$）或调解让步（$\eta=0$）均不可能在 $V^\star(s)$ 中生成任何正式准入事实；
   - **零修订重计与零误废保留条款**：对被补充协议 $d_1$ 修改的槽位 $s \in S_{\mathrm{mod}}$，$d_0$ 非 $\prec_s$-极大元故必被淘汰（绝不与 $d_1$ 叠算）；对未修改槽位 $s \notin S_{\mathrm{mod}}$，$d_0$ 保持唯一极大元；
   - **零静默当否定**：$\mathsf{DocSilent}$ 与 $\mathsf{ExplicitNeg}$ 的输出像集互不相交，彻底阻断“未检索到即判无/置零”（`C-B7-五值` / `C-B7-缺输入`）。
2. **（争议槽位按规则依赖锥局部隔离）** 将请求中的目标主张集按规则前提依赖划分为投影子请求：对任意目标规则族 $R_q$，记其所需前提键集为 $\mathcal{K}(R_q) \subseteq \mathcal{S}$。只要 $\forall s \in \mathcal{K}(R_q),\ \mathcal{R}_{\mathrm{doc}}(\mathcal{M}, s) \in \mathcal{Z}_s \sqcup \{\mathsf{ExplicitNeg}\}$，则投影子请求 $\mathsf{Req}|_{\mathcal{K}(R_q)}$ 完全不含 `FACT_NOT_FORMAL` 候选，在 `ApplicationV4.evaluate` 中直接获得正式核验结果 `ACCEPTED_FORMAL_RESULT`，**彻底消除无关附带槽位 `DISPUTED` 引起的全案 `REVIEW_ONLY_RESULT` 连坐**。
3. **（小模型逐文档分治的二次注意力计算量与 KV 显存严格降阶）** 设卷宗共 $m \ge 2$ 份文档，词元长度分别为 $\ell_1,\dots,\ell_m$，总长 $L = \sum_{j=1}^m \ell_j$。相比将整卷拼成长度 $L$ 上下文做跨文档端到端推理（二次注意力乘加项 $c_{\mathrm{attn}} L^2$，峰值 KV 驻留 $b_{\mathrm{kv}} L$），逐文档独立抽取 + 确定性偏序归约 $\mathcal{R}_{\mathrm{doc}}$ 的注意力开销为 $c_{\mathrm{attn}} \sum_{j=1}^m \ell_j^2$，峰值单次 KV 驻留仅为 $b_{\mathrm{kv}} \max_j \ell_j$；由柯西—施瓦茨不等式，当文档长度近似均衡（$\max_j \ell_j \le \gamma L / m$，$\gamma \ge 1$）时：
   $$\sum_{j=1}^m \ell_j^2 \le \frac{\gamma}{m} L^2, \qquad \max_{1 \le j \le m} \ell_j \le \frac{\gamma}{m} L,$$
   即二次注意力 FLOPs 与单次峰值 KV 显存同步下降至少 **$m / \gamma$ 倍**，而归约步骤 $\mathcal{R}_{\mathrm{doc}}$ 仅耗费 $O\bigl(|\mathcal{S}|\cdot m^2\bigr)$ 整数指针比较（相对神经网络前向可忽略不计）！

**证明**：  
(1) 由准入壁垒过滤 $\mathcal{E}_{\ge 3}(s) = \{e : \eta(e) \ge 3\}$ 知 $\eta \in \{0,1,2\}$ 恒被排除在 $\mathcal{M}^\star(s)$ 之外。对同 `tx_id` 主协议 $d_0$ 与补充协议 $d_1$（同属 $\eta = 3$）：若 $s \in S_{\mathrm{mod}}$，则 $(d_0, 3) \prec_s (d_1, 3)$，由极大元定义 $(d_0, 3) \notin \mathcal{M}^\star(s)$，唯一保留 $d_1$ 的新值；若 $s \notin S_{\mathrm{mod}}$，$d_1$ 在槽位 $s$ 无提及，$(d_0, 3)$ 在 $\mathcal{E}_{\ge 3}(s)$ 中无上界故属于 $\mathcal{M}^\star(s)$。当 $\mathcal{E}_{\ge 3}(s) = \varnothing$ 时 $|V^\star(s)| = 0$，仅输出 $\mathsf{FactUnknown}$ 或 $\mathsf{DocSilent}$，与 $v^\star = \mathsf{ExplicitNeg}$ 分支互斥。  
(2) 在 `ApplicationV4._evaluate`（第 `3147` 行）中，`facts.review` 仅当 `request.fact_attestation_refs` 内存在触发 `FACT_NOT_FORMAL` 的条目时为真；投影子请求 $\mathsf{Req}|_{\mathcal{K}(R_q)}$ 仅封装 $s \in \mathcal{K}(R_q)$ 的已准入正式事实，且 `_select_rules` 对 `proposal_refs = R_q` 的前提集合恰为 $\mathcal{K}(R_q)$，故 `missing = ()` 且 `facts.review = False`，严格走正式完备分支。  
(3) 由 $\ell_j \le \frac{\gamma}{m} L$ 及 $\sum_{j=1}^m \ell_j = L$，立得 $\sum_{j=1}^m \ell_j^2 \le \bigl(\max_j \ell_j\bigr) \sum_{j=1}^m \ell_j \le \frac{\gamma}{m} L^2$。有限偏序求极大元集对每个槽位至多两两比较 $m(m-1)/2$ 次，复杂度 $O(|\mathcal{S}| m^2)$。 $\blacksquare$

### 1.3 最小独立反例（R10-C1：主合同 + 补充协议 + 调解记录三文书卷宗上的端到端混算翻车）

- **合成反例设置**：卷宗含 3 份材料：
  - $d_1$（已签署主合同，$\eta=3$）：约定本金 $s_{\mathrm{prin}} = 500$，违约金固定额 $s_{\mathrm{pen}} = 80$；
  - $d_2$（已签署补充协议一，$\eta=3$，`amends = d_1`，$S_{\mathrm{mod}} = \{s_{\mathrm{pen}}\}$）：将违约金固定额下调变更为 $s_{\mathrm{pen}} = 30$，未重抄本金条款；未提及是否有保证人（$s_{\mathrm{guar}}$ 全卷未载）；
  - $d_3$（诉前调解微信记录，$\eta=0$）：原告曾口头表示“若本周内付清，本金只收 $400$，不要违约金”（被告未接受，调解破裂）。
- **独立真值**：$s_{\mathrm{prin}} = 500$（主合同保留极大元），$s_{\mathrm{pen}} = 30$（补充协议覆盖旧 $80$），$s_{\mathrm{guar}} = \mathsf{DocSilent}$（材料未载，不得自动判保证人承担或填写 $0$ 触发连带驳回），调解让步 $400$ 依法屏蔽。应付合计 $500 + 30 = 530$。
- **朴素小模型/拼接基线错误**：长上下文拼接时要么把 $80 + 30 = 110$ 双版叠算得 $610$，要么误采调解让步得 $400$；而 $\mathcal{R}_{\mathrm{doc}}$ 逐文档抽取后确定性输出 `(500, 30, DocSilent)`，合计精确为 $530$，且注意力计算量降至单长上下文的 $1/3$。

### 1.4 验证验收与 A 线接口
- **可否证验收指标（FAC-R10.1）**：在含“主合同+局部修订补充协议+草稿残留+调解让步+静默缺项”五类混合卷宗基准上，$\mathcal{R}_{\mathrm{doc}}$ 的主张/调解越级率 $= 0$、双版叠算率 $= 0$、`DocSilent -> False/0` 误转率 $= 0$；在 $m = 8$ 份均衡长文书卷宗上，小模型注意力乘加运算量实测下降 $\ge 7\times$。
- **对接 JC 与 A 线接口**：作为 `FactAdmissionServiceV4` 前置确定性归约器 `EpistemicBundleReducer`；A 线可在 `EpistemicDocLattice21.lean` 中机证定理 `R10-1` 的极大元唯一覆盖性与五值格无损投射性质。

---

## 2. 缺口 GAP-R10.2：错法地图 L0 结构不变量商映射与同法域未见新任务子类型的零轨迹受控泛化

### 2.1 现有证据（既有内核已支持能力 vs 精确断点）

1. **既有内核与跨法域边界已确立事实（严禁复造或越界）**：
   - `legal-math-modeling@806f60d0` `08_category_rosetta.tex` 与 `theory/jurisdiction_guard.py` 已确立：流水线组合仅在同分支/同作用域观测保持下有定义，全流水线范畴等价仅为猜想（`\conjectured{}`）；跨法域 `claim_mapping.csv` 存在明确阻碍（`obstruction_kind`），绝不能自动合并不同法域规则。
   - `legal-math-theory-foundations@13122648` 三部错法地图用统一 `B1–B8 / N / R / D / ARCH` 骨架独立盘点了中国内地 **649 条**（16 流程节点 $\times$ 9 部门法）、美国 **940 条**（含 `us/07_特有触发索引.md` 所列 176 项共通机制候选 vs 593 美国特有 / 131 州特有 / 10 法院特有）、香港 **208 条**（含 `hk/05_跨境程序对照.md`“状态不可直写”铁律）。
2. **精确断点**：
   - 已交 `R1–R8` 解决的是**同一已拟合任务模板 $\tau$ 在未见样本 $x \sim \mathcal{P}_\tau$ 上的泛化**。但在中国法 16 节点 $\times$ 9 部门法（$144$ 格工作流）中，我们不可能为每一个新案由或新程序节点都收集大规模教师轨迹！当系统首次遇到**零历史教师轨迹的同法域未见任务子类型 $\tau_{\mathrm{new}}$**（例如已在“民间借贷+劳动争议”上完成拟合，首次面对已签入中国法规则包的“建设工程价款优先受偿权 `B5-014`”或“2026 新修订在线仲裁裁决撤销后起诉 `B3-058`”）时：
     1. 哪些从三地错法地图提炼的机制可以作为**零参数 L0 结构安全门**直接零样本迁移到 $\tau_{\mathrm{new}}$？哪些带法域/机构参数的机制一旦迁移就会造成串法灾难？
     2. 在 $\tau_{\mathrm{new}}$ 上的首日自主错误率上界与所需最小新增校准样本数究竟由什么决定？

### 2.2 候选数学：纤维自由变换不变量判据与同法域未见任务增量键复杂度定理

#### 形式化分解：L0 结构骨架 $\Sigma_{\mathrm{L0}}$ 与签名规则包参数纤维 $\Theta_{J, \tau}$
将法域 $J$ 下任一法律工作流任务 $\tau$ 表示为二元组 $\tau = \bigl(\Sigma_{\mathrm{L0}}(\tau),\ \Theta_{J, \tau}\bigr)$：
- **参数纤维 $\Theta_{J, \tau}$**：完全由该法域签名规则包 `VerifiedRulePackV4` 锁定的法域专属常数、机构门槛、期间数值、起算方向、效力表与跨境登记前置条件（例如中国法民诉判决上诉 $15$ 日送达起算 vs 刑诉 $10$ 日接到次日起算、建工优先权 $18$ 个月；香港法 `Cap. 645` 登记前置、`SCT` $75,000$ 禁律师出庭、烈风黑雨顺延；美国法 `FRCP 6` 法院时区、五州助成过失 `US-B5-099`）。
- **无参数 L0 结构防呆门集合 $\mathcal{G}_{\mathrm{L0}} = \{g_1,\dots,g_{12}\}$**：仅定义在抽象类型签名（认知层级 $\mathcal{T}_{\mathrm{ep}}$、五值状态 $\mathcal{V}_5$、定点数代数 $\mathbb{Z}$、文书回执偏序链、有向无环图与集合包含）上的谓词族——具体涵盖三部工程控制表共同验证的 12 项零参数不变量：(1) 四态认知禁越级；(2) 五值缺项禁压布尔/禁填零；(3) 程序文书多态单调链（草拟 $<$ 提交 $<$ 收执 $<$ 受理/立案 $<$ 生效 $<$ 可执行，禁止跳态直写）；(4) 精确十进制/最小币值整数运算（禁浮点）；(5) 分项求和恒等校验 $\sum_i v_i = v_{\mathrm{tot}}$；(6) 备选/择一诉请禁累加（`alternatively` 取并列分支而非求和）；(7) 多主体多请求独立时钟（禁共用单一截止日）；(8) 代理动作包含于授权范围 $\mathrm{Act} \subseteq \mathrm{Scope}_{\mathrm{auth}}$；(9) 提交重试幂等键防重发；(10) 不可逆处分动作强制二次确认；(11) 裁量区间禁输出唯一单点预测；(12) 跨法域/跨程序效力隔离（$J_1$ 生效 $\not\Rightarrow J_2$ 可执行）。

定义算子/检查器 $M$ 的**纤维置换不变性（Fibre-Substitution Invariance）**：称 $M$ 是 L0 纯结构算子，当且仅当对任意两个合法签名规则包纤维 $\Theta, \Theta' \in \mathfrak{F}$ 及任意同骨架抽象状态 $\sigma$，恒有
$$M(\sigma;\ \Theta) = M(\sigma;\ \Theta') \qquad\text{（即 } M \text{ 的求值不读取任何未绑定于 }\Theta\text{ 显式输入端口的隐式法域常数）}.$$

---

#### 定理 R10-2（跨图结构可迁移充要判据与同法域未见任务增量事实键泛化界定理）

**定理陈述**：
1. **（外域错法地图机制可安全复用的充要条件）** 设 $M$ 为从任一错法地图（含 `us/07` 的 176 项共通候选或 `hk/03` 控制引擎）归纳出的候选控制检查器。$M$ 可在不引入任何跨法域串法错误的前提下复用于中国法工作流任务族 $\{\tau = (\Sigma_{\mathrm{L0}}, \Theta_{\mathsf{CN},\tau})\}$，**当且仅当** $M$ 满足纤维置换不变性（即 $M$ 关于隐式法域纤维常数的自由依赖集 $\mathrm{FreeConst}(M) = \varnothing$，一切法域数值/机构阈值/跨境承认条件均作为来自当前会话已验签名包 $\Theta_{\mathsf{CN},\tau}$ 的**显式受控参数**传入）。反之，若 $\mathrm{FreeConst}(M) \ne \varnothing$（硬编码了任何外域默认期限、利率、过失相抵规则或省略跨境认可登记直接写可执行态），则必存在合法的中国法签名规则包状态使 $M$ 产生确定性越权错判，且该类算子被 `JurisdictionGuard` + `VerifiedRulePackV4` 静态硬阻断。
2. **（同法域未见新任务子类型 $\tau_{\mathrm{new}}$ 的零教师轨迹误差分解与线性增量校准界）**  
   设系统已在中国法已见任务集 $\mathcal{T}_{\mathrm{seen}}$ 上构建了已验 L0 防呆门组 $\mathcal{G}_{\mathrm{L0}}$ 与覆盖已见事实键集 $\mathcal{K}_{\mathrm{seen}} := \bigcup_{\tau \in \mathcal{T}_{\mathrm{seen}}} \mathcal{K}(\mathcal{P}_{\mathsf{CN},\tau})$ 的前端槽位抽取器（在每个已见键 $k \in \mathcal{K}_{\mathrm{seen}}$ 上跨案由同分布抽取失误率 $\le \varepsilon_k$）。现给定一个**从未收集过任何教师推理轨迹的中国法新任务子类型** $\tau_{\mathrm{new}}$，仅接入其经核验的中国法签名规则包 $\mathcal{P}_{\mathsf{CN},\tau_{\mathrm{new}}}$（所需前提事实键集为 $\mathcal{K}_{\mathrm{new}} := \mathcal{K}(\mathcal{P}_{\mathsf{CN},\tau_{\mathrm{new}}})$，新增未见键差集记为 $\Delta\mathcal{K} := \mathcal{K}_{\mathrm{new}} \setminus \mathcal{K}_{\mathrm{seen}}$）。  
   直接令组合系统 $\widehat{S}_{\tau_{\mathrm{new}}} := \mathrm{ApplicationV4}(\mathcal{P}_{\mathsf{CN},\tau_{\mathrm{new}}}) \circ \mathcal{G}_{\mathrm{L0}} \circ \mathcal{R}_{\mathrm{doc}} \circ \widehat{\psi}_{\mathcal{K}_{\mathrm{new}}}$ 运行于 $\tau_{\mathrm{new}}$：
   - **（推理层与 L0 结构层零样本零误差）** 在给定正确准入事实向量条件下，规则涵摄、时际版本路由（`R9-1`）、论辩击败消解、数值守恒与 12 类 L0 结构防呆错误率在首日即**恒等于 $0$**（无需任何 $\tau_{\mathrm{new}}$ 教师推理轨迹！）；
   - **（端到端未见任务风险仅受增量新键 $\Delta\mathcal{K}$ 控制）** 设在新键 $k \in \Delta\mathcal{K}$ 上用极薄槽位抽取器配合少量新键标注样本（每个新键独立校准 $n_{\mathrm{slot}}$ 条单字段短文本样本，**无需收集昂贵的整案多步教师推理轨迹**！）将单键抽取+缺失误判总误差控制在 $\varepsilon^{\mathrm{new}}_k$ 以内，则 $\widehat{S}_{\tau_{\mathrm{new}}}$ 在 $\tau_{\mathrm{new}}$ 上的端到端实质错判率与假拒答率之和严格满足：
     $$\Pr_{x \sim \mathcal{P}_{\tau_{\mathrm{new}}}}\bigl[\widehat{S}_{\tau_{\mathrm{new}}}(x) \ne y^\star(x)\bigr] \le \sum_{k \in \mathcal{K}_{\mathrm{new}} \cap \mathcal{K}_{\mathrm{seen}}} \varepsilon_k \;+\; \sum_{k \in \Delta\mathcal{K}} \varepsilon^{\mathrm{new}}_k.$$
     特别地，使新增未见键总误差不超过 $\eta_{\Delta}$ 所需的**新标注短样本总数**仅为
     $$N_{\mathrm{adapt}}(\tau_{\mathrm{new}}) = O\left(\frac{|\Delta\mathcal{K}|^2}{\eta_{\Delta}^2} \log \frac{|\Delta\mathcal{K}|}{\delta}\right) \qquad\text{（仅与新增原子事实键个数 } |\Delta\mathcal{K}| \text{ 多项式相关，与规则组合路径数 } 2^{|\mathcal{R}_{\mathrm{new}}|} \text{ 完全无关！）}.$$

**证明**：  
1. **第 1 款证明**：若 $\mathrm{FreeConst}(M) = \varnothing$，则 $M$ 仅检验类型不变量（如分项和等于总计、认知标签 $\eta \ge 3$、备选分支不相加），这些不变量在任意签名规则包下均为语义公理，故零串法。反之，若 $M$ 硬编码了外域常数 $c_{\mathrm{ext}} \ne c_{\mathsf{CN}}$（如把上诉期硬编码为美国民事 $30$ 日或香港 $28$ 日，或把香港判决直接标为内地可执行），取一个处于 $\min(c_{\mathrm{ext}}, c_{\mathsf{CN}}) < \Delta t < \max(c_{\mathrm{ext}}, c_{\mathsf{CN}})$ 的合法中国法案件状态，$M$ 的输出必与中国法签名规则包真值相反。  
2. **第 2 款证明**：对任意 $x \sim \mathcal{P}_{\tau_{\mathrm{new}}}$，由于 $\mathcal{P}_{\mathsf{CN},\tau_{\mathrm{new}}}$ 已签名核验且 `ApplicationV4` 求解器配有独立 `IndependentCheckerV4`（第 `3358` 行），一旦所有前提键 $k \in \mathcal{K}_{\mathrm{new}} = (\mathcal{K}_{\mathrm{new}} \cap \mathcal{K}_{\mathrm{seen}}) \sqcup \Delta\mathcal{K}$ 的准入五值状态均与真实案卷一致（事件 $E_{\mathrm{all}}$），确定性内核 + $\mathcal{G}_{\mathrm{L0}}$ 的输出必与独立规范真值 $y^\star(x)$ 逐点相等（含真缺件时诚实输出 `MISSING_REQUIRED_FACT`）。故出错事件满足 $\bigl\{\widehat{S}_{\tau_{\mathrm{new}}}(x) \ne y^\star(x)\bigr\} \subseteq E_{\mathrm{all}}^c = \bigcup_{k \in \mathcal{K}_{\mathrm{new}}} E_k^c$。对互斥划分 $(\mathcal{K}_{\mathrm{new}} \cap \mathcal{K}_{\mathrm{seen}}) \sqcup \Delta\mathcal{K}$ 应用联合界立得误差不等式。对每个新键 $k \in \Delta\mathcal{K}$，要求单键误差 $\varepsilon^{\mathrm{new}}_k \le \eta_\Delta / |\Delta\mathcal{K}|$，由标准二项误差集中不等式（Hoeffding/Chernoff），每个新键仅需 $n_{\mathrm{slot}} = O\bigl((|\Delta\mathcal{K}|/\eta_\Delta)^2 \log(|\Delta\mathcal{K}|/\delta)\bigr)$ 条**单槽位标注短片段**（若单键抽取器在基础门槛之上误差接近零，经验伯恩斯坦界进一步降至 $O(|\Delta\mathcal{K}|/\eta_\Delta \cdot \log(|\Delta\mathcal{K}|/\delta))$），完全不需要采集教师大模型在 $\tau_{\mathrm{new}}$ 上的整案推理轨迹！ $\blacksquare$

### 2.3 最小独立反例（R10-C2：混入外域硬编码常数导致串法 vs L0 纯结构门零样本拦截未见新案由翻车）

- **反例 A（外域常数越界串法）**：在跨境民商事执行咨询中，若把“已生效金钱判决 $\Rightarrow$ 可直接申请强制执行”当作跨法域通用规则（漏掉 `hk/05_跨境程序对照.md` 与 `E7` 的法域标签隔离），会把一份尚未在香港原讼法庭依 `Cap. 645` 获准登记的内地生效判决直接输出为“可在港申请扣押执行”（100% 程序违法）；而 L0 不变量 $g_{12}$ `ExecStatus(J_1) != ExecStatus(J_2)` 不含任何具体条文常数，零样本拦截一切跨法域状态直写。
- **反例 B（未见中国法新案由零轨迹接替）**：设系统此前仅见过“民间借贷”，从未见过“建设工程施工合同优先受偿权”（已签入中国法规则包：工程竣工或约定竣工日起 **18 个月**除斥期间，`B5-014` + `C-B4-时效` 除斥期间不中止不中断）。若用未针对建工微调的小模型直接端到端回答，小模型常沿旧法记忆错答“6 个月”或错答“发催款函可中断”；而 $\widehat{S}_{\tau_{\mathrm{new}}}$ 复用已见日期抽取键（$|\Delta\mathcal{K}| = 1$，仅新增“约定/实际竣工日”单键），由签名包自动锁定 18 个月且不适用中断，首日零教师轨迹即 $100\%$ 答对！

### 2.4 验证验收与 A 线接口
- **可否证验收指标（FAC-R10.2）**：静态审计 $\mathcal{G}_{\mathrm{L0}}$ 全部 12 项检查器的 `FreeConst = \varnothing`；在留出 3 个全新中国法案由（零教师整案轨迹、仅给签名规则包与每新增槽位 $\le 30$ 条单字段短样本）的留出泛化测试中，规则适用与计算结构错误率 $= 0\%$，总耗费相比收集整案教师蒸馏数据下降 $> 10\times$。
- **对接 JC 与 A 线接口**：直接对接 `theory/jurisdiction_guard.py` 与 `ApplicationV4` 输入前置校验层；A 线可在 `UnseenTaskFibre21.lean` 中机证定理 `R10-2` 的联合界与自由常数分离充要性。

---

## 3. 缺口 GAP-R10.3：裁量区间反伪精确门禁与 `jc-business-root/1` 超预算场景的截断稀疏卷积守恒定理

### 3.1 现有证据（既有内核已支持能力 vs 精确断点）

1. **既有内核已支持**：
   - `juris-calculus@df3fa396` `compiler_core/application.py`（`_business_task_row`，第 `2611–2772` 行）已内置 `jc-business-root/1` 条件商业分析引擎：严格校验逐世界本金守恒律 `C >= 0; U >= 0; C*U = 0; C - U + recognized == principal`（第 `2743` 行），采用“求解器笛卡尔积枚举 + 校验器位掩码枚举”双独立路径（第 `2744–2747` 行），并将输出强制标为 `DecisionStatusV4.HYPOTHETICAL_RESULT`（绝不冒充法院判决或胜诉率预测）。
   - 三部错法地图均将裁量边界独立成册（中国 `D` 册 60 条、`C-B8-裁量`：“刑期/责任比例/赔偿裁量/策略输出唯一‘正确’数字 $\to$ 拦截，改并列区间”）。
2. **精确断点**：
   - **断点 A（反向拟合教师模型时的“伪精确单点污染”）**：大语言模型在责任比例（如七三开）、精神损害抚慰金或违约金酌减幅度等裁量槽位上，习惯输出看似专业的**单一具体数字**。若学生系统盲目用单点回归去拟合教师在裁量题上的单点输出，就会把教师的语料众数幻觉固化成违反 `C-B8-裁量` 的非法唯一预测！
   - **断点 B（`jc-business-root/1` 在 $W > 20$ 争议项下的指数枚举爆预算退化，以及大模型线性均值代入的 Jensen 偏差）**：`application.py` 第 `2682–2735` 行通过枚举全部 $2^W$ 个有限世界（`solver_product_enumeration` 与 `checker_bitmask_enumeration`）计算期望可回收本金 $\mathbb{E}[C]$ 与超付残差风险 $\mathbb{E}[U]$。当真实商事对账案件含 $W = 30 \sim 50$ 笔独立争议抵扣项时，$2^{30} > 10^9$ 必耗尽 `solve_budget`，退化为 `BusinessCompletionV5.PARTIAL_SCENARIOS`（第 `2721–2735` 行）；而若改由大模型或朴素表格直接用期望抵扣额 $\mathbb{E}[R]$ 代入公式 $\max(0, P - \mathbb{E}[R])$，则会因分段拐点非线性产生严重的 **Jensen 低估偏差**！

### 3.2 候选数学：裁量集值投影优势定理与截断稀疏子集和精确守恒 DP 定理

#### 定理 R10-3（裁量槽位集值优势判据与免枚举 $2^W$ 世界的截断稀疏卷积精确守恒定理）

**定理陈述**：
1. **（裁量边界集值投影严格优于单点教师定理）** 设某法律目标量的独立规范真值标准为**法定裁量区间** $Y^\star(x) = [L(z^\star(x)), U(z^\star(x))]$（其中 $L(z) < U(z)$ 由签名规则包中的法定上下限给出，且法律规则声明 `unique_point_forbidden = True`，对应 `C-B8-裁量`）。在此类任务上，独立正确性损失函数定义为：任何输出单一无区间点值 $\hat{y} \in \mathbb{R}$ 的系统因违反裁量合规门禁判为错误（损失 $= 1$），仅当输出核验区间 $[\hat{L}, \hat{U}] = [L(z^\star(x)), U(z^\star(x))]$ 并挂接人工裁量要素清单（`REVIEW_ONLY_RESULT`）时损失 $= 0$。  
   则：即便成熟教师大模型在每次采样时输出落入 $[L, U]$ 内的某个合理单点 $y_{\mathrm{LLM}}(x) \in [L, U]$，其独立合规正确率仍为 **$0\%$**；而将教师/小模型仅用于抽取法定锚点参数 $\hat{z}(x)$、再由内核区间算子输出 $[L(\hat{z}(x)), U(\hat{z}(x))]$ 的受控学生系统，其独立合规正确率达到 $\Pr[\hat{z}(x) = z^\star(x)] \ge 1 - \varepsilon_{\mathrm{slot}}$，**在独立正确性准则下严格超越单点输出教师**！
2. **（`jc-business-root/1` 免枚举 $2^W$ 世界的截断稀疏卷积精确有理数守恒定理）**  
   设商事本金对账任务的主张本金为正整数 $P \in \mathbb{Z}_{>0}$（最小币值单位），共有 $W$ 笔相互独立的争议已付/抵扣项，第 $j$ 笔整数金额为 $r_j \in \mathbb{Z}_{>0}$，条件成立权重为精确有理数 $p_j \in \mathbb{Q} \cap [0, 1]$（$j = 1,\dots,W$）。在每个世界 $b = (b_1,\dots,b_W) \in \{0, 1\}^W$（概率 $\mu(b) = \prod_{j=1}^W p_j^{b_j}(1-p_j)^{1-b_j}$）中，认定抵扣总额为 $R(b) = \sum_{j=1}^W r_j b_j$，本金余额为 $C(b) = \max(0, P - R(b))$，超付残差为 $U(b) = \max(0, R(b) - P)$。则：
   - **（朴素期望代入的严格低估偏差）** 只要分布 $\mu$ 同时对 $\{R(b) < P\}$ 与 $\{R(b) > P\}$ 赋正概率（即存在欠付世界也存在超付世界），任何用期望抵扣 $\mathbb{E}_\mu[R] = \sum_{j=1}^W p_j r_j$ 直接代入拐点函数的近似器 $\widetilde{C} := \max(0, P - \mathbb{E}_\mu[R])$、$\widetilde{U} := \max(0, \mathbb{E}_\mu[R] - P)$ 必产生**双向严格低估误差**：
     $$\mathbb{E}_\mu[C] > \max\bigl(0,\ P - \mathbb{E}_\mu[R]\bigr), \qquad \mathbb{E}_\mu[U] > \max\bigl(0,\ \mathbb{E}_\mu[R] - P\bigr)!$$
   - **（截断在 $< P$ 的多项式时间精确有理数求解与双路径校验）** 定义仅在严格小于 $P$ 的状态集 $\{0, 1, \dots, P-1\}$ 上演化的**截断稀疏动态规划分布** $q^{(j)} : \{0,\dots,P-1\} \to \mathbb{Q}$：
     $$q^{(0)}(s) := \mathbf{1}[s = 0], \qquad q^{(j)}(s) := (1 - p_j)\, q^{(j-1)}(s) + p_j\, q^{(j-1)}(s - r_j)\cdot \mathbf{1}[s \ge r_j] \quad (0 \le s \le P - 1),$$
     即一切累加后 $\ge P$ 的转移分支**直接丢弃不建状态**！令终态表 $q^{(W)}$ 上的稀疏非零状态集为 $\mathcal{S}_{<P} := \{s \in [0, P-1] : q^{(W)}(s) > 0\}$，计算：
     $$\widehat{E}_C := \sum_{s \in \mathcal{S}_{<P}} (P - s)\, q^{(W)}(s), \qquad \widehat{E}_R := \sum_{j=1}^W p_j r_j, \qquad \widehat{E}_U := \widehat{E}_C + \widehat{E}_R - P.$$
     则 $(\widehat{E}_C,\ \widehat{E}_U,\ \widehat{E}_R)$ 与穷举全部 $2^W$ 个世界所得的精确有理数期望 $(\mathbb{E}_\mu[C],\ \mathbb{E}_\mu[U],\ \mathbb{E}_\mu[R])$ **100% 精确恒等**，严格满足期望级守恒律 $\widehat{E}_C - \widehat{E}_U + \widehat{E}_R = P$，且时间复杂度从指数级 $\Theta(2^W)$ 降至伪多项式/稀疏多项式级 **$O\bigl(W \cdot |\mathcal{S}_{<P}|\bigr) \le O(W \cdot P)$**（当金额带最大公约数 $g = \gcd(P, r_1, \dots, r_W) > 1$ 时状态数进一步精确压缩至 $\le \lceil P / g \rceil$）！同时，可用**生成函数多项式模 $x^P$ 分治乘法** $Q(x) = \prod_{j=1}^W \bigl((1-p_j) + p_j x^{r_j}\bigr) \bmod x^P$ 作为**完全独立的第二校验路径**（时间 $O(W \cdot (P/g)\log(P/g))$），100% 保留 `jc-business-root/1` 的双路径独立互验架构！

**证明**：  
1. **第 1 款证明**：由损失函数定义，任何点输出系统在 $L < U$ 裁量题上合规率为 $0$；而学生系统仅当锚点槽位 $\hat{z}(x) \ne z^\star(x)$ 时才算错区间端点 $[L, U]$，故正确率 $= \Pr[\hat{z}(x) = z^\star(x)] \ge 1 - \varepsilon_{\mathrm{slot}} > 0$。  
2. **第 2 款证明**：  
   - *严格 Jensen 偏差*：函数 $\varphi_C(r) = \max(0, P - r)$ 在 $\mathbb{R}$ 上凸。设存在 $b^-$（$\mu(b^-)>0, R(b^-) < P$）与 $b^+$（$\mu(b^+)>0, R(b^+) > P$）。若 $\mathbb{E}_\mu[R] \ge P$，则 $\max(0, P - \mathbb{E}_\mu[R]) = 0$，但 $\mathbb{E}_\mu[C] \ge \mu(b^-)(P - R(b^-)) > 0$；若 $\mathbb{E}_\mu[R] < P$，则 $\max(0, P - \mathbb{E}_\mu[R]) = P - \mathbb{E}_\mu[R]$，而由点态恒等式 $C(b) = (P - R(b)) + U(b)$ 取期望得 $\mathbb{E}_\mu[C] = (P - \mathbb{E}_\mu[R]) + \mathbb{E}_\mu[U] \ge (P - \mathbb{E}_\mu[R]) + \mu(b^+)(R(b^+) - P) > P - \mathbb{E}_\mu[R]$！同理证得 $\mathbb{E}_\mu[U]$ 的严格不等式。  
   - *截断卷积精确性*：由于所有 $r_j > 0$ 非负，子集和在逐步加入第 $1,\dots,W$ 项时**单调不减**——一旦某部分和在中间步骤 $j$ 达到 $\ge P$，其后续所有扩展世界的最终总和 $R(b)$ 必满足 $R(b) \ge P$，从而在这些世界上恒有 $C(b) = \max(0, P - R(b)) = 0$！反之，任何最终满足 $R(b) \le P - 1$ 的世界，其在每一步 $1 \le j \le W$ 的前缀和均必 $\le P - 1$，从未被截断丢弃。归纳即证对一切 $0 \le s \le P - 1$，$q^{(W)}(s) = \Pr_\mu[R(b) = s]$ 精确成立！于是
     $$\mathbb{E}_\mu[C] = \sum_{s=0}^{\infty} \max(0, P - s)\Pr_\mu[R(b) = s] = \sum_{s=0}^{P-1} (P - s)\, q^{(W)}(s) = \widehat{E}_C.$$
     再对逐世界精确守恒式 $C(b) - U(b) + R(b) = P$（在全体 $2^W$ 个世界上恒成立）两边关于概率测度 $\mu$ 取线性期望，得 $\mathbb{E}_\mu[C] - \mathbb{E}_\mu[U] + \mathbb{E}_\mu[R] = P \implies \mathbb{E}_\mu[U] = \mathbb{E}_\mu[C] + \mathbb{E}_\mu[R] - P = \widehat{E}_U$。生成函数 $Q(x) \bmod x^P$ 的 $x^s$（$0 \le s < P$）系数由多项式环商同态 $\mathbb{Q}[x] \to \mathbb{Q}[x]/(x^P)$ 精确等于 $q^{(W)}(s)$，构成无共享代码路径的独立代数校验器。 $\blacksquare$

### 3.3 最小独立反例（R10-C3：$W=30$ 笔争议付款下指数枚举超时与均值代入双向失真）

- **合成反例设置**：先看 2 笔极简核对（$P = 100$，$r_1 = r_2 = 80$，$p_1 = p_2 = 1/2$）：
  - 大模型/表格均值代入：$\mathbb{E}[R] = 80 \implies \widetilde{C} = \max(0, 100 - 80) = \mathbf{20}$，$\widetilde{U} = \max(0, 80 - 100) = \mathbf{0}$（漏算 $15$ 单位应收期望并把 $15$ 单位超付返还风险算成 $0$！）；
  - 截断稀疏 DP（仅保留 $< 100$ 状态 $\{0, 80\}$，丢弃 $160 \ge 100$）：$q^{(2)}(0) = 1/4,\ q^{(2)}(80) = 1/2 \implies \widehat{E}_C = 100(1/4) + 20(1/2) = \mathbf{35}$，$\widehat{E}_U = 35 + 80 - 100 = \mathbf{15}$，与 4 世界穷举分毫不差！
  - 放大到真实多期供货对账 $W = 30$ 笔（每笔 $r_j \in \{10, 20, \dots, 80\}$，$P = 500$，$g = 10$）：`jc-business-root/1` 现有位掩码枚举需跑 $2^{30} = 1,073,741,824$ 个世界，必然超预算降级为 `PARTIAL_SCENARIOS`；而截断稀疏 DP + 模 $x^{50}$ 多项式互验仅需 $P/g = 50$ 个有理数状态，$30 \times 50 = \mathbf{1,500}$ 次乘加即给出 **100% 精确有理数真值**！

### 3.4 验证验收与 A 线接口
- **可否证验收指标（FAC-R10.3）**：在 $W \le 16$ 上与现有 `jc-business-root/1` 全世界枚举逐位有理数对比差异 $= 0$；在 $W = 40, P/g = 200$ 上双路径（截断 DP vs 模 $x^{P/g}$ 多项式乘法）100% 精确一致且单次耗时 $< 5\text{ ms}$（相比 $2^{40}$ 枚举实现从不可算到毫秒级精确可算）；在 `D` 册裁量基准上唯一数字违规输出率 $= 0\%$。
- **对接 JC 与 A 线接口**：直接作为 `compiler_core/business_root` 的新增注册精确表示模式 `exact_truncated_convolution_v2`（保持与 `exact_finite_worlds` 同级的双路径互验与 `HYPOTHETICAL_RESULT` 边界）；A 线可在 `TruncatedConservationDP21.lean` 中机证定理 `R10-3` 的期望守恒恒等式、Jensen 严格不等式与商环 $\mathbb{Q}[x]/(x^P)$ 同态等价定理。
