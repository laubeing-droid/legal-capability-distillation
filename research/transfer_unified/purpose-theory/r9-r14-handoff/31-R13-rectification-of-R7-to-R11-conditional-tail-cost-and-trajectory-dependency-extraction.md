# 候选数学原件 R13（公开脱敏严密闭环版）：R7–R11 独立反审漏洞全量修复、逆向选择回退协方差精确资源恒等式、可观测轨迹完备依赖抽取与耦合 Nogood 参数修复定理

> **状态与公开合规声明**：**【公开脱敏候选数学原件｜G 线单人推导，全合成数值（零私有案号/例数、零本地路径、零账号状态），未编写 `.lean`、未运行 CI、未做实机硬件测速（`CI_NOT_RUN` / `NOT_FORMALIZED_IN_LEAN` / `MEASUREMENT_NOT_RUN`），可直接放入公开候选仓供 A 线独立审计与机证】**
> - **前置冻结与去重锚点**：
>   1. 已交脱敏原件 `25-R7`（`089099ba...`）、`26-R8`（`486d9430...`）及 `27-R9`（`5c3ff203...`）、`28-R10`（`91cc7c9c...`）、`29-R11`（`2c322493...`）、`30-R12`（`134ab159...`）原样字节冻结不改写。
>   2. 严格对齐公开审查意见 `laubeing-droid/legal-capability-distillation` `COORDINATION_REVIEW.md`（提交 `8e8b5be83d3879926410a1917e366605104a9359` / 评论 `#8247012922`）及对 `R9–R11` 的初审反例，并与既有公开结题成果 `laubeing-droid/legal-math-theory-foundations#23`（`#issuecomment-8096315177`：已知丰富依赖快照下四对象七变更 28 项含 4 项“同值异源”精确增量重算）严格去重——**绝不重证已知依赖下的有限快照重算**，专攻“未预塞路由时如何从可访问结构化轨迹抽取并核验依赖完整性、分离旧案固定回放与现行法新例外”及 `R7–R11` 全部充要条件漏洞。

---

## 1. 缺口 GAP-R13.1：修复 `R8-3` 与 `R11-3` 的回退成本致命反例——逆向选择协方差恒等式与并行关键路径资源分账

### 1.1 现有证据与两处精确反例（彻底废除“无条件均价直乘”与“上界冒充充要”）

1. **反例 R13-C1a（驳倒 `R8-3` 无条件均价乘积判据 $\rho + p_{\mathrm{fb}} < 1$：困难案逆向选择正协方差陷阱）**：  
   设任务分布由两类等概率案件组成（$\Pr[\mathcal{X}_{\mathrm{easy}}] = \Pr[\mathcal{X}_{\mathrm{hard}}] = 1/2$）：教师大模型在简单案耗费 $1$、困难案耗费 $9$，故教师无条件期望耗费为 $\mathbb{E}[D_{\mathrm{T}}] = \frac{1+9}{2} = \mathbf{5}$。设学生主路径在每案均固定耗费 $D_{\mathrm{main}} \equiv 1$（主路径成本比 $\rho = 1/5 = 0.2$），且**恰在困难案上触发整案回退**（$\mathbf{1}_F = \mathbf{1}_{\mathcal{X}_{\mathrm{hard}}}$，回退概率 $p_{\mathrm{fb}} = 0.5$，回退增量耗费 $D_{\mathrm{fb}}^{\mathrm{inc}} = 9$）。  
   - 按 `R8-3` 误印的无条件乘积式：$\rho + p_{\mathrm{fb}} = 0.2 + 0.5 = 0.7 < 1$，错判为“节省 $30\%$ 资源”；
   - **真实期望总耗费**：$\mathbb{E}[D_{\mathrm{main}} + \mathbf{1}_F D_{\mathrm{fb}}^{\mathrm{inc}}] = 1 + \frac{1}{2} \times 9 = \mathbf{5.5} > 5 = \mathbb{E}[D_{\mathrm{T}}]$（**真实耗费反而上升 $10\%$**！根源在于回退指示变量 $\mathbf{1}_F$ 与回退代价 $D_{\mathrm{fb}}^{\mathrm{inc}}$ 强烈正相关：$\mathrm{Cov}(\mathbf{1}_F, D_{\mathrm{T}}) = +2 > 0$）。
2. **反例 R13-C1b（驳倒 `R11-3` 将回退成本上界 $q_{\mathrm{fb}}\overline{C}_{\mathrm{fb}}^{\max}$ 写成“当且仅当”：充分条件误作必要条件）**：  
   设主路固定耗费 $C_{\mathrm{main}} = 9$，回退概率 $p_{\mathrm{fb}} = 1$，实际发生的局部增量回退耗费恒为 $C_{\mathrm{fb}}^{\mathrm{inc}}(x) \equiv 1$，但粗上界取为 $\overline{C}_{\mathrm{fb}}^{\max} = 5$，教师耗费为 $C_{\mathrm{T}} \equiv 12$。  
   - **真实期望总耗费**：$9 + 1 \times 1 = \mathbf{10} < 12$（确实严格降低了资源！）；
   - 按上界不等式：$9 + 1 \times 5 = \mathbf{14} \not< 12$。证明上界替换**仅构成充分条件，绝非必要条件**！

### 1.2 候选数学：全维度条件尾期望/协方差充要资源定理与关键路径/峰值分离准则

#### 定理 R13-1（含逆向选择协方差的加性资源严格下降充要恒等式与非加性资源关键路径准则）

设案件 $x \sim \mathcal{P}_X$，学生系统在样本 $x$ 上的主路径（含小模型抽取、工具执行、重试修复、JC 内核求解与独立校验、审计落盘及一切失败尝试）实际物理耗费为可测非负随机变量 $R_{\mathrm{main}}(x) \ge 0$，回退触发事件为 $F = \{x : \mathbf{1}_F(x) = 1\}$（记 $p_{\mathrm{fb}} := \Pr[F]$），触发回退时在主路径已发生耗费之上新增的**实际增量回退耗费**为 $R_{\mathrm{fb}}^{\mathrm{inc}}(x) \ge 0$，教师系统在同一样本 $x$ 上的全耗费为 $R_{\mathrm{T}}(x) \ge 0$（均设一阶矩有限，参数化硬件算式仅作理论复杂度模型，绝不冒充实机测量值）。则：

1. **（加性守恒资源维度——能耗、总 FLOPs、总 HBM 读写字节、总计费成本的精确充要判据）**  
   对任一加性资源维度，学生端到端期望总耗费满足精确分解恒等式：
   $$\mathbb{E}\bigl[R_{\mathrm{stu}}(x)\bigr] = \mathbb{E}\bigl[R_{\mathrm{main}}(x)\bigr] + \mathbb{E}\bigl[\mathbf{1}_F(x)\, R_{\mathrm{fb}}^{\mathrm{inc}}(x)\bigr] = \begin{cases} \mathbb{E}[R_{\mathrm{main}}(x)] + p_{\mathrm{fb}}\, \mathbb{E}\bigl[R_{\mathrm{fb}}^{\mathrm{inc}}(x) \mid F\bigr], & p_{\mathrm{fb}} > 0,\\[4pt] \mathbb{E}[R_{\mathrm{main}}(x)], & p_{\mathrm{fb}} = 0,\end{cases}$$
   且当 $\operatorname{Var}(R_{\mathrm{fb}}^{\mathrm{inc}}) < \infty$ 时恒有协方差展开：
   $$\mathbb{E}\bigl[\mathbf{1}_F(x)\, R_{\mathrm{fb}}^{\mathrm{inc}}(x)\bigr] = p_{\mathrm{fb}}\, \mathbb{E}\bigl[R_{\mathrm{fb}}^{\mathrm{inc}}(x)\bigr] + \operatorname{Cov}\bigl(\mathbf{1}_F(x),\ R_{\mathrm{fb}}^{\mathrm{inc}}(x)\bigr).$$
   因此，期望资源严格降低 $\mathbb{E}[R_{\mathrm{stu}}(x)] < \mathbb{E}[R_{\mathrm{T}}(x)]$ 的**真正充分必要条件**是“自主结案净省总额严格大于回退案件额外损耗总额”：
   $$\mathbb{E}\Bigl[\mathbf{1}_{F^c}(x)\bigl(R_{\mathrm{T}}(x) - R_{\mathrm{main}}(x)\bigr)\Bigr] \;>\; \mathbb{E}\Bigl[\mathbf{1}_F(x)\bigl(R_{\mathrm{main}}(x) + R_{\mathrm{fb}}^{\mathrm{inc}}(x) - R_{\mathrm{T}}(x)\bigr)\Bigr].$$
   特别地：
   - 仅当 $\operatorname{Cov}(\mathbf{1}_F, R_{\mathrm{fb}}^{\mathrm{inc}}) \le 0$（例如回退与案件复杂度独立，或优先在短案回退）且 $R_{\mathrm{fb}}^{\mathrm{inc}}(x) \le R_{\mathrm{T}}(x)$ 时，才允许简化为无条件乘积充分判据 $\mathbb{E}[R_{\mathrm{main}}] + p_{\mathrm{fb}}\mathbb{E}[R_{\mathrm{T}}] < \mathbb{E}[R_{\mathrm{T}}]$；
   - 在一般正相关逆向选择（$\operatorname{Cov}(\mathbf{1}_F, R_{\mathrm{fb}}^{\mathrm{inc}}) > 0$）下，若二阶矩有限，由柯西—施瓦茨不等式给出**单侧充分（非必要）安全包络**：
     $$\mathbb{E}[R_{\mathrm{main}}] + p_{\mathrm{fb}}\,\mathbb{E}[R_{\mathrm{fb}}^{\mathrm{inc}}] + \sqrt{p_{\mathrm{fb}}(1 - p_{\mathrm{fb}})\operatorname{Var}(R_{\mathrm{fb}}^{\mathrm{inc}})} \;<\; \mathbb{E}[R_{\mathrm{T}}] \implies \mathbb{E}[R_{\mathrm{stu}}] < \mathbb{E}[R_{\mathrm{T}}].$$
2. **（非加性资源维度——端到端挂钟时延与峰值显存的关键路径/上确界准则）**  
   当执行图 $\mathcal{G}_{\mathrm{exec}}(x) = (V_{\mathrm{op}}, E_{\mathrm{dep}})$ 含并行分支（如 $m$ 份文档并行抽取或计算与 I/O 重叠）时，挂钟时延**不等于**各节点耗时之和，而由调度有向无环图的关键路径决定，峰值显存由并发活跃集上确界决定：
   $$\mathrm{Lat}_{\mathrm{stu}}(x) = \max_{\pi \in \mathrm{Paths}(\mathcal{G}_{\mathrm{exec}}(x))} \sum_{u \in \pi} \tau_u(x) + \mathbf{1}_F(x)\,\tau_{\mathrm{fb}}^{\mathrm{inc}}(x), \qquad \mathrm{Mem}_{\mathrm{peak}}(x) = \max_{t \in [0, \mathrm{Lat}_{\mathrm{stu}}(x)]} \sum_{u \in \mathrm{Active}_t(x)} M_u(x).$$
3. **（零分母安全与自主完成 vs 兜底完成分账修正，补严 `R8-1`）**  
   对任一评估分层子集 $\mathcal{E} \in \{\mathcal{E}_{\mathrm{solv}}, \mathcal{E}_{\mathrm{unk}}, \mathcal{E}_{\mathrm{conf}}, \mathcal{E}_{\mathrm{disc}}\}$，当样本集中 $|\mathcal{D} \cap \mathcal{E}| = 0$（如全有解合成例中无真缺件样本）时，对应分层的经验比率定义为类型化标签 $\mathsf{STRATUM\_EMPTY\_UNMEASURED}$（严禁定义 $0/0 = 0$ 冒充零妄断率！）；在非空 $\mathcal{E}_{\mathrm{solv}}$ 上必须分列**纯自主完成率** $\mathrm{Comp}_{\mathrm{auto}} = \Pr[\mathbf{1}_F = 0 \land \widehat{S}(x) = y^\star(x) \mid \mathcal{E}_{\mathrm{solv}}]$ 与**含回退系统总完成率** $\mathrm{Comp}_{\mathrm{sys}} = \Pr[\widehat{S}_{\mathrm{with\_fb}}(x) = y^\star(x) \mid \mathcal{E}_{\mathrm{solv}}]$（不触发回退 $\mathbf{1}_F = 0$ 本身绝不蕴涵正确率，仍须减去自主错判率 $\mathrm{Err}_{\mathrm{auto}}$）。

**证明**：  
(1) 由 $R_{\mathrm{stu}}(x) = R_{\mathrm{main}}(x) + \mathbf{1}_F(x) R_{\mathrm{fb}}^{\mathrm{inc}}(x)$ 及 $\mathbb{E}[\mathbf{1}_F] = p_{\mathrm{fb}}$，条件期望定义直接给出 $p_{\mathrm{fb}} > 0$ 时的等式；由 $\operatorname{Cov}(\mathbf{1}_F, Y) = \mathbb{E}[\mathbf{1}_F Y] - \mathbb{E}[\mathbf{1}_F]\mathbb{E}[Y]$ 立得协方差展开。再将 $R_{\mathrm{T}}(x)$ 按 $1 = \mathbf{1}_{F^c}(x) + \mathbf{1}_F(x)$ 拆开：
$$\mathbb{E}[R_{\mathrm{T}}] - \mathbb{E}[R_{\mathrm{stu}}] = \mathbb{E}\bigl[\mathbf{1}_{F^c}(R_{\mathrm{T}} - R_{\mathrm{main}}) + \mathbf{1}_F(R_{\mathrm{T}} - R_{\mathrm{main}} - R_{\mathrm{fb}}^{\mathrm{inc}})\bigr],$$
令其 $> 0$ 移项即得充要不等式。又由柯西—施瓦茨不等式 $|\operatorname{Cov}(\mathbf{1}_F, R_{\mathrm{fb}}^{\mathrm{inc}})| \le \sqrt{\operatorname{Var}(\mathbf{1}_F)\operatorname{Var}(R_{\mathrm{fb}}^{\mathrm{inc}})} = \sqrt{p_{\mathrm{fb}}(1-p_{\mathrm{fb}})\operatorname{Var}(R_{\mathrm{fb}}^{\mathrm{inc}})}$，代入协方差展开即得充分包络。 (2)(3) 由并行调度完工时间归纳与条件概率定义直接成立。 $\blacksquare$

### 1.3 验证验收与 A 线接口
- **可否证验收（FAC-R13.1）**：在反例 `R13-C1a`（输出 $4.5 \times 0.5$? 精确算：左端 $\frac{1}{2}(1-1) = 0$，右端 $\frac{1}{2}(1+9-9) = 0.5$，$0 \not> 0.5$，100% 检出耗费倒挂！）与 `R13-C1b`（左端 $0$，右端 $1\times(9+1-12) = -2$，$0 > -2$，100% 判定真实省耗！）上双向判别无误；A 线在形式化资源定理时统一采用定理 `R13-1` 替代 `R8-3` 的独立乘积式与 `R11-3` 的上界等价式。

---

## 2. 缺口 GAP-R13.2（与 T23 严格去重后的真正新问题）：不预塞路由时从可观测结构化轨迹抽取完备丰富依赖（含负排他门、外参表、同值异源）与“旧案回放 vs 现行法新例外”分离定理

### 2.1 现有证据（既有公开结题成果 T23 已解决部分 vs 真正未解新缺口）

1. **既有成果去重声明（绝不重证 T23）**：
   - 公开结题记录 `laubeing-droid/legal-math-theory-foundations#23`（`#issuecomment-8096315177`）已在有限反例夹具（4 对象 $\times$ 7 类单源修订 $= 28$ 项，实际变化 11 项，含 4 项“数值结果相同但外部法源/费率表依据改变”的 `same_rate_new_source`）上证明：**仅记录旧正激发依赖会漏算新扩范围、未触发排他例外与未记录外参表（漏 5 多 4）；而一旦预先存好完整丰富依赖五元组 `(解释版本, 适用域门, 否定排他集, 外参源标识, 费率/有效位)`，差量重算即可 11/11 精确命中全量变化**。
   - `R9-2` 的 `SC-DRed` 同样假定了规则超图的前提结构已经显式给定。
2. **真正未解的数学缺口**：
   - 在反向拟合大语言模型或审计黑盒/半结构化历史轨迹时，**没有人把正确的丰富依赖表预先塞给我们**！特别是：
     1. 当某条否定排他例外 $e \in D_{\mathrm{neg}}$（如“法定除外情形”）在常规正例轨迹中恒为 `False`，或外部参数表引用 $p \in D_{\mathrm{ext}}$（如某期基准利率表/司法解释文号）在同批轨迹中未发生切换时，**仅观察正例值输出 $y$ 如何避免漏抽潜伏负前提 $e$ 与同值外参源 $p$？**
     2. 当法规发生新修订（新增排他例外或切换外参法源，可能产出**相同金额但不同法律依据**！）时，如何形式化隔离**固定历史快照审计回放（`FrozenReplay`）**与**依现行法重新核验（`CurrentLawReEval`）**，防止重算器把历史回放污染或漏报“同值异源”依据漂移？

### 2.2 候选数学：值—依据有序对敏感度辨识算子、闭合输入隔离完备性证书与回放/现行法双态分流定理

#### 形式化模型：带依据摘要的可观测输出对与四类真实依赖集
设目标计算单元（教师可观测结构化输出段或候选合成模块）为映射
$$\mathcal{F} : \mathcal{Z}_{\mathrm{dom}} \times \mathcal{E}_{\mathrm{env}} \to \mathcal{Y} \times \mathcal{G}_{\mathrm{cite}}, \qquad (z, \omega) \mapsto \bigl(\mathrm{Val}(z, \omega),\ \mathrm{Ground}(z, \omega)\bigr),$$
其中：
- $z \in \mathcal{Z}_{\mathrm{dom}} \subseteq \prod_{i \in \mathcal{U}_{\mathrm{fact}}} \mathcal{V}_i$ 为案件事实五值向量；
- $\omega = (\omega_{\mathrm{ver}}, \omega_{\mathrm{ext}}) \in \mathcal{E}_{\mathrm{env}}$ 为环境配置快照（规则解释版本与外部参数表快照标识，对应 `juris-calculus` 的 `rule_pack_ref` 与 `source_bundle_ref`）；
- $\mathrm{Val} \in \mathcal{Y}$ 为实体/程序裁决值，$\mathrm{Ground} \in \mathcal{G}_{\mathrm{cite}}$ 为可观测结构化依据摘要（引用的生效条文版本哈希 + 所查外部参数表快照哈希；当教师仅输出自由文本引用时，经签名规则包锚点解析映射为规范引用集合，无法锚定者记为 `UNANCHORED_GROUND`）。

定义候选输入宇宙 $\mathcal{U} := \mathcal{U}_{\mathrm{fact}} \sqcup \mathcal{U}_{\mathrm{ext}} \sqcup \mathcal{U}_{\mathrm{ver}}$ 中坐标 $u \in \mathcal{U}$ 对映射 $\mathcal{F}$ 在域 $\mathcal{W}_{\mathrm{adm}} \subseteq \mathcal{Z}_{\mathrm{dom}} \times \mathcal{E}_{\mathrm{env}}$ 上的**真语义/依据依赖关系**：称 $u \in \mathsf{Dep}^\star(\mathcal{F})$，当且仅当存在一对仅在坐标 $u$ 取值不同、其余所有坐标完全相同的合法状态 $w = (u_1, w_{-u}),\ w' = (u_2, w_{-u}) \in \mathcal{W}_{\mathrm{adm}}$，使得**值或依据至少有一项改变**：
$$\mathcal{F}(w) \ne \mathcal{F}(w') \quad\Longleftrightarrow\quad \bigl(\mathrm{Val}(w) \ne \mathrm{Val}(w')\bigr) \;\lor\; \bigl(\mathrm{Ground}(w) \ne \mathrm{Ground}(w')\bigr).$$
更精细地，对事实坐标 $i \in \mathcal{U}_{\mathrm{fact}} \cap \mathsf{Dep}^\star(\mathcal{F})$，按单调方向划分为：
- **正构成依赖** $i \in D_{\mathrm{pos}}^\star$：将 $z_i$ 从缺失/假升为真可使某支持结论激活；
- **负排他/阻断依赖** $i \in D_{\mathrm{neg}}^\star$：在正构成满足的基准态 $w$ 上 $z_i = \mathsf{False}$ 时结论成立，将 $z_i$ 翻转为 $\mathsf{True}$ 使结论被排除或阻断（潜伏但书门！）；
- **双侧/数值耦合依赖** $i \in D_{\mathrm{mixed}}^\star$。

---

#### 定理 R13-2（潜伏依赖被动不可辨识引理、单坐标翻转完备性核验证书与“旧案回放 vs 现行法重核”四象限分离定理）

**定理陈述**：
1. **（被动同环境正例轨迹的信息论盲区——为何绝对不准靠被动日志猜完整依赖）**  
   设被动历史轨迹集 $\mathcal{D}_{\mathrm{passive}} = \{(w^{(t)}, \mathcal{F}(w^{(t)}))\}_{t=1}^N$ 在某潜伏负排他坐标 $e \in \mathcal{U}_{\mathrm{fact}}$ 上恒取未触发值 $w_e^{(t)} \equiv 0$（或在某外部费率表坐标 $p \in \mathcal{U}_{\mathrm{ext}}$ 上恒取同一快照 $w_p^{(t)} \equiv p_0$）。则在 $\mathcal{D}_{\mathrm{passive}}$ 上，“真实含排他门 $\mathcal{F}_1(w) = \mathbf{1}[z_a = 1 \land z_e = 0]$”与“漏掉排他门 $\mathcal{F}_2(w) = \mathbf{1}[z_a = 1]$”产生**逐字节完全相同的观测轨迹**；同理，当新外参源 $p_1$ 与旧源 $p_0$ 恰好给出相同数值费率 $r(p_1) = r(p_0)$ 时，任何仅观测数值输出 $\mathrm{Val}$ 而不校验依据分量 $\mathrm{Ground}$ 的依赖抽取器，对 $p$ 的检出率**恒等于 $0$**！
2. **（完备丰富依赖抽取与完整性核验证书的充分必要条件）**  
   在绝不预塞路由的前提下，给定候选宇宙 $\mathcal{U}$（由当前会话签名规则包 `VerifiedRulePackV4` 的闭合词汇表与外部快照清单确定，$|\mathcal{U}| = M$）：
   - **（下界存在性核验：逐坐标反事实对比探针）** 从任意已观测正例基准态 $w^{(0)} \in \mathcal{W}_{\mathrm{adm}}$（满足正面结论激活）出发，对每个尚未证实依赖的候选坐标 $u \in \mathcal{U}$ 执行域内单坐标扰动探针 $w^{(0 \oplus u)} := (u', w^{(0)}_{-u}) \in \mathcal{W}_{\mathrm{adm}}$（对候选负排他布尔项将 $0 \mapsto 1$；对外参源切换至对照源快照 $p' \ne p_0$ 并同时检查 $\mathrm{Val}$ 与 $\mathrm{Ground}$）：凡观测到 $\mathcal{F}(w^{(0)}) \ne \mathcal{F}(w^{(0 \oplus u)})$ 者，即以可复核见证对 $(w^{(0)}, w^{(0 \oplus u)})$ 确证 $u \in \widehat{\mathsf{Dep}}$（其中若 $\mathrm{Val}$ 不变而 $\mathrm{Ground}$ 改变，精确归类为**同值异源依赖** $u \in \widehat{D}_{\mathrm{ground\_only}}$）。
   - **（完整性闭合充要判据 `Cert_Complete`）** 抽取出的依赖集 $\widehat{\mathsf{Dep}} \subseteq \mathcal{U}$ 满足**全域无漏完整性**（$\widehat{\mathsf{Dep}} = \mathsf{Dep}^\star(\mathcal{F})$，从而基于 $\widehat{\mathsf{Dep}}$ 的差量重算在任意新旧范围/排他例外/外参修订下与全量重算 $100\%$ 等价）的**充分必要条件**是同时满足：
     1. **见证健全性**：$\forall u \in \widehat{\mathsf{Dep}}$，均存有已核实分歧见证对 $(w_u, w'_u) \in \mathcal{W}_{\mathrm{adm}}^2$（保证 $\widehat{\mathsf{Dep}} \subseteq \mathsf{Dep}^\star(\mathcal{F})$，零冗余伪依赖）；
     2. **补集隔离性（二者必居其一）**：要么 $\mathcal{F}$ 已被编译接入 `ApplicationV4` 闭合契约执行脊柱，其静态输入引用闭包 `_wire_references` 满足 $\mathrm{Refs}(\mathcal{F}) \subseteq \widehat{\mathsf{Dep}}$（由确定性纯函数性保证补集 $\mathcal{U} \setminus \widehat{\mathsf{Dep}}$ 绝对不可读 $\implies \mathsf{Dep}^\star(\mathcal{F}) \subseteq \widehat{\mathsf{Dep}}$）；要么对黑盒教师在紧致有限域 $\mathcal{W}_{\mathrm{adm}}$ 上通过覆盖阵列/全支撑单调分裂检验无反例（若仅在子集采样检验而无静态闭包隔离，则必须诚实标为 `EMPIRICALLY_TESTED_INCOMPLETE_CERTIFICATE`，**严禁在未闭合黑盒上谎称形式完备**！）。
3. **（固定旧案回放 `FrozenReplay` 与现行法新例外重核 `CurrentLawReEval` 的严格双态分离算子）**  
   对任一已封存历史运行密封包 $B_{\mathrm{hist}} = (z_{\mathrm{hist}}, \omega_{\mathrm{hist}}, y_{\mathrm{hist}}, g_{\mathrm{hist}})$ 与当前依法生效的新环境快照 $\omega_{\mathrm{curr}} = (\omega_{\mathrm{ver,curr}}, \omega_{\mathrm{ext,curr}})$（可能含新增排他例外键 $\Delta\mathcal{K}_{\mathrm{exc}} := \widehat{D}_{\mathrm{neg}}(\omega_{\mathrm{curr}}) \setminus \mathrm{Dom}(z_{\mathrm{hist}})$）：
   - **通道 I（固定历史回放 `FrozenReplay`）**：锁死原环境 $\omega_{\mathrm{hist}}$ 与原已准入事实 $z_{\mathrm{hist}}$（对应 `ApplicationV4` 的 `AuditBundleStoreV4.verify_run`），唯一检验 $\mathcal{F}(z_{\mathrm{hist}}, \omega_{\mathrm{hist}}) \stackrel{?}{=} (y_{\mathrm{hist}}, g_{\mathrm{hist}})$，**严禁将 $\omega_{\mathrm{curr}}$ 的新例外或新外参注入历史回放通道**；
   - **通道 II（现行法重核 `CurrentLawReEval`）**：若历史案卷未记载现行新法新增的排他例外事实键（$\Delta\mathcal{K}_{\mathrm{exc}} \ne \varnothing$），则**严禁默认填 `False` 放行**，必须确定性返回 `MISSING_NEW_EXCEPTION_FACT(\Delta\mathcal{K}_{\mathrm{exc}})`；若所需键齐全（$z_{\mathrm{curr}}$ 已补齐），计算 $(y_{\mathrm{curr}}, g_{\mathrm{curr}}) := \mathcal{F}(z_{\mathrm{curr}}, \omega_{\mathrm{curr}})$ 并输出精确四分审计增量标签：
     $$\Delta_{\mathrm{audit}}(B_{\mathrm{hist}}, \omega_{\mathrm{curr}}) := \begin{cases} \mathsf{INVARIANT\_VALUE\_AND\_GROUND}, & y_{\mathrm{curr}} = y_{\mathrm{hist}} \land g_{\mathrm{curr}} = g_{\mathrm{hist}},\\ \mathsf{SAME\_VALUE\_NEW\_LEGAL\_GROUND}, & y_{\mathrm{curr}} = y_{\mathrm{hist}} \land g_{\mathrm{curr}} \ne g_{\mathrm{hist}},\\ \mathsf{OUTCOME\_CHANGED\_BY\_NEW\_NORM}, & y_{\mathrm{curr}} \ne y_{\mathrm{hist}}.\end{cases}$$

**证明**：  
(1) 当 $\forall t,\ w_e^{(t)} = 0$ 时，$\mathbf{1}[z_a^{(t)}=1 \land 0=0] \equiv \mathbf{1}[z_a^{(t)}=1]$，两函数在观测集上的限制映射恒等；当 $r(p_1) = r(p_0)$ 时，$\mathrm{Val}(z, p_1) \equiv \mathrm{Val}(z, p_0)$，丢弃 $\mathrm{Ground}$ 分量后两状态不可分。  
(2) 见证健全性直接由 $\mathsf{Dep}^\star(\mathcal{F})$ 的存在量词定义给出 $\widehat{\mathsf{Dep}} \subseteq \mathsf{Dep}^\star(\mathcal{F})$；反向包含在静态引用隔离 $\mathrm{Refs}(\mathcal{F}) \subseteq \widehat{\mathsf{Dep}}$ 下由纯函数语义决定性给出：若 $u \notin \widehat{\mathsf{Dep}}$，则 $u \notin \mathrm{Refs}(\mathcal{F})$，执行过程不读取 $u$ 的字节，故改变 $u$ 时 `(Val, Ground)` 的规范摘要逐位不变，即 $u \notin \mathsf{Dep}^\star(\mathcal{F})$。两包含合并得 $\widehat{\mathsf{Dep}} = \mathsf{Dep}^\star(\mathcal{F})$。  
(3) 在通道 II 中，若 $\Delta\mathcal{K}_{\mathrm{exc}} \ne \varnothing$ 而默认填 $0$，一旦真实案情恰好满足新法新增除外条款（$z_e^\star = 1$），就会输出与现行法相反的错误结论（违反 `C-B7-缺输入`）；当键齐全时，因比较对象为二元组 $(y, g) \in \mathcal{Y} \times \mathcal{G}_{\mathrm{cite}}$，即使新旧参数表数值巧合相等（$y_{\mathrm{curr}} = y_{\mathrm{hist}}$），只要法源/外参快照摘要 $g_{\mathrm{curr}} \ne g_{\mathrm{hist}}$，必落入第二分支 $\mathsf{SAME\_VALUE\_NEW\_LEGAL\_GROUND}$，零遗漏触发审计重签。 $\blacksquare$

### 2.3 最小独立反例（R13-C2：新旧公告利率巧合相同下的“同值异源”漏重签 & 新修订新增除外条款下的历史卷宗静默缺项）

- **合成反例设置**：
  1. **同值异源**：旧快照引用第 10 期利率公告快照 `src_10`（利率 $3.00\%$，算得利息 $30$），新快照切换至第 11 期正式公告快照 `src_11`（利率仍维持 $3.00\%$，利息仍为 $30$）。仅盯数值输出 $30 = 30$ 的增量器漏掉该案重签，导致裁判文书仍引用过期公告号 `src_10`；而定理 `R13-2` 因 $\mathrm{Ground}(\text{src\_10}) \ne \mathrm{Ground}(\text{src\_11})$ 精确标出 `SAME_VALUE_NEW_LEGAL_GROUND`！
  2. **新法新增排他例外**：旧在线仲裁规则无“当事人明确书面不同意在线进行除外”（`cn/04_两轮合并账.md` `B3-058` 2026 新修订第 11 条新增但书键 $e_{\mathrm{opt\_out}}$）。对一份未记载 $e_{\mathrm{opt\_out}}$ 的旧卷宗：在 `FrozenReplay` 通道中回放旧版结果合法通过；在 `CurrentLawReEval` 通道中，因 $\Delta\mathcal{K}_{\mathrm{exc}} = \{e_{\mathrm{opt\_out}}\}$ 未载，定理 `R13-2` 拒绝默认填“未不同意”，精准输出 `MISSING_NEW_EXCEPTION_FACT(e_opt_out)` 提示补核！

---

## 3. 缺口 GAP-R13.3：修复 `R11-1` 与 `R11-2` 的工具协议漏洞——耦合参数反一刀切 Nogood 修复与读写线性化幂等前提

### 3.1 现有证据与两处精确反例

1. **反例 R13-C3a（驳倒 `R11-2` 在耦合参数报错时直接按坐标整片删除 $\Omega_j \setminus \{\theta_j^{(t)}\}$：误删真值分量导致永远无解！）**：  
   设工具 $T$ 有两个耦合参数 $(\theta_1, \theta_2) \in \Omega_1 \times \Omega_2 = \{\mathsf{CourtA}, \mathsf{CourtB}\} \times \{\mathsf{ Tier1}, \mathsf{Tier2}\}$，真实合法参数为 $\theta^\star = (\mathsf{CourtA}, \mathsf{Tier2})$。第 1 次小模型尝试 $\theta^{(1)} = (\mathsf{CourtA}, \mathsf{Tier1})$，触发跨字段耦合约束报错 `jurisdiction_tier_incompatible(arg1, arg2)`（因为 `CourtA` 只受理 `Tier2` 标的！）。  
   - 若按 `R11-2` 未区分边际不可满足与耦合不可满足的坐标切片删除，把 $j=1$ 放进 $J_{\mathrm{bad}}^{(1)}$ 并执行整片删除 $\Omega_1^{(1)} := \Omega_1^{(0)} \setminus \{\mathsf{CourtA}\} = \{\mathsf{CourtB}\}$，**真值分量 $\theta_1^\star = \mathsf{CourtA}$ 在第 1 步就被永久误删**，存活域只剩 $\{\mathsf{CourtB}\} \times \{\mathsf{Tier1}, \mathsf{Tier2}\}$，算法 $100\%$ 无法收敛到 $\theta^\star$！
2. **反例 R13-C3b（驳倒 `R11-1` 无服务端一致性前提下“`Probe == NotFound` 即可安全重发”：异步队列延迟导致双写事故）**：  
   若远端工具采用**非原子异步落库队列**（写请求 `Submit(\kappa)` 已入消息队列但尚未写入查询读库，此时立即调 `Probe(\kappa)` 返回滞后的 `NotFound`），且服务端未对幂等键 $\kappa$ 做原子唯一索引互斥，客户端据此重发第二次 `Submit(\kappa)` 就会在异步消费后产生**两条重复生效记录**！

### 3.2 候选数学：区分“坐标边际证伪”与“子元组耦合 Nogood 证伪”的健全修复格及读写线性化充要前提

#### 定理 R13-3（参数诊断健全消去分级定理与零重复副作用的读写一致性充要定理）

**定理陈述**：
1. **（耦合参数与独立坐标参数的分级健全修复定理，严密修正 `R11-2`）**  
   设真参数 $\theta^\star \in \Omega^{(0)} = \prod_{j=1}^d \Omega_j^{(0)}$（$|\Omega_j^{(0)}| = B_j$）。将工具诊断回执严格区分为两类具有不同量词语义的证伪证书：
   - **I 类：单坐标边际证伪（Marginal Coordinate Certificate）** $\mathsf{MargBad}(j, v)$——证实 $\forall \theta_{-j} \in \prod_{l \ne j}\Omega_l^{(0)},\ (v, \theta_{-j}) \text{ 均违反第 } j \text{ 维独立前置契约}$（例如第 2 维金额单位传了工具根本不支持的非法枚举，或锚点时钟类型与目标规则族静态签名不符）：此时且**仅在此时**，允许整片切去超平面 $\Omega^{(t)} := \{\theta \in \Omega^{(t-1)} : \theta_j \ne v\}$，使第 $j$ 维独立势函数下降 $1$（最多 $\sum_{j \in D_{\mathrm{marg}}} (B_j - 1)$ 步）；
   - **II 类：耦合子集关系证伪（Coupled Subset Nogood Certificate）** $\mathsf{CoupledBad}(C, \theta_C^{(t)})$（其中最小冲突支撑子集 $C \subseteq \{1,\dots,d\},\ |C| \ge 2$，证实子元组赋值 $\theta_C = \theta_C^{(t)}$ 违反跨参数关系约束 $\psi_C(\theta_C) = 0$，但并不排除其中单个分量与其他坐标配对）：此时**严禁**对 $j \in C$ 做单坐标整片删除，而必须执行**精确子立方体 Nogood 挖除**：
     $$\Omega^{(t)} := \Omega^{(t-1)} \setminus \Bigl\{\theta \in \Omega^{(t-1)} \;\Big|\; \theta_C = \theta_C^{(t)}\Bigr\}.$$
   在此分级消去律下：
   - **（100% 真值保留不变量）** 因 $\theta^\star$ 满足一切单维与耦合契约，恒有 $\theta_j^\star \ne v$（对 I 类）且 $\theta_C^\star \ne \theta_C^{(t)}$（对 II 类），故 $\forall t \ge 0,\ \theta^\star \in \Omega^{(t)}$ **绝对不被误删**！
   - **（紧复杂度边界）** 若耦合约束图分解为互不相交小团 $\mathcal{C}_1 \sqcup \dots \sqcup \mathcal{C}_r$（团大小 $|\mathcal{C}_s| = c_s$），则在有限状态语法掩码下零重复尝试且最坏收敛步数精确受控于团积之和：
     $$T_{\mathrm{repair}} \le \sum_{s=1}^r \left(\prod_{j \in \mathcal{C}_s} B_j - 1\right)$$
     （当所有约束均为单坐标边际约束 $c_s = 1$ 时精确退化为线性界 $\sum_{j=1}^d (B_j - 1)$；当存在二元耦合 $c_s = 2$ 时精确给出局部乘积界 $B_{j_1}B_{j_2} - 1$，诚实反映耦合信息下界！）。
2. **（模糊超时下零重复生效写操作的系统级充要前提，严密修正 `R11-1`）**  
   在存在网络响应丢失/超时的不可靠信道上，客户端“超时后调 `Probe(\kappa)` 见 `NotFound` 再重发 `Submit(\kappa)`”协议能保证远端零重复生效副作用，**当且仅当**远端服务端至少满足以下两项原子契约之一：
   - **(S1) 服务端幂等键原子唯一提交（Idempotent Compare-And-Set）**：远端以幂等键 $\kappa$ 为主键原子去重（重复收到同一 $\kappa$ 返回首次已提交结果而不二次执行副作用）；或
   - **(S2) 写后读强一致线性化与在途消亡保证（Read-After-Write Linearizability after Quiescence）**：当客户端发起 `Probe(\kappa)` 收到 `NotFound` 时，此前超时的那次传输请求在服务端**已确定性终止且绝不会在 `Probe` 之后延迟异步落库**。  
   若远端工具既无 (S1) 幂等键去重又违反 (S2)（异步盲队列），则**不存在任何纯客户端自动重试协议能在超时后保证零重复写**——此时控制器一旦遭遇 `Submit` 超时，唯一安全动作是转入持久化人工对账挂起态 `AMBIGUOUS_TIMEOUT_HUMAN_RECONCILE`（同样，若只读 `Probe` 连续 $K_{\mathrm{probe}}$ 次超时，确定性终止于 `UNKNOWN_TRANSPORT_SUSPENDED`，绝不无限循环，且失败探针开销全额计入 $R_{\mathrm{main}}$）！

**证明**：  
(1) 对任意 $t$，归纳假设 $\theta^\star \in \Omega^{(t-1)}$。若第 $t$ 步触发 I 类证伪 $\mathsf{MargBad}(j, v)$，因 $(v, \theta_{-j}^\star)$ 亦非法而 $\theta^\star = (\theta_j^\star, \theta_{-j}^\star)$ 合法，必有 $\theta_j^\star \ne v \implies \theta^\star \in \Omega^{(t)}$；若触发 II 类证伪 $\mathsf{CoupledBad}(C, \theta_C^{(t)})$，因 $\psi_C(\theta_C^\star) = 1 \ne 0 = \psi_C(\theta_C^{(t)})$，必有 $\theta_C^\star \ne \theta_C^{(t)} \implies \theta^\star \in \Omega^{(t)}$。又因各团 $\mathcal{C}_s$ 互不相交，可行域保持直积分解 $\Omega^{(t)} = \prod_{s=1}^r \Omega_{\mathcal{C}_s}^{(t)}$，每步至少使某一个团分量 $|\Omega_{\mathcal{C}_s}^{(t)}|$ 严格减少 $\ge 1$（且下界 $\ge 1$），对团势函数 $\sum_{s=1}^r (|\Omega_{\mathcal{C}_s}^{(t)}| - 1)$ 求和立得紧上界。  
(2) 充分性：在 (S1) 下同一 $\kappa$ 多次到达最多生效一次；在 (S2) 下 `Probe == NotFound` 蕴涵首次尝试已永久未生效，重发至多首次生效。必要性（反证）：若既无 (S1) 又无 (S2)，对手可令首次请求滞留于服务端异步缓冲区，让 `Probe` 先返回 `NotFound` 诱发客户端发第二次请求，随后令两次请求先后出队落库，因无 (S1) 去重必产生双份生效副作用。 $\blacksquare$

---

## 4. 补齐 `R7 / R8 / R10` 其余全部边界前提的精确自检清单（供 A 线直接作为机证前提类型签名）

为确保 A 线转化为 Lean 定理时**零隐含假设、零过强声称**，将协调初审指出的其余边界条件统一固化为显式类型前提：

| 原定理号 | 必须显式写入定理前提的严密边界条件（不得省略） |
|---|---|
| **R7-1** | 小规模存活集防停滞条件：$\rho$-平衡探针步数对数上界须将分裂上界写为严格收缩形式 $\max_y |\mathcal{H}_{t,z}(y)| \le \max\bigl(1,\ \min(|\mathcal{H}_t| - 1,\ \lfloor \rho |\mathcal{H}_t| \rfloor)\bigr)$（仅写 $\lceil \rho m \rceil$ 在 $\rho=0.8, m=3$ 时会得 $\lceil 2.4 \rceil = 3$ 停滞！）；且平衡分裂仅是对数步数的**充分条件而非必要条件**。 |
| **R7-3** | 共享图双向搜索全开销须显式乘入：骨架路由枚举数 $|\mathcal{S}_{\mathrm{skel}}|$、子图单次求值代价 $|V_{\mathrm{dag}}|$、最坏哈希桶碰撞或排序归并项 $O(S \log S + K_{\mathrm{match}})$、精确整数位宽因子 $W_{\mathrm{bit}}$，以及若需逐个物化全部存活图时的输出构造下界 $\Omega(H_{\mathrm{out}}\cdot |V_{\mathrm{dag}}|)$。 |
| **R7-4 / R7-5** | `R7-4` 撤销域必须绑定不可伪造的**原子权限快照句柄**（严禁靠工具字符串名字猜测范围），一切被拦截重入与失败重试开销均计入 $R_{\mathrm{main}}$；`R7-5` 支撑集分解 + 独立性仅是 $I(G; \mathrm{aux})=0$ 的**充分非必要条件**（常值算子 $G$ 天然互信息为 $0$），代理槽收缩须计入代理查询费与联合约束核实费。 |
| **R8-2** | (1) 流水号去重仅在已核验 `(发卡/清算机构命名空间, 账户标识, 唯一交易流水号, 收付方向, 币种金额, 记账日)` 六元组完整匹配且无冲正/退票记录时激活；仅凭单方收据无流水或不同流水疑似重付一律保持 `FactUnknown / Disputed`。(2) 阈值谓词 $\mathbf{1}[z \le \tau]$ 在区间 $[a, b]$（$a < b$）上分叉的充要条件是 $\tau \in [a, b)$（**闭左端点 $\tau = a$ 亦分叉**，如 $[100, 200]$ 在 $\tau = 100$ 处 $\mathbf{1}[100 \le 100]=1 \ne 0 = \mathbf{1}[200 \le 100]$！）。(3) 局部微修复步败率 $q=0$ 时用有限几何和 $\sum_{r=0}^{K-1} q^r = 1$；且检查点 $s$ 修复后若输出值改变，**必须级联失效并重算其全部下游依赖检查点 $\mathrm{Desc}^+(s)$**。 |
| **R10-1** | 跨文书归约零错判的充要前提不仅要求文书类别标签正确，还要求**提取数值、印章/载体真伪认证、签约主体权限绑定、有效修订指向链及冲突判定规则**全部为真；且局部争议隔离仅在目标诉请的**完整依赖闭包（含共享总额封顶/共同抵扣耦合项，如 `A = min(a, Cap - B)` 中 $A$ 隐式依赖 $B$！）**与一切争议/受限槽位完全无交时合法。 |
| **R10-2** | 语法无自由常数 `FreeConst = \varnothing` 对跨任务正确性**既不充分也不必要**（无常数的错误比较符 `<` 仍错，含通用数学恒等元 `0` 仍对）；正确可迁移判据为**对一切合法规则包参数纤维 $\Theta \in \mathfrak{F}_{\mathrm{valid}}$ 的语义真值保持性**：$\forall \Theta,\ M(\cdot; \Theta) = M^\star_\Theta(\cdot)$。同法域未见新任务联合误差界中，复用旧键 $k \in \mathcal{K}_{\mathrm{new}} \cap \mathcal{K}_{\mathrm{seen}}$ 须显式加上新文体分布偏移增量 $\Delta_{\mathrm{shift}}(k; \tau_{\mathrm{seen}} \to \tau_{\mathrm{new}})$（或在新文体短样上做轻量重校准）。 |
| **R10-3** | 截断在 $< P$ 的稀疏卷积 DP 精确性严格以**各争议项相互独立且金额为正整数 $r_j \in \mathbb{Z}_{>0}$、条件权重 $p_j = a_j/b_j \in \mathbb{Q}\cap[0,1]$ 来自显式声明条件模型**为前提；若含负调整项 $r_j < 0$ 须将截断上界外推至 $P + \sum_{r_j < 0}|r_j|$；若有相关世界须在联合连通分量上求值；位运算复杂度须显式乘上有理数分母位宽增长因子 $O(\sum_{j=1}^W \log b_j)$，且独立第二路径必须采用有理数精确多项式模乘 $\mathbb{Q}[x]/(x^P)$（禁用有舍入误差的浮点 FFT！）；裁量题禁唯一点值属于**外部显式给定的合规评测准则（`C-B8-裁量`）**下的结论。 |
