# 候选数学原件 R21（公开脱敏严密闭环版）：R18–R20 独立反审与自审闭环——竞合空间 ZDD 压缩与共享损失池、证据增量解锁与析取补强族、重叠回退簇最小割最优晋升及异构逆编译定理

> **状态与公开合规声明**：**【公开脱敏候选数学原件｜纯客观数学条件与合成反例推导（零私有案号/地名/例数、零本地路径、零会话来源归属、零账号状态），未编写 `.lean`、未运行 CI、未做实机硬件测速（`CI_NOT_RUN` / `NOT_FORMALIZED_IN_LEAN` / `MEASUREMENT_NOT_RUN`），可直接放入公开候选仓供 A 线独立审计与机证】**
> - **唯一目的与反审闭环定位**：针对公开交接板评论 `#8248416841` 对候选条件集提出的 **5 组严密反例**（10 个三元互斥团 $3^{10}$ 组合爆炸与共享损失池叠算、证据风险审计未扣减既有活性且误把析取补强写成合取并集、重叠案件簇逐簇独立算净收益导致联合净亏 `-2`、数据库同主体多记录伪 $k$-匿名与坐标局部钉死、单句标签域外未识别兜底），以及对刚落盘 `40-R19`、`41-R20` 的前置红队自审（跨文档噪声相关性与同源模型正向生成—逆向解析共谋盲区），逐一给出精确反例、充要/充分条件修正与多项式时间可构造算法。

---

## 1. 修复竞合穷举 $3^K$ 指数输出爆炸、共享损害池叠算与证据增量解锁/析取补强漏洞

### 1.1 三处精确反例复现
1. **反例 R21-C1a（10 个不相交三元互斥团的 $3^{10} = 59,049$ 输出爆炸）**：设案件含 $K = 10$ 笔独立子交易，每笔有 3 条两两互斥候选请求权（共 $30$ 条规则、$30$ 条互斥边）。倒排扫描仅耗 $O(30)$，但全部极大相容组合方案达 $3^{10} = 59,049$ 个——显式逐个枚举方案列表在算法上不可能具有线性时间！且若设置正前提命中阈值 $\tau_{\mathrm{core}} > 0$，会漏掉零正前提法定默认规则（$P^+(r)=\varnothing$）与纯否定排他守卫规则。
2. **反例 R21-C1b（两两不互斥但共享同一实际损失封顶的三请求权隐性叠算）**：设请求权 $r_1, r_2, r_3$ 两两之间均无二元互斥边（$\mathcal{M}_{\mathrm{comp}} = \varnothing$），各自可主张金额 $60, 60, 60$，但三者填补的是同一个实际财产损失项 $h$（核定总损失上限 $\mathrm{Cap}(h) = 100$）。仅靠二元独立集判定会放行 `{r_1, r_2, r_3}` 合计 $180 > 100$，产生 $80$ 单位超额双赔！
3. **反例 R21-C1c（证据审计未减基准活性 + 替代补强路径取并集误报）**：若抗辩 $d$ 在未交证据 $E_j$ 前已在基准集 $\mathcal{E}_{\mathrm{base}}$ 下存活，把 $d$ 计入 $E_j$ 的解锁风险属虚假归因；若抗辩 $d$ 可由补强路径 $A$（需事实 $\{f_1\}$）**或**路径 $B$（需事实 $\{f_2\}$）任一单独击败，输出并集 $\{f_1, f_2\}$ 会误导承办人以为两项皆为必需。

### 1.2 候选数学：共享损害池有界树宽压缩 DAG、真正边际暴露差集与极小析取补强族定理

**定理 R21-1（零正前提完备兼容扫描、因式分解选择图压缩表示与边际暴露—析取补强精确刻画定理）**  
设签名规则包 $\mathcal{P}$ 中每条正面规则 $r \in \mathcal{R}_{\mathrm{claim}}$ 具有正前提 $P^+(r)$、否定排他前提 $P^-(r)$（允许 $P^+(r) = \varnothing$！）及对各可赔偿损失科目 $h \in \mathcal{H}_{\mathrm{harm}}$ 的填补归属映射 $\alpha_{r,h}(z) \ge 0$（科目法定上限为 $\mathrm{Cap}_h(z)$）。
1. **（无阈值遗漏的相容规则过滤与共享损失池防叠算约束）**  
   单条规则在部分知识态 $\mathcal{I}_t$ 下相容当且仅当正前提无一被证伪且负排他前提无一已被证实：
   $$\mathrm{Compat}(r \mid \mathcal{I}_t) \iff \bigl(P^+(r) \cap \mathrm{Refuted}(\mathcal{I}_t) = \varnothing\bigr) \;\land\; \bigl(P^-(r) \cap \mathrm{AdmittedTrue}(\mathcal{I}_t) = \varnothing\bigr).$$
   候选方案子集 $\Pi \subseteq \{r : \mathrm{Compat}(r \mid \mathcal{I}_t)=1\}$ 合法且零叠算，当且仅当 $\Pi$ 为二元互斥图 $\mathcal{M}_{\mathrm{comp}}$ 的独立集，**且**在一切共享损失科目与资金池 $h \in \mathcal{H}_{\mathrm{harm}}$ 上添加容量截断汇点：
   $$V_{\mathrm{net}}(\Pi; z) := \sum_{h \in \mathcal{H}_{\mathrm{harm}}} \min\Bigl(\mathrm{Cap}_h(z),\ \sum_{r \in \Pi} \alpha_{r,h}(z)\Bigr) + \sum_{r \in \Pi} \beta_r^{\mathrm{independent}}(z),$$
   从构造上保证每个损失科目 $h$ 的受偿贡献恒 $\le \mathrm{Cap}_h(z)$。
2. **（不相交/有界树宽竞合分量的多项式压缩表示——绝不展开 $3^K$ 笛卡尔积）**  
   将相容规则集按“共享二元互斥边或共享同一非平凡损失池 $h$”的连通关系分解为连通分量 $\mathcal{C}_1 \sqcup \dots \sqcup \mathcal{C}_K$。由于 $V_{\mathrm{net}}(\Pi; z) = \sum_{\kappa=1}^K V_{\kappa}(\Pi \cap \mathcal{C}_\kappa; z)$ 跨分量严格可加，全体合法竞合空间由**分量选择有向无环图（Factored Choice-DAG / ZDD）** $\bigotimes_{\kappa=1}^K \mathcal{D}_\kappa$ 精确无损表示：存储与构建空间仅为各分量内部状态和 $O\bigl(\sum_{\kappa=1}^K |\mathcal{D}_\kappa|\bigr)$（在反例 `R21-C1a` 的 $10$ 个三元团上仅需 $10 \times 3 = \mathbf{30}$ 个符号节点，而非 $59,049$ 行！），且求任意单调线性权重下的前 $M$ 优并列方案仅需 $O\bigl(\sum_\kappa |\mathcal{D}_\kappa| + M \log M + M K\bigr)$ 时间！
3. **（证据真正边际暴露差集与极小析取补强族 DNF）**  
   定义提交证据 $E_j$（其真实可采性门禁为 $\mathrm{Admissible}(E_j) \in \{0, 1, \mathsf{Uncertain}\}$，对法定必交集 $\mathcal{E}_{\mathrm{mand}}$ 恒标 `MANDATORY_DISCLOSURE` 禁隐匿）相对基准包 $\mathcal{E}_0$ 对抗辩 $d \in \mathcal{R}_{\mathrm{def}}$ 的**严格边际推进谓词**：
   $$d \in \Delta\mathcal{D}_{\mathrm{marg}}(E_j \mid \mathcal{E}_0) \iff \mathrm{Compat}\bigl(d \mid \mathcal{I}(\mathcal{E}_0 \cup \{E_j\})\bigr) = 1 \;\land\; \bigl|P^+(d) \setminus \mathrm{AdmittedTrue}(\mathcal{I}(\mathcal{E}_0 \cup \{E_j\}))\bigr| \;<\; \bigl|P^+(d) \setminus \mathrm{AdmittedTrue}(\mathcal{I}(\mathcal{E}_0))\bigr|$$
   （即 $E_j$ 确实严格减少了对手抗辩 $d$ 尚缺的未证前提个数，排除了加入前早已同等就绪的无关背景项！）。对每个 $d \in \Delta\mathcal{D}_{\mathrm{marg}}(E_j \mid \mathcal{E}_0)$，反制补强需求输出为关于集合包含极小化的**析取范式（DNF）补强族**：
   $$\mathfrak{C}_{\mathrm{DNF}}(d \mid \mathcal{E}_0 \cup \{E_j\}) := \mathrm{Min}_{\subseteq}\Bigl\{\bigl(P^+(r_{\mathrm{cnt}}) \setminus \mathrm{AdmittedTrue}(\mathcal{I}(\mathcal{E}_0 \cup \{E_j\}))\bigr) \;\Big|\; r_{\mathrm{cnt}} \text{ 击败 } d \;\land\; \mathrm{Compat}(r_{\mathrm{cnt}} \mid \mathcal{I}(\mathcal{E}_0 \cup \{E_j\})) = 1\Bigr\}$$
   （明确语义：补齐族中**任意一个**子集 $S \in \mathfrak{C}_{\mathrm{DNF}}$ 即足以压制抗辩 $d$；若族为空集 $\varnothing$ 则标为 `NO_IN_PACK_COUNTER_RULE`）。

**证明**：  
(1) 当 $P^+(r)=\varnothing, P^-(r)=\varnothing$ 时两个交集均为空，$\mathrm{Compat}=1$ 零遗漏；对每个科目 $h$ 取 $\min(\mathrm{Cap}_h, \cdot)$ 直接封死单科目超额累加。  
(2) 不相交分量间既无互斥边又无共享 $\min(\mathrm{Cap}_h, \cdot)$ 非线性耦合，目标函数精确分解为独立分量之和，在分量串并联 DAG 上用 Eppstein $M$-最短/最长路算法即可在 $O(\sum |\mathcal{D}_\kappa| + M\log M + MK)$ 时间内惰性读出前 $M$ 个并列组合而无需展开全积。  
(3) 不等式 $|P^+(d) \setminus A(\mathcal{E}_0 \cup \{E_j\})| < |P^+(d) \setminus A(\mathcal{E}_0)|$ 成立当且仅当 $(P^+(d) \cap F^-(E_j)) \setminus A(\mathcal{E}_0) \ne \varnothing$，精确刻画了 $E_j$ 的非零边际贡献；由单调性，若 $S_1 \subsetneq S_2$ 均能激活某个击败 $d$ 的反制规则，满足 $S_1$ 已足够，故反链极小化 $\mathrm{Min}_{\subseteq}$ 无损保留全部极小充分补强方案。 $\blacksquare$

---

## 2. 修复离线蒸馏飞轮重叠案件簇净亏反例：强制合规无条件直通与超图最大权闭合（$s$-$t$ 最小割）批量晋升定理

### 2.1 反例复现（`#8248416841` 指出的重叠簇逐个算正、合并净亏反例 R21-C2）
设待评估批次中有 $10$ 件回退案件，每件省去回退可节约 $1$ 单位（总潜在节约池共 $10$ 单位）。候选规则簇 $A$ 与簇 $B$ 为针对**同一批 $10$ 件案件**的冗余替代覆盖（任上一簇即可独立解决这 $10$ 件案件，两簇全上也总共只省这 $10$ 单位！），而每簇离线形式化与常驻维护总代价均为 $K_A = K_B = 6$。
- 若按单簇独立不等式判断：单看 $A$ 预计净省 $10 - 6 = +4 > 0$；单看 $B$ 预计净省 $10 - 6 = +4 > 0$；
- 若据此将 $\{A, B\}$ 同时晋升入包：实际总节约仍为 $10$，总投入却达 $6 + 6 = 12$，**联合净收益为 $10 - 12 = -2 < 0$（真实总成本反而上升）**！（对称地，若某 $10$ 件复合案每件都**同时需要** $A$ 与 $B$ 两个算子才能免于回退，单看 $A$ 省 $0 - 6 = -6 < 0$、单看 $B$ 省 $0 - 6 = -6 < 0$ 会被逐个拒之门外，而联合晋升 $\{A, B\}$ 净省 $10 - 12$ 或当 $K=4$ 时单上皆亏 $-4$、同上净赚 $10 - 8 = +2 > 0$！）

### 2.2 候选数学：法源强制更新直通门与联合案件—缺口超图边际优化定理

**定理 R21-2（强制规范更新与效率优化双轨分离及合取依赖下多项式最小割最优批量晋升定理）**  
设离线候选更新集划分为两类不相交集合 $\mathcal{G}_{\mathrm{cand}} = \mathcal{G}_{\mathrm{law\_mand}} \sqcup \mathcal{G}_{\mathrm{eff\_opt}}$：
1. **（强制法律合规更新无条件旁路经济门）** 凡属生效法条修订、司法解释废改或经核定必须同步的现行规范适用边界修正 $g \in \mathcal{G}_{\mathrm{law\_mand}}$，**无条件晋升（不受任何经济频次阈值约束）**；经济摊销门**仅作用**于不改变规范真值、旨在用确定性算子替代高耗回退的纯效率扩充簇 $\mathcal{G}_{\mathrm{eff\_opt}}$。
2. **（联合集函数净收益判据与 Picard $s$-$t$ 最小割精确求解）**  
   在代表性验证窗口样本流 $\mathcal{D}_{\mathrm{val}}$（附带时变分布漂移折扣系数 $\gamma_{\mathrm{drift}} \in (0, 1]$）上，设每件当前需回退案件 $x \in \mathcal{D}_{\mathrm{val}}$ 实现自主结案所需补齐的**最小合取算子簇集合**为 $\mathrm{Req}(x) \subseteq \mathcal{G}_{\mathrm{eff\_opt}}$（即当且仅当 $\mathrm{Req}(x) \subseteq G$ 时案件 $x$ 免于回退，释放实测增量回退耗费 $b(x) := \gamma_{\mathrm{drift}}\cdot R_{\mathrm{fb}}^{\mathrm{inc}}(x) > 0$），每个簇 $g \in G$ 的一次性核验编译加全周期常驻扫描边际成本为 $c(g) := K_g + N_{\mathrm{stream}} R_{\mathrm{maint},g} > 0$。定义**批量子集联合净收益函数**：
   $$\mathcal{J}(G) := \sum_{x \in \mathcal{D}_{\mathrm{val}}} b(x)\cdot \mathbf{1}\bigl[\mathrm{Req}(x) \subseteq G\bigr] \;-\; \sum_{g \in G} c(g).$$
   则：
   - 批量晋升子集 $G \subseteq \mathcal{G}_{\mathrm{eff\_opt}}$ 在折扣窗口上严格降低总期望成本的必要条件是 $\mathcal{J}(G) > 0$（对已选基底 $G_0$ 追加新簇 $g$ 的判据必须是**相对当前基底的边际增量** $\Delta \mathcal{J}(g \mid G_0) := \mathcal{J}(G_0 \cup \{g\}) - \mathcal{J}(G_0) > 0$，在反例 `R21-C2` 替代覆盖下 $\Delta\mathcal{J}(B \mid \{A\}) = 0 - 6 = -6 < 0$ 当场拒收 $B$！）；
   - 在合取依赖模型 $\mathbf{1}[\mathrm{Req}(x) \subseteq G]$ 下，全局最优晋升子集 $G^\star \in \arg\max_{G \subseteq \mathcal{G}_{\mathrm{eff\_opt}}} \mathcal{J}(G)$ 等价于二分有向图上的**最大权闭合子图（Picard Maximum-Weight Closure）**——源点 $s$ 向案件节点 $x$ 连容量 $b(x)$ 边，$x$ 向所有 $g \in \mathrm{Req}(x)$ 连容量 $+\infty$ 边，$g$ 向汇点 $t$ 连容量 $c(g)$ 边——可在**严格多项式时间**（最大流/最小割）内求得全局精确最优解 $G^\star$（若 $\mathcal{J}(G^\star) = 0$ 则 $G^\star = \varnothing$ 保守拒换）！（注：该结论仍为基于历史验证流的统计预测，上线后须按实测运行账单持续监控并在净收益转负时按第七层机制回滚。）

**证明**：  
在构造的有向网络中，任何有限容量 $s$-$t$ 割 $(S, T)$（$s \in S, t \in T$）不能切断容量 $+\infty$ 的边 $(x, g)$，故若 $x \in S \setminus \{s\}$ 则必有 $\mathrm{Req}(x) \subseteq S \cap \mathcal{G}_{\mathrm{eff\_opt}} =: G$。割容量恰为 $\sum_{x \notin S} b(x) + \sum_{g \in G} c(g) = \sum_{x \in \mathcal{D}_{\mathrm{val}}} b(x) - \mathcal{J}(G)$。因此最小化 $s$-$t$ 割容量精确等价于最大化联合净收益 $\mathcal{J}(G)$，且因平凡割 $S = \{s\}$ 容量为 $\sum_x b(x)$（对应 $G = \varnothing, \mathcal{J}(\varnothing) = 0$），最优解恒满足 $\mathcal{J}(G^\star) \ge 0$。 $\blacksquare$

---

## 3. 补齐 `R18–R20` 其余五项严密边界条件（供 A 线直接作为机证前提类型签名）

1. **去重主体经验不可链接性与全敏感坐标扰动（加固 `R18-1`）**：  
   在公开背景库 $\mathcal{C}_{\mathrm{pub}}$ 中，若 $k$ 条历史记录全部归属于**同一个真实当事人实体**（同主体多案），攻击者仍能 $100\%$ 锁定该当事人！故经验匿名判据必须按**去重后的互异真实主体等价类计数**（`l-diversity` / Distinct-Principal Support）：
   $$N_{\mathrm{distinct\_party}}\bigl(\beta,\ \Pi_{\mathrm{QI}}(\widetilde{\mathcal{M}});\ \mathcal{C}_{\mathrm{pub}}\bigr) := \Bigl|\Bigl\{\mathrm{PrincipalID}(c) \;\Big|\; c \in \mathcal{C}_{\mathrm{pub}},\ (t(c), v(c)) \in \mathsf{Cell}_{\mathcal{P}_d} \land \Pi_{\mathrm{QI}}(c) \sim \Pi_{\mathrm{QI}}(\widetilde{\mathcal{M}})\Bigr\}\Bigr| \;\ge\; k_{\min},$$
   且若对手拥有非均匀先验 $P_0(e)$，最大后验重识别风险显式受控于最大单主体条件质量 $\max_{e} \Pr[E = e \mid \mathrm{Obs}(\widetilde{\mathcal{M}})] \le \theta_{\mathrm{risk}}$（绝不作无条件“零泄露”绝对承诺）；同时合成孪生采样必须检验**每一个**需保护敏感坐标 $j$ 在胞腔投影上的变异性 $|\Pi_j(\mathsf{Cell}_{\mathcal{P}_d})| \ge 2$，凡被钉死 $|\Pi_j(\mathsf{Cell})| = 1$ 的敏感坐标必须做区间粗粒化抹除或仅留本地句柄。
2. **言语行为微原语的“域外未分类诚实弃权态 `SA00`”与主体/要约实例绑定（加固 `R18-4 / R19-2`）**：  
   54 原语集 $\Sigma_{\mathrm{SA},54}$ 是受控业务覆盖集而非自然语言全集。必须增设第 55 个显式兜底符号 **`SA00_UnclassifiedOrMultiIntent`**（当小模型置信度低于阈值、一句话混合多重冲突意图或无法唯一绑定 `(发信主体, 收信主体, 所指要约实例 ID, 发言人授权凭证)` 时强制输出 `SA00`）。Mealy 状态机 $\mathcal{T}_{54}$ 读入任何影响当前待决分支的 `SA00` 时，**严禁静默猜测转移**，确定性转入 `AMBIGUOUS_UTTERANCE_HUMAN_REVIEW` 并保留转移前后的并列可能状态集！
3. **双时钟候选资格与最终实体适用的分离（加固 `R18-5`）**：  
   $\mathsf{ActivePenetrate}(d, x)$ 仅判定解释性材料 $d$ 在当前会话时间/地域配置下的**候选参评资格（Candidate Eligibility）**，且在 `final == 1` 分支上同样必须保留地域、过渡豁免与该材料自身废止止期 $t_{\mathrm{exp\_end}}(d)$ 约束：`t_pub(d) <= \tau_{final} < t_{exp_end}(d) \land region_ok \land \neg trans_exempt`；多个同层级解释材料冲突时不得任选其一，须转 `CONFLICT_CERTIFICATE / REVIEW_ONLY`；“已生效终审不自动重开”仅为软件日常批处理守护不变量，不否定当事人在法定再审事由下依法提起审判监督程序的法定权利。
4. **跨文档多源漏斗的相关噪声修正（加固 `R20-1`）**：  
   若 $m$ 份文档源自同一份 OCR 损坏底稿的复制粘贴（非独立噪声源），伪候选碰撞率不再按 $\rho^{m-1}$ 指数衰减！故 `R20-1` 指数消噪增益的显式前提是**来源物理生成链路条件独立**（如银行核心账单系统导出的电子回单 vs 当事人手机原始聊天载体 vs 税务开票系统底账，通过来源载体哈希与生成通道标签校验独立源个数 $m_{\mathrm{indep}} \ge 2$；同源复印件只计 $m_{\mathrm{indep}} = 1$！）。
5. **正向文书生成与逆编译回验的“异构解耦防共谋铁律”（加固 `R20-3`）**：  
   若正向起草与逆向盲读使用**同一个小模型与同一套提示词对称镜像**，模型对某一法条或双重否定的固有理解盲区可能发生“正向写错、逆向同样读错”的**同源共谋漏检（Correlated Parser Blindness）**！因此 `RoundTripVerify` 必须实行**异构双层解耦**：
   - 对主体角色、诉请金额/备选结构、日期期间、法条/案例号引用及证据编号映射五类核心结构槽，逆编译器**100% 采用零神经网络的确定性文法/正则解析器**（与生成模型绝对零共享权重盲区！）；
   - 对自由说理段的要件覆盖检查，采用与生成提示词完全解耦的独立原子蕴涵核查器；**局部段落修补后必须在整篇新文书 $D'$（或完整跨段指代/编号依赖锥）上重新执行全局 `RoundTripVerify`**（防止未改段落中的代词“上述款项”、证据顺位号或交叉引用悬空），且明确声明：逆编译同构仅证明**文书相对内核密封规格 $\mathcal{S}^\star$ 的内部忠实一致性**，不能证明 $\mathcal{S}^\star$ 之外未入卷新事实的外部真实性。

---

## 4. 闭合 `R19–R20` 初审五项深水区反例：Helly 三集两两相交总交为空、EFSM 数据寄存器、新规则保守重索引、角色绑定桥接与四维并存缺口向量

### 4.1 定理 R21-3（修复 `R20-1` 成对冲突定位漏洞：Helly 高阶冲突反例与 $O(m)$ 包含极小不可满足核 MUS 提取定理）

- **反例 R21-C3（三文档候选集两两交集均非空但三者总交集为空——驳倒成对 $O(m^2)$ 比较可定位全部冲突）**：  
  设 3 份权威文书对同一槽位的候选集分别为 $\widehat{S}_1 = \{1, 2\},\ \widehat{S}_2 = \{2, 3\},\ \widehat{S}_3 = \{1, 3\}$。  
  此时**任意两份文书**均相容（$\widehat{S}_1 \cap \widehat{S}_2 = \{2\} \ne \varnothing$，$\widehat{S}_2 \cap \widehat{S}_3 = \{3\} \ne \varnothing$，$\widehat{S}_1 \cap \widehat{S}_3 = \{1\} \ne \varnothing$），成对冲突扫描返回“零冲突”；但三者总交集 $\widehat{S}_1 \cap \widehat{S}_2 \cap \widehat{S}_3 = \varnothing$！证明跨文书矛盾的极小不可满足核（Minimal Unsatisfiable Subset, MUS）阶数可为任意 $r \in \{2, \dots, m\}$！

**定理 R21-3（任意阶包含极小冲突核的线性调用提取与真值漏抽误锁边界）**  
1. **（包含极小核 $\subseteq$-Minimal MUS 提取）** 当 $\mathcal{K}_{\mathrm{lock}}(\{1,\dots,m\}) = \varnothing$ 时，通过顺序消去算法（初置 $M := \{1,\dots,m\}$；对 $j = 1,\dots,m$，若 $\mathcal{K}_{\mathrm{lock}}(M \setminus \{j\}) = \varnothing$ 则令 $M \leftarrow M \setminus \{j\}$），在**恰好 $m$ 次**约束交集求解（每次计入候选笛卡尔校验或 CSP 求解真实成本 $C_{\mathrm{CSP}}(k, m)$）内，必输出一个满足 $\mathcal{K}_{\mathrm{lock}}(M) = \varnothing$ 且删去任一元素均恢复相容（$\forall j \in M,\ \mathcal{K}_{\mathrm{lock}}(M \setminus \{j\}) \ne \varnothing$）的**包含极小冲突文书核**（注：保证 $\subseteq$-极小而非基数最小；求全局最小基数冲突核等价于最小击中集，属 NP-hard）。
2. **（漏抽真值与系统性同源错译的诚实边界）** 若某单份文书漏抽了真值（$\Pi_{j_0}(g^\star) \notin \widehat{S}_{j_0}$），交集核可能退化为空集，亦可能被碰巧一致的伪值误锁为 $|\mathcal{K}_{\mathrm{lock}}| = 1$（概率受伪碰撞项控制，**绝非零风险**）；若多份文档共用同一错译底稿/同一 OCR 系统性偏置，则独立消噪假设不成立。此外，`R20-1(2)` 的多级纠错平方降阶仅在块间噪声条件独立且确定性局部不变量对单块真值具有汉明最小距离 $\ge 2 r_\ell + 1$（以及局部重试成功率有正下界 $p_{\mathrm{succ},\ell} \ge p_{\min} > 0$）时成立，不可无条件泛化至无冗余校验的自由槽位。

**证明**：消去循环不变量保持 $\mathcal{K}_{\mathrm{lock}}(M) = \varnothing$；结束时对任意留在 $M$ 中的元素 $j$，在其被考察时刻必有 $\mathcal{K}_{\mathrm{lock}}(M_{\mathrm{then}} \setminus \{j\}) \ne \varnothing$，因最终 $M_{\mathrm{end}} \subseteq M_{\mathrm{then}}$ 且交集可行性对删减约束单调递增（$A \subseteq B \implies \mathcal{K}_{\mathrm{lock}}(B) \subseteq \mathcal{K}_{\mathrm{lock}}(A)$），必有 $\mathcal{K}_{\mathrm{lock}}(M_{\mathrm{end}} \setminus \{j\}) \ne \varnothing$，故 $M_{\mathrm{end}}$ 严格 $\subseteq$-极小。 $\blacksquare$

### 4.2 补严 `R19-1 / R19-2 / R20-2` 的精确类型签名与留出异质组合基准准则

1. **在途守护机全成本项与新规则入包重索引（加固 `R19-1`）**：  
   单步守护真实复杂度为 $O\bigl(|\Delta U_{\mathrm{ext}}| + K_{\mathrm{due}}\log N_{\mathrm{case}} + \Delta_{\mathrm{idx}} + \sum_{u \in \Delta U_{\mathrm{ext}}}|\mathcal{I}_{\mathrm{inv}}(u)|\cdot C_{\mathrm{JC}}\bigr)$（显式计入读取全部外部变更键与空桶哈希查找 $|\Delta U_{\mathrm{ext}}|$ 及索引维护 $\Delta_{\mathrm{idx}}$；当核心母法修订命中全库时退化为线性 $O(N_{\mathrm{case}}C_{\mathrm{JC}})$，不冒称无条件次线性）。关键安全门：**旧运行保存的决定集 $S_{\mathrm{det}}^{\mathrm{old}}(m)$ 对后续新加入的规则 $r_{\mathrm{new}}$（可能读取旧包从未引用过的新事实键 $k_{\mathrm{new}}$）不自动完备**——每当规则包新增规则集 $\Delta\mathcal{R}_{\mathrm{new}}$ 时，必须按新规则静态输入闭包 $\mathrm{Refs}(\Delta\mathcal{R}_{\mathrm{new}})$ 与所属母法族对未结案库做一次保守联合重索引！
2. **言语行为转换器的“有限控制 + 无界数据寄存器自动机（EFSM）”精确建模（加固 `R19-2`）**：  
   因金额 $v \in \mathbb{Z}_{\ge 0}$、时间戳 $t \in \mathbb{Z}$ 与并发要约实例 ID 属于无界数据域，$\mathcal{T}_{54}$ 严格定义为**扩展有限状态寄存器转换器（Extended Finite-State Register Transducer）**：有限控制态集 $Q_{\mathrm{ctrl}}$ + 以 `(offer_instance_id, sender_id, recipient_id)` 为键的有界活跃要约寄存器表；小模型单步 $O(1)$ 窗口分类仅在**前置指代消解器已将跨句代词（如“那笔款”、“按上次说的”）绑定至显式活跃实体/要约缓存槽**后成立（指代不明一律落入 `SA00` 挂起）；且“54 分类 vs $2^K$”仅表述输出标签空间基数差异，不直接等同于物理算力倍数。
3. **动态算子桥接的“语义角色—账户—权限—时钟”全契约锁扣与四维并存缺口向量（加固 `R20-2`）**：  
   - **桥接反例 R21-C4**：同法域、同为人民币“分”单位且总金额守恒的映射，若把“付款方账户”接进下游“收款方账户”或把“预付款返还”接进“违约金基数”，总量守恒仍 $100\%$ 实质错判！故确定性桥接锁扣 $\mathsf{Latch}_{\mathrm{dock}}$ 必须额外强制校验**语义槽角色类型等价（$\mathrm{SemanticRole}(\hat{\omega}(o)) = \mathrm{ExpectedRole}(i)$）、主体/账户绑定一致性、来源认知层级不降级、时间锚点一致及执行回执里程碑达标**；
   - **多假设类推格与非互斥四维缺口向量**：当结构类推存在 $r \ge 2$ 个独立未决准用前提 $\Delta P_1, \dots, \Delta P_r$ 时，保留至多 $2^r$ 格（超阈值转符号参数化条件输出），不强压为二分；当未见难题阻塞时，四类缺口可**同时并存**（非互斥划分！），诊断器输出四分量直积缺口向量 $\vec{\Delta}_{\mathrm{gap}}(x) = (\Delta_{\mathrm{fact}}, \Delta_{\mathrm{auth}}, \Delta_{\mathrm{op}}, \Delta_{\mathrm{tool}})$，全成本统计必须计入缺口诊断、检索、重求值、锁扣核验与失败重试全部开销。
4. **防刷题留出异质组合基准准则（多币种分账 $\times$ 发件/收件起算分离 + 通用确定性基线先验扣除）**：  
   在评测小模型动态桥接与泛化价值时：(i) 必须包含此前未同题耦合的留出组合（如同一对账单含 `100 CNY + 20 USD` 双币种且缺当日核准折算汇率源 + 通知函同时载明 `发件日` 与 `收件日`：确定性规则必须禁止异币直接相加、严禁以发件日冒充收件起算日，且缺 USD 汇率源仅挂起外币折算子项而**绝不阻塞**已核清的 `100 CNY` 本金与收件起算期限子项！）；(ii) **基线扣除纪律**：对同一固定抽取输入，必须先运行纯既有通用确定性基线，凡既有确定性基线不靠小模型提议即可解出的部分一律记为“既有算子直接复用”，**唯有确定性基线因缺静态接线而阻塞、经小模型提议 $\hat{\omega}$ 并过锁扣才解出的增量部分，方可计入小模型桥接/类推净贡献**！

