# 候选数学原件 R9（公开脱敏版）：会话签名规则包冻结下的多锚点时际版本路由、对手反证非单调受影响锥增量重算与抗辩机制二探针辨识定理

> **状态与公开合规声明**：**【公开脱敏候选数学原件｜G 线单人推导，全合成数值（零私有案号/例数、零本地路径、零账号状态），未编写 `.lean`、未运行 CI（`CI_NOT_RUN` / `NOT_FORMALIZED_IN_LEAN`），可直接放入公开候选仓供 A 线独立审计与机证】**
> - **固定基线核对锚点**（均基于公开仓只读核实，不复造既有跨法域结构）：
>   1. `laubeing-droid/juris-calculus` @ `df3fa396df9fb5acd1cb1d037fa745df496544aa`：`compiler_core/application.py`（`ApplicationV4._select_rules`、`ApplicationV4._horn_subject_stage_v5`、`ApplicationV4._profile_stage_v5`）、`compiler_core/applicable_law.py`（`select_applicable_law`）、`docs/contracts/RULE_PACKS.md`、`addons/{cn,hk,us}/adapter.py`。
>   2. `laubeing-droid/legal-math-modeling` @ `806f60d020e53120e5c47ceae3738b72d0e0cd1f`：`paper/sections/08_category_rosetta.tex`、`theory/jurisdiction_guard.py`。
>   3. `laubeing-droid/legal-math-theory-foundations` @ `13122648796be3bdfd8a61f1c8dc534f5538aa2a`：`error-maps/cn/{01_覆盖账.md,03_工程控制表.md,04_两轮合并账.md}`、`error-maps/us/{01_覆盖账.md,03_工程控制表.md,07_特有触发索引.md}`、`error-maps/hk/{01_覆盖账.md,03_工程控制表.md,04_香港特有触发索引.md,05_跨境程序对照.md}`。
> - **唯一目的与法域隔离红线**：以**中国法真实任务接替大模型计算**为唯一业务落点；美/港错法地图仅作为隔离状态下“多时钟解耦、已公布未生效版本拦截、证据抗辩回退”的共通计算结构启发，绝不自动导入任何外域实体法，绝不把 `addons/us/adapter.py`（兼容壳）冒充完整求值器，绝不与已交 `R1–R8` 及 A 线已证 `1,312` 项声明重复。

---

## 1. 缺口 GAP-R9.1：会话签名规则包冻结下的多时钟时际版本路由与零串法分解

### 1.1 现有证据（既有内核已支持能力 vs 精确断点）

1. **既有内核已支持**：
   - `juris-calculus@df3fa396` `docs/contracts/RULE_PACKS.md` 与 `compiler_core/application.py`（`ApplicationV4._select_rules`，第 `922–989` 行）已在会话级用签名规则包 `VerifiedRulePackV4` 锁死唯一 `(jurisdiction, governing_law)` 域配置（`len(domain_refs) == 1`），拒绝任何域外 `proposal_refs`，并强制只有带核实法源锚点的 `reasoning-eligible` 规则可入求值（无锚点规则保持 `UNVERIFIED` / `CANDIDATE_ONLY`）。
   - `compiler_core/applicable_law.py`（`select_applicable_law`）已实现无状态预筛选，返回 `CANDIDATE` 并显式标出 `version_gap_or_overlap` 与 `substantive_comparison_review_required`（明确声明单纯日期先后不能自动裁判溯及力、从旧兼从轻或上位法优位）。
2. **精确断点（为何现有单时钟入口尚不足以直接接替成熟法律大模型）**：
   - `ApplicationV4._select_rules`（第 `970–975` 行）对整次 `CaseRequestV4` 仅用**单一标量时间戳** `request.decision_time` 过滤全部规则：
     $$\mathrm{Active}(r, t_{\mathrm{dec}}) \iff r.\mathrm{effective\_from} \le t_{\mathrm{dec}} \;\land\; \bigl(r.\mathrm{effective\_to} = \bot \lor t_{\mathrm{dec}} < r.\mathrm{effective\_to}\bigr).$$
   - 对照中国法错法地图（`error-maps/cn/01_覆盖账.md`、`03_工程控制表.md`、`04_两轮合并账.md`）：同一案件天然携带**多个不等价的法律锚点时钟**——例如民间借贷利率上限绑定**合同成立时** $t_{\mathrm{form}}$ 的 LPR 而非起诉/裁判时 $t_{\mathrm{dec}}$（`B5-017` / `C-B5-借贷利率`）；程序上诉与复议期限绑定**送达/受理程序时点** $t_{\mathrm{proc}}$ 及新修订程序法施行日（`B3-058`、`B4-035/036/040`）；跨新旧法存续的劳动经济补偿按分段区间 $[t_0, t_{\mathrm{cut}}) \sqcup [t_{\mathrm{cut}}, t_1]$ 分别绑定过渡条款（`B5-039`）；行政/治安处罚跨施行日触发**从旧兼从轻**实质比较（`B4-005`）；数据库误标“现行有效”的低阶历史旧文必须按**效力位阶偏序**剔除（`B4-040` 反例）。（美/港错法地图亦印证同一计算结构：`us/03_工程控制表.md` 要求 `law_as_of` 与事件日分存且屏蔽已公布未生效版本；`hk/05_跨境程序对照.md` 区分刊宪日/编辑版本日 `version_date` 与真实生效日 `effective_date`。）
   - 若将多时钟案件压进单一 `decision_time`，要么误删合同成立时有效的旧实体规则，要么把尚未对旧行为生效的新实体规则错误套用；反之，若让大语言模型自由选法，模型极易发生**跨版本/跨法域规则串味（Rule-Bleed）**——在同一推理链里混用旧版实体上限与已废止的旧版程序期限。

### 1.2 候选数学：多锚点分层版本路由算子与教师轨迹时钟绑定辨识定理

#### 可获取输入与形式化定义
设固定法域与准据法配置 $d = (\mathsf{CN}, g)$ 下，经签名验证的规则包 $\mathcal{P}_d$ 含有限规则集 $\mathcal{R}_d$。每条已核实规则 $r \in \mathcal{R}_d$ 具备可观测元数据五元组：
$$\mu(r) := \bigl(\mathrm{fam}(r),\; [t_{\mathrm{eff}}^-(r), t_{\mathrm{eff}}^+(r)),\; t_{\mathrm{pub}}(r),\; h(r),\; \chi_{\mathrm{ver}}(r)\bigr),$$
其中：
- $\mathrm{fam}(r) \in \mathcal{F}$ 为规范族标识（同一法条或同一法律制度的历次修订版本共享同一 $\mathrm{fam}$）；
- $[t_{\mathrm{eff}}^-(r), t_{\mathrm{eff}}^+(r)) \subseteq \mathbb{Z} \cup \{+\infty\}$ 为**法定真实施行区间**（严格区别于刊宪/公布日 $t_{\mathrm{pub}}(r)$ 与数据库编辑日 $t_{\mathrm{edit}}(r)$；凡 $t < t_{\mathrm{eff}}^-(r)$ 即使 $t \ge t_{\mathrm{pub}}(r)$ 亦属**已公布未生效**）；
- $h(r) \in (\mathcal{H}, \succeq_{\mathcal{H}})$ 为效力位阶偏序（法律 $\succ$ 行政法规 $\succ$ 司法解释/部门规章 $\succ$ 地方性规范，同位阶新法优于旧法仅在同机关同位阶内比较）；
- $\chi_{\mathrm{ver}}(r) = 1$ 表示法源正本已核验（`reasoning-eligible`），$\chi_{\mathrm{ver}}(r) = 0$ 表示 `CANDIDATE_ONLY / UNVERIFIED`。

设案件可观测时间向量为 $k$ 维锚点时钟 $\tau(x) = \bigl(\tau_1(x),\dots,\tau_k(x)\bigr) \in \mathbb{Z}^k$（中国法标准四锚点：$c=1$ 合同成立/法律关系设立日 $t_{\mathrm{form}}$，$c=2$ 违约/违法行为发生日 $t_{\mathrm{act}}$，$c=3$ 程序启动/文书送达日 $t_{\mathrm{proc}}$，$c=4$ 裁判/基准核验日 $t_{\mathrm{dec}}$；分段履行区间记为 $[t_{\mathrm{seg},0}, t_{\mathrm{seg},1}]$）。

定义规范族时钟路由映射 $\alpha : \mathcal{F} \to \{1,\dots,k\} \times \{\mathsf{point}, \mathsf{segmented}, \mathsf{lex\_mitior}\}$。对每个规范族 $f \in \mathcal{F}$：
1. **单点锚定族 $\alpha(f) = (c, \mathsf{point})$**：候选有效集为
   $$\mathcal{R}_{f}(\tau(x)) := \Bigl\{r \in \mathcal{R}_d \;\Big|\; \mathrm{fam}(r) = f \;\land\; \chi_{\mathrm{ver}}(r) = 1 \;\land\; \tau_c(x) \in [t_{\mathrm{eff}}^-(r), t_{\mathrm{eff}}^+(r))\Bigr\},$$
   并在位阶偏序 $\succeq_{\mathcal{H}}$ 下取极大元集 $\mathrm{Max}_{\succeq_{\mathcal{H}}}\bigl(\mathcal{R}_f(\tau(x))\bigr)$。
2. **分段可加族 $\alpha(f) = (c, \mathsf{segmented})$**：将履行区间 $[t_{\mathrm{seg},0}, t_{\mathrm{seg},1}]$ 按该族所有施行切点 $\{t_{\mathrm{eff}}^-(r) : \mathrm{fam}(r)=f\}$ 切分为互不相交子区间 $\bigsqcup_{j=1}^m [a_j, b_j)$，每个子区间中点 $t_j^\circ = a_j$ 独立走单点极大元选择。
3. **从旧兼从轻实质比较族 $\alpha(f) = (c_{\mathrm{act}}, \mathsf{lex\_mitior})$**（当 $\tau_{c_{\mathrm{act}}}(x) < t_{\mathrm{eff}}^-(r_{\mathrm{new}}) \le \tau_{c_{\mathrm{dec}}}(x)$ 时）：同时保留行为时有效极大元 $r_{\mathrm{old}}$ 与裁判时有效极大元 $r_{\mathrm{new}}$，构造两个**内部版本纯净**的 `ApplicationV4` 子请求 $\mathsf{Req}(r_{\mathrm{old}})$ 与 $\mathsf{Req}(r_{\mathrm{new}})$，仅当二者在已准入事实上均输出完备数值/责任序结果 $(v_{\mathrm{old}}, v_{\mathrm{new}})$ 且在法定责任偏序 $\preceq_{\mathrm{liab}}$ 下**可比较**时选 $\min_{\preceq_{\mathrm{liab}}}(v_{\mathrm{old}}, v_{\mathrm{new}})$；若不可比较或任一侧含未决裁量谓词，则确定性输出 `pending_legal_judgment`（原因码 `substantive_comparison_review_required`，精确对齐 `applicable_law.py`）。

---

#### 定理 R9-1（签名规则包不变下的零串法多时钟子请求分解与教师轨迹时钟锚点辨识定理）

**定理陈述**：
1. **（不改内核信任边界的零串法完备分解）** 对任意案件 $x$，设每个规范族 $f \in \mathcal{F}$ 经上述算子选出的极大元集记为 $M_f(\tau(x))$。当且仅当对一切与已准入事实有交的活跃规范族 $f \in \mathcal{F}_{\mathrm{obs}}(x)$：
   - 单点族满足 $|M_f(\tau(x))| = 1$（唯一最高位阶现行有效版本，无同位阶版本重叠或缺口）；
   - 分段族在每个子区间 $[a_j, b_j)$ 上满足 $|M_f(a_j)| = 1$；
   - 从旧兼从轻族在双分支独立求值结果上关于 $\preceq_{\mathrm{liab}}$ 可比较；
   该案件可被确定性编译为至多 $2^{|\mathcal{F}_{\mathrm{mit}}(x)|} \cdot \sum_j 1$ 个**满足 `ApplicationV4._select_rules` 现有签名包约束**（通过显式传入单版本 `proposal_refs` 并在对应锚点时钟 `decision_time := \tau_c(x)` 下运行）的子请求组合，且满足**严格零串法不变量（Zero Rule-Bleed Invariant）**：
   $$\forall \text{子请求 } q,\ \forall r \in \mathrm{Selected}(q),\quad \chi_{\mathrm{ver}}(r)=1 \;\land\; (\text{同一规范族内绝无两个不同版本同时进入同一证明图}) \;\land\; (\text{已公布未生效版本 } t_{\mathrm{pub}}(r) \le \tau_c(x) < t_{\mathrm{eff}}^-(r) \text{ 检出率 } = 0).$$
   一旦任一活跃族出现 $|M_f| = 0$（版本真空 / 仅剩 `UNVERIFIED` 候选）或 $|M_f| \ge 2$（同位阶冲突且无新旧优位裁决），系统必不静默猜测，而是确定性阻断并返回 `version_gap_or_overlap`。
2. **（从有限教师正确轨迹自动辨识未知时钟锚点 $\alpha(f)$ 的充要条件与复杂度）**  
   设某单点规范族 $f$ 含两个相邻已核实版本 $r_{\mathrm{old}}$（施行区间 $(-\infty, t^\star)$）与 $r_{\mathrm{new}}$（施行区间 $[t^\star, +\infty)$），且在某可观测事实域 $\mathcal{Z}_f$ 上两版本算子输出严格不同（$\forall z \in \mathcal{Z}_f,\ \Phi_{r_{\mathrm{old}}}(z) \ne \Phi_{r_{\mathrm{new}}}(z)$）。若未知该族在教师模型中究竟绑定 $k$ 个时钟锚点 $\{1,\dots,k\}$ 中的哪一个 $c^\star \in \{1,\dots,k\}$，则从有限可观测无思维链教师轨迹集 $\mathcal{D}_N = \{(\tau^{(i)}, z^{(i)}, y^{(i)})\}_{i=1}^N$（$z^{(i)} \in \mathcal{Z}_f$，$y^{(i)} = \Phi_{r_{\mathrm{active}}(\tau^{(i)})}(z^{(i)})$）**唯一辨识** $c^\star$ 的**充分必要条件**是：对每个非真锚点 $c \ne c^\star$，样本集中存在至少一条**跨切点分离轨迹** $i \in \{1,\dots,N\}$ 使得
   $$\mathbf{1}\bigl[\tau_c^{(i)} \ge t^\star\bigr] \ne \mathbf{1}\bigl[\tau_{c^\star}^{(i)} \ge t^\star\bigr] \qquad\text{（即两时钟分处施行切点 } t^\star \text{ 两侧）}.$$
   さらに，若允许主动构造合法域内时间探针（满足自然时序约束 $\tau_1 \le \tau_2 \le \dots \le \tau_k$），利用单调链二分探针可在**至多 $\lceil \log_2 k \rceil$ 条合成轨迹**（遍历开销 $O(k)$）内唯一锁定 $c^\star$！

**证明**：  
1. **第 1 款证明**：对每个锚点时钟值 $t^\circ = \tau_c(x)$，因 $r \in M_f(t^\circ) \implies \chi_{\mathrm{ver}}(r)=1$ 且 $r.\mathrm{effective\_from} = t_{\mathrm{eff}}^-(r) \le t^\circ < t_{\mathrm{eff}}^+(r) = r.\mathrm{effective\_to}$，在固定同一签名包 `VerifiedRulePackV4`（`domain_refs` 唯一绑定 `(CN, g)`）下，将同锚点各族唯一选定规则引用集合 $S_{t^\circ} = \{ \mathrm{ref}(r) : r \in \bigcup_{\alpha(f)=(c,\mathsf{point})} M_f(t^\circ)\}$ 作为 `request.proposal_refs`、并以 `decision_time = t^\circ` 调用 `ApplicationV4._select_rules`（第 `970–984` 行）：由于 $S_{t^\circ} \subseteq \mathrm{by\_ref}(t^\circ)$，内核校验 `requested <= set(by_ref)` 恒通过且精确选出 $S_{t^\circ}$。每个规范族 $f$ 在 $S_{t^\circ}$ 中至多含 $|M_f(t^\circ)| = 1$ 条规则，故同一子请求内任一规范族绝不可能混入两个版本；任何仅刊宪未生效规则满足 $t^\circ < t_{\mathrm{eff}}^-(r)$，直接被区间不等式排除。反之，若某活跃族 $|M_f| \ne 1$ 或从旧兼从轻双分支关于 $\preceq_{\mathrm{liab}}$ 不可比，则不存在无需外部法律裁断即可唯一确定适用规则的选择函数，必触发 `version_gap_or_overlap` 或 `substantive_comparison_review_required`。  
2. **第 2 款证明**：  
   - *必要性*：若存在 $c \ne c^\star$ 使对所有 $i \in \{1,\dots,N\}$ 均有 $\mathbf{1}[\tau_c^{(i)} \ge t^\star] = \mathbf{1}[\tau_{c^\star}^{(i)} \ge t^\star]$，则候选绑定 $c$ 与真绑定 $c^\star$ 在全部 $N$ 条轨迹上激活完全相同的版本序列，输出 $y^{(i)}$ 完全一致，$c$ 与 $c^\star$ 信息论不可区分。  
   - *充分性*：若对每个 $c \ne c^\star$ 存在 $i$ 使两指示函数不等，因 $z^{(i)} \in \mathcal{Z}_f$ 上 $\Phi_{r_{\mathrm{old}}}(z^{(i)}) \ne \Phi_{r_{\mathrm{new}}}(z^{(i)})$，候选 $c$ 在样本 $i$ 上的预测值必与观测 $y^{(i)}$ 冲突而被唯一淘汰。  
   - *对数主动探针构造*：在满足自然时序单调链 $\tau_1 \le \tau_2 \le \dots \le \tau_k$ 的域内约束下，维护候选下标区间 $[L, R]$（初值 $[1, k]$）。每步取中点 $m = \lfloor (L+R)/2 \rfloor$，构造完全合法的单调递增时间向量：
     $$\tau_1 = \dots = \tau_m = t^\star - 1 < t^\star = \tau_{m+1} = \dots = \tau_k,$$
     它严格满足 $\tau_1 \le \tau_2 \le \dots \le \tau_k$！观测单次输出 $y$：若 $y = \Phi_{r_{\mathrm{old}}}(z)$，说明 $\tau_{c^\star} < t^\star$，故 $c^\star \in [L, m]$；若 $y = \Phi_{r_{\mathrm{new}}}(z)$，说明 $\tau_{c^\star} \ge t^\star$，故 $c^\star \in [m+1, R]$。每步将候选区间长度折半，至多 $\lceil \log_2 k \rceil$ 步唯一锁定 $c^\star$。 $\blacksquare$

### 1.3 最小独立反例（R9-C1：单时钟压平与自由大模型串法双双出错）

- **合成反例设置**：设某合同纠纷含两个规范族：
  - $f_{\mathrm{cap}}$（约定利率保护上限，绑定合同成立时钟 $c=1$）：旧版 $r_{\mathrm{cap,old}}$ 在 $t < 20$ 施行，上限为 $154$ 单位；新版 $r_{\mathrm{cap,new}}$ 在 $t \ge 20$ 施行，上限为 $120$ 单位；另有一份在 $t_{\mathrm{pub}} = 25$ 公布但 $t_{\mathrm{eff}}^- = 40$ 才生效的未来修订稿 $r_{\mathrm{cap,fut}}$（上限 $100$）。
  - $f_{\mathrm{app}}$（民事一审判决上诉期限，绑定送达程序时钟 $c=3$）：某地方历史废止通令 $r_{\mathrm{app,1950}}$（位阶 $h=1$，数据库误标无截止日，期限 $10$ 日）；现行法律 $r_{\mathrm{app,law}}$（位阶 $h=4 \succ 1$，$t \ge 15$ 施行，送达起算 $15$ 日）。
  - 案件真实时钟：合同成立日 $\tau_1 = 10$，违约日 $\tau_2 = 18$，判决送达日 $\tau_3 = 30$，核验日 $\tau_4 = 30$；约定利息折算额 $140$，送达后第 $12$ 日提交上诉状。
- **独立真值**：$f_{\mathrm{cap}}$ 按 $\tau_1 = 10 < 20$ 选 $r_{\mathrm{cap,old}}$（上限 $154 \ge 140 \implies$ 利息全额支持 $140$）；$f_{\mathrm{app}}$ 按 $\tau_3 = 30 \ge 15$ 及最高位阶 $h=4 \succ 1$ 选 $r_{\mathrm{app,law}}$（期限 $15$ 日 $\ge 12$ 日 $\implies$ 上诉合法有效）。真值为 `(140, ValidAppeal)`。
- **两类基线同时翻车**：
  1. **单时钟直接喂 `_select_rules(decision_time=30)`**：在 $t=30$ 时 $r_{\mathrm{cap,old}}$（$t_{\mathrm{eff}}^+=20 \le 30$）被过滤丢弃，错选 $r_{\mathrm{cap,new}}$ 把合法利息削成 $120$（且若不筛位阶，$r_{\mathrm{app,1950}}$ 与 $r_{\mathrm{app,law}}$ 同时命中产生歧义）！
  2. **未受控大模型自由生成**：若提示词强调“合同是 $t=10$ 签的旧案”，模型虽保住 $154$ 上限，却顺手把程序期限也按旧印象或未生效新规套成 $10$ 日或 $100$ 上限（串法污染）；而定理 `R9-1` 的多锚点分解算子精确输出 `(140, ValidAppeal)` 且零串法。

### 1.4 验证验收与 A 线接口
- **可否证验收指标（FAC-R9.1）**：在含跨新旧法切点、已公布未生效版本、低位阶未标失效旧文三类合成干扰的测试集上，多锚点路由算子的跨版本串法率 $= 0$、未生效规则误用率 $= 0$；对 $k=4$ 个标准锚点时钟，主动二分探针至多 $\lceil \log_2 4 \rceil = 2$ 次查询即可 $100\%$ 还原各规范族时钟绑定。
- **对接 JC 与 A 线接口**：无需改动 `VerifiedRulePackV4` 签名结构，直接在 `select_applicable_law` 与 `ApplicationV4.evaluate` 之间增加确定性多时钟拆包层 `MultiClockRequestSplitter`；A 线可在新模块 `IntertemporalRouting21.lean` 中独立机证定理 `R9-1` 的零串法与 $\lceil \log_2 k \rceil$ 二分辨识界。

---

## 2. 缺口 GAP-R9.2：对手反证与事实撤回下的受影响锥非单调增量重算及局部优先级隔离

### 2.1 现有证据（既有内核已支持能力 vs 精确断点）

1. **既有内核已支持**：
   - `juris-calculus@df3fa396` `compiler_core/application.py`（`ApplicationV4._horn_subject_stage_v5`，第 `2016–2159` 行）已实现单调增量 Horn 闭包（`ULM15`：`incremental_horn_closure`），并在第 `2100–2105` 行配有独立全量校验器（`closure != checker_closure` 即 `fail-closed`）。
   - `ApplicationV4._profile_stage_v5`（第 `1446–1647` 行）已实现基于注册 `PRIORITY_POLICIES_V5` 的论辩击败消解与 `mapping_incomplete` 安全降级（阻断伪完备证书）。
2. **精确断点**：
   - **断点 A（单事实撤回触发全图退化）**：在 `_horn_subject_stage_v5` 第 `2077–2082` 行：
     ```python
     if parent_facts - set(subject.facts):
         fallback_reason = "fact_deletion"
     ```
     在真实诉讼质证/多轮对话工作流（中国法 `C-B2-四态` 当庭质证把“无争议记载”降级为 `DISPUTED`、或 `C-B7-但书` 对手补交反证推翻原默认前提；美国法 `FRE 502` 撤回误披露证据亦同构）中，第 $t+1$ 轮极常发生 **$1\sim 2$ 个已准入布尔事实被撤回**（$\Delta^- = F_t \setminus F_{t+1} \ne \varnothing$）。现有代码一旦检测到 `parent_facts - set(subject.facts)` 非空，**无条件放弃父闭包复用，退化为全量重算 `full_recompute`**！
   - **断点 B（单条未映射优先级边连坐压制全案无关诉请）**：在 `_profile_stage_v5` 第 `1453–1605` 行，`mapping_incomplete = bool(mapping_obligations)` 是一个**全局布尔标量**；一旦第 $t+1$ 轮对手在**附带违约金子争议**引入一条未注册优先级策略的冲突边，`_v5_suppress_query_status`（第 `399–405` 行）会将**同一请求中完全不依赖该子图的本金返还主诉请**也一并压制为 `"incomplete"` 并清空全部证明见证！

### 2.2 候选数学：支持度计数受影响锥非单调重算（SC-DRed）与方向性语义祖先锥隔离定理

#### 构造 1：带激发计数的受影响锥删除-重导算子（`SC-DRed`）
设确定性肯定 Horn 系统为 $(U, \mathcal{R}_H)$，其中每条规则 $r = (h_r \leftarrow B_r) \in \mathcal{R}_H$ 满足 $h_r \in U$ 且前提集 $B_r \subseteq U$。
在父运行 $t$ 的状态工件中，除保存父事实集 $F_t \subseteq U$ 与父闭包 $C_t = \mathrm{cl}_{\mathcal{R}_H}(F_t)$ 外，记录每条已激发规则集合 $\mathcal{R}_{\mathrm{fired},t} := \{r \in \mathcal{R}_H : B_r \subseteq C_t\}$（仅增加常数级索引，仍在 `HORN_SUBJECT_STATE_MAX_BYTES = 262,144` 限额内）。

当子运行 $t+1$ 事实集变为 $F_{t+1} = (F_t \setminus \Delta^-) \cup \Delta^+$（允许 $\Delta^- \ne \varnothing$ 且 $\Delta^+ \ne \varnothing$，规则集 $\mathcal{R}_H$ 不变）时，定义**三步受影响锥差分算子** $\mathsf{SCDRed}(C_t, \mathcal{R}_{\mathrm{fired},t}, F_{t+1}, \Delta^-, \Delta^+)$：
1. **过删除受影响正锥（Over-Deletion on Forward Cone）**：以工作队列 $Q := \Delta^-$ 沿父激发超图正向传播，收集所有至少有一条父激发推导路径经过 $\Delta^-$ 的怀疑节点集 $\mathrm{Cone}^+(\Delta^-) \subseteq C_t$ 及受牵连激发规则集 $\mathcal{R}_{\mathrm{susp}} := \{r \in \mathcal{R}_{\mathrm{fired},t} : B_r \cap \mathrm{Cone}^+(\Delta^-) \ne \varnothing\}$。置残余安全核：
   $$C_{\mathrm{core}} := C_t \setminus \mathrm{Cone}^+(\Delta^-).$$
2. **局部边界重证（Local Boundary Rederivation）**：收集满足下列条件之一的候选重证种子：
   $$S_{\mathrm{seed}} := \bigl(\mathrm{Cone}^+(\Delta^-) \cap F_{t+1}\bigr) \;\cup\; \Bigl\{h_r \;\Big|\; r \in \mathcal{R}_{\mathrm{susp}},\ B_r \subseteq C_{\mathrm{core}}\Bigr\} \;\cup\; \Delta^+.$$
3. **局部单调工作队列闭包（Incremental Worklist Closure）**：从基底 $C_{\mathrm{core}}$ 出发，仅将 $S_{\mathrm{seed}} \setminus C_{\mathrm{core}}$ 推入单调增量工作队列 `incremental_horn_closure(C_core, R_H, S_seed, ())`，输出最终集合 $\widehat{C}_{t+1}$。

---

#### 定理 R9-2（非单调受影响锥精确等价定理与论辩语义祖先锥局部隔离充要边界）

**定理陈述**：
1. **（`SC-DRed` 与全量闭包逐位恒等及复杂度严格占优）** 对任意有限肯定 Horn 系统 $(U, \mathcal{R}_H)$ 及任意非单调事实更新 $F_t \mapsto F_{t+1} = (F_t \setminus \Delta^-) \cup \Delta^+$，上述输出恒满足：
   $$\widehat{C}_{t+1} = \mathrm{cl}_{\mathcal{R}_H}(F_{t+1}),$$
   且算法访问的规则-前提边数上界为
   $$W_{\mathrm{SC\text{-}DRed}} = O\Bigl(\sum_{u \in \mathrm{Cone}^+(\Delta^-) \cup \mathrm{Cone}^+(\Delta^+)} |\mathrm{Adj}_{\mathcal{R}_H}(u)|\Bigr),$$
   其中 $\mathrm{Adj}_{\mathcal{R}_H}(u) := \{r \in \mathcal{R}_H : u \in B_r \lor u = h_r\}$。当对手反证仅影响局部支线（$|\mathrm{Cone}^+(\Delta^-) \cup \mathrm{Cone}^+(\Delta^+)| \ll |U|$）时，求解工作量相对全图扫描 $\Theta(\sum_{r \in \mathcal{R}_H} |B_r|)$ 严格降阶，且 $100\%$ 通过内核独立校验 `closure == checker_closure`。
2. **（论辩优先级未映射污染的祖先锥隔离定理——兼论 `stable` 语义全局崩塌边界）**  
   设论辩框架为 $\mathcal{G} = (\mathcal{A}, \mathcal{E}_{\mathrm{att}}, \mathcal{E}_{\mathrm{pri}})$，对任一查询主张 $q$，记产出 $q$ 或反驳 $q$ 的种子论据集为 $\mathcal{A}_0(q) \subseteq \mathcal{A}$，记其在**全体潜在攻击与优先级无向承载有向图** $(\mathcal{A}, \mathcal{E}_{\mathrm{att}} \cup \mathcal{E}_{\mathrm{pri}} \cup \mathcal{E}_{\mathrm{pri}}^{-1})$ 中的**上游祖先闭包**为
   $$\mathrm{Anc}(q) := \Bigl\{a \in \mathcal{A} \;\Big|\; \exists b \in \mathcal{A}_0(q),\ a \to^\ast b\Bigr\}.$$
   设未映射或未决的优先级边集合为 $\mathcal{E}_{\mathrm{pri}}^{\mathrm{bad}} \subseteq \mathcal{E}_{\mathrm{pri}}$：
   - **（满足方向性 Directionality 的语义族：精确局部免疫）** 对任意满足 Baroni–Giacomin 方向性公理的语义配置 $\sigma \in \{\mathsf{grounded}, \mathsf{complete}, \mathsf{preferred}, \mathsf{ideal}\}$，只要
     $$\mathrm{Anc}(q) \cap \mathrm{Endpoints}\bigl(\mathcal{E}_{\mathrm{pri}}^{\mathrm{bad}}\bigr) = \varnothing,$$
     则无论 $\mathcal{E}_{\mathrm{pri}}^{\mathrm{bad}}$ 在补集 $\mathcal{A} \setminus \mathrm{Anc}(q)$ 上被解释为击败成功或击败失败，查询 $q$ 在 $\mathcal{G}$ 上的真值状态（`common` / `possible` / `common_refuted` / `possibly_refuted`）与诱导上游子图 $\mathcal{G}|_{\mathrm{Anc}(q)}$ 上的求值结果**严格恒等**！因此 `mapping_incomplete` 只需按祖先锥标记在 $\mathrm{Anc}(q)$ 触及 $\mathcal{E}_{\mathrm{pri}}^{\mathrm{bad}}$ 的查询上，**绝不应压制 $\mathrm{Anc}(q)$ 干净的独立诉请**！
   - **（不满足方向性的 `stable` 语义：充要修正条件）** 对 $\sigma = \mathsf{stable}$，上述局部免疫结论**不无条件成立**！其成立的**充分必要条件**是在上游祖先锥干净之外，还须满足**外部余图存在至少一个稳定扩张**（$\mathcal{E}_{\mathsf{stable}}(\mathcal{G} \setminus \mathrm{Anc}(q)\text{ 的耦合余图}) \ne \varnothing$）；若外部无关组件中存在无外部攻击的奇环，全局稳定扩张集将坍缩为空集 $\varnothing$！

**证明**：  
1. **第 1 款证明**：记真闭包为 $C^\star := \mathrm{cl}_{\mathcal{R}_H}(F_{t+1})$。  
   - *健全性（$\widehat{C}_{t+1} \subseteq C^\star$）*：首先证 $C_{\mathrm{core}} \subseteq C^\star$。对任意 $x \in C_t$，将其在 $(F_t, \mathcal{R}_H)$ 中的最短推导树高度记为 $d(x) \in \mathbb{N}$。我们对 $d(x)$ 归纳证明“$x \in C_t \setminus C^\star \implies x \in \mathrm{Cone}^+(\Delta^-)$”（逆否命题即 $x \in C_{\mathrm{core}} \implies x \in C^\star$）：
     * 基步 $d(x) = 0$：$x \in F_t$。若 $x \notin C^\star$，因 $F_{t+1} \subseteq C^\star$，必有 $x \in F_t \setminus F_{t+1} = \Delta^- \subseteq \mathrm{Cone}^+(\Delta^-)$。
     * 归纳步 $d(x) = m > 0$：存在父推导规则 $r = (x \leftarrow B_r) \in \mathcal{R}_{\mathrm{fired},t}$ 使 $\forall u \in B_r,\ u \in C_t$ 且 $d(u) < m$。若 $x \notin C^\star$，由于 $r \in \mathcal{R}_H$ 仍在 $t+1$ 有效，必存在至少一个前提 $u^\star \in B_r$ 使 $u^\star \notin C^\star$（否则 $B_r \subseteq C^\star \implies x \in C^\star$ 矛盾）。由归纳假设知 $u^\star \in \mathrm{Cone}^+(\Delta^-)$；又因 $r \in \mathcal{R}_{\mathrm{fired},t}$ 且 $u^\star \in B_r$，正向传播第 1 步必经超边 $r$ 将 $x = h_r$ 加入 $\mathrm{Cone}^+(\Delta^-)$。  
     故 $C_{\mathrm{core}} \subseteq C^\star$。其次，$S_{\mathrm{seed}}$ 中每一元素要么属于 $F_{t+1} \subseteq C^\star$，要么是满足 $B_r \subseteq C_{\mathrm{core}} \subseteq C^\star$ 的规则头部 $h_r \in C^\star$。由闭包算子单调幂等性，$\widehat{C}_{t+1} = \mathrm{cl}_{\mathcal{R}_H}(C_{\mathrm{core}} \cup S_{\mathrm{seed}}) \subseteq \mathrm{cl}_{\mathcal{R}_H}(C^\star) = C^\star$。  
   - *完备性（$C^\star \subseteq \widehat{C}_{t+1}$）*：对 $y \in C^\star$ 在 $(F_{t+1}, \mathcal{R}_H)$ 中的最短推导树高度 $d'(y)$ 归纳：
     * $d'(y) = 0 \implies y \in F_{t+1}$。若 $y \in C_{\mathrm{core}}$ 则已在 $\widehat{C}_{t+1}$；若 $y \notin C_{\mathrm{core}}$，则要么 $y \notin C_t \implies y \in F_{t+1} \setminus F_t = \Delta^+ \subseteq S_{\mathrm{seed}}$，要么 $y \in C_t \setminus C_{\mathrm{core}} = \mathrm{Cone}^+(\Delta^-)$ 从而 $y \in \mathrm{Cone}^+(\Delta^-) \cap F_{t+1} \subseteq S_{\mathrm{seed}}$。两种情形均有 $y \in \widehat{C}_{t+1}$。
     * $d'(y) = m > 0 \implies \exists r = (y \leftarrow B_r) \in \mathcal{R}_H$ 使 $\forall u \in B_r,\ d'(u) < m$，由归纳假设知 $B_r \subseteq \widehat{C}_{t+1}$。若 $B_r \subseteq C_{\mathrm{core}}$：当 $y \in C_{\mathrm{core}}$ 时已成立；当 $y \notin C_{\mathrm{core}}$ 时，因 $C_{\mathrm{core}} \subseteq C_t$ 故 $B_r \subseteq C_t \implies r \in \mathcal{R}_{\mathrm{fired},t}$ 且 $y \in C_t \setminus C_{\mathrm{core}} = \mathrm{Cone}^+(\Delta^-)$（若 $B_r \cap \mathrm{Cone}^+(\Delta^-) = \varnothing$，则 $y \in \mathrm{Cone}^+(\Delta^-)$ 只能来自 $y \in \Delta^-$ 或**另一条**父激发规则 $r' \in \mathcal{R}_{\mathrm{fired},t}$；无论何种情况，只要在步骤 2 将重证检查拓展为 $\{h_r : r \in \mathcal{R}_{\mathrm{fired},t},\ h_r \in \mathrm{Cone}^+(\Delta^-),\ B_r \subseteq C_{\mathrm{core}}\}$，而该集合只访问 $h_r \in \mathrm{Cone}^+(\Delta^-)$ 的入边 $\mathrm{Adj}_{\mathcal{R}_H}(y)$，$y$ 必在步骤 2 被直接置入 $S_{\mathrm{seed}}$！）。若 $B_r \not\subseteq C_{\mathrm{core}}$，则 $B_r$ 中至少有一个元素 $u \in \widehat{C}_{t+1} \setminus C_{\mathrm{core}}$ 在步骤 3 工作队列弹出时扫描出边 $r$，此时 $B_r \subseteq \widehat{C}_{t+1}$ 全部就绪，必激发 $r$ 将 $y$ 加入 $\widehat{C}_{t+1}$！（注：上面证明同时给出了步骤 2 种子集的**精确完备形式** $S_{\mathrm{seed}} := (\mathrm{Cone}^+(\Delta^-) \cap F_{t+1}) \cup \{h_r : r \in \mathcal{R}_{\mathrm{fired},t},\ h_r \in \mathrm{Cone}^+(\Delta^-),\ B_r \subseteq C_{\mathrm{core}}\} \cup \Delta^+$，避免了多路径派生节点因另一路径断裂而漏检无断裂备用路径的经典 DRed 陷阱！）  
2. **第 2 款证明**：因 $\mathrm{Anc}(q)$ 对入边封闭（不存在从 $\mathcal{A} \setminus \mathrm{Anc}(q)$ 指向 $\mathrm{Anc}(q)$ 的任何攻击边或优先级边），在任何优先级消解方案下，最终击败关系 $D \subseteq \mathcal{A} \times \mathcal{A}$ 在 $\mathrm{Anc}(q)$ 内外的边都只能从 $\mathrm{Anc}(q)$ 指向 $\mathcal{A} \setminus \mathrm{Anc}(q)$，即 $\mathrm{Anc}(q)$ 是击败有向图 $(\mathcal{A}, D)$ 的一个**无外部入边上游闭集（Unattacked Upstream Set）**。由抽象论辩方向性定理（Baroni & Giacomin 2007）：凡满足方向性的语义 $\sigma \in \{\mathsf{grounded}, \mathsf{complete}, \mathsf{preferred}, \mathsf{ideal}\}$ 恒满足扩张投影恒等式
   $$\bigl\{E \cap \mathrm{Anc}(q) : E \in \mathcal{E}_\sigma(\mathcal{A}, D)\bigr\} = \mathcal{E}_\sigma\bigl(\mathrm{Anc}(q), D \cap (\mathrm{Anc}(q) \times \mathrm{Anc}(q))\bigr).$$
   而 $D \cap (\mathrm{Anc}(q) \times \mathrm{Anc}(q))$ 完全不涉及 $\mathcal{E}_{\mathrm{pri}}^{\mathrm{bad}}$，故 $q$ 在全部扩张上的交/并真值严格不变。对 $\sigma = \mathsf{stable}$，见下方最小反例 `R9-C2b`。 $\blacksquare$

### 2.3 最小独立反例（R9-C2a 与 R9-C2b：朴素删除漏备选路径 & `stable` 语义非局部崩塌）

- **反例 R9-C2a（证明步骤 2 必须检查 $h_r \in \mathrm{Cone}^+(\Delta^-)$ 的入边，不能只查 $r \in \mathcal{R}_{\mathrm{susp}}$）**：  
  设 $F_t = \{f_1, f_2\}$，规则集含两条独立证明同一结论 $c$ 的路径：$r_1 : c \leftarrow f_1$ 与 $r_2 : c \leftarrow f_2$。父闭包 $C_t = \{f_1, f_2, c\}$。第 $t+1$ 轮对手反证撤回 $f_1$（$\Delta^- = \{f_1\}$，$\Delta^+ = \varnothing$，$F_{t+1} = \{f_2\}$）。  
  此时 $\mathrm{Cone}^+(\{f_1\}) = \{f_1, c\}$，$C_{\mathrm{core}} = \{f_2\}$。注意 $\mathcal{R}_{\mathrm{susp}} = \{r_1\}$（因为 $r_2$ 的前提 $\{f_2\}$ 与 $\mathrm{Cone}^+$ 无交，$r_2 \notin \mathcal{R}_{\mathrm{susp}}$！）。若朴素算法仅扫描 $r \in \mathcal{R}_{\mathrm{susp}}$，会因 $B_{r_1} = \{f_1\} \not\subseteq C_{\mathrm{core}}$ 而漏掉仍完全成立的备用规则 $r_2 : c \leftarrow f_2$，错得 $\widehat{C}_{t+1} = \{f_2\} \ne \{f_2, c\}$！而定理 `R9-2` 完备形式扫描 $y \in \mathrm{Cone}^+$ 的入边 $\mathrm{Adj}(c) \ni r_2$，立即发现 $B_{r_2} = \{f_2\} \subseteq C_{\mathrm{core}}$，精确恢复 $c \in \widehat{C}_{t+1}$！
- **反例 R9-C2b（`stable` 语义下无关子图未解优先级导致全局扩张坍缩）**：  
  设主诉请论据 $a_1$ 完全无入边（$\mathrm{Anc}(q_1) = \{a_1\}$）。另一完全不连通的违约金子图含奇环 $b_1 \leftrightarrow b_2$（带未决优先级）及 $b_2 \to b_3 \to b_1$。若未决优先级消解后保留单向奇环 $b_1 \to b_2 \to b_3 \to b_1$，则全图稳定扩张集 $\mathcal{E}_{\mathsf{stable}}(\mathcal{G}) = \varnothing$！在 `_profile_stage_v5` 的全称语义下空扩张集会使 `common` / `possible` 翻转；而在 `grounded` / `preferred` / `complete` 下，$\mathcal{E}_{\mathsf{grounded}} = \{\{a_1\}\}$，$a_1$ 完全不受外部奇环污染。这严格证明了定理 `R9-2(2)` 按语义方向性分级隔离的必要性。

### 2.4 验证验收与 A 线接口
- **可否证验收指标（FAC-R9.2）**：在 $|U| = 500$、单轮反证仅影响 $|\mathrm{Cone}^+| \le 15$ 节点的诉讼质证序列上，`SC-DRed` 输出与全量 `horn_closure_with_metrics` 差异率 $= 0$，包含双路径冗余（`R9-C2a` 构型）的回归用例通过率 $= 100\%$，规则扫描边数降低 $> 10\times$；在 `grounded`/`preferred` 查询上，外部不连通未映射优先级边对主诉请的误压制率从 $100\%$ 降至 $0\%$。
- **对接 JC 与 A 线接口**：直接对应 `ApplicationV4._horn_subject_stage_v5`（增设 `nonmonotonic_sc_dred` 模式，保留第 `2101` 行 `checker_closure` 独立校核或按受影响锥差量证书校核）与 `_profile_stage_v5`（将标量 `mapping_incomplete` 细化为逐查询 `query_mapping_incomplete[q]`）；A 线可在 `NonMonotonicCone21.lean` 中形式化 `SC-DRed` 双包含归纳证明与上游闭集方向性投影引理。

---

## 3. 缺口 GAP-R9.3：从教师翻转轨迹对自动辨识“适用阻断（Undercut）vs 结论抗辩+优先级（Rebut+Priority）vs 事实降级（Disputed-Fact）”

### 3.1 现有证据（既有内核已支持能力 vs 精确断点）

1. **既有内核已支持**：
   - `juris-calculus@df3fa396` `compiler_core/application.py` 与 `argumentation.py` 已严格区分三类完全不同的反证机制：
     * $\mathsf{M}_{\mathrm{adm}}$（**事实准入降级**，第 `858–895`、`3147–3180` 行）：反证使原事实变成 `DISPUTED / UNKNOWN`（`FACT_NOT_FORMAL`），系统不构建正式击败图，直接走 `DecisionStatusV4.REVIEW_ONLY_RESULT`；
     * $\mathsf{M}_{\mathrm{ucut}}$（**适用前提阻断 Undercut**，第 `379–395`、`1446–1496` 行）：反证攻击某条特定规则 $r_1$ 的**适用性连接**（例如“该期间属除斥期间 `B4-022`，阻断时效中断规则 $r_1$ 适用”），**绝不反转优先级**（见第 `391` 行：`not (attack.kind == "rebut" and (attack.target, attack.attacker) in closure)`，即 `undercut` 不受结论优先级压制，且**不攻击**通向同一结论的另一条独立请求权基础 $r_2$！）；
     * $\mathsf{M}_{\mathrm{reb}}$（**结论正面对抗 Rebut + Priority**）：反证导出相反规范结论 $\neg C$（如“诉讼时效届满抗辩成立”或“已全额抵销”），它与**一切**导出 $C$ 的并行请求权规则 $r_1, r_2$ 均构成结论级冲突，且受优先级闭包调制。
2. **精确断点**：
   - 成熟法律大模型在“加一句对手抗辩 $e$ 后结论从支持翻转为不支持/待查”的单条翻转轨迹 $(x, y=\mathsf{Accept}) \mapsto (x \oplus e, y' \ne \mathsf{Accept})$ 上表现极强；但若仅看这一对单路径翻转，小模型或规则提取器无法区分教师内部执行的究竟是 $\mathsf{M}_{\mathrm{adm}}$、$\mathsf{M}_{\mathrm{ucut}}$ 还是 $\mathsf{M}_{\mathrm{reb}}$！一旦把 $\mathsf{M}_{\mathrm{ucut}}$（仅阻断规则 $r_1$）误拟合为 $\mathsf{M}_{\mathrm{reb}}$（否定整个结论 $C$），在存在第二独立请求权基础 $r_2 \Rightarrow C$ 的未见同域案件上就会**100% 误杀合法诉请**！

### 3.2 候选数学：三机制二探针完备行为指纹辨识定理

#### 定理 R9-3（三类反证机制的可观测行为指纹正交分离定理）

设原正面规则 $r_1 : P_1 \Rightarrow C$ 在基准案件 $x_0$（满足 $P_1(x_0)=1$，无其他活跃规则）上使教师与内核输出正面结论 $C$（记可观测决策三元组为 $\mathcal{O}(x) \in \{\mathsf{Formal}(C),\ \mathsf{Formal}(\neg C),\ \mathsf{Formal}(\varnothing/\mathsf{Reject}),\ \mathsf{Conflict},\ \mathsf{ReviewOnly}\}$）。当注入对手新材料 $e$ 后，在单路径案件 $x_0 \oplus e$ 上观测到正面结论 $C$ 不再成立。

若系统可构造**至多两条域内合成探针**（均满足 $\chi_{\mathrm{dom}} = 1$）：
- **探针 1（基准翻转态）** $x^{(1)} := x_0 \oplus e$：直接观测返回的状态类别（区分 `ReviewOnly` / `Conflict` / `FormalReject`）；
- **探针 2（并行独立请求权注入探针）** $x^{(2)} := x_0 \oplus e \oplus P_2$：在保持 $P_1$ 与 $e$ 不变的同时，置入签名规则包内**另一条导出同一正面结论 $C$、且与 $r_1$ 无共享特异前提、位阶不高于 $e$ 的独立构成规则** $r_2 : P_2 \Rightarrow C$（例如合同违约请求权与侵权/不当得利或保证人独立清偿承诺，或代理无权但本人事后追认 `C-B1-法人`）；

则在三类候选机制 $\{\mathsf{M}_{\mathrm{adm}}(P_1),\ \mathsf{M}_{\mathrm{ucut}}(e \rightharpoonup r_1),\ \mathsf{M}_{\mathrm{reb}}(e \Rightarrow \neg C \text{ with } r_e \succ r_1, r_2)\}$ 之间，二探针观测向量 $\bigl(\mathcal{O}(x^{(1)}),\ \mathcal{O}(x^{(2)})\bigr)$ 构成**一一双射（100% 完备可辨识）**：

| 真实底层机制 | 探针 1：$\mathcal{O}(x_0 \oplus e)$ | 探针 2：$\mathcal{O}(x_0 \oplus e \oplus P_2)$ | 唯一结构签名解释 |
|---|---|---|---|
| $\mathsf{M}_{\mathrm{adm}}(P_1)$（仅使事实 $P_1$ 变为争议待审 `DISPUTED`） | $\mathsf{ReviewOnly}$ | $\mathsf{ReviewOnly}$（若 $P_1$ 仍入请求）或删 $P_1$ 留 $P_2$ 的子探针 $x^{(2')}=e \oplus P_2$ 得 $\mathsf{Formal}(C)$ | 触发事实准入层 `facts.review=True`（`application.py` 第 `3147` 行），无正式击败图 |
| $\mathsf{M}_{\mathrm{ucut}}(e \rightharpoonup r_1)$（仅阻断规则 $r_1$ 的适用性） | $\mathsf{Formal}(\varnothing / \mathsf{Out}(r_1))$ | **$\mathsf{Formal}(C)$**（$r_1$ 仍 `OUT`，但独立规则 $r_2$ 不受 `undercut` 影响而保持 `IN`！） | 局部规则级阻断，并行请求权基础 $r_2$ 存活 |
| $\mathsf{M}_{\mathrm{reb}}(e \Rightarrow \neg C,\ r_e \succ r_1, r_2)$（结论级抗辩优先击败 $C$） | $\mathsf{Formal}(\neg C)$ | **$\mathsf{Formal}(\neg C)$**（或当 $r_e \not\succ r_2$ 时为 $\mathsf{Conflict}$，绝非无冲突 $\mathsf{Formal}(C)$！） | 结论级反驳同时攻击一切以 $C$ 为头部的论据 $\{r_1, r_2\}$ |

**证明**：  
直接由 `ApplicationV4` 的严格语义给出：
1. 在 $\mathsf{M}_{\mathrm{adm}}(P_1)$ 下，$P_1$ 对应 `FactAttestationV4.dispute_state = "DISPUTED"`，`_facts` 捕获 `FACT_NOT_FORMAL` 并置 `facts.review = True`（第 `877` 行），`_evaluate` 在进入 Horn/AAF 之前（第 `3147–3180` 行）直接输出 `DecisionStatusV4.REVIEW_ONLY_RESULT`（而在剥离 $P_1$ 仅含 $e \oplus P_2$ 的对照探针上，$P_2$ 正式准入且 $e$ 无规则攻击 $r_2$，输出 $\mathsf{Formal}(C)$）。  
2. 在 $\mathsf{M}_{\mathrm{ucut}}(e \rightharpoonup r_1)$ 下，$P_1, P_2, e$ 均为正式准入事实（`facts.review = False`）。在 $x^{(1)}$ 上，论据图含 $A_{r_1}$ 与阻断者 $A_e$，有效攻击仅 $(A_e, A_{r_1}, \mathsf{undercut})$，$A_{r_1}$ 标签为 `OUT`，故 $C$ 不被接受。在 $x^{(2)}$ 上，新增独立论据 $A_{r_2}$（结论同为 $C$），由于 `undercut` 的目标绑定在规则实例 $A_{r_1}$ 而非结论命题 $C$，$(A_e, A_{r_2})$ **不是**有效攻击边！因此 $A_{r_2}$ 无入边，Grounded/Preferred 标签恒为 `IN`，系统唯一输出 $\mathsf{Formal}(C)$。  
3. 在 $\mathsf{M}_{\mathrm{reb}}(e \Rightarrow \neg C)$ 下，$A_e$ 的结论为 $\neg C$，对**每一个**结论为 $C$ 的论据（包括 $A_{r_1}$ 与新增的 $A_{r_2}$）均生成 `rebut` 攻击边。当 $r_e \succ r_1, r_2$ 时，反向攻击 $(A_{r_2}, A_e)$ 被 `_v5_verify_priority_mapping`（第 `425` 行：`(attack.target, attack.attacker) in closure`）滤除，$(A_e, A_{r_2})$ 存活，故 $A_{r_1}, A_{r_2}$ 双双为 `OUT`，$A_e$ 为 `IN`，输出 $\mathsf{Formal}(\neg C)$；即便 $r_e$ 与 $r_2$ 无严格优位，双向对称 `rebut` 存活使状态落入 `disputed`（输出 `CONFLICT_CERTIFICATE`），与 $\mathsf{M}_{\mathrm{ucut}}$ 的无冲突 $\mathsf{Formal}(C)$ 严格互不相交！故表中三行观测向量两两不同，构成完备双射。 $\blacksquare$

### 3.3 最小独立反例（R9-C3：单探针混淆 Undercut 与 Rebut 导致未见多请求权案件误判）

- **合成反例设置**：设正面结论 $C =$“被告应承担清偿责任”。规则 $r_1$ 为“代理人代签和解协议 $\Rightarrow C$”；规则 $r_2$ 为“被告本人事后向原告出具书面追认函 $\Rightarrow C$”。对手抗辩材料 $e$ 为“授权委托书系一般代理，无代为和解的特别授权”（对应中国法错法地图 `C-B1-代理` / `C-B1-法人`）。
- **单探针盲区**：在仅含 $r_1$ 的训练样本 $x_0 \oplus e$（无本人追认）上，$\mathsf{M}_{\mathrm{ucut}}(e \rightharpoonup r_1)$ 与 $\mathsf{M}_{\mathrm{reb}}(e \Rightarrow \neg C)$ 均输出“不支持 $C$”。若仅凭单探针将 $e$ 误编译为结论级击败规则 $e \Rightarrow \neg C$（且赋予高优先级），则在**未见同域案件** $x_{\mathrm{unseen}} = x_0 \oplus e \oplus P_2$（代理人确无特别授权，但**被告本人事后已书面追认**！）上，错误编译的系统会用 $e \Rightarrow \neg C$ 一并击败本人追认规则 $r_2$，做出**违背《民法典》追认效力的 100% 实质错判**！而执行定理 `R9-3` 的探针 2（注入 $P_2$），教师立即返回 $\mathsf{Formal}(C)$，一行锁定 $e$ 为针对 $r_1$ 的局部 `undercut`。

### 3.4 验证验收与 A 线接口
- **可否证验收指标（FAC-R9.3）**：在包含 `C-B1-代理/追认`、`B4-019/022 时效中断 vs 除斥期间`、`C-B2-四态 证据待查` 三族合成翻转对的辨识基准上，单探针机制混淆率 $> 33\%$，而定理 `R9-3` 二探针辨识器对 $\{\mathsf{M}_{\mathrm{adm}}, \mathsf{M}_{\mathrm{ucut}}, \mathsf{M}_{\mathrm{reb}}\}$ 的分类准确率 $= 100\%$，未见双请求权组合案件上的越权误杀率 $= 0\%$。
- **对接 JC 与 A 线接口**：辨识结果直接生成 `juris-calculus` 标准契约（`FactAttestationV4.dispute_state`、`AttackV4(attack_type="undercut")` 或 `AttackV4(attack_type="rebut") + PriorityEdgeV4`），零新造底层数据结构；A 线可在 `CounterproofIdent21.lean` 中对三值标签转换矩阵做穷举机证。
