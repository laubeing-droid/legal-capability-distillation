# 候选数学原件 R12（公开脱敏版）：多层级强行法“截断—重定性守恒”复合算子、前置管辖/防拆单门禁与逐笔时点先息后本冲抵半群定理

> **状态与公开合规声明**：**【公开脱敏候选数学原件｜G 线单人推导，全合成数值（零私有案号/例数、零本地路径、零账号状态），未编写 `.lean`、未运行 CI（`CI_NOT_RUN` / `NOT_FORMALIZED_IN_LEAN`），可直接放入公开候选仓供 A 线独立审计与机证】**
> - **固定基线核对锚点**：
>   1. `laubeing-droid/juris-calculus` @ `df3fa396df9fb5acd1cb1d037fa745df496544aa`：`compiler_core/application.py`（`_select_rules` 扁平单域配置第 `922–989` 行、精确表达式求值 `evaluate_expression_v5` 第 `1610–1646` 行）、`compiler_core/conflict_of_laws.py`（旧信号计数启发式，非正式裁判器）、`compiler_core/domain_composition.py`。
>   2. `laubeing-droid/legal-math-theory-foundations` @ `13122648796be3bdfd8a61f1c8dc534f5538aa2a`：`error-maps/cn/{01_覆盖账.md,03_工程控制表.md,04_两轮合并账.md}`（定金超 $20\%$ 部分效力转换 `B5-022 / C-B5-定金`、预扣砍头息本金重设 `B5-015 / C-B5-砍头息`、借贷 $4\times\mathrm{LPR}$ 超额截断 `B5-017`、经济补偿高工资分支局部封顶 `B5-039`、法律另定更长期限下限保留 `B4-035`、逐笔费用—利息—本金冲抵 `B5-019 / C-B5-冲抵顺序`、迟延履行一般利息与日万分之 $1.75$ 加倍部分分算 `B5-052 / C-B5-迟延履行`、专属管辖/仲裁前置 `C-B3-前置/仲裁协议/管辖`），以及隔离结构启发 `error-maps/us/03_工程控制表.md`（`C-B7-preemption` 上位法优先 vs 保护性保留下限 savings clause）与 `error-maps/hk/03_工程控制表.md`（`E1` 同源合同防拆单聚合与自愿弃超锁顶）。
> - **唯一目的与去重声明**：以**中国法同一主权法域内的上位强行法/特别规定/地方标准/当事人约定四层复合计算与多期动态债务冲抵**为唯一落点；外域“联邦/州优位 vs 保护下限”与“审裁处防拆单聚合”仅作隔离代数结构启发，绝不迁入任何外域实体规则，与 `R1–R11` 及 A 线已证 `1,312` 项声明完全零重叠。

---

## 1. 缺口 GAP-R12.1：强行法部分无效“截断—余量重定性守恒”算子与上位封顶/保护下限/专属前置三态复合格

### 1.1 现有证据（既有内核已支持能力 vs 精确断点）

1. **既有内核已支持**：
   - `juris-calculus@df3fa396` 已支持基于布尔论辩图的整条规则击败（`IN / OUT / UNDEC`）以及同分支精确有理数/整数算术 `ExactExpressionV5`（`application.py` 第 `1620` 行）。
2. **精确断点（为何布尔规则击败 + 简单 `min` 截断无法接替大模型在复合规范题上的正确输出）**：
   - **断点 A（布尔整条击败与朴素截断双双违背“部分有效 + 余量重定性守恒”）**：在中国法民商事实务中，当当事人约定数额 $v_{\mathrm{act}}$ 超过强行法上限 $U_{\mathrm{cap}}$ 时，法律效果往往既不是“整条约定归零（布尔 `OUT`）”，也不是“把超额部分直接凭空抹除（单纯 `min(v_act, U_cap)`）”，而是**将原单一法律关系分裂为“上限内原定性有效部分”与“超限余量自动重定性（Re-Typing）为普通返还/抵扣项”**！  
     最典型的核实法条锚点是定金规则（`cn/03_工程控制表.md` `C-B5-定金`、`B5-022`）：定金约定额 $D$ 不得超过主合同标的额 $M$ 的 $20\%$，**超过部分不产生定金双倍罚则效力，但作为已实际交付的预付款/不当得利本金仍须按 $1\times$ 原数返还或抵作价款**！若仅做简单上限截断 $\min(D, 0.2M)$ 而不做余量重定性守恒分裂，就会把原告多交的真实本金直接赖掉！同理，预扣“砍头息” $I_{\mathrm{pre}}$（`C-B5-砍头息`、`B5-015`）不是简单删掉利息项，而是将后续一切计息与 $4\times\mathrm{LPR}$ 封顶的**真实本金基数重设为 $P_0 = P_{\mathrm{face}} - I_{\mathrm{pre}}$**！
   - **断点 B（上位强行封顶 vs 保护性保留下限 vs 条件分支局部封顶的三态混淆）**：在多层级规范交互中（结构上平行于美国法 `C-B7-preemption` 的强制优位 vs savings clause 保护下限），中国法内部同时存在三种截然不同的复合代数律：(i) **强行上限覆盖** $\min(v_{\mathrm{sub}}, U_{\mathrm{mand}})$（如借贷利率上限）；(ii) **保护性下限保留** $\max(v_{\mathrm{base}}, v_{\mathrm{special}})$（如 `B4-035` 行政复议申请期一般 $60$ 日，“法律规定的申请期限超过六十日的除外” $\implies$ 仅允许特别法向上延长，不允许向下缩短！）；(iii) **子分支门控封顶**（如 `B5-039` 经济补偿“三倍社平工资及 12 年封顶”**仅在劳动者月工资高于三倍社平的高工资子分支激活**，对普通工资长工龄劳动者**严禁**套用 12 年上限！）。大模型在长文本推理中高频把这三类算子张冠李戴（例如对月薪低于三倍社平的 18 年工龄员工错误截断为 12 个月）。
   - **断点 C（同源合同拆单规避管辖/门槛与专属前置覆盖）**：对照 `cn/03`（`C-B3-管辖` 专属管辖覆盖协议管辖、`C-B3-前置` 仲裁/复议前置）及 `hk/03 E1` 隔离结构启发（同 `source_id/contract_id` 拆单检测），单笔请求孤立喂给规则引擎会漏检“同一基础合同拆成多笔规避级别/专属程序”。

### 1.2 候选数学：截断—重定性质量守恒分解算子与多层级规范三态门控格定理

#### 构造 1：带余量重定性的质量守恒分裂算子（`TruncateAndRetype`）
设当事人实际给付或约定非负整数金额为 $v \in \mathbb{Z}_{\ge 0}$（原主张法律类型标签为 $\tau_{\mathrm{prim}}$，对应法定乘数或权益算子 $\rho_{\mathrm{prim}} : \mathbb{Z}_{\ge 0} \to \mathbb{Z}$），强行法对类型 $\tau_{\mathrm{prim}}$ 规定的法定有效上限函数为 $U(z) \in \mathbb{Z}_{\ge 0}$，超限部分的法定承接类型标签为 $\tau_{\mathrm{res}}$（对应返还/冲抵算子 $\rho_{\mathrm{res}} : \mathbb{Z}_{\ge 0} \to \mathbb{Z}$，满足本金非灭失性 $\rho_{\mathrm{res}}(\Delta) = \Delta$ 或抵充主债）。定义**守恒分裂映射** $\mathsf{Split}_{U}^{(\tau_{\mathrm{prim}} \to \tau_{\mathrm{res}})} : \mathbb{Z}_{\ge 0} \to \mathbb{Z}_{\ge 0}^2$：
$$\bigl(v_{\mathrm{prim}},\ v_{\mathrm{res}}\bigr) := \Bigl(\min\bigl(v,\ U(z)\bigr),\quad v - \min\bigl(v,\ U(z)\bigr)\Bigr),$$
总规范给付效果定义为双通道合成：
$$\Phi_{\mathrm{TR}}(v, z) := \rho_{\mathrm{prim}}\bigl(v_{\mathrm{prim}}\bigr) + \rho_{\mathrm{res}}\bigl(v_{\mathrm{res}}\bigr).$$

#### 构造 2：四层规范交互的条件门控格算子（`GatedHierarchyCombine`）
对基准值 $v_0$、下位/特别/约定值 $v_1$、法定界值 $B(z)$ 与分支激活谓词 $g(z) \in \{0, 1\}$，严格区分三类闭式原语：
1. **门控上限算子**：$\mathsf{GatedCap}(v_1, B(z), g(z)) := \begin{cases} \min(v_1, B(z)), & g(z) = 1,\\ v_1, & g(z) = 0;\end{cases}$
2. **保护性保留下限算子（Savings-Floor）**：$\mathsf{SavingsFloor}(v_0, v_1, g_{\mathrm{law}}(z)) := \begin{cases} \max(v_0, v_1), & g_{\mathrm{law}}(z) = 1\text{（特别法有效授权位阶达标）},\\ v_0, & g_{\mathrm{law}}(z) = 0;\end{cases}$
3. **前置与管辖优位覆盖链（同源聚合后求值）**：先把同一基础法律关系键 `contract_root_id` 下的并发/拆分诉请聚合为总标的 $M_{\mathrm{agg}} = \sum_{i \in \mathrm{Group}(\mathrm{root})} M_i$，再按严格全序字典序求值：
   $$\mathsf{PreGate}_{\mathrm{mand}} \;\succ\; \mathsf{ExclusiveForum} \;\succ\; \mathsf{ValidArbitrationClause} \;\succ\; \mathsf{ValidAgreedForum}(M_{\mathrm{agg}}) \;\succ\; \mathsf{StatutoryDefaultForum}(M_{\mathrm{agg}}).$$

---

#### 定理 R12-1（截断—重定性本金守恒定理与三态规范算子从三条教师探针唯一辨识定理）

**定理陈述**：
1. **（严格本金质量守恒与防双向错判性质）** 对一切 $v \in \mathbb{Z}_{\ge 0}$ 与上限 $U(z) \in \mathbb{Z}_{\ge 0}$，分裂算子 $\mathsf{Split}_{U}$ 恒满足精确本金守恒律 $v_{\mathrm{prim}} + v_{\mathrm{res}} = v$ 且 $0 \le v_{\mathrm{prim}} \le U(z),\ v_{\mathrm{res}} \ge 0$。当 $\rho_{\mathrm{prim}}(u) = k u\ (k \ge 2)$（如收受定金方根本违约双倍返还 $k=2$）、$\rho_{\mathrm{res}}(\Delta) = \Delta$（已付超额部分单倍返还）且 $v > U(z)$ 时，真实法律应付额 $\Phi_{\mathrm{TR}}(v, z) = k U(z) + (v - U(z)) = v + (k - 1)U(z)$ 严格夹在“无视上限（$kv$）”与“单纯截断丢弃余量（$k U(z)$，当 $v > k U(z)$ 时甚至低于原告实付本金 $v$！）”之间：
   $$k\, U(z) \;<\; \Phi_{\mathrm{TR}}(v, z) \;<\; k\, v \qquad (\forall v > U(z)).$$
2. **（四类候选规范复合模式的三探针完备可辨识定理）** 设在已知上限常数 $U > 0$ 与线性乘数 $k \ge 2$ 下，需从可观测教师输入输出中唯一辨识未知规范复合机制属于以下四类中的哪一类：
   - $\mathcal{M}_1$（无封顶直乘）：$f_1(v, g) = k v$；
   - $\mathcal{M}_2$（无重定性单纯截断）：$f_2(v, g) = k \min(v, U)$；
   - $\mathcal{M}_3$（无条件截断—重定性守恒）：$f_3(v, g) = k \min(v, U) + \max(0, v - U)$；
   - $\mathcal{M}_4$（条件门控截断—重定性，仅在分支 $g = 1$ 封顶，如 `B5-039` 高工资分支）：$f_4(v, g) = \mathbf{1}[g=1]\bigl(k\min(v,U)+\max(0,v-U)\bigr) + \mathbf{1}[g=0]\, k v$（或对 $k=1$ 补偿年限直接取 $g=1 \mapsto \min(v, U),\ g=0 \mapsto v$）。  
   则仅需**两条域内超限探针** $(v^\circ, g=1)$ 与 $(v^\circ, g=0)$（其中任取一个严格超限整数 $v^\circ = U + \Delta$，$\Delta \ge 1$），观测向量 $\bigl(f(U+\Delta, 1),\ f(U+\Delta, 0)\bigr)$ 在 $\{\mathcal{M}_1, \mathcal{M}_2, \mathcal{M}_3, \mathcal{M}_4\}$ 上**两两互不相同**（分别为 $(kU+k\Delta, kU+k\Delta)$、$(kU, kU)$、$(kU+\Delta, kU+\Delta)$、$(kU+\Delta, kU+k\Delta)$），**$O(1)$ 步 $100\%$ 唯一锁定真算子**！

**证明**：  
(1) $v_{\mathrm{prim}} + v_{\mathrm{res}} = \min(v, U) + (v - \min(v, U)) = v$ 恒成立。当 $v > U$ 且 $k \ge 2$ 时，$v - U > 0 \implies kU < kU + (v - U) = \Phi_{\mathrm{TR}}(v, z)$，且 $(k-1)(v - U) > 0 \implies kU + (v - U) < kU + k(v - U) = kv$。  
(2) 因 $\Delta \ge 1$ 且 $k \ge 2$，三个数值 $kU < kU + \Delta < kU + k\Delta$ 严格递增两两不等，故四个二元组两两不同，构成集合 $\{\mathcal{M}_1,\mathcal{M}_2,\mathcal{M}_3,\mathcal{M}_4\}$ 到 $\mathbb{Z}^2$ 的单射。对 $k=1$ 的纯封顶场景（区分无封顶 $v$、全局封顶 $\min(v,U)$、门控封顶 $\mathsf{GatedCap}(v, U, g)$），同一对探针输出 $(U+\Delta, U+\Delta)$、$(U, U)$、$(U, U+\Delta)$ 亦两两不同。 $\blacksquare$

### 1.3 最小独立反例（R12-C1：实付定金超 $20\%$ 时单纯截断算子吞没原告本金 & 低工资长工龄误套 12 年上限）

- **反例 A（定金超限吞本金）**：主合同总额 $M = 100$（法定定金上限 $U = 20$），买方实际转款标注定金 $v = 35$，卖方根本违约拒不交货。
  - 无视上限大模型输出双倍 $2 \times 35 = \mathbf{70}$（违法超限）；
  - 朴素截断代码 `2 * min(35, 20)` 输出 $\mathbf{40}$（买方实付 $35$，卖方违约总共才退 $40$，相当于多交的 $15$ 本金被白白吞没，若买方实付 $45$ 甚至倒亏 $5$！）；
  - 定理 `R12-1` `TruncateAndRetype` 输出 $(v_{\mathrm{prim}}=20, v_{\mathrm{res}}=15) \implies 2\times 20 + 1\times 15 = \mathbf{55}$，精确符合现行法与本金守恒！
- **反例 B（`B5-039` 门控封顶误套普通职工）**：职工工龄 $v = 16$ 年，月薪 $8$ 单位，当地社平工资三倍线为 $30$ 单位（高工资门控谓词 $g = \mathbf{1}[8 > 30] = 0$）。大模型见“工龄 $> 12$ 年”即套 12 个月封顶错算为 $8 \times 12 = \mathbf{96}$；而 $\mathsf{GatedCap}(16, 12, g=0) = 16$ 精确给出 $8 \times 16 = \mathbf{128}$！

### 1.4 验证验收与 A 线接口
- **可否证验收指标（FAC-R12.1）**：在 `B5-022 定金超限`、`B5-015 砍头息重设本金`、`B5-039 高低工资双分支`、`B4-035 特别法更长期限保留`、`E1/C-B3 同合同拆单管辖` 五组合成测试集上，本金灭失率 $= 0\%$、低工资误封顶率 $= 0\%$、拆单漏检率 $= 0\%$。
- **对接 JC 与 A 线接口**：直接编译为 `ExactExpressionV5` 的标准宏节点与 `ApplicationV4` 入案前同源合同聚合器；A 线可在 `TruncateRetypeHierarchy21.lean` 中机证定理 `R12-1` 的质量守恒律与双探针单射性。

---

## 2. 缺口 GAP-R12.2：多期部分清偿的“费用—利息—本金”时点冲抵半群与迟延履行双轨分离定理

### 2.1 现有证据（既有内核已支持能力 vs 精确断点）

1. **既有内核已支持**：
   - `juris-calculus@df3fa396` 已提供无浮点漂移的精确有理数/整数运算内核 `ExactExpressionV5`（含 `rounding_required` 显式开放义务标记，`application.py` 第 `1627–1635` 行）。
2. **精确断点**：
   - 对照 `error-maps/cn/01_覆盖账.md`、`03_工程控制表.md`、`04_两轮合并账.md`：
     * **`C-B5-冲抵顺序` / `B5-019`**：债务人分多笔在不同时点 $t_1 < t_2 < \dots < t_m$ 部分还款 $a_1, \dots, a_m$ 时，无特别约定下依法按 **(1) 实现债权的费用 $F$ $\to$ (2) 截至该还款日已发生的一般利息 $I$ $\to$ (3) 主债务本金 $P$** 的顺序逐笔即时冲抵，且**下一段 $[t_r, t_{r+1})$ 的利息只能以冲抵后剩余的新本金 $P_r$ 为基数计息**！
     * **`C-B5-迟延履行` / `B5-052`**：执行阶段“加倍部分债务利息 $=$（生效文书确定的除一般债务利息外的金钱债务本金余额）$\times$ 日万分之 $1.75$ $\times$ 迟延天数”，必须与一般债务利息**严格双轨分算**（一般利息决不能滚入万分之 $1.75$ 的计息基数；生效文书未确定给付迟延期间一般利息的，一般利息严格置 $0$，禁止大模型自行补算！）。
   - **大模型与朴素公式的高频实质错判**：大模型极常采用**“期末总算总减”错误捷径**——用初始本金 $P_0$ 一口气算完整个期间 $[t_0, t_m]$ 的总利息，最后一次性减去还款总和 $\sum_{r=1}^m a_r$！这导致已经归还的本金在后续时间段被继续重复计息！

### 2.2 候选数学：非交换分段仿射债务冲抵状态转移半群与期末总减严格高估偏差定理

#### 形式化定义：四维债务状态向量与时点事件算子
将任意时点 $t$ 的精确债务账面状态定义为非负有理数（或最小币值缩放整数）四元组：
$$s = (P,\ I_{\mathrm{gen}},\ I_{\mathrm{dbl}},\ F) \in \mathbb{Q}_{\ge 0}^4,$$
其中 $P$ 为未清偿本金余额，$I_{\mathrm{gen}}$ 为已发生未清偿一般债务利息（仅当生效依据/合同显式确立标志 $\chi_{\mathrm{gen}} \in \{0, 1\}$ 为 $1$ 时计提），$I_{\mathrm{dbl}}$ 为已发生未清偿迟延履行加倍部分利息（仅在履行期届满日 $t_{\mathrm{due\_exec}}$ 之后按法定日利率 $\lambda_{\mathrm{dbl}} = \frac{175}{1,000,000}$ 仅对本金类基数 $P$ 计提，**绝不以 $I_{\mathrm{gen}}$ 为基数**），$F$ 为已确认未清偿实现债权费用。

定义两类基本状态转移算子：
1. **期间计提演化算子** $\mathcal{A}_{\Delta t}(P, I_{\mathrm{gen}}, I_{\mathrm{dbl}}, F)$（经过非负天数 $\Delta t_{\mathrm{gen}}, \Delta t_{\mathrm{dbl}} \ge 0$，一般日利率为 $\lambda_{\mathrm{gen}}$）：
   $$\mathcal{A}_{\Delta t}(P, I_{\mathrm{gen}}, I_{\mathrm{dbl}}, F) := \Bigl(P,\quad I_{\mathrm{gen}} + \chi_{\mathrm{gen}}\, \lambda_{\mathrm{gen}} \Delta t_{\mathrm{gen}}\, P,\quad I_{\mathrm{dbl}} + \lambda_{\mathrm{dbl}} \Delta t_{\mathrm{dbl}}\, P,\quad F\Bigr).$$
2. **定序瀑布冲抵算子** $\mathcal{W}_\pi(a)(s)$（在给付金额 $a \ge 0$ 与法定/约定冲抵全序排列 $\pi = (\pi_1, \pi_2, \pi_3, \pi_4)$ 下，默认法定序 $\pi_{\mathrm{law}} = (F,\ I_{\mathrm{gen}},\ I_{\mathrm{dbl}},\ P)$ 或在执行前三元态 $(F, I_{\mathrm{gen}}, P)$）：
   令初始剩余给付额 $r_0 := a$；对 $k = 1, 2, 3, 4$ 依次执行：
   $$s'_{\pi_k} := s_{\pi_k} - \min\bigl(s_{\pi_k},\ r_{k-1}\bigr), \qquad r_k := r_{k-1} - \min\bigl(s_{\pi_k},\ r_{k-1}\bigr),$$
   若终态仍有超付余量 $r_4 > 0$，精确转入超付返还残差槽 $U_{\mathrm{over}} := U_{\mathrm{over}} + r_4$（与 `jc-business-root/1` 守恒律完全闭环！）。

对按时间排序的事件序列 $t_0 \le t_1 \le \dots \le t_m \le t_{\mathrm{end}}$（在 $t_r$ 发生给付 $a_r$ 与新增确认费用 $f_r$），精确总演化定义为左复合链：
$$s_{\mathrm{end}} := \mathcal{A}_{t_{\mathrm{end}} - t_m} \circ \mathcal{W}_\pi(a_m) \circ \mathcal{F}_{+f_m} \circ \mathcal{A}_{t_m - t_{m-1}} \circ \dots \circ \mathcal{W}_\pi(a_1) \circ \mathcal{F}_{+f_1} \circ \mathcal{A}_{t_1 - t_0}(s_0).$$

---

#### 定理 R12-2（冲抵与计提算子非交换性、“期末总减”严格多算债务偏差公式与冲抵序二探针辨识定理）

**定理陈述**：
1. **（逐笔单步会计守恒不变量）** 在任意给付序列 $\{a_r\}_{r=1}^m$ 下，每步瀑布冲抵算子 $\mathcal{W}_\pi(a_r)$ 严格保持总账守恒：
   $$\bigl(\|s\|_1 - \| \mathcal{W}_\pi(a_r)(s) \|_1\bigr) + \Delta U_{\mathrm{over}, r} = a_r,$$
   且迟延履行加倍部分 $I_{\mathrm{dbl}}$ 对一般利息 $I_{\mathrm{gen}}$ 的偏导数恒等于 **$0$**（彻底杜绝一般利息滚入万分之 $1.75$ 基数的复利错法 `C-B5-迟延履行`）。
2. **（“期末一次性总减”相对法定逐笔冲抵的精确高估偏差闭式）**  
   考虑最常见三元执行前债务 $(P_0, I_0=0, F_0=0)$，有效日利率 $\lambda > 0$，在中间时点 $t_1 \in (t_0, t_{\mathrm{end}})$（记 $\Delta t_1 = t_1 - t_0 > 0,\ \Delta t_2 = t_{\mathrm{end}} - t_1 > 0$）发生一笔部分还款 $a_1$（且总未超付）。记大模型常用的“期末总计息后总减”残余欠款总额为
   $$D_{\mathrm{naive}} := P_0 + \lambda (\Delta t_1 + \Delta t_2) P_0 - a_1,$$
   记法定“先息后本即时冲抵”精确残余欠款总额为 $D_{\mathrm{exact}} := \|\mathcal{A}_{\Delta t_2}(\mathcal{W}_{(F,I,P)}(a_1)(\mathcal{A}_{\Delta t_1}(P_0, 0, 0)))\|_1$。则二者之差满足**精确非负闭式恒等式**：
   $$D_{\mathrm{naive}} - D_{\mathrm{exact}} = \lambda\, \Delta t_2 \cdot \max\bigl(0,\ a_1 - \lambda \Delta t_1 P_0\bigr) \ge 0!$$
   特别地，**当且仅当**该笔中途还款超过了截至 $t_1$ 已产生的利息（$a_1 > \lambda \Delta t_1 P_0$，即实际冲减了正数本金 $\Delta P_1 = a_1 - \lambda \Delta t_1 P_0 > 0$）时，“期末总减”**严格多收债务人 $\lambda \Delta t_2 (a_1 - \lambda \Delta t_1 P_0) > 0$ 的非法虚增利息**！
3. **（约定/法定冲抵顺序排列 $\pi \in \{ (F,I,P),\ (P,I,F) \}$ 的单探针可辨识性）**  
   在给定一笔满足 $0 < a_1 < \lambda \Delta t_1 P_0 + P_0$ 且 $\Delta t_2 > 0$ 的单次中途还款合成轨迹上，“先息后本” $\pi_{I \to P}$ 与“先本后息（当事人特别约定）” $\pi_{P \to I}$ 在期末 $t_{\mathrm{end}}$ 产出的总欠款严格相差
   $$D_{\pi_{I \to P}} - D_{\pi_{P \to I}} = \lambda \Delta t_2 \Bigl(\min(P_0, a_1) - \max\bigl(0, a_1 - \lambda \Delta t_1 P_0\bigr)\Bigr) > 0,$$
   故仅凭 **1 条中途部分还款可观测输出**即可 $100\%$ 区分教师采用的是法定先息后本还是约定先本后息！

**证明**：  
(1) 由 $\sum_{k=1}^4 \min(s_{\pi_k}, r_{k-1}) = \sum_{k=1}^4 (r_{k-1} - r_k) = r_0 - r_4 = a_r - \Delta U_{\mathrm{over}, r}$ 立得守恒式；由 $\mathcal{A}_{\Delta t}$ 第 3 分量增量 $\lambda_{\mathrm{dbl}}\Delta t_{\mathrm{dbl}} P$ 不含 $I_{\mathrm{gen}}$ 知其对 $I_{\mathrm{gen}}$ 偏导为 $0$。  
(2) 在 $t_1$ 计提后状态为 $(P_0,\ \lambda \Delta t_1 P_0,\ 0)$。经先息后本冲抵 $a_1$：
- 若 $a_1 \le \lambda \Delta t_1 P_0$：利息余 $\lambda \Delta t_1 P_0 - a_1$，本金仍为 $P_0$；经 $\Delta t_2$ 后本息合计 $P_0 + (\lambda \Delta t_1 P_0 - a_1) + \lambda \Delta t_2 P_0 = D_{\mathrm{naive}}$，差值为 $0$；
- 若 $a_1 > \lambda \Delta t_1 P_0$（且 $a_1 \le P_0 + \lambda \Delta t_1 P_0$）：利息清零，新本金降至 $P_1 = P_0 - (a_1 - \lambda \Delta t_1 P_0)$；经 $\Delta t_2$ 后总欠款为
  $$D_{\mathrm{exact}} = P_1 + \lambda \Delta t_2 P_1 = P_0 + \lambda \Delta t_1 P_0 - a_1 + \lambda \Delta t_2 P_0 - \lambda \Delta t_2 (a_1 - \lambda \Delta t_1 P_0) = D_{\mathrm{naive}} - \lambda \Delta t_2 (a_1 - \lambda \Delta t_1 P_0).$$
合并两分支即得 $D_{\mathrm{naive}} - D_{\mathrm{exact}} = \lambda \Delta t_2 \max(0, a_1 - \lambda \Delta t_1 P_0)$。  
(3) 在先本后息 $\pi_{P \to I}$ 下（单利不计复利），$t_1$ 时优先冲减本金 $\Delta P' = \min(P_0, a_1)$，新本金为 $P'_1 = P_0 - \min(P_0, a_1)$，期末总欠款为 $D_{\pi_{P \to I}} = P_0 + \lambda \Delta t_1 P_0 - a_1 + \lambda \Delta t_2 \bigl(P_0 - \min(P_0, a_1)\bigr) = D_{\mathrm{naive}} - \lambda \Delta t_2 \min(P_0, a_1)$。与 (2) 相减：因 $\lambda \Delta t_1 P_0 > 0$ 且 $a_1 > 0$，当 $a_1 \le \lambda \Delta t_1 P_0$ 时 $\min(P_0, a_1) > 0 = \max(0, a_1 - \lambda \Delta t_1 P_0)$；当 $\lambda \Delta t_1 P_0 < a_1 < P_0 + \lambda \Delta t_1 P_0$ 时 $a_1 - \lambda \Delta t_1 P_0 < \min(P_0, a_1)$，故括号内恒严格大于 $0$，单探针差值恒非零！ $\blacksquare$

### 2.3 最小独立反例（R12-C2：中途还款 600 单位后“期末总减”虚增欠款与迟延加倍混算一般利息翻车）

- **合成反例设置**：本金 $P_0 = 1000$，日利率 $\lambda = 0.001$（千分之一/日），第 $100$ 日（$\Delta t_1 = 100$，此时已生息 $100$）债务人还款 $a_1 = 600$，求第 $200$ 日（$\Delta t_2 = 100$）剩余本息总额。
  - **大模型“期末总减”错解**：$1000 + 1000 \times 0.001 \times 200 - 600 = 1200 - 600 = \mathbf{600}$；
  - **法定逐笔先息后本真值**：第 $100$ 日 $600$ 先清偿已生息 $100$，余 $500$ 冲减本金至 $P_1 = 500$；后 $100$ 日仅以 $500$ 计息得 $50$，第 $200$ 日真实欠款为 $500 + 50 = \mathbf{550}$（与定理公式 $D_{\mathrm{naive}} - D_{\mathrm{exact}} = 0.001 \times 100 \times (600 - 100) = \mathbf{50}$ 分毫不差！）；
  - 若另有约定“先本后息”，则第 $100$ 日 $600$ 全冲本金至 $P'_1 = 400$（留未付息 $100$ 不滚利），后 $100$ 日生息 $40$，期末欠款 $400 + 100 + 40 = \mathbf{540}$。三个数字 $600 / 550 / 540$ 截然可分！

### 2.4 验证验收与 A 线接口
- **可否证验收指标（FAC-R12.2）**：在含砍头息预扣、$3\sim 10$ 笔跨月不规则部分还款、执行期届满后一般利息与万分之 $1.75$ 加倍利息双轨并行的复合账单基准上，有理数精确无舍入漂移通过率 $= 100\%$，期末总减虚增利息检出率 $= 100\%$，一般利息误滚入加倍基数发生率 $= 0\%$。
- **对接 JC 与 A 线接口**：直接编译为 `ExactExpressionV5` 的确定性有理数折叠算子 `ChronologicalOffsetWaterfallV1`（在最终交付分币值时才统一触发 `rounding_required` 单次法定舍入，避免逐段提前四舍五入累计误差 `C-B5-Decimal / C-B5-舍入`）；A 线可在 `OffsetWaterfallSemigroup21.lean` 中机证定理 `R12-2` 的守恒等式与非负偏差恒等式。
