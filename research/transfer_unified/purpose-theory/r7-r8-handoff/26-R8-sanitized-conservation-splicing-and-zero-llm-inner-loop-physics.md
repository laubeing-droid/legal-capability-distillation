# 候选数学原件 R8（公开脱敏严密版）：破除共形拒答三难的结构守恒抽取、多段局部微修复与全口径物理显存/算力/时延占优定理

> **状态与公开合规声明**：**【公开脱敏候选数学原件｜G 线单人推导，全合成数值（零私有案号/例数、零本地路径），未编写 `.lean`、未运行 CI（`CI_NOT_RUN` / `NOT_FORMALIZED_IN_LEAN`），可直接放入公开候选仓供 A 线独立审计与机证】**
> - **唯一目的对齐**：针对“不把共形覆盖冒充新能力或零误判、不把拒绝输出当任务完成、将多段可替代计算接起来、不把抽象成本当真实省算力”四项硬要求，对本地原稿 `R5/R6` 完成**全量公开脱敏**与**前置自我反审加固**（补齐异方差尺度上界 $\kappa$、同日双笔真实独立给付 vs 同流水号收据转述防误删反例、二次注意力计算量 $\mathcal{F}_{\mathrm{attn}}$ 与 KV-Cache 显存带宽 $b_{\mathrm{kv}}$ 全项精确入账，以及短输出任务不省耗的精确失效边界）。

---

## 1. 四指标硬分账与标量共形包装器的异方差三难不可能性定理

### 1.1 有解自主完成率与拒答率硬分账（禁止把 `Unknown` 计入成功）

设未见同域案件 $x \sim \mathcal{P}_X$ 的独立规范真值为 $y^\star(x) \in \mathcal{Y} \cup \{\mathsf{Unknown}\}$。在客观有解子集 $\mathcal{E}_{\mathrm{solv}} := \{x : y^\star(x) \in \mathcal{Y}\}$（$\Pr[\mathcal{E}_{\mathrm{solv}}] > 0$）与真缺件子集 $\mathcal{E}_{\mathrm{unk}} := \{x : y^\star(x) = \mathsf{Unknown}\}$ 上，任何自主受控系统 $\widehat{F} : \mathcal{X} \to \mathcal{Y} \cup \{\mathsf{Unknown}\}$ 必须同时报告四项不可互抵的指标：
1. **有解自主真实完成率**：$\mathrm{Comp}_{\mathrm{auto}}(\widehat{F}) := \Pr[\widehat{F}(x) = y^\star(x) \mid x \in \mathcal{E}_{\mathrm{solv}}]$；
2. **有解实质错判率**：$\mathrm{Err}_{\mathrm{solv}}(\widehat{F}) := \Pr[\widehat{F}(x) \in \mathcal{Y} \land \widehat{F}(x) \ne y^\star(x) \mid x \in \mathcal{E}_{\mathrm{solv}}]$；
3. **有解假拒答率**：$\mathrm{Refuse}_{\mathrm{false}}(\widehat{F}) := \Pr[\widehat{F}(x) = \mathsf{Unknown} \mid x \in \mathcal{E}_{\mathrm{solv}}]$（恒满足 $\mathrm{Comp}_{\mathrm{auto}} + \mathrm{Err}_{\mathrm{solv}} + \mathrm{Refuse}_{\mathrm{false}} = 1$）；
4. **真缺件妄断率**：$\mathrm{Err}_{\mathrm{fab}}(\widehat{F}) := \Pr[\widehat{F}(x) \in \mathcal{Y} \mid x \in \mathcal{E}_{\mathrm{unk}}]$。

### 1.2 定理 R8-1：含异方差尺度比 $\kappa$ 的标量共形区间 + 死区拒答三难不可能性定理

**定理 R8-1（标量共形死区包装器在离散同源重计分布上的三难不可能性定理）**  
设某全有解子任务（$\Pr[\mathcal{E}_{\mathrm{solv}}] = 1$）依赖净本金整数槽位 $z^\star(x) \in \mathbb{Z}_{>0}$，下游确定性算子为阈值判据 $\Phi(z) := \mathbf{1}[z \le \tau]$（合成参数：基准本金 $B_0 = 100$，阈值 $\tau = 200$，离散重计倍数 $m_{\mathrm{dup}} = 3$，满足 $B_0 < \tau < m_{\mathrm{dup}} B_0 = 300$，且离散跳变幅度 $\Delta_{\mathrm{dup}} := (m_{\mathrm{dup}} - 1) B_0 = 200 > \tau - B_0 = 100$）。设同域分布 $\mathcal{P}_X$ 由两类案件混合：
- **常规单据族 $\mathcal{X}_{\mathrm{std}}$（权重 $1 - p_{\mathrm{exc}}$，$0 < p_{\mathrm{exc}} < 1/2$）**：$z^\star(x) = 100$（真值 $\Phi(100) = 1$），裸标量小模型输出 $\hat{z}(x) = 100$，预测不确定度尺度为 $\sigma(x) = \sigma_{\mathrm{std}} > 0$（归一化残差 $R(x) = 0$）；
- **多单据同笔重计少数族 $\mathcal{X}_{\mathrm{exc}}$（权重 $p_{\mathrm{exc}}$，如合同、转账单与收据三处记载同一笔 $100$）**：真实净本金仍为 $z^\star(x) = 100$（真值 $\Phi(100) = 1$），但裸标量小模型误加三处数字输出 $\hat{z}(x) = 300$，且其不确定度尺度比满足有界不可分性 $\sigma(x) = \sigma_{\mathrm{exc}} \le \kappa \cdot \sigma_{\mathrm{std}}$，其中尺度区分比满足：
  $$1 \le \kappa < \frac{\Delta_{\mathrm{dup}}}{\tau - B_0} = \frac{200}{100} = 2 \qquad\text{（例如模型对错误加总同样高置信度给出 }\kappa = 1\text{）}.$$

对规模 $n_{\mathrm{cal}}$ 校准集上任意显著性水平 $\alpha \in \bigl[\frac{1}{n_{\mathrm{cal}}+1}, 1\bigr)$，记校准集抽中 $\mathcal{X}_{\mathrm{exc}}$ 的个数为 $M_{\mathrm{exc}}$，秩阈值为 $k_\alpha := n_{\mathrm{cal}} + 1 - \lceil (n_{\mathrm{cal}} + 1)(1 - \alpha) \rceil$。则在**一切**校准实现上，标量共形死区系统 $\widehat{F}_{\mathrm{conf},\alpha}$ 必陷入以下两类失败之一：
1. **（当 $M_{\mathrm{exc}} \le k_\alpha - 1$ 时：少数派分支 $100\%$ 实质越权错判）**  
   校准分位数 $\hat{q}_{1-\alpha} = 0 \implies \hat{\delta}(x) \equiv 0$，系统在 $\mathcal{X}_{\mathrm{exc}}$ 全域零死区报警并输出 $\Phi(300) = 0 \ne 1$，少数派条件实质错判率 $= \mathbf{100\%}$；
2. **（当 $M_{\mathrm{exc}} \ge k_\alpha$ 时：全分布 $100\%$ 拒答、自主完成率归零且回退总成本严格倒挂）**  
   校准分位数 $\hat{q}_{1-\alpha} = \Delta_{\mathrm{dup}} / \sigma_{\mathrm{exc}} = 200 / \sigma_{\mathrm{exc}}$。此时：
   - 对常规案件 $x \in \mathcal{X}_{\mathrm{std}}$：在线半径 $\hat{\delta}(x) = \lceil \frac{200}{\sigma_{\mathrm{exc}}} \sigma_{\mathrm{std}} \rceil \ge \lceil \frac{200}{\kappa} \rceil > 100 = \tau - B_0$，故 $B_0 + \hat{\delta}(x) \ge 201 > \tau$，区间 $[100 - \hat{\delta}, 100 + \hat{\delta}]$ 跨越阈值 $200$，**$100\%$ 常规案件被拒答为 $\mathsf{Unknown}$**；
   - 对少数派案件 $x \in \mathcal{X}_{\mathrm{exc}}$：在线半径 $\hat{\delta}(x) = \lceil \frac{200}{\sigma_{\mathrm{exc}}} \sigma_{\mathrm{exc}} \rceil = 200$，区间 $[300 - 200, 300 + 200] = [100, 500]$ 跨越阈值 $200$，**$100\%$ 少数派案件亦被拒答为 $\mathsf{Unknown}$**；
   - 从而 $\mathrm{Comp}_{\mathrm{auto}}(\widehat{F}_{\mathrm{conf},\alpha}) = \mathbf{0\%}$、$\mathrm{Refuse}_{\mathrm{false}}(\widehat{F}_{\mathrm{conf},\alpha}) = \mathbf{100\%}$，接整案回退（$C_{\mathrm{fb}} \ge C_{\mathrm{teacher}}$）后总成本 $C_{\mathrm{small}} + C_{\mathrm{fb}} > C_{\mathrm{teacher}}$ 严格倒挂！
3. **（即便假设完美异方差神谕 $\kappa \to \infty$ 的固有天花板）**  
   即便小模型拥有神谕级尺度 $\sigma_{\mathrm{exc}} \gg \sigma_{\mathrm{std}}$ 使常规案件不被连坐，标量共形死区包装器在 $\mathcal{X}_{\mathrm{exc}}$ 上至多只能输出 $\mathsf{Unknown}$（$\mathrm{Comp}_{\mathrm{auto}}|_{\mathcal{X}_{\mathrm{exc}}} = \mathbf{0\%}$），**绝对无法像结构守恒算子那样自主算出正确净额 $100$**！

**证明**：  
校准集残差仅取 $0$（共 $n_{\mathrm{cal}} - M_{\mathrm{exc}}$ 个）与 $200 / \sigma_{\mathrm{exc}}$（共 $M_{\mathrm{exc}}$ 个）。排序第 $r_{\mathrm{idx}} = n_{\mathrm{cal}} + 1 - k_\alpha$ 小元素在 $r_{\mathrm{idx}} \le n_{\mathrm{cal}} - M_{\mathrm{exc}} \iff M_{\mathrm{exc}} \le k_\alpha - 1$ 时精确为 $0$，在 $M_{\mathrm{exc}} \ge k_\alpha$ 时精确为 $200 / \sigma_{\mathrm{exc}}$。在后一情形下，由 $\sigma_{\mathrm{exc}} \le \kappa \sigma_{\mathrm{std}}$ 及 $\kappa < 2$ 得 $\frac{200}{\sigma_{\mathrm{exc}}} \sigma_{\mathrm{std}} \ge \frac{200}{\kappa} > 100$；因 $\hat{\delta}(x)$ 为不小于该严格大于 $100$ 实数的上取整整数，必有 $\hat{\delta}(x) \ge 101$，从而盒内同时含 $100$（$\Phi(100)=1$）与 $201$（$\Phi(201)=0$），按盒恒值门禁必输出 $\mathsf{Unknown}$。第 3 款直接由死区门禁仅能放行 $\Phi(\hat{z}(x)) = \Phi(300) = 0$（错判）或输出 $\mathsf{Unknown}$（拒答）二选一立得。 $\blacksquare$

---

## 2. 定理 R8-2：防误删真双付的凭证号—类别守恒去重算子与多段检查点微修复定理

### 2.1 前置自我反审加固：绝不能把“同日两笔真实独立付款”误当成重复转述删掉！

如果在事件去重时粗暴规定“同日同金额同主体的两行记录一律合并为 1 笔”，一旦当事人在同一天确实分两次各转了 $100$ 元（两张不同银行流水号凭证，真实净本金应为 $200$ 元），粗暴去重就会将其误砍成 $100$ 元！

**精确有出处事件去重与过桥净流算子 `ConservNetFlow`（$O(r^2)$ 纯确定性算子）**：
设文书词法扫描出的每条正向肯定数值事件（$\nu_a = 0$）具有元组 $e_a = (\kappa_a,\ \mathrm{src}_a,\ \mathrm{dst}_a,\ t_a,\ v_a,\ \mathrm{serial}_a,\ \mathrm{citeRef}_a)$，其中：
- $\kappa_a \in \{\mathtt{Promise},\ \mathtt{Transfer},\ \mathtt{Receipt},\ \mathtt{Claim}\}$；
- $\mathrm{serial}_a \in \Sigma_{\mathrm{id}} \cup \{\mathsf{None}\}$ 为显式凭证流水号/票号；$\mathrm{citeRef}_a \in \{0, \dots, r\}$ 为显式指代指针（如“上述款项已出具收据”）。

执行四步确定性规约：
1. **非给付类隔离**：`Promise`（合同约定额）与 `Claim`（诉请主张额）进入各自契约/请求槽位，**绝不进入实付本金池**；
2. **显式同流水号与收据配对归并**：
   - 两笔 `Transfer` 若均带非空流水号且 **$\mathrm{serial}_a = \mathrm{serial}_b \ne \mathsf{None}$**，确定性归并为同一笔转账（重复附件去重）；
   - 两笔 `Transfer` 若 $\mathrm{serial}_a \ne \mathrm{serial}_b$ 且均非空，**确定性保留为两笔独立给付**（绝不因同日同额误删！）；
   - 一笔 `Receipt` 若通过 $\mathrm{citeRef}$ 或唯一同额同主体匹配到已存在 `Transfer`，作为该笔 `Transfer` 的佐证合入而不新增金额；
3. **无流水号同日同额双 `Transfer` 歧义显式挂起**：若存在两笔同主体同日同额 `Transfer` 且至少其一 $\mathrm{serial} = \mathsf{None}$、无显式“第二笔/另行支付”区分词，**绝不静默相加也绝不静默合并**，仅将这两处跨度 $(s_a, s_b)$ 送入 128-Token 局部微核验器 $V_{\mathrm{micro}}$（若仍无法区分则输出双分支区间 $[v_a, 2 v_a]$ 交下游盒恒值判据处理！）；
4. **显式回流/过桥扣除**：对带有已核回流/代收转付标记的反向或出边转账扣除过桥额，输出有向净流入区间 $[\underline{Z}_{\mathrm{net}}, \overline{Z}_{\mathrm{net}}]$。

**定理 R8-2（凭证号—类别守恒算子的零误加、零误删与最小对照反例定理）**  
1. **（三单据同笔重计与两笔异号真双付的同时精确分离）**  
   - 在“合同约定 $100$ + 流水号 `#T01` 转账 $100$ + 收据确认收到 `#T01` 款 $100$”三单据样本上，裸累加输出 $300$，而 `ConservNetFlow` 精确输出单点 $[100, 100]$（自主完成率 $100\%$，错判率 $0\%$）；
   - 在“同日流水号 `#T01` 转账 $100$ + 流水号 `#T02` 转账 $100$”真双付样本上，粗暴按`(主体, 日期, 金额)`去重错误输出 $100$，而 `ConservNetFlow` 精确输出单点 $[200, 200]$（零误删！）；
   - 在“同日两处无流水号记载转账 $100$”真歧义样本上，`ConservNetFlow` 输出精确包络区间 $[100, 200]$：若下游阈值为 $\Phi(z) = \mathbf{1}[z \le 250]$，因 $[100, 200] \subseteq (-\infty, 250]$ 仍 **$100\%$ 免回退自主放行 $\Phi = 1$**；仅当下游阈值恰落在 $(100, 200)$ 内（如 $\tau = 150$）时才精准触发局部微核验或 `Unknown`！
2. **（$S$ 段串联流水线的检查点局部微修复线性成本定理）**  
   对由 $S \ge 2$ 段组成的替代流水线（单段主路代价 $c_s > 0$，$\sum_{s=1}^S c_s = C_{\mathrm{pipe}} < C_{\mathrm{LLM}}$，第 $s$ 段触发局部跨度微核验概率为 $q_s \in [0, 1)$，单次局部窗口微核验代价 $C_{\mathrm{micro}} \ll C_{\mathrm{LLM}}$，微核验后仍未解而触发整案回退的条件概率为 $\varepsilon_{\mathrm{res}} \in [0, 1]$）：
   - **无中间状态锁存的整案回退期望总成本**（当各段独立 $q_s \equiv q,\ c_s \equiv C_{\mathrm{pipe}}/S$ 时）精确等于：
     $$\mathbb{E}\bigl[C_{\mathrm{whole}}(S)\bigr] = \bigl(1 - (1 - q)^S\bigr)\!\left(C_{\mathrm{LLM}} + \frac{C_{\mathrm{pipe}}}{S q}\right),$$
     当 $(1 - q)^S < \dfrac{C_{\mathrm{pipe}} / (S q)}{C_{\mathrm{LLM}} + C_{\mathrm{pipe}} / (S q)}$ 时严格大于 $C_{\mathrm{LLM}}$（发生多段级联倒挂）；
   - **锁存阶段类型化检查点的局部微修复期望总成本**对任意段间相关分布恒满足线性上界：
     $$\mathbb{E}\bigl[C_{\mathrm{ckpt\text{-}micro}}(S)\bigr] \le C_{\mathrm{pipe}} + C_{\mathrm{micro}} \sum_{s=1}^S q_s + C_{\mathrm{LLM}} \varepsilon_{\mathrm{res}} \sum_{s=1}^S q_s.$$

**证明**：  
(1) 由 `ConservNetFlow` 第 1–3 步确定性分支语义逐例代入即证：第一例 `Promise` 隔离、`Receipt` 归并入 `#T01` 仅剩单边 $100$；第二例 `#T01 != #T02` 两边均保留相加得 $200$；第三例输出区间 $[100, 200]$，当 $\tau = 250$ 时 $\max_{z \in [100,200]} z = 200 \le 250$ 恒取 $1$，当 $\tau = 150$ 时 $\Phi(100)=1 \ne 0=\Phi(200)$ 触发死区。  
(2) 整案回退中第 $s$ 段执行概率为 $(1-q)^{s-1}$（当 $\tau \ge s$ 时执行；注意若 $S$ 段全过——概率 $(1-q)^S$——主路跑满 $S$ 段，其主路消耗已在 $\sum_{s=1}^S c_0 (1-q)^{s-1} = \frac{C_{\mathrm{pipe}}}{S q}(1 - (1-q)^S)$ 中被精确统计，因为 $\sum_{s=1}^S \mathbf{1}[\tau \ge s] = \min(\tau, S)$，其中未回退记 $\tau = S+1$，对 $\mathbf{1}[\tau \ge s]$ 求期望正是 $(1-q)^{s-1}$！），再加回退项 $\Pr[\tau \le S] C_{\mathrm{LLM}} = (1-(1-q)^S) C_{\mathrm{LLM}}$ 即得精确闭式解；检查点微修复上界由指示函数逐段求和线性期望直接得证。 $\blacksquare$

---

## 3. 定理 R8-3：全项计入二次注意力 $\mathcal{F}_{\mathrm{attn}}$、KV-Cache 显存流量 $b_{\mathrm{kv}}$、语法掩码与工具 RTT 的真实硬件占优定理及短任务不省耗边界

为彻底杜绝遗漏二次项或系统开销，下面将 **二次注意力计算量**、**逐词元 KV-Cache 显存重复读取字节数**、**受控语法状态机掩码开销** 与 **CPU/网络工具开销** 100% 显式写入闭式物理方程！

### 3.1 全项不省略的三维物理账本定义

对激活参数量为 $P$、注意力层数与头宽积满足单层每对词元注意力乘加系数 $\alpha_{\mathrm{attn}}(M) := 4 L_{\mathrm{layer}}(M) d_{\mathrm{attn}}(M)$、权重字节 $b_w$、每词元 KV 字节 $b_{\mathrm{kv}}(M)$ 的模型 $M$：
- **单次调用（输入总长 $L_{\mathrm{in}}$，其中未缓存新预填充长 $L_{\mathrm{new}} \le L_{\mathrm{in}}$，历史已缓存前缀长 $L_{\mathrm{pre}} = L_{\mathrm{in}} - L_{\mathrm{new}}$，自回归解码长 $L_{\mathrm{out}}$）的完整三维物理量为**：
  1. **总算术 FLOPs（线性层 + 因果注意力精确和）**：
     $$\mathcal{F}_{\mathrm{full}}(M; L_{\mathrm{in}}, L_{\mathrm{new}}, L_{\mathrm{out}}) := 2 P (L_{\mathrm{new}} + L_{\mathrm{out}}) + \alpha_{\mathrm{attn}}(M)\!\left(L_{\mathrm{new}} L_{\mathrm{pre}} + \frac{L_{\mathrm{new}}(L_{\mathrm{new}}+1)}{2} + L_{\mathrm{out}} L_{\mathrm{in}} + \frac{L_{\mathrm{out}}(L_{\mathrm{out}}+1)}{2}\right);$$
  2. **总 HBM 显存搬运字节数（激活权重流 + KV-Cache 写入与逐词元解码全量重读）**：
     $$\mathcal{M}_{\mathrm{full}}(M; L_{\mathrm{in}}, L_{\mathrm{new}}, L_{\mathrm{out}}) := (1 + L_{\mathrm{out}}) b_w P + b_{\mathrm{kv}}(M)\!\left(L_{\mathrm{new}} + L_{\mathrm{out}} + L_{\mathrm{pre}} + L_{\mathrm{out}} L_{\mathrm{in}} + \frac{L_{\mathrm{out}}(L_{\mathrm{out}}-1)}{2}\right);$$
  3. **全链路单案墙钟时延**：
     $$\mathcal{T}_{\mathrm{full}} := N_{\mathrm{launch}} T_{\mathrm{launch}} + \mathcal{T}_{\mathrm{GPU}}(\mathcal{F}_{\mathrm{full}}, \mathcal{M}_{\mathrm{full}}) + L_{\mathrm{out}}^{\mathrm{tot}} t_{\mathrm{FSM}} + T_{\mathrm{CPU\text{-}JC}} + T_{\mathrm{RTT\text{-}tools}},$$
     其中 $t_{\mathrm{FSM}} \ge 0$ 为受控指针语法每解码词元的掩码开销（原生教师自由解码 $t_{\mathrm{FSM}} = 0$）。

### 3.2 严格物理占优与双侧边界定理

**定理 R8-3（全项物理账本下的“零模型工具内环”三维占优充要条件与两类真实失效反例）**  
对比两套系统处理长文书 $L_{\mathrm{doc}}$ 的多步工具任务：
- **前缀缓存教师系统 $\mathsf{Sys}_T$**：$1$ 次预填充 $L_{\mathrm{doc}}$，$T_T$ 轮增量追加回执（总长 $L_{\mathrm{rcpt}}$），累计解码 $L_{T,\mathrm{gen}}$ 个词元（只读激活权重 $1 + T_T$ 次或单会话流式 $1 + L_{T,\mathrm{gen}}$ 次，其中解码段必读 $L_{T,\mathrm{gen}} b_w P_{T,\mathrm{act}}$ 及 $\ge L_{T,\mathrm{gen}} L_{\mathrm{doc}} b_{\mathrm{kv}}(T)$ 字节 KV-Cache！），工具总往返 $\mathbb{E}[T_{\mathrm{RTT},T}]$；
- **零模型工具内环接替系统 $\mathsf{Sys}_{\mathrm{R8}}$**：阶段 I 仅调 $1$ 次小模型 $S$（预填充 $L_{\mathrm{doc}}$，受控解码 $L_{\mathrm{idx}}$ 个紧凑锚定词元）；阶段 II 内环全部 $T_{\mathrm{JC}}$ 轮工具选择、指针取参、回执验签与区间短路 **100% 在 CPU 上由确定性 JC 算子完成（$0$ 次 GPU 调用！）**；阶段 III 期望触发 $\bar{m}_{\mathrm{win}}$ 次短窗口（$L_{\mathrm{win}} \ll L_{\mathrm{doc}}$，解码 $L_{\mathrm{win,out}}$）微核验，残余整案教师回退率为 $p_{\mathrm{fb}}^{\mathrm{res}} \in [0, 1)$。

则：
1. **（含二次注意力与 KV-Cache 带宽的全项三维严格占优判据）**  
   记主路全项比值（对每个物理维度 $D \in \{\mathcal{F}_{\mathrm{full}}, \mathcal{M}_{\mathrm{full}}, \mathcal{T}_{\mathrm{full}}\}$）为 $\rho_D := \frac{\mathbb{E}[D_{\mathrm{prim}}(\mathsf{Sys}_{\mathrm{R8}})]}{\mathbb{E}[D(\mathsf{Sys}_T)]}$。由于含残余整案回退后的期望总消耗精确为 $\mathbb{E}[D(\mathsf{Sys}_{\mathrm{R8}})] = \mathbb{E}[D_{\mathrm{prim}}(\mathsf{Sys}_{\mathrm{R8}})] + p_{\mathrm{fb}}^{\mathrm{res}} \mathbb{E}[D(\mathsf{Sys}_T)]$，三维物理资源**同时严格下降的充分必要条件**为：
   $$\max\Bigl(\rho_{\mathcal{F}_{\mathrm{full}}},\;\; \rho_{\mathcal{M}_{\mathrm{full}}},\;\; \rho_{\mathcal{T}_{\mathrm{full}}}\Bigr) + p_{\mathrm{fb}}^{\mathrm{res}} < 1.$$
   特别地，在 KV-Cache 显存流量项上，由于教师解码重读长文书 KV 达 $L_{T,\mathrm{gen}} L_{\mathrm{doc}} b_{\mathrm{kv}}(T)$ 字节，而 $\mathsf{Sys}_{\mathrm{R8}}$ 主路仅重读 $L_{\mathrm{idx}} L_{\mathrm{doc}} b_{\mathrm{kv}}(S) + \bar{m}_{\mathrm{win}} L_{\mathrm{win,out}} L_{\mathrm{win}} b_{\mathrm{kv}}(S)$ 字节（微窗口不携带全文 $L_{\mathrm{doc}}$ 的 KV-Cache！），KV 显存带宽按 $(L_{\mathrm{idx}} / L_{T,\mathrm{gen}}) \cdot (b_{\mathrm{kv}}(S) / b_{\mathrm{kv}}(T))$ 双乘积剧烈收缩！
2. **（合成全项物理实算核证——零漏项）**  
   取 $L_{\mathrm{doc}} = 16{,}000,\ b_w = 1$：
   - 教师 $T$：$P_{T,\mathrm{act}} = 20 \times 10^9,\ \alpha_{\mathrm{attn}}(T) = 4 \times 60 \times 4096 \approx 1.0 \times 10^6,\ b_{\mathrm{kv}}(T) = 1.0 \times 10^5\text{ B/tok}$，$L_{\mathrm{rcpt}} = 500,\ L_{T,\mathrm{gen}} = 400$，$3$ 轮工具 $\mathbb{E}[T_{\mathrm{RTT},T}] = 0.36\text{ s}$：
     * $\mathcal{F}_{\mathrm{full}}(T) \approx 2(2\text{e}10)(16900) + 1\text{e}6 \bigl(\frac{16000^2}{2} + 500(16250) + 400(16700)\bigr) = 6.76\text{e}14 + 1.428\text{e}14 = \mathbf{8.188 \times 10^{14}\text{ FLOPs}}$；
     * $\mathcal{M}_{\mathrm{full}}(T) \approx 401 \times 20\text{ GB} + 1\text{e}5 \bigl(16900 + 400 \times 16500 + 80000\bigr) = 8{,}020\text{ GB} + \mathbf{669.7\text{ GB (KV)}} = \mathbf{8{,}689.7\text{ GB}}$；
   - 零模型内环系统 $\mathsf{Sys}_{\mathrm{R8}}$：$P_S = 8 \times 10^9,\ \alpha_{\mathrm{attn}}(S) = 3.0 \times 10^5,\ b_{\mathrm{kv}}(S) = 6.0 \times 10^4\text{ B/tok}$，$L_{\mathrm{idx}} = 50$，$\bar{m}_{\mathrm{win}} = 0.2, L_{\mathrm{win}} = 128, L_{\mathrm{win,out}} = 10$，$2$ 轮工具 $\mathbb{E}[T_{\mathrm{RTT,JC}}] = 0.24\text{ s}$，$t_{\mathrm{FSM}} = 0.05\text{ ms/tok}$（$52\text{ tok} \to 2.6\text{ ms}$），$T_{\mathrm{CPU\text{-}JC}} = 2.4\text{ ms}$，$p_{\mathrm{fb}}^{\mathrm{res}} = 4\%$：
     * 主路 $\mathcal{F}_{\mathrm{full}}(\text{R8}) \approx 2(8\text{e}9)(16050 + 27.6) + 3\text{e}5 \bigl(\frac{16000^2}{2} + 50 \times 16025\bigr) = 2.572\text{e}14 + 0.386\text{e}14 = \mathbf{2.958 \times 10^{14}\text{ FLOPs}}$（$\rho_{\mathcal{F}} = 0.361$，加 $4\%$ 回退为 **$0.401 < 1$**，净省 **$59.9\%$**）；
     * 主路 $\mathcal{M}_{\mathrm{full}}(\text{R8}) \approx (51 + 0.2 \times 11) \times 8\text{ GB} + 6\text{e}4 \bigl(16050 + 50 \times 16000 + 1225 + 0.2 \times 1418\bigr) = 425.6\text{ GB} + \mathbf{49.0\text{ GB (KV，较教师 669.7 GB 降 92.7\%！)}} = \mathbf{474.6\text{ GB}}$（$\rho_{\mathcal{M}} = 0.0546$，加 $4\%$ 回退为 **$0.0946 < 1$**，净省 **$90.5\%$**）；
     * 在 $400\text{ TFLOP/s}$ 与 $2{,}000\text{ GB/s}$ 机器上，含 FSM 掩码 $2.6\text{ ms}$ 与 CPU 校验 $2.4\text{ ms}$ 后，总墙钟从教师 **$6.75\text{ s}$** 降至 **$1.49\text{ s}$**（$\rho_{\mathcal{T}} + 0.04 = 0.221 < 1$，**端到端实机提速 $4.53$ 倍**）！
3. **（诚实边界反例：两类绝对不能声称省算力的退化情形）**  
   - **反例 R8-C1（教师本身零 CoT 极短标签分类 + 高预填充稠密比）**：若原任务本身无需 CoT、零工具调用，且稀疏 MoE 教师经前缀或极轻激活参数仅输出 $L_{T,\mathrm{gen}} = 2$ 个标签词元，而替代方案既跑了一次 $P_S \approx 0.8 P_{T,\mathrm{act}}$ 的长文预填充、又输出 $L_{\mathrm{idx}} = 80 \gg 2$ 个结构化槽位词元，则权重解码显存流 $(1 + 80) P_S > (1 + 2) P_{T,\mathrm{act}}$，**替代方案在 HBM 带宽与延迟上反而比直接分类的教师更慢**！（因此反向替代仅针对原教师需执行多步计算/长链 CoT/多轮工具调用的复合法律任务有效。）
   - **反例 R8-C2（小模型仍放在内环多轮重预填充）**：即定理 R6-1，一旦 $T_S$ 轮内环重预填充使 $\rho_{\mathcal{F}} > 1$，对任意 $p_{\mathrm{fb}}^{\mathrm{res}} \ge 0$ 必发生物理算力倒挂。

**证明**：  
全项公式直接由因果自注意力下三角配对数 $\sum_{j=1}^{L_{\mathrm{new}}} (L_{\mathrm{pre}} + j) = L_{\mathrm{new}} L_{\mathrm{pre}} + \frac{L_{\mathrm{new}}(L_{\mathrm{new}}+1)}{2}$、解码步读取前缀与已生成词元数 $\sum_{t=0}^{L_{\mathrm{out}}-1} (L_{\mathrm{in}} + t) = L_{\mathrm{out}} L_{\mathrm{in}} + \frac{L_{\mathrm{out}}(L_{\mathrm{out}}-1)}{2}$ 及线性层每词元每参数 $2$ 次乘加（$1$ 乘 $1$ 加）精确求和得出；含残余整案回退的期望恒等式由沉没主路开销加概率 $p_{\mathrm{fb}}^{\mathrm{res}}$ 乘完整教师开销对期望线性展开并两边同除 $\mathbb{E}[D(\mathsf{Sys}_T)] > 0$ 立得充要条件 $\max_D \rho_D + p_{\mathrm{fb}}^{\mathrm{res}} < 1$；两项反例代入不等式反向即证。 $\blacksquare$

---

## 4. 供 A 线直接接续机证的公开脱敏命题清单（纯整数/有理数清分母可证）

1. **`conformalHeteroscedasticTrilemma_dichotomy`**（定理 R8-1）：对任意正整数尺度 `1 ≤ sigExc ≤ sigStd`（或 `sigExc < 2 * sigStd`），机证在 `(n - m)` 个 `0` 与 `m` 个 `200 / sigExc` 的校准表上，一切显著性阈值要么在异常族上 `100%` 越权错判，要么在全分布上 `100%` 跨越阈值 `200` 触发拒答（`Comp_auto = 0`）；
2. **`conservNetFlow_separatesDupReceiptFromDualSerial`**（定理 R8-2(1)）：形式化 `ConservNetFlow` 四步规约，同时机证三单据同流水号 `#T01` 输出 `[100, 100]`、异流水号 `#T01/#T02` 输出 `[200, 200]`、无流水号双转账输出保守区间 `[100, 200]`；
3. **`zeroLLMInnerLoop_fullKVAndAttnDominance_iff`**（定理 R8-3(1) & R8-C1）：形式化含二次注意力三角和与 KV-Cache 读写项的整数物理资源函数 `fullFlops` / `fullHbmBytes`，机证三维同时占优充要判据 `max(ρ_F, ρ_M, ρ_T) + p_fb < 1` 以及短输出 `L_T = 2 < 80 = L_idx` 时的显存带宽反转反例。
