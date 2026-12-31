# 候选数学原件 R7（公开脱敏严密修订版）：R1–R4 反审漏洞闭环、共享图逆像复杂度修正与关联槽位代理收缩定理

> **状态与公开合规声明**：**【公开脱敏候选数学原件｜G 线单人推导，零私有案号/例数、零本地路径，未编写 `.lean`、未运行 CI（`CI_NOT_RUN` / `NOT_FORMALIZED_IN_LEAN`），可直接放入公开候选仓供 A 线独立审计与机证】**
> - **唯一目的与问题来源**：针对已交候选 `R1/R2` 在独立审查（`#8246604574`）中暴露的 **5 处数学反例**，以及 `R3/R4` 在总协调初审（`#8246711946`）中指出的 **7 处前提/复杂度/关联性漏洞**，不打文字补丁、不回避任何失败点，逐一给出**最小形式化反例 + 修正后的充要/充分前提 + 可构造算法与逐行严密证明**，从而把“从合法可观测有限轨迹自动辨识既有计算法学（JC/Harness/技能）算子组合，并在不穷举真实世界的前提下驱动工具查询”地基彻底夯实。

---

## 1. 修复 R1 与 R3 的两处辨识漏洞：域外探针误杀真算子、虚假缺失率击穿死区与共享 DAG 逆像复杂度

### 1.1 定理 R7-1：域外探针误杀同域真算子反例与“受限任务支撑域内区分探针”充要修正（修复 A 审 R1 漏洞 1 & 协调审 R3 漏洞 3）

#### 漏洞定位与最小独立反例
`R1-ID` 与 `R3-Probe` 曾在整个类型笛卡尔积 $\mathcal{Z}_{\mathrm{slot}}$ 上寻找成对区分探针 $z_{\mathrm{probe}}$。然而真实法律任务具有**结构前置不变量** $\mathcal{Z}_{\mathrm{dom}} \subsetneq \mathcal{Z}_{\mathrm{slot}}$（例如“实付已退金额 $p \le$ 实收总额 $D$”、“截止日 $t_{\mathrm{end}} \ge$ 起算日 $t_{\mathrm{start}}$”）。

- **最小合成反例 R7-C1（域外探针淘汰任务域精确算子）**：  
  设输入槽位为 $(z_1, z_2) \in \mathbb{Z}_{\ge 0}^2$，真实任务可行域由前置业务不变量限定为 $\mathcal{Z}_{\mathrm{dom}} := \{(z_1, z_2) \in \mathbb{Z}_{\ge 0}^2 : z_1 \ge z_2\}$，真实目标函数在 $\mathcal{Z}_{\mathrm{dom}}$ 上为非负差 $F^\star(z_1, z_2) = z_1 - z_2$。  
  既有库中高效无分支算子为 $\Phi_1(z_1, z_2) := z_1 - z_2$（在 $\mathcal{Z}_{\mathrm{dom}}$ 全域与 $F^\star$ **100% 逐点恒等**，但未做域外截断），另一带冗余分支算子为 $\Phi_2(z_1, z_2) := \max(0, z_1 - z_2)$。  
  若探针生成器在无约束积空间 $\mathbb{Z}_{\ge 0}^2$ 中求分歧点 $\Phi_1(z) \ne \Phi_2(z)$，唯一解出**域外点** $z_{\mathrm{oob}} = (3, 5) \notin \mathcal{Z}_{\mathrm{dom}}$；若外部规约对非法负数延伸定义为 $0$，则 $\Phi_1(3, 5) = -2 \ne 0$ 被**错误淘汰**（甚至若库中仅有 $\Phi_1$，算法误报 `NoExactJCMatch` 拒绝接替本可 100% 精确替代的任务）！

#### 修正定理与证明

**定理 R7-1（任务域可行集 $\mathcal{Z}_{\mathrm{dom}}$ 相对等价与域内受限探针完备消歧定理）**  
设已知显式可判定的任务域前置不变量谓词 $\chi_{\mathrm{dom}} : \mathcal{Z}_{\mathrm{slot}} \to \{0, 1\}$，可行域为 $\mathcal{Z}_{\mathrm{dom}} := \{z \in \mathcal{Z}_{\mathrm{slot}} : \chi_{\mathrm{dom}}(z) = 1\} \supseteq \mathrm{supp}(\mathcal{P}_{Z^\star})$。定义候选算子图在 $\mathcal{Z}_{\mathrm{dom}}$ 上的**域内诱导等价关系**：
$$G_a \equiv_{\mathrm{dom}} G_b \iff \forall z \in \mathcal{Z}_{\mathrm{dom}},\quad G_a(z) = G_b(z).$$
修正成对分歧探针约束为**严格域内可查询分歧**：
$$\mathcal{D}_{\mathrm{dom}}(G_a, G_b) := \bigl\{z \in \mathcal{Z}_{\mathrm{slot}} \;\big|\; \chi_{\mathrm{dom}}(z) = 1 \;\land\; \mathrm{Queryable}(z) = 1 \;\land\; G_a(z) \ne G_b(z)\bigr\}.$$
则：
1. **（域外等价商集零误杀）** 若两候选 $G_a, G_b$ 满足 $\mathcal{D}_{\mathrm{dom}}(G_a, G_b) = \varnothing$ 且 $\mathrm{Queryable}$ 覆盖 $\mathcal{Z}_{\mathrm{dom}}$，则 $G_a \equiv_{\mathrm{dom}} G_b$；在同域分布 $\mathcal{P}_X$（$\mathrm{supp}(\mathcal{P}_{Z^\star}) \subseteq \mathcal{Z}_{\mathrm{dom}}$）上任选节点数/算术代价最小代表元 $G_{\min} \in [G_a]_{\equiv_{\mathrm{dom}}}$，与真算子 $G^\star$ 的同域泛化差异恒等于 **$0$**（禁止生成任何 $\chi_{\mathrm{dom}}(z) = 0$ 的域外探针！）。
2. **（显式 $\rho$-平衡分裂条件下的自适应步数精确界）** 设商集 $\overline{\mathcal{H}}_0 = \mathcal{H}_{\mathrm{surv}} / {\equiv_{\mathrm{dom}}}$ 规模为 $H \ge 2$，且真等价类 $[G^\star] \in \overline{\mathcal{H}}_0$。
   - **无平衡假设的一般紧上界**：只要每对不同等价类 $[G_a] \ne [G_b]$ 存在 $z \in \mathcal{P}_{\mathrm{dom}}$ 使 $\mathcal{D}_{\mathrm{dom}}(G_a, G_b)$ 含 $z$，Minimax 探针选择必在 **$T \le H - 1$** 步内唯一锁定 $[G^\star]$（且该上界在单点针孔算子族 $G_h(z) := \mathbf{1}[z = h]\ (h = 1,\dots,H)$ 上是**不可改进的绝对下界 $H - 1$**，绝不能对一般算子族无条件声称 $O(\log H)$ 步！）；
   - **$\rho$-平衡分裂充分条件下的对数步数**：当且仅当对任意大小 $|\mathcal{H}_t| \ge 2$ 的存活子集，存在域内可查询探针 $z \in \mathcal{P}_{\mathrm{dom}}$ 满足最大同值块比例 $\max_y |\mathcal{H}_{t,z}(y)| \le \lceil \rho |\mathcal{H}_t| \rceil$（常数 $\rho \in [1/B_{\mathrm{out}}, 1)$）时，最坏自适应探针步数受控于 $O\bigl(\log_{1/\rho} H\bigr)$。

**证明**：  
(1) 当 $\mathrm{Queryable}$ 覆盖 $\mathcal{Z}_{\mathrm{dom}}$ 时，$\mathcal{D}_{\mathrm{dom}}(G_a, G_b) = \varnothing \iff \forall z \in \mathcal{Z}_{\mathrm{dom}}, G_a(z) = G_b(z) \iff G_a \equiv_{\mathrm{dom}} G_b$。若 $[G_a] = [G^\star]$，对一切满足 $z^\star(x) \in \mathcal{Z}_{\mathrm{dom}}$ 的同域样本 $x$，恒有 $G_a(z^\star(x)) = G^\star(z^\star(x)) = F^\star(z^\star(x))$，故取 $[G^\star]$ 中代价最小元不产生任何同域误差。  
(2) $T \le H - 1$ 由每步至少淘汰 1 个等价类归纳即得。对针孔算子族 $G_h(z) = \mathbf{1}[z = h]$（$h \in \{1,\dots,H\}$）：任意单次探针 $z \in \{1,\dots,H\}$ 上至多有 1 个候选输出 $1$，其余 $H - 1$ 个候选全部输出 $0$；对手在前 $H - 2$ 步每次对所选探针 $z_t$ 回答 $0$，第 $H - 2$ 步后仍剩至少 $H - (H - 2) = 2$ 个候选未区分，故任何确定性自适应算法最坏必查 $\ge H - 1$ 步（证明一般候选族绝对不能无条件声称对数步！）。当 $\rho$-平衡条件成立时，对 $|\mathcal{H}_t| \ge 2$，因 $\rho < 1$ 且在整数上有 $\lceil \rho m \rceil \le \max(1, \lfloor \rho m + 1 - 1/B \rfloor)$（更直接地，只要 $\rho m \le m - 1$ 即 $m \ge \lceil 1/(1-\rho) \rceil$，就有 $\lceil \rho m \rceil < \rho m + 1 \le \tilde{\rho} m$ 对常数 $\tilde{\rho} = \frac{1+\rho}{2} < 1$ 在 $m \ge \frac{2}{1-\rho}$ 上成立，进入 $m < \frac{2}{1-\rho}$ 后至多再经 $\lceil \frac{2}{1-\rho} \rceil$ 常数步终止），总步数 $\le \log_{1/\tilde{\rho}} H + \lceil \frac{2}{1-\rho} \rceil = O(\log_{1/\rho} H)$。 $\blacksquare$

---

### 1.2 定理 R7-2：缺失检测假阳性击穿死区率反例与双侧缺失—死区联合资源修正（修复 A 审 R1 漏洞 2）

#### 漏洞定位与最小独立反例
`19-R1` 定理 R1-3 仅约束了缺失检测器的**漏报率**（假阴性）$\varepsilon_{\mathrm{fn\text{-}miss}} := \Pr[\exists k \in S^\star : z^\star_k(x) = \mathsf{Unknown} \land \hat{u}_k(x) = 0]$，却在定理 R1-4 界定有解案件死区回退率 $q_{\mathrm{fb}}$ 时**遗漏了缺失检测器的误报率（假阳性）**
$$\varepsilon_{\mathrm{fp\text{-}miss}} := \Pr_{x \sim \mathcal{P}_X}\Bigl[\forall k \in S^\star,\ z^\star_k(x) \in \mathcal{Z}_k \;\land\; \exists k \in S^\star,\ \hat{u}_k(x) = 1\Bigr]!$$

- **最小合成反例 R7-C2（零区间误差下虚假缺失误报击穿资源门槛）**：  
  设全量案件均为客观有解案件（$\forall x, z^\star(x) \in \mathcal{Z}_{S^\star}$），小模型点预测 100% 精确且共形半径恒为 $0$（$\hat{z}(x) \equiv z^\star(x), \hat{\delta}(x) \equiv 0, \alpha = 0.01, \xi_j = 0, \kappa_j = 0$）。按 `19-R1` 原式算出的几何死区上界仅为 $0.01$（远低于临界回退上限 $q_{\mathrm{fb}}^{\max} = 0.50$）。  
  但若小模型的缺失标记器过于保守，在 $60\%$ 的非标准排版有解文书上误报 $\hat{u}_1(x) = 1$（$\varepsilon_{\mathrm{fp\text{-}miss}} = 0.60$，此时漏报率 $\varepsilon_{\mathrm{fn\text{-}miss}} = 0$ 完全达标！）：
  - 若不回退：有解案件自主完成率暴跌至 $\mathrm{Comp}_{\mathrm{auto}} = 40\%$（假拒答 $60\%$）；
  - 若触发回退救援：实际回退率 $q_{\mathrm{fb}} = 0.60 > 0.50 = q_{\mathrm{fb}}^{\max}$，**全流程总资源直接倒挂**！

#### 修正定理与证明

**定理 R7-2（计入缺失误报率 $\varepsilon_{\mathrm{fp\text{-}miss}}$ 的有解自主完成率下界与真实回退率精确上界）**  
在 `R1` 软硬衔接门禁 $\widehat{F}_{\mathrm{R1}}$ 下，记客观有解事件为 $\mathcal{E}_{\mathrm{solv}} = \{\forall k \in S^\star, z^\star_k(x) \in \mathcal{Z}_k\}$（设 $\Pr[\mathcal{E}_{\mathrm{solv}}] = \pi_{\mathrm{solv}} > 0$）。在 `19-R1` 前提 H3.1–H3.3 与 H4.2–H4.3 基础上，显式引入有解集上的**联合缺失误报率** $\varepsilon_{\mathrm{fp\text{-}miss}} := \Pr[\mathcal{E}_{\mathrm{solv}} \land \exists k \in S^\star, \hat{u}_k(x) = 1]$。则：
1. **（有解案件假拒答/回退触发总概率的完整上界）** 有解案件未能主路直通（即输出 $\mathsf{Unknown}$，无论是因为 $\hat{u}_k = 1$ 误报还是盒跨跳变面）的联合概率 $p_{\mathrm{esc,solv}} := \Pr[\mathcal{E}_{\mathrm{solv}} \land \widehat{F}_{\mathrm{R1}}(x) = \mathsf{Unknown}]$ 满足：
   $$p_{\mathrm{esc,solv}} \le \varepsilon_{\mathrm{fp\text{-}miss}} + \alpha + \sum_{j=1}^J \Bigl(\xi_j + \kappa_j (2 \bar{w}_j)^\beta\Bigr).$$
2. **（有解案件自主真实完成率的精确正下界——拒答不计完成）** 不依赖回退时，有解集上的自主真实完成率满足：
   $$\mathrm{Comp}_{\mathrm{auto}}(\widehat{F}_{\mathrm{R1}}) \ge 1 - \frac{\alpha + \varepsilon_{\mathrm{fp\text{-}miss}} + \sum_{j=1}^J \bigl(\xi_j + \kappa_j (2 \bar{w}_j)^\beta\bigr)}{\pi_{\mathrm{solv}}}.$$
3. **（修复后的总资源下降充分条件）** 当所有输出 $\mathsf{Unknown}$ 的案件中触发昂贵回退的总概率满足 $q_{\mathrm{fb}} \le p_{\mathrm{esc,solv}} + \Pr[\mathcal{E}_{\mathrm{unk}} \land \text{fallback triggered}]$（若对 $\hat{u}_k = 1$ 且经 $O(1)$ 正则字面量扫描确认原文确无对应类型数字的真缺件案件不调大模型回退，则回退仅发生在原文存在候选数字但被判未决的事件上，从而 $q_{\mathrm{fb}} \le p_{\mathrm{esc,solv}} + \varepsilon_{\mathrm{unk\text{-}amb}}$）时，只要：
   $$\varepsilon_{\mathrm{fp\text{-}miss}} + \varepsilon_{\mathrm{unk\text{-}amb}} + \alpha + \sum_{j=1}^J \Bigl(\xi_j + \kappa_j (2 \bar{w}_j)^\beta\Bigr) < \frac{\Delta_{\mathrm{prim}}}{C_{\mathrm{fb}}},$$
   全流程真实总资源必在有限摊销批次后严格低于教师基线。

**证明**：  
(1) 事件 $\{\mathcal{E}_{\mathrm{solv}} \land \widehat{F}_{\mathrm{R1}}(x) = \mathsf{Unknown}\}$ 可分解为两互斥分支之并：$E_A := \{\mathcal{E}_{\mathrm{solv}} \land \exists k \in S^\star, \hat{u}_k(x) = 1\}$（概率恰为 $\varepsilon_{\mathrm{fp\text{-}miss}}$）与 $E_B := \{\mathcal{E}_{\mathrm{solv}} \land \forall k \in S^\star, \hat{u}_k(x) = 0 \land \Phi_{m^\star} \text{ 在 } \mathcal{B}(x) \text{ 上非常值}\}$。在 $E_B$ 上应用 `19-R1` 定理 R1-4(2) 的三角不等式推导得 $\Pr[E_B] \le \alpha + \sum_{j=1}^J (\xi_j + \kappa_j(2\bar{w}_j)^\beta)$，相加即得 (1)。  
(2) 在 $\mathcal{E}_{\mathrm{solv}}$ 上，主路发生错误或假拒答的事件包含于 $G_{\mathrm{box}}^c \cup E_A \cup E_B$；更精确地，只要 $G_{\mathrm{box}}$ 成立且未落入 $E_A \cup E_B$，系统必进入第三分支输出 $\Phi_{m^\star}(\hat{z}(x)) = \Phi_{m^\star}(z^\star(x)) = y^\star(x)$（真实完成！）。注意 $E_B \cap G_{\mathrm{box}}$ 的概率已由三角不等式受控于 $\sum_{j=1}^J (\xi_j + \kappa_j(2\bar{w}_j)^\beta)$，故 $\{\mathcal{E}_{\mathrm{solv}} \land \widehat{F}_{\mathrm{R1}}(x) \ne y^\star(x)\} \subseteq G_{\mathrm{box}}^c \cup E_A \cup (E_B \cap G_{\mathrm{box}})$，概率不超过 $\alpha + \varepsilon_{\mathrm{fp\text{-}miss}} + \sum_{j=1}^J (\xi_j + \kappa_j(2\bar{w}_j)^\beta)$，两边除以 $\pi_{\mathrm{solv}} = \Pr[\mathcal{E}_{\mathrm{solv}}]$ 并用 $1$ 减即得 (2)。(3) 代入 $q_{\mathrm{fb}} C_{\mathrm{fb}} < \Delta_{\mathrm{prim}}$ 即得。 $\blacksquare$

---

### 1.3 定理 R7-3：双向逆像合成器的完整账面复杂度与共享节点 DAG 割集分解修正（修复协调审 R3 漏洞 2）

总协调 `#8246711946` 准确指出：`21-R3` 定理 R3-2 正文摘要式将桶校验项简写成了 $(n_{\mathrm{aud}} + \bar{b})$（漏乘了 $n_{\mathrm{aud}} \cdot \bar{b}$），且未显式计入最坏桶碰撞负载 $b_{\max}$、定点位宽 $W_{\mathrm{bit}}$、输出规模 $|\mathcal{H}_{\mathrm{surv}}|$、路由赋值枚举数 $B_{\mathrm{tot}}^{n_{\mathrm{aud}}}$（或逐样本可分路由）以及**带共享中间节点的非树 DAG 割集宽度**。现给出零省略的精确复杂度定理：

**定理 R7-3（带共享子图割集宽度 $w_{\mathrm{cut}}$ 与定点位宽 $W_{\mathrm{bit}}$ 的双向逆像合成精确复杂度定理）**  
设目标复合算子 DAG $G = (V, E, v_{\mathrm{out}})$ 由分层割集（Cutset）划分为底部子图块（输出 $w_{\mathrm{cut}} \ge 1$ 个中间导线值 $(U_1, \dots, U_{w_{\mathrm{cut}}})$，每根导线取自前向深度-$\le d_1$ 规范子图库 $\mathcal{F}_{d_1}$，$F := |\mathcal{F}_{d_1}|$）与顶部汇点块 $T(U_1, \dots, U_{w_{\mathrm{cut}}})$（取自顶部骨架库 $\mathcal{T}_{d_2}$，$T_2 := |\mathcal{T}_{d_2}|$，对共享节点的 DAG，共享节点置于底部块输出导线中即可无损避免重复展开！）。  
注意路由可分性：**每个样本 $i \in \{1,\dots,n_{\mathrm{aud}}\}$ 的软路由候选集 $\mathcal{K}_i \subseteq \{0,\dots,B_{\mathrm{tot}}-1\}$（$|\mathcal{K}_i| \le B_{\max}$）必须在单样本内与文本分类器输出绑定**（若允许对每个样本自由任选无约束路由，则 $B_{\mathrm{tot}} \ge |\mathcal{Y}|$ 时任意投影路由均可平凡过拟合一切样本！故固定单样本锚定路由 $\hat{\mathbf{k}}^{(i)}$ 或顶层校验 $|\mathcal{K}_i| \le B_{\max}$）。设全部整数运算位宽不超过 $W_{\mathrm{bit}}$（字运算成本 $\psi(W_{\mathrm{bit}}) = \Theta(W_{\mathrm{bit}} / 64)$），非饱和单点样本集 $\mathcal{I}_{\mathrm{point}}$ 大小 $n_{\mathrm{pt}} = |\mathcal{I}_{\mathrm{point}}| \ge 1$，投影哈希表在所查键上的最大桶大小为 $b_{\max} \le F$（平均查询桶大小 $\bar{b}_{\mathrm{query}} \le b_{\max}$），最终幸存图个数为 $H_{\mathrm{out}} := |\mathcal{H}_{\mathrm{surv}}|$。则 Algorithm R3-Synth 的**精确最坏时间与空间复杂度**为：
$$\mathrm{Time}_{\mathrm{worst}}(\text{R3-Synth}) = O\!\left(\psi(W_{\mathrm{bit}}) \cdot \Bigl[ n_{\mathrm{aud}} \cdot F + T_2 \cdot F^{w_{\mathrm{cut}} - 1} \cdot \bigl(n_{\mathrm{aud}} + n_{\mathrm{aud}} \cdot b_{\max}\bigr) \Bigr] + H_{\mathrm{out}}\right),$$
$$\mathrm{Space}_{\mathrm{worst}}(\text{R3-Synth}) = O\!\left(n_{\mathrm{aud}} \cdot W_{\mathrm{bit}} \cdot F + H_{\mathrm{out}} \cdot |V|\right).$$
**退化边界明示**：
1. 仅当割集宽度 $w_{\mathrm{cut}} = 2$（单未知逆像导线连接）且非饱和样本使桶碰撞受控 $b_{\max} = O(1)$ 时，主项才达到 $O\bigl(\psi(W_{\mathrm{bit}}) n_{\mathrm{aud}} (1 + T_2) F + H_{\mathrm{out}}\bigr)$ 的平方根加速；
2. 若所有 $n_{\mathrm{aud}}$ 个样本均落入顶层 $\min/\max$ 的饱和半无限区间（即 $n_{\mathrm{pt}} = 0$，无任何单点逆像样本！），则哈希点查退化为单一全桶 $b_{\max} = F$，时间复杂度精确退化回朴素界 $\Theta\bigl(\psi(W_{\mathrm{bit}}) n_{\mathrm{aud}} T_2 F^{w_{\mathrm{cut}}}\bigr)$（这也是定理 R3-1 饱和遮蔽在算法复杂度上的精确投影！）。

**证明**：  
前向建表对 $F$ 个子图在 $n_{\mathrm{aud}}$ 样本上求值并计算长度 $n_{\mathrm{pt}} \le n_{\mathrm{aud}}$ 的键哈希，耗费 $O(\psi(W_{\mathrm{bit}}) n_{\mathrm{aud}} F)$ 时间与 $O(n_{\mathrm{aud}} W_{\mathrm{bit}} F)$ 位存储。逆向阶段共枚举 $T_2 \cdot F^{w_{\mathrm{cut}} - 1}$ 组固定前缀 $(T, U_1, \dots, U_{w_{\mathrm{cut}}-1})$：每组在 $n_{\mathrm{aud}}$ 个样本上求 `SolveLast` 耗时 $O(\psi(W_{\mathrm{bit}}) n_{\mathrm{aud}})$；在哈希表中定位桶耗时 $O(\psi(W_{\mathrm{bit}}) n_{\mathrm{pt}})$；桶内至多有 $b_{\max}$ 个候选 $U_{w_{\mathrm{cut}}}$，每个候选须在全部 $n_{\mathrm{aud}}$ 个样本上逐一核对饱和区间包含与单点全等，耗时 $O(\psi(W_{\mathrm{bit}}) n_{\mathrm{aud}} b_{\max})$；输出收集每个幸存解耗时 $O(1)$（拷贝图结构耗时 $O(H_{\mathrm{out}} |V|)$）。各项相加即得精确界；当 $n_{\mathrm{pt}} = 0$ 时空键将全部 $F$ 个候选聚于同桶（$b_{\max} = F$），代入得 $T_2 F^{w_{\mathrm{cut}}-1} n_{\mathrm{aud}} F = n_{\mathrm{aud}} T_2 F^{w_{\mathrm{cut}}}$。 $\blacksquare$

---

## 2. 修复 R2 与 R4 的五大核心漏洞：累积撤权闭包、全步改选费、全树贪心差距、读一次语法条件与“关联非活跃槽位代理收缩”新定理

### 2.1 定理 R7-4：多步工具链的“三跳绕回已撤回权限”反例与累积撤权域单调封锁 + 全步改选预算修正（修复 A 审 R2 漏洞 4 & 5）

#### 漏洞定位与两项最小独立反例
1. **三跳绕回已撤回权限反例（R7-C3）**：`20-R2` 定理 R2.6 规则 3 仅要求当工具 $a$ 返回 `AuthRevoked` 时，直接替换工具 $a'$ 满足 $\mathrm{Scope}(a') \cap \mathrm{Scope}(a) = \varnothing$。设权限域上工具 $a_1$ 与 $a_3$ 共享同一受保护个人隐私域 $\mathrm{Scope}(a_1) = \mathrm{Scope}(a_3) = \{s_{\mathrm{priv}}\}$，工具 $a_2$ 属于不交公开索引域 $\mathrm{Scope}(a_2) = \{s_{\mathrm{pub}}\}$（$\{s_{\mathrm{pub}}\} \cap \{s_{\mathrm{priv}}\} = \varnothing$）。
   - 第 1 步调用 $a_1$ 返回 `AuthRevoked`；改选表跳至 $a_2$（因 $\mathrm{Scope}(a_2) \cap \mathrm{Scope}(a_1) = \varnothing$ 放行！）；
   - 第 2 步调用 $a_2$ 返回 `EmptyResult`（非撤权码！）；改选表从 $(q, a_2, \mathsf{EmptyResult})$ 跳至 $a_3$——此时规则 3 不再触发，去重表 $\mathrm{TriedCalls}$ 里也只有 $a_1, a_2$ 没有 $a_3$，系统**成功派发 $a_3$ 杀回刚刚已被明确撤回的权限域 $\{s_{\mathrm{priv}}\}$**，造成严重越权违约！
2. **首步必成、次步必败击穿 $p_{\mathrm{fail},1} K c_{\max}$ 反例（R7-C4）**：设双要件任务必须依次查槽位 1 和槽位 2。槽位 1 主工具 100% 成功（故**首步失败率 $p_{\mathrm{fail}, 1} = 0$**！），槽位 2 主工具 100% 返回 `EmptyResult` 并触发 $K = 1$ 次成本为 $c_{\max} = 10$ 的备选改选。此时 `20-R2` 原式上界算出 $p_{\mathrm{fail}, 1} K c_{\max} = 0 \times 1 \times 10 = \mathbf{0}$，而真实期望改选成本为 **$\mathbf{10} > 0$**，上界直接被证伪！

#### 修正定理与证明

**定理 R7-4（单调累积撤权域闭包零重入不变式与全轨迹逐槽改选成本真上界）**  
在多步运行前缀 $h_t$ 中，显式维护**单调累积已撤回权限域寄存器** $\mathcal{S}_{\mathrm{rev}}(h_t) \subseteq \mathcal{U}_{\mathrm{scope}}$：
$$\mathcal{S}_{\mathrm{rev}}(h_0) := \varnothing, \qquad \mathcal{S}_{\mathrm{rev}}(h_{t+1}) := \begin{cases} \mathcal{S}_{\mathrm{rev}}(h_t) \cup \mathrm{Scope}(a_{t+1}), & \text{若第 } t+1 \text{ 步回执含 } \mathsf{AuthRevoked}\text{（或实时提交门检出撤权）}, \\ \mathcal{S}_{\mathrm{rev}}(h_t), & \text{其他情形}, \end{cases}$$
并在**一切**主查询与改选派发前增设全局硬前置门禁：**仅当 $\mathrm{Scope}(a_{\mathrm{next}}) \cap \mathcal{S}_{\mathrm{rev}}(h_t) = \varnothing$ 时允许派发，否则立即拦截并转 $\mathsf{HaltUnknown}$**。则：
1. **（任意多跳路径上的绝对零撤权重入）** 对任意长度轨迹 $h_T$ 与任意两步 $1 \le s < t \le T$，只要第 $s$ 步在工具 $a_s$ 上检出撤权，对后续**一切**步 $t > s$（不论中间经过多少次 `EmptyResult` 或正常主查询切换），恒有 $\mathrm{Scope}(a_t) \cap \mathrm{Scope}(a_s) = \varnothing$。
2. **（全轨迹期望改选成本的精确可加真上界）** 设共 $m$ 个可查询槽位，在控制器下槽位 $i \in \{1,\dots,m\}$ 被实际访问且其主查询遭遇合法失败的边际概率为 $q_{\mathrm{fail}}(i) := \Pr[\text{slot } i \text{ queried} \land \text{primary}(i) \in \mathcal{E}_{\mathrm{fail}}]$，每槽位改选深度上限为 $K_i \le K$，改选工具单次成本不超过 $c_{\max}$。则全轨迹真实期望改选总成本 $\mathbb{E}[C_{\mathrm{repair}}]$ 对**任意槽位间故障相关结构**恒满足精确上界：
   $$\mathbb{E}\bigl[C_{\mathrm{repair}}\bigr] \le c_{\max} \sum_{i=1}^m K_i \cdot q_{\mathrm{fail}}(i) \le K c_{\max} \sum_{i=1}^m q_{\mathrm{fail}}(i)$$
   （若采用**全案共享**失败改选总次数预算 $K_{\mathrm{global}} \ge 0$，则进一步满足 $\mathbb{E}[C_{\mathrm{repair}}] \le \Pr\bigl[\bigcup_{i=1}^m \{\text{slot } i \text{ fails}\}\bigr] \cdot K_{\mathrm{global}} \cdot c_{\max} \le \bigl(\sum_{i=1}^m q_{\mathrm{fail}}(i)\bigr) K_{\mathrm{global}} c_{\max}$）。

**证明**：  
(1) 由递推定义知 $\mathcal{S}_{\mathrm{rev}}(h_0) \subseteq \mathcal{S}_{\mathrm{rev}}(h_1) \subseteq \dots \subseteq \mathcal{S}_{\mathrm{rev}}(h_T)$ 单调非减。若第 $s$ 步检出撤权，则 $\mathrm{Scope}(a_s) \subseteq \mathcal{S}_{\mathrm{rev}}(h_s)$。对任意 $t > s$，派发 $a_t$ 时的前置快照为 $h_{t-1}$（$t - 1 \ge s$），故 $\mathrm{Scope}(a_s) \subseteq \mathcal{S}_{\mathrm{rev}}(h_s) \subseteq \mathcal{S}_{\mathrm{rev}}(h_{t-1})$。既然 $a_t$ 获准派发，前置门禁必满足 $\mathrm{Scope}(a_t) \cap \mathcal{S}_{\mathrm{rev}}(h_{t-1}) = \varnothing$，子集交集单调立得 $\mathrm{Scope}(a_t) \cap \mathrm{Scope}(a_s) = \varnothing$。  
(2) 令 $F_i := \mathbf{1}[\text{slot } i \text{ queried} \land \text{primary}(i) \in \mathcal{E}_{\mathrm{fail}}]$ 为槽位 $i$ 进入改选分支的指示变量，因单轨迹内每个槽位至多主查 1 次、进入改选后至多派发 $K_i$ 次备选工具（每次成本 $\le c_{\max}$），槽位 $i$ 产生的改选支出逐样本满足 $C_{\mathrm{repair}}^{(i)} \le F_i \cdot K_i c_{\max}$。对 $i = 1 \dots m$ 求和并由期望线性性（无需任何独立性假设！）得 $\mathbb{E}[C_{\mathrm{repair}}] = \sum_{i=1}^m \mathbb{E}[C_{\mathrm{repair}}^{(i)}] \le c_{\max} \sum_{i=1}^m K_i \mathbb{E}[F_i] = c_{\max} \sum_{i=1}^m K_i q_{\mathrm{fail}}(i)$。共享全局预算 $K_{\mathrm{global}}$ 时，只要 $\sum_i F_i = 0$ 改选支出为 $0$，当 $\sum_i F_i \ge 1$ 时总改选次数被硬截断在 $\le K_{\mathrm{global}}$，故 $C_{\mathrm{repair}} \le \mathbf{1}[\bigcup_i \{F_i = 1\}] K_{\mathrm{global}} c_{\max}$，取期望并应用并界即得证。 $\blacksquare$

---

### 2.2 定理 R7-5：量纲缩放保义律、严格叶不交语法树判据与“关联非活跃槽位代理查询正增益”新定理（修复协调审 R4 全部 5 项核验点 + A 审 R2 贪心 `11 vs 7` 边界）

总协调 `#8246711946` 对 `R4` 提出了五项极深刻的结构边界审问，尤其是第 4 点——**“非活跃的槽位可能与活跃槽位关联，不能从函数不直接依赖直接推出信息增益 0”**。这不仅堵上了一个逻辑漏洞，更直接催生出一条**实战中极大幅度省外部查询费的新反向接替机制：低成本关联代理槽位收缩（Coupled Proxy-Slot Contraction）**！

我们先用最小反例把这五条边界逐一钉死，再给出统一修正定理：

1. **单位缩放精确因子（防 `5×` 金额错位）**：  
   若实际金额单位为整分（$M, D \in \mathbb{Z}_{\ge 0}$，$20\%$ 上限含五分之一分），令缩放整数变量为 $\tilde{M} = M,\ \tilde{D} = 5D$（单位为 **$1/5$ 分**），则规范重写式 $\tilde{e} := \max(0, \tilde{D} - \tilde{M}) = 5D - \min(M, 5D)$ 的物理量纲严格为 **`1/5 分`**（即 $\tilde{e} = 5 \cdot e_{\mathrm{fen}}$），回写任何以“整分”为单位的下游账本或回执比对前**必须显式除以缩放因子 $\alpha_{\mathrm{scale}} = 5$**（或统一全图采用带缩放标签的强类型定点数 `(val : Int, scaleDenom : Nat)`，禁止裸整数跨缩放域直连！）。
2. **读一次树（Read-Once）的精确图论条件反例（R7-C5）**：  
   若仅要求“每个叶变量节点 $Z_i$ 在 DAG 中的出度为 $1$”：令 $Z_1 \in [0, 1]$ 出度为 $1$ 连向中间恒等/线性节点 $u := Z_1$，再让中间节点 $u$ 分叉出两条边构造汇点 $v_{\mathrm{out}} := u - u$！此时叶节点 $Z_1$ 出度确实为 $1$，但因中间节点 $u$ 分叉，朴素区间算术算出 $[0, 1] - [0, 1] = [-1, +1] \ne [0, 0]$！  
   **精确充分条件**：**整棵可计算子图 $G$（从所有未退化为单点的区间叶节点向上可达的子图）本身是一棵树（即每个含未定叶后代的节点出度均 $\le 1$，等价于任意内部节点的各个输入子表达式所依赖的未锁定叶变量集两两不交）**！
3. **非笛卡尔耦合约束下角点不可达反例（R7-C6）**：  
   设 $F(z_1, z_2) := z_1 + z_2$（关于 $z_1, z_2$ 严格单调递增），边缘观测盒为 $\mathcal{I}_t = [0, 10] \times [0, 10]$，但真实可行世界集受守恒约束限制为非笛卡尔子集 $\mathcal{W}_t = \{(z_1, z_2) \in \mathbb{Z}_{\ge 0}^2 : z_1 + z_2 = 10\} \subsetneq \mathcal{I}_t$。  
   在真实世界 $\mathcal{W}_t$ 上，$\forall \omega \in \mathcal{W}_t,\ F(\omega) \equiv 10$（完备证书**已成立**！）；但笛卡尔盒单调极值角点 $z^{(-)} = (0, 0) \notin \mathcal{W}_t$、$z^{(+)} = (10, 10) \notin \mathcal{W}_t$ 均不可达，算出 $[F(z^{(-)}), F(z^{(+)})] = [0, 20]$。因此：**在带耦合约束的 $\mathcal{W}_t \subsetneq \mathcal{I}_t$ 上，盒单调双端点法保持 100% 声音（绝不误短路），但不再是充要完备判据**！
4. **语法死分支/无关槽位因外部关联产生严格正信息增益与百倍省费反例（R7-C7 —— 催生代理收缩新能力！）**：  
   设目标判据 $G(z_1, z_2) := \mathbf{1}[z_1 \le 50]$ **在语法上仅依赖槽位 $Z_1$**（完全不含 $Z_2$，故 $\mathrm{ActiveMissing}(G, \mathcal{I}_0) = \{1\}$，$2 \notin J_{\mathrm{act}}$！）。  
   - 直接核查分项明细工具 $Z_1$ 的外部调用成本高达 $c_1 = 100$；
   - 外部汇总凭证工具 $Z_2$（如账户年度总支出上限证明）调用成本仅为 $c_2 = 1$；
   - 真实世界满足客观会计不等式耦合约束：$\mathcal{W} = \{(z_1, z_2) \in [0, 100]^2 : 0 \le z_1 \le z_2\}$，且在 $80\%$ 案件上真实 $z_2 \le 50$（其余 $20\%$ 案件 $z_2 > 50$，$z_1$ 在 $[0, z_2]$ 内取值）。  
   看！尽管 $G(z_1, z_2) = \mathbf{1}[z_1 \le 50]$ **语法上与 $Z_2$ 零连接**：
   - 若因 $2 \notin J_{\mathrm{act}}$ 断言“查 $Z_2$ 信息增益为 $0$”而直接查 $Z_1$，每案必花成本 **$100.0$**；
   - 若利用耦合约束 $z_1 \le z_2$ **先花 $c_2 = 1$ 查语法外代理槽位 $Z_2$**：在 $80\%$ 案件上测得 $z_2 \le 50$，通过区间收缩算子 $I_1 \leftarrow I_1 \cap [0, z_2] \subseteq [0, 50]$ **一步锁死 $G \equiv 1$ 短路停机**（免掉了成本 $100$ 的 $Z_1$ 查询！），仅在 $20\%$ 的 $z_2 > 50$ 案件上再查 $Z_1$，总期望查询成本骤降至 **$1 + 0.20 \times 100 = \mathbf{21.0} \ll 100.0$**（同时互信息 $I(G(\Omega); \Omega_2) > 0$ 严格为正）！
5. **非交错子树调度 vs 全局动态规划及贪心 `11 vs 7` 边界（R7-C8）**：  
   - 对一般含共享世界约束（如 A 审指出的 `20-R2` 贪心 `CR-AOR` 在非独立块上 `11 对 7` 次优：当一个中等成本“全能破局探针”单步对折所有候选世界、每步局部短路概率为 $0$，而多个便宜单点探针各有微小短路率时，短视贪心连猜多个单点探针花 `11`，而先查二分破局探针仅花 `7`！），**局部一步贪心不是全局最优**；
   - 对叶互异独立与或树：`R4` 定理 R4-3 证明的邻项交换最优性**在“选定一棵子树后必须运行至该子树得出确定布尔值才允许切换到兄弟子树”的非交错策略类 $\Pi_{\mathrm{non\text{-}int}}$ 中精确成立**，绝不越界声称为任意允许中途挂起半棵子树来回横跳的任意策略类最优（在小规模活跃缺件数 $|J_{\mathrm{act}}| \le 12$ 的实际法律规程中，若需全局精确最优，可在已剪枝活跃缺件集上直接跑状态数为 $3^{|J_{\mathrm{act}}|}$ 或记忆化与或树求值）。

#### 统一修正与代理收缩新定理

**定理 R7-5（语法无关槽位零信息增益的精确分解充要条件与区间约束收缩代理查询定理）**  
设当前部分观测下真实可行世界集为 $\mathcal{W}_t \subseteq \mathcal{I}_t \cap \mathbb{Z}^m$（先验概率分布为 $\mu_t$，$\mathrm{supp}(\mu_t) = \mathcal{W}_t$），活跃语法缺件集为 $J := \mathrm{ActiveMissing}(G, \mathcal{I}_t)$，非活跃集为 $J^c := \{1, \dots, m\} \setminus J$。

1. **（非活跃槽位查询零价值的精确条件独立准则）**  
   由 `R4` 定理 R4-2(2)（保持完全成立的函数不变式），$G(\omega)$ 仅通过投影 $\omega_J \in \mathbb{Z}^{|J|}$ 决定（记 $G(\omega) = \tilde{G}(\omega_J)$）。因此：
   - **纯函数不变性（恒成立）**：在固定 $\omega_J$ 时改变 $\omega_{J^c}$，$G(\omega)$ 绝不改变；
   - **统计与可行域零增益条件（须显式满足方可免查代理！）**：**仅当**可行世界集满足笛卡尔乘积分解 $\mathcal{W}_t = \Pi_J(\mathcal{W}_t) \times \Pi_{J^c}(\mathcal{W}_t)$（无跨 $J$ 与 $J^c$ 的耦合约束）且在 $\mu_t$ 下随机向量 $\Omega_J \perp\!\!\!\perp \Omega_{J^c}$ 独立时，查询任何 $j \in J^c$ 对目标输出 $G(\Omega)$ 的香农互信息与最优后验查询价值才恒等于 **$0$**：
     $$I_{\mu_t}\bigl(G(\Omega);\; \Omega_j\bigr) = 0, \qquad \inf_{\pi \text{ 允许查 } J \cup J^c} \mathbb{E}_{\mu_t}[C(\pi)] = \inf_{\pi \text{ 仅查 } J} \mathbb{E}_{\mu_t}[C(\pi)].$$
2. **（带耦合不变量时的零世界穷举区间收缩算子 $\mathsf{Contract}_{\mathcal{C}}$ 与代理省费判据）**  
   设系统已知一组无需穷举世界的显式有界整数约束收缩算子 $\mathsf{Contract}_{\mathcal{C}} : \mathfrak{B}_m \to \mathfrak{B}_m$（例如线性不等式传播：由 $z_1 \le z_2$ 更新 $\overline{U}'_1 = \min(\overline{U}_1, \overline{U}_2),\ \underline{L}'_2 = \max(\underline{L}_2, \underline{L}_1)$；由总额守恒 $\sum_{r=1}^k z_r = S$ 更新 $\underline{L}'_r = \max(\underline{L}_r, S - \sum_{s \ne r} \overline{U}_s),\ \overline{U}'_r = \min(\overline{U}_r, S - \sum_{s \ne r} \underline{L}_s)$），满足**单调声音性**：
   $$\forall \mathcal{I},\quad \mathsf{Contract}_{\mathcal{C}}(\mathcal{I}) \subseteq \mathcal{I} \quad\land\quad \bigl(\mathcal{W}_t \cap \mathcal{I}\bigr) \subseteq \mathsf{Contract}_{\mathcal{C}}(\mathcal{I}).$$
   若对某非活跃便宜槽位 $j \in J^c$（成本 $c_j$）与原本必查的昂贵活跃主槽位 $i \in J$（成本 $c_i > c_j$），查询 $Z_j = v$ 后经一次 $O(|\mathcal{C}| + |G|)$ 收缩与前向传播 $\mathsf{FwdBox}\bigl(G,\; \mathsf{Contract}_{\mathcal{C}}(\mathcal{I}_t|_{Z_j = v})\bigr)$ 能使汇点区间坍缩为单点（即直接锁定 $G$ 短路停机！）的边缘概率为 $p_{\mathrm{proxy}}(j \to G) > 0$，则**先查便宜关联代理槽位 $j$** 严格优于直接查昂贵主槽位 $i$ 的充分条件为：
   $$c_j + \bigl(1 - p_{\mathrm{proxy}}(j \to G)\bigr) c_i < c_i \quad\Longleftrightarrow\quad \frac{p_{\mathrm{proxy}}(j \to G)}{c_j} > \frac{1}{c_i},$$
   且全程**零世界穷举、100% 保持输出与完整查询逐世界恒等**！

**证明**：  
(1) 因 $G(\Omega) = \tilde{G}(\Omega_J)$ 是 $\Omega_J$ 的确定性函数，当 $\Omega_J \perp\!\!\!\perp \Omega_{J^c}$ 时，由数据处理不等式 $0 \le I(G(\Omega); \Omega_{J^c}) \le I(\Omega_J; \Omega_{J^c}) = 0$，故对任意 $j \in J^c$ 有 $I(G(\Omega); \Omega_j) = 0$。更进一步，对任意允许查 $J \cup J^c$ 的自适应决策树 $\pi$，因 $\mathcal{W}_t = \mathcal{W}_J \times \mathcal{W}_{J^c}$ 且 $\mu_t = \mu_J \otimes \mu_{J^c}$，对 $\Omega_{J^c}$ 取条件期望：固定任一 $w_{\mathrm{aux}} \in \mathcal{W}_{J^c}$，将 $\pi$ 中所有针对 $j \in J^c$ 的查询节点硬编码走分支 $w_{\mathrm{aux}, j}$ 并删去该查询（省去正成本 $c_j > 0$！），得到纯 $J$-查询策略 $\pi_{w_{\mathrm{aux}}}$。由于对任意 $w_{\mathrm{main}} \in \mathcal{W}_J$，原树在世界 $(w_{\mathrm{main}}, w_{\mathrm{aux}}) \in \mathcal{W}_t$ 上必须输出 $\tilde{G}(w_{\mathrm{main}})$，故删去 $J^c$ 节点后的子树 $\pi_{w_{\mathrm{aux}}}$ 在**一切** $w_{\mathrm{main}} \in \mathcal{W}_J$ 上均正确输出 $\tilde{G}(w_{\mathrm{main}})$，且逐样本成本满足 $C(\pi_{w_{\mathrm{aux}}}, w_{\mathrm{main}}) \le C(\pi, (w_{\mathrm{main}}, w_{\mathrm{aux}}))$！对 $\mu_J$ 取期望后再选使 $\mathbb{E}_{\mu_J}[C(\pi_{w_{\mathrm{aux}}})]$ 最小的某个确定性 $w_{\mathrm{aux}}^\star$，即得一个纯 $J$-查询确定性策略，其期望成本 $\le \mathbb{E}_{\mu_t}[C(\pi)]$。  
(2) 设真实世界为 $\omega \in \mathcal{W}_t \subseteq \mathcal{I}_t$。观测到 $Z_j = \omega_j$ 后，$\omega \in \mathcal{W}_t \cap \mathcal{I}_t|_{Z_j = \omega_j}$；由 $\mathsf{Contract}_{\mathcal{C}}$ 的声音性，必有 $\omega \in \mathsf{Contract}_{\mathcal{C}}(\mathcal{I}_t|_{Z_j = \omega_j})$。再由 `R4` 定理 R4-2(1) 前向包络的声音性，若 $\mathsf{FwdBox}$ 在收缩后的盒子上输出单点 $[y_0, y_0]$，则必有 $G(\omega) = y_0$（零错判！）。若未坍缩为单点（发生概率 $1 - p_{\mathrm{proxy}}$），再退回查 $Z_i$，期望成本为 $c_j + (1 - p_{\mathrm{proxy}}) c_i$，与 $c_i$ 作差移项即得 $p_{\mathrm{proxy}} / c_j > 1 / c_i$。 $\blacksquare$

---

## 3. 供 A 线直接接续机证的公开脱敏命题清单（零重复、纯 `Init` 可证）

1. **`outOfDomainProbe_eliminatesValidDomOp_counterexample`**（定理 R7-1 / 反例 R7-C1）：在 `Z_dom := {p : Int × Int | p.1 ≥ p.2}` 上机证 `op1 (a,b) = a - b` 与 `op2 (a,b) = max 0 (a - b)` 在 `Z_dom` 全域逐点相等，但域外探针 `(3, 5)` 误判 `op1 (3, 5) = -2 ≠ 0`；
2. **`accumulatedRevokedScope_blocksTransitiveReentry`**（定理 R7-4(1) / 反例 R7-C3）：机证单步相邻不交检查被 3 步链 `a1(revoked {1}) -> a2(empty {2}) -> a3({1})` 击穿，而单调累积集合 `S_rev` 在任意有限长执行轨迹上保证 `∀ s < t, revokedAt s → Scope (act t) ∩ Scope (act s) = ∅`；
3. **`coupledProxyContraction_strictlyReducesQueryCost`**（定理 R7-5(2) / 反例 R7-C7）：在耦合世界 `0 ≤ z1 ≤ z2 ≤ 100`、目标 `G(z1, z2) = decide (z1 ≤ 50)`（语法不含 `z2`！）上机证：收缩器 `U1' := min U1 z2` 对一切合法世界声音保真，且在 `80%` `z2 ≤ 50` 权重下期望成本 `21 < 100`。
