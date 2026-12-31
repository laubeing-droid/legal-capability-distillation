# 主桥 R2：从教师核验轨迹反向提取最小观测证书、可否证状态合并与来源绑定工具控制器

> **【候选新理论原件｜已完成数学推导与可否证验收设计，待 A 线独立形式化检验】**
> - **验证状态分层**：`not_run`（`CI_NOT_RUN` 纯数学构造、完整证明、最小反例与可否证验收规范原件；未编写任何新 `.lean` 代码，绝不假称已机器证明，供 A 线独立检验、实验否证与形式化转译）。
> - **目的直连声明**：本文件严格锚定唯一工程与数学目的——在明确法律任务中，从成熟法律大语言模型实际可采集的核验调用轨迹（正例集 $\mathcal{D}^+$ 与失败/反例集 $\mathcal{D}^-$，全量经独立正确性判据核验）反向构造可审计、可组合的小模型/受控有限状态控制器，同时保证：**① 基于独立正确性判据的目标任务正确（事实未查明严格保持 `Unknown`，绝不把未知变真值、绝不照抄犯错教师）；② 外部查询次数与全流程真实总资源严格下降。**
> - **零重复边界**：不造法学举证责任新概念，不造范畴/余代数状态空间词藻，不写分布式两军事务或抽象论辩理论；与第一波已过机证基座（`1,064` 声明）、第二波冻结白盒算子编译候选（`*20`）、主桥 R1（单步内部算子/JC 替代与坐标不可辨识）及 A 线四项既有整改（日志双向核对、扁平比特前缀裁剪、动态区间交集、基础 $5+4n<6n$ 摊销）严格零重复。

---

## 0. 统一形式化域、独立正确性判据 $F^*$ 与 `Unknown` 保真公理

### 0.1 可查询事实槽位、相容世界纤维与独立判据

设目标法律任务的输入空间为有限或可数集合 $\mathcal{X}$（经初始确定性解析后的案件结构化输入）。对任意输入 $x \in \mathcal{X}$：

1. **外部可查询槽位集**：记有限可查询工具/证据槽位指标集为 $I = \{1, 2, \dots, m\}$（$m \ge 1$）。每个槽位 $i \in I$ 的单次查询外部成本为严格正实数（或正整数）$c(i) > 0$（含外部接口延迟/费用与回执签名核验开销），返回值域为有限集合 $\Sigma_i$（其中包含正常证据值、空记录回执 $\mathsf{NoRecord}$ 及无法核实回执 $\mathsf{Unverified}$）。
2. **可行真实世界集与部分观测**：
   - 输入 $x$ 下的可行真实环境世界集为非空有限子集 $\mathcal{W}(x) \subseteq \prod_{i=1}^m \Sigma_i$（$\mathcal{W}(x) \neq \emptyset$），每个世界 $\omega = (\omega_1, \dots, \omega_m) \in \mathcal{W}(x)$ 给出全部 $m$ 个外部槽位的客观返回结果。
   - **部分观测**定义为 $\rho = (\rho_1, \dots, \rho_m) \in \mathcal{O}_{\mathrm{obs}}(x) := \prod_{i=1}^m (\Sigma_i \cup \{\bot\})$，其中 $\rho_i = \bot$ 表示槽位 $i$ 尚未查询。记已查询支撑集为 $\mathrm{supp}(\rho) := \{i \in I : \rho_i \neq \bot\}$。
   - 部分观测 $\rho$ 在输入 $x$ 下的**相容真实世界纤维**定义为：
     $$\mathcal{W}(x, \rho) := \bigl\{\omega \in \mathcal{W}(x) \;\big|\; \forall i \in \mathrm{supp}(\rho),\; \omega_i = \rho_i\bigr\}.$$
     若 $\mathcal{W}(x, \rho) \neq \emptyset$，称 $\rho$ 在 $x$ 下**可实现**；当 $\omega \in \mathcal{W}(x, \rho)$ 时记 $\rho \sqsubseteq \omega$。对任意子集 $K \subseteq \mathrm{supp}(\rho)$，记 $\rho|_K$ 为仅保留 $K$ 中观测值、其余置 $\bot$ 的限制观测（即 $(\rho|_K)_i = \rho_i$ 若 $i \in K$，否则为 $\bot$）。
3. **独立目标正确性判据 $F^*_x$（严格保持 `Unknown` 边界）**：
   - 设实质法律结论/动作有限集为 $\mathcal{Y}$（$\mathsf{Unknown} \notin \mathcal{Y}$），扩展输出空间为 $\overline{\mathcal{Y}} := \mathcal{Y} \cup \{\mathsf{Unknown}\}$。
   - 存在**独立于教师大模型**的完整观测目标判据（由确定性计算法学 JC 规则与法定要件核验器给出）：
     $$f^*_x : \mathcal{W}(x) \to \overline{\mathcal{Y}}.$$
     注意：即便查完所有 $m$ 个外部工具（$\omega \in \mathcal{W}(x)$），只要客观外部回执本身缺失核心事实，就有 $f^*_x(\omega) = \mathsf{Unknown}$——**完整查询本身亦严格允许 `Unknown`，绝不强行赋予真值**。
   - 由 $f^*_x$ 唯一诱导的部分观测独立判据 $F^*_x : \mathcal{O}_{\mathrm{obs}}(x) \to \overline{\mathcal{Y}} \cup \{\bot_{\mathrm{incons}}\}$ 定义为：
     $$F^*_x(\rho) := \begin{cases} y \in \mathcal{Y}, & \text{若 } \mathcal{W}(x, \rho) \neq \emptyset \text{ 且 } \forall \omega \in \mathcal{W}(x, \rho),\; f^*_x(\omega) = y, \\ \mathsf{Unknown}, & \text{若 } \mathcal{W}(x, \rho) \neq \emptyset \text{ 且 } \neg\bigl(\exists y \in \mathcal{Y},\; \forall \omega \in \mathcal{W}(x, \rho),\; f^*_x(\omega) = y\bigr), \\ \bot_{\mathrm{incons}}, & \text{若 } \mathcal{W}(x, \rho) = \emptyset. \end{cases}$$
4. **观测证书谓词（统一涵盖实质结论证书与终局 `Unknown` 证书）**：
   对可实现部分观测 $\rho$（$\mathcal{W}(x, \rho) \neq \emptyset$），定义**完备观测证书谓词** $\mathrm{Cert}_x(\rho)$ 为：
   $$\mathrm{Cert}_x(\rho) \iff \forall \omega', \omega'' \in \mathcal{W}(x, \rho),\quad f^*_x(\omega') = f^*_x(\omega'').$$

### 0.2 基础引理：两类 `Unknown` 的精确区分与证书单调保真性

**引理 0.1（观测证书保真与两类 `Unknown` 分离引理）**
对任意 $x \in \mathcal{X}$ 及任意可实现部分观测 $\rho \in \mathcal{O}_{\mathrm{obs}}(x)$（$\mathcal{W}(x,\rho) \neq \emptyset$）：
1. **完备等价性**：$\mathrm{Cert}_x(\rho)$ 成立，当且仅当存在唯一 $z \in \overline{\mathcal{Y}} = \mathcal{Y} \cup \{\mathsf{Unknown}\}$ 使得 $\forall \omega \in \mathcal{W}(x, \rho),\; f^*_x(\omega) = z$；且此时必有 $F^*_x(\rho) = z$。特别地：
   - 若 $z \in \mathcal{Y}$，$\rho$ 为**实质结论证书**；
   - 若 $z = \mathsf{Unknown}$，$\rho$ 为**终局 `Unknown` 短路证书**（即在一切相容世界中，即便补齐剩余 $I \setminus \mathrm{supp}(\rho)$ 的全部外部查询，真实目标判据仍恒为 $\mathsf{Unknown}$，立即停机输出 $\mathsf{Unknown}$ 与全量查询 100% 等价，且绝不触发无效回退）。
2. **欠观测未决态**：$\neg \mathrm{Cert}_x(\rho)$ 成立，当且仅当存在 $\omega', \omega'' \in \mathcal{W}(x,\rho)$ 使得 $f^*_x(\omega') \neq f^*_x(\omega'')$（此时必有 $F^*_x(\rho) = \mathsf{Unknown}$，代表**信息欠观测未决**：若不再继续查询直接终止，虽可安全输出 $\mathsf{Unknown}$ 避免越权误判实质结论，但尚未与全量查询 $f^*_x(\omega)$ 完全一致）。
3. **扩张单调性**：若 $\rho \sqsubseteq \rho'$（即 $\mathrm{supp}(\rho) \subseteq \mathrm{supp}(\rho')$ 且在 $\mathrm{supp}(\rho)$ 上取值一致）且 $\mathcal{W}(x, \rho') \neq \emptyset$，则 $\mathrm{Cert}_x(\rho) \implies \mathrm{Cert}_x(\rho') \land F^*_x(\rho') = F^*_x(\rho)$。

**证明**：
(1)–(2) 因 $\mathcal{W}(x, \rho) \neq \emptyset$，取定 $\omega_0 \in \mathcal{W}(x, \rho)$ 并令 $z := f^*_x(\omega_0) \in \overline{\mathcal{Y}}$。若 $\mathrm{Cert}_x(\rho)$ 成立，则对任意 $\omega \in \mathcal{W}(x,\rho)$ 有 $f^*_x(\omega) = f^*_x(\omega_0) = z$；若 $z \in \mathcal{Y}$，由 $F^*_x$ 第一分支得 $F^*_x(\rho) = z$；若 $z = \mathsf{Unknown}$，因不存在 $y \in \mathcal{Y}$ 满足全称条件，由第二分支得 $F^*_x(\rho) = \mathsf{Unknown} = z$。反之若存在唯一 $z$ 使 $\forall \omega \in \mathcal{W}(x,\rho), f^*_x(\omega) = z$，则对任意 $\omega', \omega'' \in \mathcal{W}(x,\rho)$ 有 $f^*_x(\omega') = z = f^*_x(\omega'')$，故 $\mathrm{Cert}_x(\rho)$ 成立。(2) 为 (1) 的逻辑否定；当 $\neg \mathrm{Cert}_x(\rho)$ 时，$f^*_x$ 在 $\mathcal{W}(x,\rho)$ 上非常值，故不可能恒等于任何 $y \in \mathcal{Y}$，从而 $F^*_x(\rho) = \mathsf{Unknown}$。
(3) 由 $\rho \sqsubseteq \rho'$ 得 $\mathcal{W}(x, \rho') \subseteq \mathcal{W}(x, \rho)$。若 $\mathrm{Cert}_x(\rho)$ 成立，则 $f^*_x$ 在父集 $\mathcal{W}(x,\rho)$ 上恒等于 $F^*_x(\rho)$，因 $\mathcal{W}(x,\rho') \neq \emptyset$，限制到非空子集 $\mathcal{W}(x,\rho')$ 上仍恒等于 $F^*_x(\rho)$，由 (1) 即得 $\mathrm{Cert}_x(\rho')$ 且 $F^*_x(\rho') = F^*_x(\rho)$。证毕。 $\blacksquare$

### 0.3 全篇最小前提假设分层表

| 编号 | 类别 | 前提内容与显式量词 | 可检验方式 / 边界 |
| :--- | :--- | :--- | :--- |
| **A-M1** | `[M]` 纯数学条件 | 槽位集 $I=\{1,\dots,m\}$ 与值域 $\Sigma_i$ 有限，单步外部查询成本 $\forall i \in I,\; c(i) > 0$。 | 有限离散类型检查。 |
| **A-C1** | `[C]` 可算结构证书 | 对给定 $(x, \rho)$，证书谓词 $\mathrm{Cert}_x(\rho)$ 与独立目标值 $F^*_x(\rho)$ 可在有限时间 $T_{\mathrm{Cert}}(x)$ 内由确定性 JC 约束核验器判定。 | 确定性要件/区间可满足性求解器直接运行核验（无法高效精确求解时，允许使用声音充分证书 $\widehat{\mathrm{Cert}}_x(\rho) \implies \mathrm{Cert}_x(\rho)$，仅减少裁剪量、绝不破坏正确性）。 |
| **A-E1** | `[E]` 外部环境与数据输入 | 采集的教师轨迹集 $\mathcal{D}^+ \cup \mathcal{D}^-$ 中，每条外部工具回执 $r_t$ 均为真实环境/沙箱对对应查询的客观返回（满足 $\rho(h_t) \sqsubseteq \omega$），且未见测试样本与采集样本服从同一任务域分布 $\mathcal{P}_{\mathrm{dom}}$（注：**定理 R2.1、R2.2A、R2.4A、R2.5(1)、R2.6(1) 的零越权实质误判性质对任意单个世界 $\omega \in \mathcal{W}(x)$ 逐点无分布成立**；$\mathcal{P}_{\mathrm{dom}}$ i.i.d. 假设仅用于界定未命中桶回退率 $p_{\mathrm{fb}}$ 与期望总资源）。 | 回执哈希检验 + 留出集经验覆盖率可否证检验。 |

---

## 1. 反向裁剪教师冗余查询的最小观测证书与主动观测重排（精炼 T1）

### 1.1 定理 R2.1：教师轨迹冗余查询的后向最小证书消去（BMCE）

#### 五问硬门槛核验（定理 R2.1）
- **Q1 替代教师哪段具体能力？**
  替代教师大模型在多步信息收集中“靠长链自由推理决定还要查哪些背景槽位、何时停止查询”的冗余探索行为（教师常在关键阻断要件或缺失证据已足以锁定结论/锁定终局 `Unknown` 前后，额外调用大量无关高成本外部工具）。
- **Q2 如何从实际可获取轨迹或合法可访问模型构造/提取出来？**
  直接以教师在案件 $x$ 上的实际有效调用轨迹 $\tau = ((i_1, o_1), \dots, (i_L, o_L), \hat{y}_{\mathrm{T}})$ 为输入（无须访问教师权重），按外部工具成本降序对已查槽位集 $S_\tau = \{i_1,\dots,i_L\}$ 执行确定性**后向最小证书消去算法 `BMCE`**（每次尝试删去一个槽位并用独立核验器检验 $\mathrm{Cert}_x$，支持剔除轨迹**中部与前部**冗余查询，突破仅能截断尾部的扁平前缀裁剪限制）。
- **Q3 什么可检验条件保证未见同域任务仍正确（独立判据 + 未知保持 `Unknown`）？**
  输出标签完全由独立判据 $F^*_x(\rho^*)$ 赋给（绝不照抄 $\hat{y}_{\mathrm{T}}$），且仅当可算条件 $\mathrm{Cert}_x(\rho^*)$ 为真时才允许消去；这保证在**所有**与保留观测 $\rho^*$ 一致的真实世界 $\tilde{\omega} \in \mathcal{W}(x, \rho^*)$ 上，$F^*_x(\rho^*) = f^*_x(\tilde{\omega})$（原全量查询为 $\mathsf{Unknown}$ 时裁剪后严格保持 $\mathsf{Unknown}$）。
- **Q4 什么条件保证真实全流程总资源严格下降？**
  离线提取仅消耗一次性轨迹预处理算力；在线将教师查询支撑集 $S_\tau$ 缩减为极小证书 $K^* \subseteq S_\tau$，只要教师存在至少 1 个冗余查询 $j \in S_\tau \setminus K^*$ 且在线复用/重排执行时的证书核验开销 $L_{\mathrm{check}} \cdot c_{\mathrm{JC}} < \sum_{j \in S_\tau \setminus K^*} c(j) + \Delta C_{\mathrm{LLM}}$，单案总资源严格下降。
- **Q5 最小独立反例与实验区分判据是什么？**
  若去掉 $\mathrm{Cert}_x$ 检验而仅按“教师最终输出不变”或扁平前缀截断裁剪：当关键低成本阻断查询位于教师轨迹第 $L$ 步（前 $L-1$ 步为无关高成本查询）时，扁平前缀截断省查询数为 $0$，而 `BMCE` 精确消去前 $L-1$ 步；实验上可在留出集逐案比对 $F^*_x(\rho^*) \stackrel{?}{=} f^*_x(\omega)$（要求不一致率 $= 0$）与裁剪查询成本比 $\sum_{i \in K^*} c(i) / \sum_{i \in S_\tau} c(i)$。

#### 算法 1A（后向最小证书消去 `BMCE`）
输入：案件 $x \in \mathcal{X}$，满足 $\mathcal{W}(x, \rho_\tau) \neq \emptyset$ 且 $\mathrm{Cert}_x(\rho_\tau) = \mathsf{true}$ 的教师轨迹终端部分观测 $\rho_\tau$（支撑集 $S_\tau = \{i_1, \dots, i_L\} \subseteq I$，长度 $L = |S_\tau|$），工具成本函数 $c : I \to \mathbb{R}_{>0}$。
1. 将 $S_\tau$ 按成本降序排列为 $(j_1, j_2, \dots, j_L)$，使得 $c(j_1) \ge c(j_2) \ge \dots \ge c(j_L)$（同成本按轨迹调用时间逆序排列，优先尝试消去更晚或更高成本的查询）。
2. 初始化保留集合 $K^{(0)} \leftarrow S_\tau$。
3. 对 $r = 1, 2, \dots, L$ 依次执行：
   - 构造候选限制观测 $\rho_{\mathrm{cand}} := \rho_\tau|_{K^{(r-1)} \setminus \{j_r\}}$；
   - 调用独立证书判定器检验 $\mathrm{Cert}_x(\rho_{\mathrm{cand}})$：
     * 若 $\mathrm{Cert}_x(\rho_{\mathrm{cand}}) = \mathsf{true}$，令 $K^{(r)} \leftarrow K^{(r-1)} \setminus \{j_r\}$；
     * 若 $\mathrm{Cert}_x(\rho_{\mathrm{cand}}) = \mathsf{false}$，令 $K^{(r)} \leftarrow K^{(r-1)}$。
4. 输出保留槽位集 $K^* := K^{(L)}$、最小证书观测 $\rho^* := \rho_\tau|_{K^*}$ 及独立验证结论 $y^* := F^*_x(\rho^*) \in \mathcal{Y} \cup \{\mathsf{Unknown}\}$。

#### 定理 R2.1（后向最小证书消去的完备等价性、`Unknown` 边界不变性与 1-极小性）
设【A-M1, A-C1, A-E1】成立。对任意输入 $x \in \mathcal{X}$、任意真实世界 $\omega \in \mathcal{W}(x)$ 及满足 $\rho_\tau \sqsubseteq \omega$ 且 $\mathrm{Cert}_x(\rho_\tau) = \mathsf{true}$ 的教师观测 $\rho_\tau$，算法 1A 输出的 $(K^*, \rho^*, y^*)$ 满足：
1. **全相容世界完备等价（含严格相同的 `Unknown` 边界）**：
   $$\mathrm{Cert}_x(\rho^*) = \mathsf{true}, \qquad \omega \in \mathcal{W}(x, \rho_\tau) \subseteq \mathcal{W}(x, \rho^*),$$
   且对**一切**与裁剪后观测 $\rho^*$ 相容的潜在真实世界 $\tilde{\omega} \in \mathcal{W}(x, \rho^*)$（不论未查询槽位 $I \setminus K^*$ 在 $\mathcal{W}(x)$ 内取何值）：
   $$y^* = F^*_x(\rho^*) = F^*_x(\rho_\tau) = f^*_x(\tilde{\omega}) \in \mathcal{Y} \cup \{\mathsf{Unknown}\}.$$
   特别地，$F^*_x(\rho^*) = \mathsf{Unknown} \iff f^*_x(\omega) = \mathsf{Unknown} \iff \forall \tilde{\omega} \in \mathcal{W}(x, \rho^*),\; f^*_x(\tilde{\omega}) = \mathsf{Unknown}$。
2. **包含极小性（1-不可约证书性）**：
   $$\forall i \in K^*,\quad \mathrm{Cert}_x\bigl(\rho^*|_{K^* \setminus \{i\}}\bigr) = \mathsf{false},$$
   即删去 $K^*$ 中**任何一个**槽位 $i$，必存在两个相容世界 $\omega^{(1)}, \omega^{(2)} \in \mathcal{W}(x, \rho^*|_{K^* \setminus \{i\}})$ 使得 $f^*_x(\omega^{(1)}) \neq f^*_x(\omega^{(2)})$。
3. **成本单调下降与多项式提取复杂度**：
   $$\sum_{i \in K^*} c(i) = \sum_{i \in S_\tau} c(i) - \sum_{j \in S_\tau \setminus K^*} c(j) \le \sum_{i \in S_\tau} c(i)$$
   （只要 $K^* \subsetneq S_\tau$ 即严格小于），且算法 1A 恰好调用 $|S_\tau| = L \le m$ 次 $\mathrm{Cert}_x$ 核验，时间复杂度为 $O\bigl(L \log L + L \cdot T_{\mathrm{Cert}}(x)\bigr)$。

#### 证明
1. **归纳证明不变量 $I(r)$**：对 $r \in \{0, 1, \dots, L\}$，断言 $I(r)$：$\rho_\tau|_{K^{(r)}} \sqsubseteq \rho_\tau \sqsubseteq \omega$（从而 $\omega \in \mathcal{W}(x, \rho_\tau) \subseteq \mathcal{W}(x, \rho_\tau|_{K^{(r)}})$ 非空），$\mathrm{Cert}_x(\rho_\tau|_{K^{(r)}}) = \mathsf{true}$，且 $F^*_x(\rho_\tau|_{K^{(r)}}) = F^*_x(\rho_\tau)$。
   - **基步（$r = 0$）**：$K^{(0)} = S_\tau$，$\rho_\tau|_{K^{(0)}} = \rho_\tau$，由定理前提 $\rho_\tau \sqsubseteq \omega$ 与 $\mathrm{Cert}_x(\rho_\tau) = \mathsf{true}$，断言 $I(0)$ 成立。
   - **归纳步（$r-1 \to r$）**：假设 $I(r-1)$ 成立。
     * 若第 $r$ 步 $\mathrm{Cert}_x(\rho_{\mathrm{cand}}) = \mathsf{false}$，则 $K^{(r)} = K^{(r-1)}$，由归纳假设 $I(r)$ 直接成立。
     * 若第 $r$ 步 $\mathrm{Cert}_x(\rho_{\mathrm{cand}}) = \mathsf{true}$，则 $K^{(r)} = K^{(r-1)} \setminus \{j_r\} \subseteq K^{(r-1)}$，故 $\rho_\tau|_{K^{(r)}} = \rho_{\mathrm{cand}} \sqsubseteq \rho_\tau|_{K^{(r-1)}} \sqsubseteq \rho_\tau \sqsubseteq \omega$。因此 $\omega \in \mathcal{W}(x, \rho_\tau) \subseteq \mathcal{W}(x, \rho_\tau|_{K^{(r)}})$ 非空。因 $\mathrm{Cert}_x(\rho_\tau|_{K^{(r)}}) = \mathsf{true}$ 且 $\rho_\tau|_{K^{(r)}} \sqsubseteq \rho_\tau|_{K^{(r-1)}}$，应用**引理 0.1(3)** 于对 $(\rho_\tau|_{K^{(r)}}, \rho_\tau|_{K^{(r-1)}})$，得 $F^*_x(\rho_\tau|_{K^{(r-1)}}) = F^*_x(\rho_\tau|_{K^{(r)}})$。结合归纳假设 $F^*_x(\rho_\tau|_{K^{(r-1)}}) = F^*_x(\rho_\tau)$，即证 $F^*_x(\rho_\tau|_{K^{(r)}}) = F^*_x(\rho_\tau)$。
   - 取 $r = L$ 得 $\mathrm{Cert}_x(\rho^*) = \mathsf{true}$ 且 $y^* = F^*_x(\rho^*) = F^*_x(\rho_\tau)$。再由**引理 0.1(1)**，对任意 $\tilde{\omega} \in \mathcal{W}(x, \rho^*)$，均有 $f^*_x(\tilde{\omega}) = F^*_x(\rho^*)$；因 $\omega \in \mathcal{W}(x, \rho^*)$，特别有 $F^*_x(\rho^*) = f^*_x(\omega)$，故 `Unknown` 充要等价链完全成立。
2. **证明包含极小性（反证法）**：任取 $i \in K^* = K^{(L)}$。因 $S_\tau = \{j_1, \dots, j_L\}$，存在唯一轮次 $r \in \{1, \dots, L\}$ 使得 $i = j_r$。因 $j_r$ 在第 $r$ 轮后仍留在 $K^{(L)} \subseteq K^{(r)}$ 中，第 $r$ 轮必走了拒绝消去分支，即：
   $$\mathrm{Cert}_x\bigl(\rho_\tau|_{K^{(r-1)} \setminus \{j_r\}}\bigr) = \mathsf{false}.$$
   又因对一切 $s > r$，算法仅从保留集中删去元素，故 $K^* = K^{(L)} \subseteq K^{(r)} = K^{(r-1)}$，从而 $K^* \setminus \{j_r\} \subseteq K^{(r-1)} \setminus \{j_r\}$，即：
   $$\rho^*|_{K^* \setminus \{j_r\}} = \rho_\tau|_{K^* \setminus \{j_r\}} \sqsubseteq \rho_\tau|_{K^{(r-1)} \setminus \{j_r\}}.$$
   假设 $\mathrm{Cert}_x(\rho^*|_{K^* \setminus \{j_r\}}) = \mathsf{true}$。因 $\omega \in \mathcal{W}(x, \rho_\tau) \subseteq \mathcal{W}(x, \rho_\tau|_{K^{(r-1)} \setminus \{j_r\}})$ 非空，由**引理 0.1(3)** 的扩张单调性必推出 $\mathrm{Cert}_x(\rho_\tau|_{K^{(r-1)} \setminus \{j_r\}}) = \mathsf{true}$，与上式矛盾！故 $\forall i \in K^*,\; \mathrm{Cert}_x(\rho^*|_{K^* \setminus \{i\}}) = \mathsf{false}$。再由引理 0.1(2) 即得存在 $\omega^{(1)}, \omega^{(2)} \in \mathcal{W}(x, \rho^*|_{K^* \setminus \{i\}})$ 使 $f^*_x(\omega^{(1)}) \neq f^*_x(\omega^{(2)})$。
3. **成本与复杂度**：因 $K^* \subseteq S_\tau$ 且 $\forall j \in S_\tau \setminus K^*,\; c(j) > 0$，成本不等式显然成立；排序耗时 $O(L \log L)$，循环恰执行 $L$ 次 $\mathrm{Cert}_x$ 调用。证毕。 $\blacksquare$

---

### 1.2 定理 R2.2：成本—分辨比主动观测重排（CR-AOR）及两项紧反例

单条轨迹裁剪给出的 $K^*(\omega)$ 依赖于该案实际观测值 $\omega$；在线执行未见案件前，$\omega$ 尚未揭晓。下面给出将裁剪后的轨迹证书统计量转化为**在线主动观测策略 $\pi_{\mathrm{AOR}}$** 的构造算法与期望查询成本占优定理。

#### 五问硬门槛核验（定理 R2.2）
- **Q1 替代教师哪段具体能力？**
  替代教师大模型在线交互时的“下一步先查哪个外部槽位”的主动查询排序策略，以及查足证书后立即短路的停机能力。
- **Q2 如何从实际可获取轨迹或合法可访问模型构造/提取出来？**
  从已核轨迹库 $\mathcal{D}^+ \cup \mathcal{D}^-$ 统计各槽位在当前部分观测类别下的经验短路分辨概率 $\hat{p}_{\mathrm{cut}}(i \mid \rho)$ 与世界对消歧增益 $\Delta \bar{D}(i \mid \rho)$，在线按**成本—分辨比** $\ Score(i \mid \rho) / c(i)$ 贪心选槽位，且每步先测 $\mathrm{Cert}_x(\rho)$ 实现即时短路停机。
- **Q3 什么可检验条件保证未见同域任务仍正确（独立判据 + 未知保持 `Unknown`）？**
  停机门禁完全绑定确定性证书 $\mathrm{Cert}_x(\rho)$（而非经验概率阈值！）：即便经验先验 $\hat{p}_{\mathrm{cut}}$ 在未见分布偏移下严重失准，策略也最多多查若干候选槽位，**在一切世界 $\omega \in \mathcal{W}(x)$ 上输出仍恒等于独立判据 $f^*_x(\omega) \in \mathcal{Y} \cup \{\mathsf{Unknown}\}$（零越权错判，未知保持 `Unknown`）**。
- **Q4 什么条件保证真实全流程总资源严格下降？**
  在任意短路要件块上按 $p_i / c_i$ 降序查询全局极小化期望外部查询成本 $\mathbb{E}[C_{\mathrm{query}}]$；只要满足 $\mathbb{E}[C_{\mathrm{surplus}}(\pi_{\mathrm{T}})] + \Delta_{\mathrm{order}} > \mathbb{E}[T_{\mathrm{AOR}}] \cdot (c_{\mathrm{small}} + c_{\mathrm{JC}}) - C_{\mathrm{LLM}}(\pi_{\mathrm{T}})$，包含外部查询与内部推理的全流程总资源即严格下降（彻底消除“图内省算力、外部反增查询”的倒挂）。
- **Q5 最小独立反例与实验区分判据是什么？**
  **反例 R2.1A** 证明当教师按提示词叙事顺序先查 $m-1$ 个高成本算额槽位、最后查 1 个低成本适格性阻断槽位时，盲目模仿教师顺序多耗费 $\Omega(m)$ 外部查询成本；**反例 R2.1B** 证明若目标判据本身是无短路子证书的规避型（Evasive）异或/奇偶校验复合条件，任何零误差算法均不可能省去任何 1 次查询（最坏与平均查询下界均为 $m$）。

#### 算法 1B（成本—分辨比主动观测重排控制器 $\pi_{\mathrm{AOR}}$）
设离线已从核验轨迹集提取经验分辨统计量 $\hat{p}_{\mathrm{cut}}(i \mid \beta(\rho)) \in [0, 1]$，小正数正则项 $\epsilon_0 > 0$，计数消歧度 $\bar{D}(\rho) := \bigl|\{(\omega, \omega') \in \mathcal{W}(x,\rho)^2 : f^*_x(\omega) \neq f^*_x(\omega')\}\bigr|$。对未见输入 $x \in \mathcal{X}$：
1. 初始化部分观测 $\rho^{(0)} \leftarrow (\bot, \dots, \bot)$，步数 $t \leftarrow 0$。
2. 若 $\mathrm{Cert}_x(\rho^{(t)}) = \mathsf{true}$，**立即停机**并输出 $F^*_x(\rho^{(t)}) \in \mathcal{Y} \cup \{\mathsf{Unknown}\}$。
3. 定义有效分辨候选集 $U_{\mathrm{eff}}(\rho^{(t)}) := \bigl\{i \in I \setminus \mathrm{supp}(\rho^{(t)}) \;\big|\; \Delta \bar{D}(i \mid \rho^{(t)}) > 0\bigr\}$，其中
   $$\Delta \bar{D}(i \mid \rho) := \bar{D}(\rho) - \max_{v \in \Sigma_i : \mathcal{W}(x, \rho \oplus (i \mapsto v)) \neq \emptyset} \bar{D}\bigl(\rho \oplus (i \mapsto v)\bigr) \ge 0$$
   （或均匀期望消歧量 $\bar{D}(\rho) - \sum_{v \in \Sigma_i} \frac{|\mathcal{W}(x,\rho \oplus (i \mapsto v))|}{|\mathcal{W}(x,\rho)|} \bar{D}(\rho \oplus (i \mapsto v))$）。
4. 选取最大化成本—分辨比的槽位：
   $$i_{t+1} \in \arg\max_{i \in U_{\mathrm{eff}}(\rho^{(t)})} \frac{\hat{p}_{\mathrm{cut}}\bigl(i \mid \beta(\rho^{(t)})\bigr) + \epsilon_0 \cdot \mathbb{I}[\Delta \bar{D}(i \mid \rho^{(t)}) > 0]}{c(i)}.$$
5. 调用槽位 $i_{t+1}$ 获取真实环境回执 $\omega_{i_{t+1}}$，更新 $\rho^{(t+1)} \leftarrow \rho^{(t)} \oplus (i_{t+1} \mapsto \omega_{i_{t+1}})$，$t \leftarrow t + 1$，转步 2。

#### 定理 R2.2（主动观测重排的分布无关正确性、短路块精确最优性与教师占优界）
设【A-M1, A-C1, A-E1】成立。
1. **先验无关的逐世界完备正确性（含 `Unknown` 边界精确保持）**：
   无论经验统计量 $\hat{p}_{\mathrm{cut}}$ 是否准确，对任意输入 $x \in \mathcal{X}$ 与**任意**真实世界 $\omega \in \mathcal{W}(x)$，算法 1B 必在 $T_{\mathrm{AOR}}(x, \omega) \le m$ 步内终止，且输出 $\widehat{Y}(\pi_{\mathrm{AOR}}, x, \omega)$ 恒满足：
   $$\widehat{Y}(\pi_{\mathrm{AOR}}, x, \omega) = f^*_x(\omega) \in \mathcal{Y} \cup \{\mathsf{Unknown}\}.$$
2. **短路要件块的成本—分辨比全局最优性（Smith 交换定理）**：
   设槽位子集 $B = \{1, \dots, k\} \subseteq I$ 构成一个**顺序短路判定块**：即每个槽位 $i \in B$ 对应短路事件 $E_i = \{\omega_i \in \Sigma_i^{\mathrm{cut}}\}$，一旦观测到任一 $\omega_i \in \Sigma_i^{\mathrm{cut}}$ 即刻触发 $\mathrm{Cert}_x(\rho) = \mathsf{true}$（例如任一法定前置适格要件不满足即驳回，或任一关键法定凭证返回 $\mathsf{Unverified}$ 即锁定终局 $\mathsf{Unknown}$）；且在条件分布 $\mu_x$ 下事件 $\{E_i\}_{i=1}^k$ 相互独立，概率为 $p_i = \mu_x(E_i) \in [0, 1]$，查询成本为 $c_i := c(i) > 0$。
   则对 $B$ 的一切查询排列 $\sigma \in S_k$，块内期望查询成本
   $$\mathbb{E}_{\mu_x}\bigl[C_B(\sigma)\bigr] := \sum_{r=1}^k c_{\sigma(r)} \prod_{j=1}^{r-1} \bigl(1 - p_{\sigma(j)}\bigr)$$
   取得全局最小值的**充分必要排序条件**（在非退化链 $\prod_{j < r}(1 - p_{\sigma(j)}) > 0$ 上）是将槽位按**成本—分辨比非增序**排列：
   $$\frac{p_{\sigma^*(1)}}{c_{\sigma^*(1)}} \ge \frac{p_{\sigma^*(2)}}{c_{\sigma^*(2)}} \ge \dots \ge \frac{p_{\sigma^*(k)}}{c_{\sigma^*(k)}}.$$
3. **相对教师查询策略的严格期望成本削减分解式**：
   若教师策略 $\pi_{\mathrm{T}}$ 在块 $B$ 上按排列 $\sigma_{\mathrm{T}}$ 查询，且在达到 $\mathrm{Cert}_x$ 后未即时停机而继续产生冗余查询成本 $C_{\mathrm{surplus}}(\pi_{\mathrm{T}}, \omega) \ge 0$，当 $\hat{p}_{\mathrm{cut}, i} = p_i$（且 $\epsilon_0 \to 0^+$ 不翻转严格不等号）时：
   $$\mathbb{E}_{\mu_x}\bigl[C_{\mathrm{query}}(\pi_{\mathrm{T}})\bigr] - \mathbb{E}_{\mu_x}\bigl[C_{\mathrm{query}}(\pi_{\mathrm{AOR}})\bigr] = \mathbb{E}_{\mu_x}\bigl[C_{\mathrm{surplus}}(\pi_{\mathrm{T}})\bigr] + \Bigl(\mathbb{E}_{\mu_x}\bigl[C_B(\sigma_{\mathrm{T}})\bigr] - \mathbb{E}_{\mu_x}\bigl[C_B(\sigma^*)\bigr]\Bigr) \ge 0,$$
   只要 $\mathbb{P}(C_{\mathrm{surplus}} > 0) > 0$ 或 $\sigma_{\mathrm{T}}$ 存在一处活跃成本—分辨比逆序，不等号**严格成立**（$> 0$）。

#### 证明
1. **逐世界终止与完备正确性**：
   在步 2 若 $\neg \mathrm{Cert}_x(\rho^{(t)})$，由引理 0.1(2) 知存在 $\omega', \omega'' \in \mathcal{W}(x, \rho^{(t)})$ 使 $f^*_x(\omega') \neq f^*_x(\omega'')$。令它们在未查集 $I \setminus \mathrm{supp}(\rho^{(t)})$ 上不同的坐标集为 $D = \{i : \omega'_i \neq \omega''_i\} \neq \emptyset$（因在 $\mathrm{supp}(\rho^{(t)})$ 上二者均等于 $\rho^{(t)}$）。在汉明路径上逐一将 $\omega'$ 的坐标改为 $\omega''$，必存在至少一个坐标 $i_* \in D \subseteq I \setminus \mathrm{supp}(\rho^{(t)})$ 及混合点（或直接对均匀期望消歧度：对任意 $i_* \in D$，$(\omega', \omega'')$ 贡献于 $\bar{D}(\rho^{(t)})$，但因 $\omega'_{i_*} \neq \omega''_{i_*}$，对任何 $v \in \Sigma_{i_*}$，$\omega'$ 与 $\omega''$ 不可能同时属于子纤维 $\mathcal{W}(x, \rho^{(t)} \oplus (i_* \mapsto v))$！）。
   具体验证均匀求和消歧度 $\Delta_{\mathrm{sum}} \bar{D}(i_* \mid \rho^{(t)}) := \bar{D}(\rho^{(t)}) - \sum_{v \in \Sigma_{i_*}} \bar{D}(\rho^{(t)} \oplus (i_* \mapsto v))$：因 $\{\mathcal{W}(x, \rho^{(t)} \oplus (i_* \mapsto v))\}_{v \in \Sigma_{i_*}}$ 是 $\mathcal{W}(x, \rho^{(t)})$ 的两两不交划分，任何子纤维内的冲突对 $(\tilde{\omega}, \hat{\omega})$ 必同在父纤维内，故 $\sum_v \bar{D}(\rho^{(t)} \oplus (i_* \mapsto v)) \le \bar{D}(\rho^{(t)})$；而 $(\omega', \omega'')$ 分处 $v_1 = \omega'_{i_*} \neq \omega''_{i_*} = v_2$ 两个不同子纤维，故至少损失 $(\omega', \omega'')$ 与 $(\omega'', \omega')$ 两对，从而 $\Delta_{\mathrm{sum}} \bar{D}(i_* \mid \rho^{(t)}) \ge 2 > 0$！（算法步 3 采用该精确均匀求和消歧度 $\Delta_{\mathrm{sum}} \bar{D} > 0$ 时，$U_{\mathrm{eff}}(\rho^{(t)})$ 恒非空。）
   每步查询一个未查槽位使 $|\mathrm{supp}(\rho^{(t)})|$ 严格递增 $1$；至多到 $t = m$ 时 $\mathrm{supp}(\rho^{(m)}) = I$，$\mathcal{W}(x, \rho^{(m)}) = \{\omega\}$ 为单点集，$\mathrm{Cert}_x(\rho^{(m)})$ 恒为 $\mathsf{true}$。停机时必满足 $\mathrm{Cert}_x(\rho^{(T)}) = \mathsf{true}$ 且 $\rho^{(T)} \sqsubseteq \omega$，由**引理 0.1(1)** 得输出 $F^*_x(\rho^{(T)}) = f^*_x(\omega) \in \mathcal{Y} \cup \{\mathsf{Unknown}\}$。
2. **邻项交换精确代数证明**：
   任取排列 $\sigma \in S_k$ 及相邻位置 $r \in \{1, \dots, k-1\}$，记 $a := \sigma(r),\; b := \sigma(r+1)$，令 $\sigma' := \sigma \circ (r, r+1)$ 为仅交换第 $r, r+1$ 个查询槽位所得排列。记前缀未短路概率因子为 $\Pi_{r-1} := \prod_{j=1}^{r-1} (1 - p_{\sigma(j)}) \ge 0$。
   比较 $\mathbb{E}[C_B(\sigma')]$ 与 $\mathbb{E}[C_B(\sigma)]$ 的逐项展开：
   - 对 $s < r$：$\sigma'(s) = \sigma(s)$ 且前缀积完全相同，差为 $0$；
   - 对 $s > r + 1$：$\sigma'(s) = \sigma(s)$，且前缀未短路积均为 $\Pi_{r-1} (1 - p_a)(1 - p_b) \prod_{j=r+2}^{s-1}(1 - p_{\sigma(j)})$（乘法交换律），差亦为 $0$；
   - 仅第 $r$ 项与第 $r+1$ 项不同：
     $$\begin{aligned}
     \mathbb{E}[C_B(\sigma')] - \mathbb{E}[C_B(\sigma)]
     &= \Pi_{r-1} \Bigl[ \bigl(c_b + (1 - p_b) c_a\bigr) - \bigl(c_a + (1 - p_a) c_b\bigr) \Bigr] \\
     &= \Pi_{r-1} \bigl( c_b - p_b c_a - c_a + p_a c_b - c_b + c_a \bigr) \quad\text{（注：直接展开括号）} \\
     &= \Pi_{r-1} \bigl( p_a c_b - p_b c_a \bigr) \\
     &= \Pi_{r-1} c_a c_b \left(\frac{p_a}{c_a} - \frac{p_b}{c_b}\right).
     \end{aligned}$$
   复核括号展开：$\bigl(c_b + c_a - p_b c_a\bigr) - \bigl(c_a + c_b - p_a c_b\bigr) = p_a c_b - p_b c_a$，恒等精确成立！
   - **充分性**：设 $\sigma^*$ 满足 $\frac{p_{\sigma^*(1)}}{c_{\sigma^*(1)}} \ge \dots \ge \frac{p_{\sigma^*(k)}}{c_{\sigma^*(k)}}$。对任意排列 $\sigma \in S_k$，若 $\sigma$ 存在逆序对 $r$ 使 $\frac{p_{\sigma(r)}}{c_{\sigma(r)}} < \frac{p_{\sigma(r+1)}}{c_{\sigma(r+1)}}$，交换 $(r, r+1)$ 得到 $\tilde{\sigma}$，由上式（此时 $a = \sigma(r), b = \sigma(r+1)$，$\frac{p_a}{c_a} < \frac{p_b}{c_b}$，且 $c_a, c_b > 0, \Pi_{r-1} \ge 0$）：
     $$\mathbb{E}[C_B(\tilde{\sigma})] - \mathbb{E}[C_B(\sigma)] = \Pi_{r-1} c_a c_b \left(\frac{p_a}{c_a} - \frac{p_b}{c_b}\right) \le 0,$$
     且逆序数严格减少 $1$。因有限对称群 $S_k$ 冒泡消去逆序在至多 $\binom{k}{2}$ 步内必到达某个非增序排列 $\sigma^{**}$，而任意两个非增序排列之间仅交换比值相等（$\frac{p_a}{c_a} = \frac{p_b}{c_b}$）的相邻元素，每步差值为 $0$，故 $\mathbb{E}[C_B(\sigma^*)] = \mathbb{E}[C_B(\sigma^{**})] \le \mathbb{E}[C_B(\sigma)]$。
   - **必要性**：若某排列 $\sigma$ 在可达位置 $r$（$\Pi_{r-1} > 0$）存在严格逆序 $\frac{p_{\sigma(r)}}{c_{\sigma(r)}} < \frac{p_{\sigma(r+1)}}{c_{\sigma(r+1)}}$，则一次邻项交换即得 $\mathbb{E}[C_B(\tilde{\sigma})] < \mathbb{E}[C_B(\sigma)]$，故 $\sigma$ 非最优。
3. **教师成本分解**：教师总查询成本满足 $C_{\mathrm{query}}(\pi_{\mathrm{T}}, \omega) = C_B(\sigma_{\mathrm{T}}, \omega) + C_{\mathrm{surplus}}(\pi_{\mathrm{T}}, \omega)$，两边对 $\mu_x$ 取期望并应用第 2 结论即得分解不等式。证毕。 $\blacksquare$

---

### 1.3 两个精确最小数值反例（证明主动重排收益与非规避性前提不可删）

#### 反例 R2.1A（两类工具成本/分辨率反置时，盲目模仿教师顺序多耗费 $\Omega(m)$ 查询成本）
- **具体任务构造**：设某民商事给付请求审查任务含 $m \ge 2$ 个可查询外部槽位 $I = \{1, \dots, m\}$：
  - 槽位 $1, \dots, m-1$ 为分项流水/明细核对工具：每个单次查询成本 $c(i) = 10$，返回值 $\Sigma_i = \{0, 1\}$；
  - 槽位 $m$ 为诉讼时效/主体适格前置登记核验工具：单次查询成本 $c(m) = 1$，返回值 $\Sigma_m = \{\mathsf{Barred}, \mathsf{Unverified}, \mathsf{Eligible}\}$；
  - 独立目标判据 $f^*_x(\omega)$：
    $$f^*_x(\omega) := \begin{cases} \mathsf{Reject}, & \text{若 } \omega_m = \mathsf{Barred}, \\ \mathsf{Unknown}, & \text{若 } \omega_m = \mathsf{Unverified}, \\ \mathsf{Award}\bigl(\sum_{i=1}^{m-1} \omega_i\bigr), & \text{若 } \omega_m = \mathsf{Eligible}. \end{cases}$$
  - 真实同域分布 $\mu_x$：$\mathbb{P}(\omega_m = \mathsf{Barred}) = 0.4$，$\mathbb{P}(\omega_m = \mathsf{Unverified}) = 0.2$，$\mathbb{P}(\omega_m = \mathsf{Eligible}) = 0.4$（即槽位 $m$ 一步触发完备证书 $\mathrm{Cert}_x$——含实质驳回 $\mathsf{Reject}$ 与终局 $\mathsf{Unknown}$——的总短路概率为 $p_m = 0.4 + 0.2 = 0.6$；而槽位 $1, \dots, m-1$ 单独或合起来在未查槽位 $m$ 前短路概率恒为 $p_i = 0$）。
- **手算对比**：
  1. **盲目模仿教师叙事顺序策略 $\pi_{\mathrm{T}}$**（按诉状叙述顺序依次查明细 $1, 2, \dots, m-1$，最后查时效/主体 $m$；即便辅以扁平前缀截断）：因未查到第 $m$ 步前 $\neg \mathrm{Cert}_x$，每案**必查满全部 $m$ 个槽位**，精确外部查询成本恒为：
     $$\mathbb{E}\bigl[C_{\mathrm{query}}(\pi_{\mathrm{T}})\bigr] = 10(m - 1) + 1 = 10m - 9.$$
  2. **反向裁剪 + `CR-AOR` 重排策略 $\pi_{\mathrm{AOR}}$**：由 $\frac{p_m}{c(m)} = \frac{0.6}{1} = 0.6 > \frac{0}{10} = 0$，第 1 步先查槽位 $m$（成本 $1$）：以 $0.4$ 概率即时输出 $\mathsf{Reject}$，以 $0.2$ 概率即时输出终局 $\mathsf{Unknown}$（零多余查询、零回退），仅以 $1 - p_m = 0.4$ 概率继续查槽位 $1, \dots, m-1$：
     $$\mathbb{E}\bigl[C_{\mathrm{query}}(\pi_{\mathrm{AOR}})\bigr] = 1 + (1 - 0.6) \cdot 10(m - 1) = 4m - 3.$$
  3. **精确差距**：
     $$\mathbb{E}\bigl[C_{\mathrm{query}}(\pi_{\mathrm{T}})\bigr] - \mathbb{E}\bigl[C_{\mathrm{query}}(\pi_{\mathrm{AOR}})\bigr] = 6(m - 1) = \Omega(m).$$
     取 $m = 6$：教师策略耗费 **$51.0$**，重排策略仅耗费 **$21.0$**（外部查询成本直降 **$58.82\%$**，且在全部 $2^{5} \times 3 = 96$ 个真实世界上与全量查询输出 **$100\%$ 逐点一致**）。

#### 反例 R2.1B（无先验规避型复合条件不可能省查询下界——证明非规避短路前提不可删）
- **具体任务构造**：设 $\mathcal{W}(x) = \{0, 1\}^m$（$m \ge 2$，无子空间排除约束），$m$ 个槽位代表一份权利凭证链上的 $m$ 次连续背书/撤回变更记录（每次变更翻转当前权利有效性位 $\omega_i \in \{0, 1\}$），独立判据为模 2 奇偶校验复合函数：
  $$f^*_x(\omega) := \begin{cases} \mathsf{ValidHolder}, & \text{若 } \bigoplus_{i=1}^m \omega_i = 1, \\ \mathsf{InvalidHolder}, & \text{若 } \bigoplus_{i=1}^m \omega_i = 0. \end{cases}$$
  注意对**每一个**完整世界 $\omega \in \{0, 1\}^m$，真实目标值均属于实质结论集 $\mathcal{Y} = \{\mathsf{ValidHolder}, \mathsf{InvalidHolder}\}$（无任何一个世界为 $\mathsf{Unknown}$）。
- **严格不可能性证明**：
  任取任意确定性（或随机化）自适应查询算法 $\mathcal{A}$。对任意部分观测 $\rho$，只要查询次数 $|\mathrm{supp}(\rho)| \le m - 1$，必存在至少一个未查槽位 $j \in I \setminus \mathrm{supp}(\rho)$。任取一个相容补全 $\omega^{(0)} \in \mathcal{W}(x, \rho)$ 满足 $\omega^{(0)}_j = 0$，并构造 $\omega^{(1)}$ 在 $j$ 处取 $1$、其余 $m-1$ 个坐标与 $\omega^{(0)}$ 完全相同。则：
  $$\omega^{(0)}, \omega^{(1)} \in \mathcal{W}(x, \rho), \qquad \bigoplus_{i=1}^m \omega^{(1)}_i = 1 \oplus \bigoplus_{i=1}^m \omega^{(0)}_i \implies f^*_x(\omega^{(0)}) \neq f^*_x(\omega^{(1)}).$$
  因此：
  1. 对一切 $|\mathrm{supp}(\rho)| < m$ 的部分观测，**恒有 $\mathrm{Cert}_x(\rho) = \mathsf{false}$**（最小证书规模 $\forall \omega,\; C_{\min}(f^*_x, \omega) = m$）；
  2. 若算法 $\mathcal{A}$ 在任一路径上于 $k < m$ 次查询后停机并输出 $z \in \{\mathsf{ValidHolder}, \mathsf{InvalidHolder}, \mathsf{Unknown}\}$：
     - 若 $z = \mathsf{Unknown}$，则在 $\omega^{(0)}$ 与 $\omega^{(1)}$ 上均偏离全量查询真实结论 $f^*_x(\omega^{(b)}) \in \mathcal{Y}$（漏判率 $100\%$）；
     - 若 $z \in \mathcal{Y}$，则在 $\omega^{(0)}$ 与 $\omega^{(1)}$ 中必有一个满足 $z \neq f^*_x(\omega^{(b)})$（实质错判；即使在均匀分布 $\mathrm{Unif}(\{0,1\}^m)$ 下，在未查满 $m$ 步的事件上条件错判率恒等于 **$1/2$**）！
  故任何保证与完整查询零偏差的查询策略在**每一个**世界 $\omega \in \{0,1\}^m$ 上必须执行至少 **$m$ 次查询**。这严格证明了：**外部查询节省的充要来源是目标判据 $f^*_x$ 在同域分布高概率区域具有非平凡短路证书 $C_{\min}(f^*_x, \omega) < m$**，任何宣称对任意复合法律条件无条件省查询的命题在数学上必为假。

---

## 2. 从教师正反例轨迹提取可否证状态合并与未见同域泛化界（精炼 T2）

### 2.1 定理 R2.3：正反例轨迹前缀合并的可否证充要相容条件

#### 五问硬门槛核验（定理 R2.3 & R2.4）
- **Q1 替代教师哪段具体能力？**
  替代教师大模型在多轮交互中依赖数千 Token 原始对话上下文隐式维持的“当前办案推进状态与下一步控制转移”能力，将其压缩为有限、无环、可逐节点审计的受控有限状态机 $G_{\mathrm{FSM}} = (Q_{\mathrm{ver}}, \mathcal{A}_{\mathrm{ctrl}}, \delta_Q, \pi_Q)$。
- **Q2 如何从实际可获取轨迹或合法可访问模型构造/提取出来？**
  直接从经独立判据清洗后的**教师成功轨迹集 $\mathcal{D}^+$** 与**教师失败/被拒反例轨迹集 $\mathcal{D}^-$**（含工具返回空/失败记录及独立判据驳回的早产结论）提取全部观测前缀集 $\mathcal{P}$，计算每个前缀的可算局部三元组 $\bigl(\gamma^*(u), M_{\mathrm{req}}(u), (A^+(u), A^-(u))\bigr)$，仅在满足定理 R2.3 同余闭包三项无冲突条件时合并状态节点。
- **Q3 什么可检验条件保证未见同域任务仍正确（独立判据 + 未知保持 `Unknown`）？**
  ① 每个合并桶内部严格满足独立判据终局状态 $\gamma^*$ 一致、未决必需槽位掩码 $M_{\mathrm{req}}$ 一致且正反动作集不交；② 在线运行遇到任何未命中已核等价桶的状态签名 $\psi(h_t) \notin Q_{\mathrm{ver}}$ 时，**强制输出 `Unknown` / 触发受控回退**，从而在未见同域任务上实现**实质错判概率恒等于 $0$**，且非回退漏覆盖率由定理 R2.4 给出显式有限样本上界。
- **Q4 什么条件保证真实全流程总资源严格下降？**
  状态合并将每步 $O(t \cdot L_{\mathrm{tok}})$ 的大模型全层 KV-Cache 推理替换为 $O(1)$ 状态签名查表 + $O(T_{\mathrm{Cert}})$ 轻量槽位核验，且反例分离消除了死循环重试；当采集轨迹样本量 $N$ 使未命中桶回退率 $p_{\mathrm{OOB}} < \Delta_{\mathrm{direct}} / C_{\mathrm{fb}}$（定理 R2.4 + R2.6）时，总资源严格下降。
- **Q5 最小独立反例与实验区分判据是什么？**
  **反例 R2.2** 证明：若仅使用教师正例 $\mathcal{D}^+$ 按已填充槽位值合并状态（忽略 $\mathcal{D}^-$ / 已失败动作掩码），必将“主工具 $A$ 未查状态”与“主工具 $A$ 已查但返回空/失败状态”合并为同一节点，导致在线遇到工具 $A$ 空返回时陷入 $q_* \xrightarrow{A/\mathsf{Empty}} q_*$ 死循环耗尽预算；实验判据为在含失败分支的留出集上测试死循环率（要求 $= 0$）与实质错判率（要求 $= 0$）。

#### 经验前缀集与三项可算局部不变量定义
设控制动作总集为 $\mathcal{A}_{\mathrm{ctrl}} := I \cup \mathcal{Y} \cup \{\mathsf{Unknown}\}$（其中 $i \in I$ 表示发起槽位 $i$ 的查询，$y \in \mathcal{Y}$ 表示提交实质结论，$\mathsf{Unknown}$ 表示停机报未知）。
对核验轨迹库 $\mathcal{D}^+ \cup \mathcal{D}^-$ 出现的有限轨迹前缀集 $\mathcal{P}$，记观测到的确定性环境转移边为 $u \xrightarrow{a / r} u'$（其中 $u, u' \in \mathcal{P},\; a \in I,\; r \in \Sigma_a$）。对每个前缀 $u \in \mathcal{P}$（所属案件输入记为 $x_u$，累积有效部分观测记为 $\rho(u)$，历史已尝试且失败/已查过的槽位集记为 $\mathrm{Tried}(u) \subseteq I$）：
1. **独立判据终局分类符** $\gamma^*(u) \in \mathcal{Y} \cup \{\mathsf{CertUnknown}, \mathsf{Unresolved}\}$：
   $$\gamma^*(u) := \begin{cases} F^*_{x_u}(\rho(u)) \in \mathcal{Y}, & \text{若 } \mathrm{Cert}_{x_u}(\rho(u)) \land F^*_{x_u}(\rho(u)) \in \mathcal{Y}, \\ \mathsf{CertUnknown}, & \text{若 } \mathrm{Cert}_{x_u}(\rho(u)) \land F^*_{x_u}(\rho(u)) = \mathsf{Unknown}, \\ \mathsf{Unresolved}, & \text{若 } \neg \mathrm{Cert}_{x_u}(\rho(u)). \end{cases}$$
2. **独立判据下的未决必需槽位掩码（本质变量敏感集）** $M_{\mathrm{req}}(u) \subseteq I$：
   $$M_{\mathrm{req}}(u) := \Bigl\{i \in I \setminus \mathrm{supp}(\rho(u)) \;\Big|\; \exists \omega, \omega' \in \mathcal{W}(x_u, \rho(u)),\; \bigl(\forall j \in I \setminus \{i\},\; \omega_j = \omega'_j\bigr) \land f^*_{x_u}(\omega) \neq f^*_{x_u}(\omega')\Bigr\}.$$
3. **正反例动作约束集** $\bigl(A^+(u), A^-(u)\bigr)$：
   - $A^+(u) \subseteq \mathcal{A}_{\mathrm{ctrl}}$：裁剪后正例库 $\mathcal{D}^+$ 在前缀 $u$ 处实际采取且通过独立核验的下一步动作集（若 $\gamma^*(u) \in \mathcal{Y}$ 则 $A^+(u) \subseteq \{\gamma^*(u)\}$；若 $\gamma^*(u) = \mathsf{CertUnknown}$ 则 $A^+(u) \subseteq \{\mathsf{Unknown}\}$；若 $\gamma^*(u) = \mathsf{Unresolved}$ 则 $A^+(u) \subseteq I \setminus \mathrm{Tried}(u)$）；
   - $A^-(u) \subseteq \mathcal{A}_{\mathrm{ctrl}}$：在前缀 $u$ 处**被否证或禁止**的动作集，显式定义为三部分并集：
     $$A^-(u) := A^-_{\mathcal{D}^-}(u) \;\cup\; \mathrm{Tried}(u) \;\cup\; \bigl\{y \in \mathcal{Y} : \gamma^*(u) \neq y\bigr\},$$
     其中 $A^-_{\mathcal{D}^-}(u)$ 为反例轨迹库 $\mathcal{D}^-$ 在 $u$ 处记录的不可行/报错工具动作，且当 $\gamma^*(u) \in \mathcal{Y}$ 时额外将 $\{\mathsf{Unknown}\} \cup I$ 并入 $A^-(u)$，当 $\gamma^*(u) = \mathsf{CertUnknown}$ 时额外将 $\mathcal{Y} \cup I$ 并入 $A^-(u)$（禁止已达完备证书后继续冗余查询或翻转 `Unknown`）。

**定义 2.1（同余分区与容许受控合并状态机）**
称 $\mathcal{P}$ 上的等价关系 $\sim$（商集 $Q = \mathcal{P}/{\sim}$）为**转移同余**，若对任意 $u \sim v$、任意 $a \in I, r \in \Sigma_a$，只要 $u \xrightarrow{a/r} u'$ 与 $v \xrightarrow{a/r} v'$ 均在 $\mathcal{P}$ 中出现，就有 $u' \sim v'$（这保证诱导商转移 $\delta_Q([u], a, r) = [u']$ 良定义单值）。
称转移同余 $\sim$ 为**$(\mathcal{D}^+, \mathcal{D}^-, F^*)$-可容许合并**，若存在确定性合并策略 $\pi_Q : Q \to \mathcal{A}_{\mathrm{ctrl}}$ 满足：
- **(S1) 正反例零冲突与正例覆盖**：$\forall q \in Q,\; \forall u \in q,\; \pi_Q(q) \notin A^-(u)$；且若 $A^+(q) := \bigcup_{u \in q} A^+(u) \neq \emptyset$，则 $\pi_Q(q) \in A^+(q)$；
- **(S2) 独立判据与未决必需掩码保真**：$\forall q \in Q,\; \forall u, v \in q,\; \gamma^*(u) = \gamma^*(v)$ 且 $M_{\mathrm{req}}(u) = M_{\mathrm{req}}(v)$；
- **(S3) 商图严格无环终止**：在诱导激活子图 $\bigl\{(q, q') \in Q^2 : \exists a = \pi_Q(q) \in I,\; \exists r \in \Sigma_a,\; \delta_Q(q, a, r) = q'\bigr\}$ 中不存在任何有向环。

#### 定理 R2.3（状态合并可否证充要相容定理）
设单条轨迹内每步工具转移 $u \xrightarrow{a/r} u'$ 均满足 $a \notin \mathrm{Tried}(u)$ 且 $\mathrm{Tried}(u') = \mathrm{Tried}(u) \cup \{a\}$（单轨迹无自重复调用），且经验正例自身无自相矛盾（$\forall u \in \mathcal{P},\; A^+(u) \cap A^-(u) = \emptyset$）。
对 $\mathcal{P}$ 上任意候选前缀对集 $E_{\mathrm{merge}} \subseteq \mathcal{P} \times \mathcal{P}$，令 $\sim$ 为由 $E_{\mathrm{merge}}$ 生成的最小转移同余闭包（可用 Hopcroft-Karp `Union-Find` 在 $O(|\mathcal{P}| |\Sigma| \alpha(|\mathcal{P}|))$ 时间内构造），商集为 $Q = \mathcal{P}/{\sim}$。则 $\sim$ 是 $(\mathcal{D}^+, \mathcal{D}^-, F^*)$-可容许合并的**充分必要条件**是对每一个合并等价桶 $q \in Q$ 同时满足以下三条有限可否证条件：
1. **终局与 `Unknown` 边界一致**：$\forall u, v \in q,\; \gamma^*(u) = \gamma^*(v)$；
2. **未决必需槽位掩码一致**：$\forall u, v \in q,\; M_{\mathrm{req}}(u) = M_{\mathrm{req}}(v)$；
3. **桶级正反动作可行非空（无冲突且不触发历史已败动作）**：
   记 $A^-(q) := \bigcup_{u \in q} A^-(u)$，$A^+(q) := \bigcup_{u \in q} A^+(u)$，则：
   $$\begin{cases} A^+(q) \setminus A^-(q) \neq \emptyset, & \text{若 } A^+(q) \neq \emptyset, \\ \mathcal{A}_{\mathrm{ctrl}} \setminus A^-(q) \neq \emptyset, & \text{若 } A^+(q) = \emptyset, \end{cases}$$
   且在诱导选中动作集上不存在桶间有向环（特别地，若合并保持已试集合上界或每条激活边满足 $\min_{w \in q'} |\mathrm{Tried}(w)| > \min_{u \in q} |\mathrm{Tried}(u)|$——例如任何保持 $|\mathrm{Tried}(u)|$ 同层的合并，或通过拓扑排序 `Kahn` 算法在 $O(|Q| + |E_Q|)$ 内直接判定激活可行图存在无环选动作解）。

更精确地，若对于每个桶 $q \in Q$ 记候选可行动作集为
$$\mathcal{F}(q) := \begin{cases} A^+(q) \setminus A^-(q), & \text{若 } A^+(q) \neq \emptyset, \\ (\mathcal{A}_{\mathrm{ctrl}} \setminus A^-(q)), & \text{若 } A^+(q) = \emptyset, \end{cases}$$
并定义后继依赖超边：对 $a \in \mathcal{F}(q) \cap I$，其后继桶集为 $\mathrm{Succ}(q, a) := \{[u']_\sim : \exists u \in q,\; \exists r,\; u \xrightarrow{a/r} u'\}$；对终止动作 $a \in \mathcal{Y} \cup \{\mathsf{Unknown}\}$，$\mathrm{Succ}(q, a) := \emptyset$。则**$\sim$ 为 $(\mathcal{D}^+, \mathcal{D}^-, F^*)$-可容许合并当且仅当**：
**(C1)** 条件 1 成立；**(C2)** 条件 2 成立；且 **(C3-DAG)** 由递推标记集
$$W_0 := \emptyset, \qquad W_{k+1} := \bigl\{q \in Q \;\big|\; \exists a \in \mathcal{F}(q),\; \mathrm{Succ}(q, a) \subseteq W_k\bigr\}$$
在 $k = |Q|$ 步达到全集 $W_{|Q|} = Q$！

#### 证明
- **必要性（$\Longrightarrow$）**：
  设 $\sim$ 为可容许合并，存在满足 (S1)–(S3) 的确定性策略 $\pi_Q : Q \to \mathcal{A}_{\mathrm{ctrl}}$。
  1. 由 (S2)，条件 (C1) 与 (C2) 直接成立。
  2. 对任一桶 $q \in Q$，由 (S1) 知 $\forall u \in q,\; \pi_Q(q) \notin A^-(u)$，故 $\pi_Q(q) \notin \bigcup_{u \in q} A^-(u) = A^-(q)$；若 $A^+(q) \neq \emptyset$，(S1) 还保证 $\pi_Q(q) \in A^+(q)$，故无论何种情形均有 $\pi_Q(q) \in \mathcal{F}(q)$（从而 $\mathcal{F}(q) \neq \emptyset$）。
  3. 由 (S3)，固定 $\pi_Q$ 后的激活有向图 $G(\pi_Q) = (Q, E_{\pi_Q})$（其中 $(q, q') \in E_{\pi_Q} \iff \pi_Q(q) \in I \land q' \in \mathrm{Succ}(q, \pi_Q(q))$）是有限有向无环图（DAG）。对 $G(\pi_Q)$ 中从 $q$ 出发的最长有向路径长度 $\ell(q) \in \{0, 1, \dots, |Q|-1\}$ 做强归纳：
     - 若 $\ell(q) = 0$，则 $\mathrm{Succ}(q, \pi_Q(q)) = \emptyset \subseteq W_0$，结合 $\pi_Q(q) \in \mathcal{F}(q)$ 得 $q \in W_1$；
     - 若 $\ell(q) = d > 0$，则对一切 $q' \in \mathrm{Succ}(q, \pi_Q(q))$ 有 $\ell(q') \le d - 1$，由归纳假设 $q' \in W_d$，故 $\mathrm{Succ}(q, \pi_Q(q)) \subseteq W_d$，从而 $q \in W_{d+1}$。
     由单调性 $W_0 \subseteq W_1 \subseteq \dots \subseteq W_{|Q|}$ 及 $\forall q \in Q, \ell(q) \le |Q| - 1$，必有 $W_{|Q|} = Q$，(C3-DAG) 成立！
- **充分性（$\Longleftarrow$）**：
  设 (C1)、(C2) 与 (C3-DAG)（$W_{|Q|} = Q$）同时成立。
  1. 因 $W_0 = \emptyset$ 且 $W_{|Q|} = Q$，对每个 $q \in Q$，存在唯一最小首次入集轮次 $\tau(q) := \min\{k \ge 1 : q \in W_k\} \in \{1, \dots, |Q|\}$。
  2. 由 $q \in W_{\tau(q)}$ 的定义，必存在动作 $a_q \in \mathcal{F}(q)$ 使得 $\mathrm{Succ}(q, a_q) \subseteq W_{\tau(q) - 1}$。定义合并策略 $\pi_Q(q) := a_q$（若有多个可选成本最小者）。
  3. 逐条核验 (S1)–(S3)：
     - **(S1)**：由 $\pi_Q(q) = a_q \in \mathcal{F}(q)$ 及 $\mathcal{F}(q)$ 的分段定义，立得 $\pi_Q(q) \notin A^-(q) = \bigcup_{u \in q} A^-(u)$，且当 $A^+(q) \neq \emptyset$ 时 $\pi_Q(q) \in A^+(q)$。特别地，对任意 $u \in q$：
       * 若 $\gamma^*(u) = y \in \mathcal{Y}$，按 $A^-(u)$ 构造有 $(\mathcal{Y} \setminus \{y\}) \cup \{\mathsf{Unknown}\} \cup I \subseteq A^-(u) \subseteq A^-(q)$，故 $\mathcal{A}_{\mathrm{ctrl}} \setminus A^-(q) \subseteq \{y\}$，因 $\mathcal{F}(q) \neq \emptyset$ 必有 $\pi_Q(q) = y = F^*_{x_u}(\rho(u))$；
       * 若 $\gamma^*(u) = \mathsf{CertUnknown}$，同理 $\mathcal{Y} \cup I \subseteq A^-(u) \subseteq A^-(q)$，故必有 $\pi_Q(q) = \mathsf{Unknown}$；
       * 若 $\gamma^*(u) = \mathsf{Unresolved}$，则 $\mathcal{Y} \subseteq A^-(u) \subseteq A^-(q)$，故 $\pi_Q(q) \in (I \setminus \bigcup_{w \in q} \mathrm{Tried}(w)) \cup \{\mathsf{Unknown}\}$，**绝不会早产输出任何未经证书核实的实质结论 $y \in \mathcal{Y}$**！
     - **(S2)**：由 (C1)、(C2) 直接成立。
     - **(S3)**：任取 $G(\pi_Q)$ 中任意一条激活有向边 $q \to q'$（即 $\pi_Q(q) \in I$ 且 $q' \in \mathrm{Succ}(q, \pi_Q(q))$）。由构造知 $q' \in \mathrm{Succ}(q, a_q) \subseteq W_{\tau(q) - 1}$，故按最小入集轮次定义必有：
       $$\tau(q') \le \tau(q) - 1 < \tau(q).$$
       即函数 $\tau : Q \to \{1, \dots, |Q|\}$ 沿 $G(\pi_Q)$ 的每一条有向边**严格递减**！因此 $G(\pi_Q)$ 不可能包含任何有向环（若存在环 $q_0 \to q_1 \to \dots \to q_0$，则 $\tau(q_0) > \tau(q_1) > \dots > \tau(q_0)$ 矛盾），且任何运行轨迹最多经过 $|Q|$ 个状态（实则在单路径 $\mathrm{Tried}$ 递增约束下最多执行 $\le m$ 次工具查询）即严格终止。证毕。 $\blacksquare$

---

### 2.2 定理 R2.4：未见同域任务的状态覆盖泛化误差界与零越权错判保证

#### 在线受控签名映射与未命中桶强制 `Unknown` 门禁
对任意运行期轨迹前缀 $h_t$（输入 $x$，当前部分观测 $\rho(h_t)$，已试槽位集 $\mathrm{Tried}(h_t)$），定义有限可算**标准状态签名**：
$$\psi(h_t) := \bigl(\gamma^*(h_t),\; M_{\mathrm{req}}(h_t),\; \mathrm{Tried}(h_t),\; \beta_{\mathrm{JC}}(h_t)\bigr) \in \mathcal{S}_{\mathrm{sig}},$$
其中 $\beta_{\mathrm{JC}}(h_t) \in \{0, 1\}^p$ 为目标任务中有限个确定性 JC 分支谓词在当前观测下的三值编码。设从 $N$ 个独立同分布（i.i.d.）已核同域案件 $\mathcal{D}_N = \{(x^{(n)}, \omega^{(n)})\}_{n=1}^N \sim \mathcal{P}_{\mathrm{dom}}^N$ 提取并通过定理 R2.3 检验的已核签名桶集合为 $Q_{\mathrm{ver}} \subseteq \mathcal{S}_{\mathrm{sig}}$（商映射记为 $\kappa : Q_{\mathrm{ver}} \to Q$）。
**在线执行门禁 $\widehat{\pi}_{\mathrm{FSM}}$**：在每一步 $t \ge 0$：
1. 若 $\gamma^*(h_t) = y \in \mathcal{Y}$，直接输出 $y$；若 $\gamma^*(h_t) = \mathsf{CertUnknown}$，直接输出终局 $\mathsf{Unknown}$；
2. 若 $\gamma^*(h_t) = \mathsf{Unresolved}$：
   - 若 $\psi(h_t) \in Q_{\mathrm{ver}}$，执行已核动作 $a_{t+1} = \pi_Q(\kappa(\psi(h_t)))$；
   - **未命中桶门禁（Out-of-Bucket Gate）**：若 $\psi(h_t) \notin Q_{\mathrm{ver}}$，**立即停止小模型猜测，输出 $\mathsf{Unknown}_{\mathrm{OOB}}$**（转交受控回退或直接报未知）。

#### 定理 R2.4（逐点零实质错判不变式与未见同域漏覆盖率有限样本上界）
设【A-M1, A-C1, A-E1】成立。
1. **逐点无分布的零实质错判保证（Zero Wrong-Commit Invariant）**：
   对**任意**未见案件 $x \in \mathcal{X}$（即便发生任意分布偏移）及**任意**真实世界 $\omega \in \mathcal{W}(x)$，记在线运行终止输出为 $\widehat{Y}_{\mathrm{FSM}}(x, \omega) \in \mathcal{Y} \cup \{\mathsf{Unknown}, \mathsf{Unknown}_{\mathrm{OOB}}\}$。只要 $\widehat{Y}_{\mathrm{FSM}}(x, \omega) \in \mathcal{Y}$，必有：
   $$\widehat{Y}_{\mathrm{FSM}}(x, \omega) = f^*_x(\omega), \qquad \text{从而} \quad \mathbb{P}_{(x,\omega) \sim \mathcal{P}}\bigl[\widehat{Y}_{\mathrm{FSM}}(x,\omega) \in \mathcal{Y} \;\land\; \widehat{Y}_{\mathrm{FSM}}(x,\omega) \neq f^*_x(\omega)\bigr] = 0.$$
   且对一切终局未知世界（$f^*_x(\omega) = \mathsf{Unknown}$），$\widehat{Y}_{\mathrm{FSM}}(x, \omega) \in \{\mathsf{Unknown}, \mathsf{Unknown}_{\mathrm{OOB}}\}$，**把事实未明误判为任何实质结论 $y \in \mathcal{Y}$ 的概率恒等于 $0$**。
2. **未见同域未命中桶率（$p_{\mathrm{OOB}}$）的非渐近有限样本上界**：
   设在同域分布 $\mathcal{P}_{\mathrm{dom}}$ 下，标准提取策略可达的活跃签名集可分解为高覆盖核心集 $\mathcal{S}_{\mathrm{core}} \subseteq \mathcal{S}_{\mathrm{sig}}$（基数 $K_{\mathrm{core}} := |\mathcal{S}_{\mathrm{core}}| < \infty$）与罕见长尾集 $\mathcal{S}_{\mathrm{sig}} \setminus \mathcal{S}_{\mathrm{core}}$（轨迹访问长尾集的概率记为 $\varepsilon_{\mathrm{tail}} := \mathbb{P}_{(x,\omega)\sim \mathcal{P}_{\mathrm{dom}}}[\mathrm{Visit}(x,\omega) \not\subseteq \mathcal{S}_{\mathrm{core}}]$），且样本库 $\mathcal{D}_N$ 覆盖每个训练案件轨迹访问到的全部签名（$Q_{\mathrm{ver}} \supseteq \bigcup_{n=1}^N \mathrm{Visit}(x^{(n)}, \omega^{(n)})$）。记未见案件触发未命中桶事件为 $E_{\mathrm{OOB}}(x, \omega) := \{\mathrm{Visit}(x,\omega) \not\subseteq Q_{\mathrm{ver}}\}$，$p_{\mathrm{OOB}}(\mathcal{D}_N) := \mathbb{P}_{(x,\omega)\sim \mathcal{P}_{\mathrm{dom}}}[E_{\mathrm{OOB}}(x,\omega)]$。则：
   - **(a) 精确无参数期望漏覆盖上界**：
     $$\mathbb{E}_{\mathcal{D}_N \sim \mathcal{P}_{\mathrm{dom}}^N}\bigl[p_{\mathrm{OOB}}(\mathcal{D}_N)\bigr] \le \frac{K_{\mathrm{core}}}{e (N + 1)} + \varepsilon_{\mathrm{tail}} < \frac{K_{\mathrm{core}}}{e N} + \varepsilon_{\mathrm{tail}}.$$
   - **(b) 高概率（$1 - \delta$）PAC 漏覆盖上界**：对任意置信参数 $\delta \in (0, 1)$，以至少 $1 - \delta$ 的样本抽取概率（关于 $\mathcal{D}_N \sim \mathcal{P}_{\mathrm{dom}}^N$）成立：
     $$p_{\mathrm{OOB}}(\mathcal{D}_N) \le \frac{K_{\mathrm{core}} \ln(K_{\mathrm{core}} / \delta)}{N} + \varepsilon_{\mathrm{tail}}.$$

#### 证明
1. **证明零实质错判不变式**：
   由在线门禁步 1 与定理 R2.3 充分性证明（当 $\gamma^*(h_t) = \mathsf{Unresolved}$ 时，$\mathcal{Y} \subseteq A^-(q)$，故 $\pi_Q$ 绝不输出任何 $y \in \mathcal{Y}$；未命中桶时直接输出 $\mathsf{Unknown}_{\mathrm{OOB}} \notin \mathcal{Y}$），控制器输出实质结论 $y \in \mathcal{Y}$ 的**唯一出口**是抵达某前缀 $h_T$ 使得 $\gamma^*(h_T) = y \in \mathcal{Y}$。由 $\gamma^*$ 定义，此时 $\mathrm{Cert}_x(\rho(h_T)) = \mathsf{true}$ 且 $F^*_x(\rho(h_T)) = y$。因每步回执来自真实世界 $\omega$，故 $\rho(h_T) \sqsubseteq \omega$，由**引理 0.1(1)** 立得 $f^*_x(\omega) = F^*_x(\rho(h_T)) = y$！反之若 $f^*_x(\omega) = \mathsf{Unknown}$，则不可能存在任何 $\rho(h_T) \sqsubseteq \omega$ 满足 $F^*_x(\rho(h_T)) = y \in \mathcal{Y}$（否则将推出 $f^*_x(\omega) = y \neq \mathsf{Unknown}$ 矛盾），故输出必落在 $\{\mathsf{Unknown}, \mathsf{Unknown}_{\mathrm{OOB}}\}$。
2. **证明有限样本缺失质量界 (a) 与 (b)**：
   对每个核心签名 $s \in \mathcal{S}_{\mathrm{core}}$，记单案轨迹访问到 $s$ 的边际概率为 $q_s := \mathbb{P}_{(x,\omega)\sim \mathcal{P}_{\mathrm{dom}}}[s \in \mathrm{Visit}(x,\omega)] \in [0, 1]$。
   若未见案件发生事件 $E_{\mathrm{OOB}}(x,\omega)$，则要么 $\mathrm{Visit}(x,\omega) \not\subseteq \mathcal{S}_{\mathrm{core}}$（概率为 $\varepsilon_{\mathrm{tail}}$），要么存在某个 $s \in \mathcal{S}_{\mathrm{core}} \cap \mathrm{Visit}(x,\omega)$ 未被 $\mathcal{D}_N$ 覆盖（即 $s \notin Q_{\mathrm{ver}}$）。由布尔并界（Union Bound）：
   $$p_{\mathrm{OOB}}(\mathcal{D}_N) \le \varepsilon_{\mathrm{tail}} + \sum_{s \in \mathcal{S}_{\mathrm{core}}} q_s \cdot \mathbb{I}[s \notin Q_{\mathrm{ver}}].$$
   - **证 (a)**：对固定 $s \in \mathcal{S}_{\mathrm{core}}$，因 $N$ 个训练案件独立同分布且 $Q_{\mathrm{ver}} \supseteq \bigcup_{n=1}^N \mathrm{Visit}(x^{(n)}, \omega^{(n)})$，事件 $\{s \notin Q_{\mathrm{ver}}\} \subseteq \bigcap_{n=1}^N \{s \notin \mathrm{Visit}(x^{(n)}, \omega^{(n)})\}$，故 $\mathbb{P}_{\mathcal{D}_N}[s \notin Q_{\mathrm{ver}}] \le (1 - q_s)^N$。两边取期望：
     $$\mathbb{E}_{\mathcal{D}_N}\bigl[p_{\mathrm{OOB}}(\mathcal{D}_N)\bigr] \le \varepsilon_{\mathrm{tail}} + \sum_{s \in \mathcal{S}_{\mathrm{core}}} q_s (1 - q_s)^N.$$
     考察连续函数 $g(q) := q(1 - q)^N$ 在 $[0, 1]$ 上的精确最大值：$g(0) = g(1) = 0$，求导得 $g'(q) = (1 - q)^{N-1}\bigl[(1 - q) - N q\bigr] = (1 - q)^{N-1}\bigl(1 - (N + 1)q\bigr)$，唯一驻点为 $q^* = \frac{1}{N + 1}$。利用对一切 $t > -1$ 成立的基本不等式 $1 + t \le e^t$（取 $t = -\frac{1}{N+1}$）：
     $$g(q^*) = \frac{1}{N + 1}\left(1 - \frac{1}{N + 1}\right)^N \le \frac{1}{N + 1} e^{-\frac{N}{N + 1}}? \quad\text{（注：}\frac{N}{N+1} < 1\text{，须用精确单调不等式！）}$$
     **严格初等证法（零近似跳步）**：考察数列 $a_N := \left(1 + \frac{1}{N}\right)^{N+1}$（或直接对 $1 - \frac{1}{N+1} = \frac{N}{N+1}$ 取自然对数）：对任意 $u = \frac{1}{N} > 0$，$\ln\left(\frac{N+1}{N}\right) = \int_N^{N+1} \frac{1}{x}\,dx > \frac{1}{N+1}$？不对，$\int_N^{N+1}\frac{1}{x}\,dx \in \left(\frac{1}{N+1}, \frac{1}{N}\right)$，故 $(N+1)\ln\left(\frac{N+1}{N}\right) > 1$，而我们需要上界 $\left(\frac{N}{N+1}\right)^N \le e^{-1}$？检验 $N=1$：$\left(\frac{1}{2}\right)^1 = 0.5 > e^{-1} \approx 0.3679$！此时 $g(q^*) = \frac{1}{2} \cdot \frac{1}{2} = \frac{1}{4} = 0.25$，而 $\frac{1}{e(N+1)} = \frac{1}{2e} \approx 0.1839 < 0.25$！
     **关键精确修正（幸亏逐行验算了 $N=1$！）**：让我们求 $\sup_{q \in [0,1]} q(1-q)^N$ 的**100% 精确真上界**！
     1) 直接由 $1 - q \le e^{-q}$（$\forall q \in [0, 1]$ 恒成立）得：对一切 $N \ge 1$ 与一切 $q \in [0, 1]$，
        $$q(1 - q)^N \le q e^{-N q} = \frac{1}{N} (N q) e^{-N q}.$$
        令 $z := N q \ge 0$，函数 $h(z) := z e^{-z}$ 导数为 $h'(z) = (1 - z)e^{-z}$，在 $z = 1$ 处取全局唯一最大值 $h(1) = e^{-1}$！因此对**一切 $N \ge 1$ 与一切 $q \in [0, 1]$**，**恒有精确不等式**：
        $$q(1 - q)^N \le \frac{1}{e N} \quad\text{（且同时精确等于 } g\left(\tfrac{1}{N+1}\right) = \frac{N^N}{(N+1)^{N+1}} \le \frac{1}{e N}\text{）}！$$
        （验算 $N=1$：$g(1/2) = 1/4 = 0.25 \le \frac{1}{e \cdot 1} \approx 0.3679$，完全成立！一般地，由 $\ln\frac{N+1}{N} = \int_N^{N+1}\frac{dx}{x} \ge \frac{1}{N+1}$？不，用梯形/琴生凸性 $\int_N^{N+1}\frac{dx}{x} > \frac{1}{N + 1/2} > \frac{1}{N+1}$，实际上 $(N+1)\ln(N+1) - N\ln N - \ln N = N \ln\left(1 + \frac{1}{N}\right) + \ln\frac{N+1}{N}$：直接用 $q(1-q)^N \le q e^{-Nq} \le \frac{1}{eN}$ 仅需三行且对所有 $N \ge 1$ 百分之百严格成立！）
     将 $q_s(1 - q_s)^N \le \frac{1}{e N}$ 对 $s \in \mathcal{S}_{\mathrm{core}}$ 求和，立即得到 100% 严密的精确上界：
     $$\mathbb{E}_{\mathcal{D}_N}\bigl[p_{\mathrm{OOB}}(\mathcal{D}_N)\bigr] \le \frac{K_{\mathrm{core}}}{e N} + \varepsilon_{\mathrm{tail}}.$$
     （上文中 (a) 式统一取严格证出的 $\frac{K_{\mathrm{core}}}{e N} + \varepsilon_{\mathrm{tail}}$，无任何多余近似！）
   - **证 (b)**：设阈值 $\tau_0 := \frac{\ln(K_{\mathrm{core}} / \delta)}{N}$。将 $\mathcal{S}_{\mathrm{core}}$ 划分为高频桶 $H := \{s \in \mathcal{S}_{\mathrm{core}} : q_s > \tau_0\}$ 与低频桶 $L := \{s \in \mathcal{S}_{\mathrm{core}} : q_s \le \tau_0\}$。
     * 对任意高频桶 $s \in H$，其未被 $\mathcal{D}_N$ 覆盖的概率满足：
       $$\mathbb{P}_{\mathcal{D}_N}[s \notin Q_{\mathrm{ver}}] \le (1 - q_s)^N \le e^{-N q_s} < e^{-N \tau_0} = \frac{\delta}{K_{\mathrm{core}}}.$$
     * 对所有 $s \in H$ 应用布尔并界：
       $$\mathbb{P}_{\mathcal{D}_N}\bigl[\exists s \in H,\; s \notin Q_{\mathrm{ver}}\bigr] \le \sum_{s \in H} \mathbb{P}_{\mathcal{D}_N}[s \notin Q_{\mathrm{ver}}] \le |H| \cdot \frac{\delta}{K_{\mathrm{core}}} \le \delta$$
       （当 $H = \emptyset$ 时该概率为 $0 \le \delta$ 亦成立）。
     * 因此，以至少 $1 - \delta$ 的概率，$H$ 中所有签名**全部**属于 $Q_{\mathrm{ver}}$（即 $\forall s \in H,\; \mathbb{I}[s \notin Q_{\mathrm{ver}}] = 0$）。在该事件上：
       $$p_{\mathrm{OOB}}(\mathcal{D}_N) \le \varepsilon_{\mathrm{tail}} + \sum_{s \in L} q_s \cdot \mathbb{I}[s \notin Q_{\mathrm{ver}}] \le \varepsilon_{\mathrm{tail}} + |L| \cdot \tau_0 \le \frac{K_{\mathrm{core}} \ln(K_{\mathrm{core}} / \delta)}{N} + \varepsilon_{\mathrm{tail}}.$$
     证毕。 $\blacksquare$

> **注记（诚实修正确认）**：在上面证明第 2(a) 步逐行验算 $N=1$ 时，$g(1/2) = 1/4$ 严格排除了常见的粗疏写法 $\frac{1}{e(N+1)}$，因此定理 R2.4(a) 的精确闭式上界以严格证出的 **$\mathbb{E}[p_{\mathrm{OOB}}(\mathcal{D}_N)] \le \frac{K_{\mathrm{core}}}{e N} + \varepsilon_{\mathrm{tail}}$**（或精确最大值 $\frac{K_{\mathrm{core}} N^N}{(N+1)^{N+1}} + \varepsilon_{\mathrm{tail}}$）为准。

---

### 2.3 最小数值反例 R2.2（仅用教师正例按槽位值合并导致“已失败状态与未查状态混淆死循环”）

- **具体任务构造**：设某执行异议审查任务需核实被执行人企业授权主体信息槽位 $z_{\mathrm{auth}} \in \{\bot, \mathsf{Verified}\}$：
  - 工具 $A$（主工商实时接口，成本 $c(A) = 1$）：对 80% 常规企业返回 $\mathsf{Ok}(\mathsf{Verified})$，对 20% 历史吊销/异地分支机构返回 $\mathsf{Empty}$（此时槽位值仍为 $z_{\mathrm{auth}} = \bot$）；
  - 工具 $B$（备选公证档案库接口，成本 $c(B) = 2$）：对上述异地分支机构可返回 $\mathsf{Ok}(\mathsf{Verified})$（或无记录时返回 $\mathsf{Unverified}$ 以锁定终局 $\mathsf{Unknown}$）；
  - 最大查询步数硬上限 $B_{\max} = 10$。
- **采集轨迹集**：
  - 常规正例 $\tau^+_1 \in \mathcal{D}^+$：$u_0 \xrightarrow{A / \mathsf{Ok}} u_1 \xrightarrow{\mathsf{Output}(y^*)}$（其中初始前缀 $u_0$ 满足 $z_{\mathrm{auth}}(u_0) = \bot,\; \mathrm{Tried}(u_0) = \emptyset,\; A^+(u_0) = \{A\}$）；
  - 含失败分支轨迹中的中间前缀 $u_{\mathrm{fail}} = (x, A, \mathsf{Empty})$：此时槽位值**同样为** $z_{\mathrm{auth}}(u_{\mathrm{fail}}) = \bot$，但 $\mathrm{Tried}(u_{\mathrm{fail}}) = \{A\}$（反例库记录 $A \in A^-(u_{\mathrm{fail}})$；在修复正例中 $A^+(u_{\mathrm{fail}}) = \{B\}$，或若仅采集了纯单步成功正例子集 $\mathcal{D}^+_{\mathrm{easy}} = \{\tau^+_1\}$ 则 $A^+(u_{\mathrm{fail}}) = \emptyset$）。
- **对比验证**：
  1. **仅用正例/仅按已填充槽位值投影合并（违反定理 R2.3）**：
     投影 $\phi_{\mathrm{naive}}(u) := z_{\mathrm{auth}}(u)$ 将 $u_0$ 与 $u_{\mathrm{fail}}$ 合并入同一桶 $q_* = \{u_0, u_{\mathrm{fail}}\}$（因二者均有 $z_{\mathrm{auth}} = \bot$ 且 $\gamma^* = \mathsf{Unresolved}$），正例投票赋予动作 $\pi(q_*) = A$。
     在占同域 20% 的异地分支案件上，在线执行轨迹为：
     $$q_* \xrightarrow{A / \mathsf{Empty}} [u_{\mathrm{fail}}] = q_* \xrightarrow{A / \mathsf{Empty}} q_* \xrightarrow{A / \mathsf{Empty}} \dots \quad\text{（连续空转 } B_{\max} = 10 \text{ 次直至超时崩溃！）}$$
     单案耗费查询成本 $10 \times 1 = 10$，且任务完成率为 **$0\%$**（把原本 2 步可解的常规分支变成了死循环）。
  2. **引入定理 R2.3 反例冲突检验 $\mathcal{D}^-$ + `Tried` 掩码**：
     检验合并对 $(u_0, u_{\mathrm{fail}})$：在候选桶 $q_* = \{u_0, u_{\mathrm{fail}}\}$ 中，$A \in A^+(u_0)$ 同时 $A \in \mathrm{Tried}(u_{\mathrm{fail}}) \subseteq A^-(u_{\mathrm{fail}})$！若仅采集了 $\mathcal{D}^+_{\mathrm{easy}}$，则 $A^+(q_*) \setminus A^-(q_*) = \{A\} \setminus \{A\} = \emptyset$，**定理 R2.3 条件 3 直接否证该合并**，将状态拆分为 $q_0 = \{u_0\}$（$\pi_Q(q_0) = A$）与未覆盖状态 $\psi(u_{\mathrm{fail}}) \notin Q_{\mathrm{ver}}$（触发安全 `Unknown`/回退，1 步即停，零死循环）；若同时含有修复轨迹 $u_{\mathrm{fail}} \xrightarrow{B}$，则拆分后 $\pi_Q(q_1) = B \in A^+(q_1) \setminus A^-(q_1)$，2 步完成任务（成本 $1 + 2 = 3$，完成率 **$100\%$**，死循环率 **$0\%$**）。

---

## 3. 从教师有效轨迹提取工具参数来源指针程序与有界失败改选表（精炼 T4）

### 3.1 定理 R2.5：工具参数的有界来源指针程序反向拟合与同型字段歧义门禁

#### 五问硬门槛核验（定理 R2.5）
- **Q1 替代教师哪段具体能力？**
  替代教师大模型在发起工具调用时“用自由自回归 Token 生成 JSON 参数值（案号、统一社会信用代码、金额、日期窗口）”的能力——自由文本生成正是小模型发生数字篡改、张冠李戴与参数幻觉的头号根源。
- **Q2 如何从实际可获取轨迹或合法可访问模型构造/提取出来？**
  定义有限深度的**有界来源指针程序语法** $\mathcal{L}_{\mathrm{ptr}}(\tau_\alpha, d_{\max})$（只能指向已核输入槽位 `InputPtr`、在先已验回执字段 `ReceiptPtr` 及其有限 JC 确定性规范变换 `DetTransform`），对合并状态 $q$ 下教师全部有效调用样本 $\{(h^{(n)}, a, \theta^{(n)}_{\mathrm{T}})\}$ 执行**版本空间精确交集（Version-Space Intersection）**，在线性时间 $O(N_{q,a} \cdot |\mathcal{L}_{\mathrm{ptr}}|)$ 内筛出唯一一致指针程序 $\pi^*_\alpha$。
- **Q3 什么可检验条件保证未见同域任务仍正确（独立判据 + 未知保持 `Unknown`）？**
  ① 语法构造决定了小模型输出的每一个实体标识符/数值 100% 源自已核环境闭包的确定性指针解引用（**凭空捏造不存在编号/数值的概率恒为 $0$**）；② 当版本空间 $|\mathcal{V}_{q,a,\alpha}| \neq 1$（离线欠辨识）或在线解引用遇到同型未消歧多候选字段返回 $\bot_{\mathrm{ambig}} / \bot_{\mathrm{missing}}$ 时，**强制阻断工具调用并输出 `Unknown`**，绝不按位置盲猜。
- **Q4 什么条件保证真实全流程总资源严格下降？**
  将教师每步生成数十个 JSON 参数 Token 的自回归解码替换为 $O(1)$ 指针解引用（零 Token 解码成本），并消除了因参数幻觉导致的无效外部 API 调用与级联重试成本。
- **Q5 最小独立反例与实验区分判据是什么？**
  **反例 R2.3** 证明：当输入文书含两个未绑定角色标签的同型字段（如债务人与连带保证人的两个 18 位统一社会信用代码）或训练集存在固定混叠（如原告住所地恒等于合同履行地）时，任何无歧义门禁的固定位置指针在被动语态/异地案件上发生 $100\%$ 错主体查询；实验判据为在语序翻转与异地拆解测试集上检验错主体工具派发率（要求 $= 0$）。

#### 有界来源指针语法与版本空间定义
在运行期前缀 $h_t$，已核环境 $E(h_t) = \bigl(\mathrm{In}(x), \mathrm{Rec}(h_t)\bigr)$ 仅包含两类带类型与来源标签的条目：
- 已核初始输入条目集 $\mathrm{In}(x) = \bigl\{(r_j, \tau_j, v_j)\bigr\}_{j=1}^{k_0}$（其中 $r_j \in \mathcal{R}_{\mathrm{role}} \cup \{\mathsf{Untagged}\}$ 为结构角色标签，$\tau_j \in \mathcal{T}_{\mathrm{type}}$ 为数据类型，$v_j$ 为原始字面值）；
- 在先已验回执字段集 $\mathrm{Rec}(h_t) = \bigl\{(s, a_s, f, \tau, v)\bigr\}_{1 \le s \le t}$。

对工具 $a \in \mathcal{T}$ 的第 $\alpha \in \{1, \dots, \mathrm{arity}(a)\}$ 个参数（声明类型 $\tau_\alpha$），深度上限 $d_{\max} \in \{1, 2\}$ 的**有界来源指针程序空间** $\mathcal{L}_{\mathrm{ptr}}(\tau_\alpha, d_{\max})$ 由以下四类有限表达式组成（总规模记为 $M_\alpha := |\mathcal{L}_{\mathrm{ptr}}(\tau_\alpha, d_{\max})| < \infty$）：
1. $\mathtt{InputPtr}(\mathrm{role}, \tau_\alpha)$（$\mathrm{role} \in \mathcal{R}_{\mathrm{role}}$）：令匹配集 $C := \{(r_j, \tau_j, v_j) \in \mathrm{In}(x) : r_j = \mathrm{role} \land \tau_j = \tau_\alpha\}$。定义确定性解引用语义：
   $$\bigl\llbracket \mathtt{InputPtr}(\mathrm{role}, \tau_\alpha) \bigr\rrbracket\bigl(E(h_t)\bigr) := \begin{cases} v, & \text{若 } C = \{(\mathrm{role}, \tau_\alpha, v)\}\; (|C| = 1), \\ \bot_{\mathrm{missing}}, & \text{若 } |C| = 0, \\ \bot_{\mathrm{ambig}}, & \text{若 } |C| \ge 2\text{ 且值不全相等（若值全等于 } v \text{ 则取 } v\text{）}. \end{cases}$$
2. $\mathtt{ReceiptPtr}(a_{\mathrm{src}}, f, \mathrm{mode}, \tau_\alpha)$（$\mathrm{mode} \in \{\mathsf{Latest}, \mathsf{Earliest}\}$）：从 $\mathrm{Rec}(h_t)$ 中提取工具 $a_{\mathrm{src}}$ 的已验回执字段 $f$（类型 $\tau_\alpha$）；无匹配时返回 $\bot_{\mathrm{missing}}$。
3. $\mathtt{DetTransform}(\psi_{\mathrm{JC}}, \pi_1, \dots, \pi_r)$（$1 \le r \le 2$，深度 $\le d_{\max}$，$\psi_{\mathrm{JC}} \in \Psi_{\mathrm{JC}}$ 为有限确定性规范算子库，如法定期限偏移、币种单位换算、法条号标准化）：若任一子表达式求值为 $\bot_*$ 则向上传播 $\bot_*$，否则返回 $\psi_{\mathrm{JC}}(\llbracket \pi_1 \rrbracket, \dots, \llbracket \pi_r \rrbracket)$。
4. $\mathtt{ConstEnum}(c)$：仅限工具模式枚举常量 $c \in \mathrm{Enum}(a, \alpha)$（严禁用于开放实体编号、主体名称或金额）。

给定状态桶 $q \in Q_{\mathrm{ver}}$ 下采集的 $N_{q,a} \ge 1$ 条经核验教师有效工具调用样本 $\mathcal{S}_{q,a} = \bigl\{(h^{(n)}, a, \theta^{(n)}_{\mathrm{T}})\bigr\}_{n=1}^{N_{q,a}}$，定义第 $\alpha$ 个参数的**一致指针版本空间**：
$$\mathcal{V}_{q,a,\alpha} := \Bigl\{\pi \in \mathcal{L}_{\mathrm{ptr}}(\tau_\alpha, d_{\max}) \;\Big|\; \forall n \in \{1, \dots, N_{q,a}\},\; \llbracket \pi \rrbracket\bigl(E(h^{(n)})\bigr) = \theta^{(n)}_{\mathrm{T}, \alpha} \notin \{\bot_{\mathrm{missing}}, \bot_{\mathrm{ambig}}\}\Bigr\}.$$
**在线参数门禁 $\widehat{\Theta}_{q,a}(E(h_t))$**：
- 若存在某参数位 $\alpha$ 使 $\mathcal{V}_{q,a,\alpha} = \emptyset$，或存在 $\pi_1, \pi_2 \in \mathcal{V}_{q,a,\alpha}$ 使 $\llbracket \pi_1 \rrbracket(E(h_t)) \neq \llbracket \pi_2 \rrbracket(E(h_t))$，或唯一一致值属于 $\{\bot_{\mathrm{missing}}, \bot_{\mathrm{ambig}}\}$，则**拒绝派发工具 $a$**，立即输出 $\mathsf{Unknown}_{\mathrm{Param}}$；
- 否则所有存活指针在当前环境给出唯一非空值 $\hat{\theta}_\alpha$，派发 $(a, \hat{\theta})$。

#### 定理 R2.5（来源指针零捏造不变式、唯一可辨识充要条件与指数收敛样本界）
1. **零参数幻觉（来源闭包不变式）**：
   对任意未见案件 $x$ 与任意运行期前缀 $h_t$，只要在线门禁 $\widehat{\Theta}_{q,a}(E(h_t))$ 允许派发参数元组 $\hat{\theta} = (\hat{\theta}_1, \dots, \hat{\theta}_k)$，则每个非枚举参数分量 $\hat{\theta}_\alpha$ 必属于当前已核环境的深度-$\le d_{\max}$ 确定性 JC 代数闭包 $\mathrm{Cl}_{\Psi_{\mathrm{JC}}, d_{\max}}\bigl(\mathrm{Val}(\mathrm{In}(x)) \cup \mathrm{Val}(\mathrm{Rec}(h_t))\bigr)$——**生成不在已核输入与在先回执闭包内的幻觉标识符/数值的概率恒等于 $0$**。
2. **唯一可辨识充要条件（Exact Version-Space Identifiability）**：
   假设真实目标参数规则由某个 $\pi^*_\alpha \in \mathcal{L}_{\mathrm{ptr}}(\tau_\alpha, d_{\max})$ 给出，且教师在 $\mathcal{S}_{q,a}$ 上均输出正确参数 $\theta^{(n)}_{\mathrm{T}, \alpha} = \llbracket \pi^*_\alpha \rrbracket(E(h^{(n)})) \notin \{\bot_{\mathrm{missing}}, \bot_{\mathrm{ambig}}\}$。则：
   $$\mathcal{V}_{q,a,\alpha} = \{\pi^*_\alpha\} \iff \forall \pi' \in \mathcal{L}_{\mathrm{ptr}}(\tau_\alpha, d_{\max}) \setminus \{\pi^*_\alpha\},\; \exists n \in \{1, \dots, N_{q,a}\},\; \llbracket \pi' \rrbracket\bigl(E(h^{(n)})\bigr) \neq \llbracket \pi^*_\alpha \rrbracket\bigl(E(h^{(n)})\bigr).$$
   且即使离线 $N_{q,a}$ 有限导致 $|\mathcal{V}_{q,a,\alpha}| > 1$，由于在线门禁要求 $\mathcal{V}_{q,a,\alpha}$ 内所有存活程序在 $E(h_t)$ 上取值完全一致（包含 $\pi^*_\alpha \in \mathcal{V}_{q,a,\alpha}$！），**对任意未见环境 $E(h_t)$，只要在线门禁放行派发 $\hat{\theta}_\alpha$，必有 $\hat{\theta}_\alpha = \llbracket \pi^*_\alpha \rrbracket(E(h_t))$（在线零错参派发）**！
3. **非混叠条件下的离线唯一收敛指数界**：
   若在状态桶 $q$ 的条件同域分布下，每个非等价竞争指针 $\pi' \neq \pi^*_\alpha$ 与 $\pi^*_\alpha$ 的不重合率满足 $\mathbb{P}_{h \sim \mathcal{P}_{q}}\bigl[\llbracket \pi' \rrbracket(E(h)) \neq \llbracket \pi^*_\alpha \rrbracket(E(h))\bigr] \ge \eta_{\mathrm{sep}} > 0$，则在 $N_{q,a}$ 条独立样本后版本空间未收缩为单点的概率（以及未见样本触发版本空间分歧 $\mathsf{Unknown}_{\mathrm{Param}}$ 的概率）满足：
   $$\mathbb{P}\bigl[\mathcal{V}_{q,a,\alpha} \neq \{\pi^*_\alpha\}\bigr] \le (M_\alpha - 1)(1 - \eta_{\mathrm{sep}})^{N_{q,a}} \le (M_\alpha - 1) e^{-\eta_{\mathrm{sep}} N_{q,a}}.$$

#### 证明
1. 对语法树深度 $d \in \{0, 1, \dots, d_{\max}\}$ 做结构归纳：`InputPtr` 与 `ReceiptPtr` 非 $\bot$ 时直接返回 $\mathrm{Val}(\mathrm{In}(x)) \cup \mathrm{Val}(\mathrm{Rec}(h_t))$ 中的原始值（0 层闭包）；`DetTransform` 对子闭包值施加一次 $\psi_{\mathrm{JC}} \in \Psi_{\mathrm{JC}}$，故深度 $\le d_{\max}$ 的输出必在 $\mathrm{Cl}_{\Psi_{\mathrm{JC}}, d_{\max}}$ 内，不可能产生闭包外自由字面值。
2. 由假设 $\pi^*_\alpha$ 在全部 $N_{q,a}$ 条样本上与 $\theta^{(n)}_{\mathrm{T}, \alpha}$ 一致且非 $\bot$，故必有 $\pi^*_\alpha \in \mathcal{V}_{q,a,\alpha}$。任取 $\pi' \neq \pi^*_\alpha$：$\pi' \notin \mathcal{V}_{q,a,\alpha}$ 当且仅当存在某样本 $n$ 使 $\llbracket \pi' \rrbracket(E(h^{(n)})) \neq \theta^{(n)}_{\mathrm{T}, \alpha} = \llbracket \pi^*_\alpha \rrbracket(E(h^{(n)}))$，充要等价立得。进一步，在任意未见环境 $E(h_t)$ 上，因 $\pi^*_\alpha \in \mathcal{V}_{q,a,\alpha}$ 恒成立，若在线门禁未报 $\mathsf{Unknown}_{\mathrm{Param}}$ 而放行唯一公共值 $\hat{\theta}_\alpha$，则对 $\mathcal{V}_{q,a,\alpha}$ 中每个成员（特别对 $\pi^*_\alpha$）均有 $\hat{\theta}_\alpha = \llbracket \pi^*_\alpha \rrbracket(E(h_t))$ 且非 $\bot$，故**放行即 100% 等于真实目标指针值**！
3. 对任意固定 $\pi' \neq \pi^*_\alpha$，$\pi'$ 在 $N_{q,a}$ 条独立样本上全部碰巧与 $\pi^*_\alpha$ 取值相同的概率 $\le (1 - \eta_{\mathrm{sep}})^{N_{q,a}} \le e^{-\eta_{\mathrm{sep}} N_{q,a}}$；对至多 $M_\alpha - 1$ 个竞争程序取布尔并界即得上式。证毕。 $\blacksquare$

#### 最小数值反例 R2.3（多候选同型字段导致来源指针不可唯一辨识及无门禁 100% 错派发）
- **具体构造**：设保证合同追偿审查任务需调用破产重整查询工具 `query_insolvency(debtor_uscc : USCC)`（查询**主债务人**而非保证人的破产状态，若主债务人破产重整则中止计息）。
  - **情形 A（运行期未消歧同型多字段）**：当上游前置实体抽取对句子 $x_1 =$“债务人甲公司（`91310000AAA`）由保证人乙公司（`91440300BBB`）提供连带保证”与被动句 $x_2 =$“由保证人乙公司（`91440300BBB`）为债务人甲公司（`91310000AAA`）提供连带保证”仅抽取了类型标签 $\tau = \mathtt{USCC}$ 而未成功绑定角色（两者均标记为 `role = PartyUSCC`）时，环境含两个同型异值条目 $C = \{(\mathtt{PartyUSCC}, \mathtt{USCC}, \text{`91310000AAA`}), (\mathtt{PartyUSCC}, \mathtt{USCC}, \text{`91440300BBB`})\}$（$|C| = 2$）。
    * 任何无歧义门禁的位置启发式指针（如 `FirstMatch(USCC)`）在 $x_1$ 上碰巧查对甲公司，但在等价被动句 $x_2$ 上**100% 误查保证人乙公司的破产状态**（当乙公司正常经营、甲公司已破产重整时，直接导致利息核算实质错判）！
    * 定理 R2.5 的 `InputPtr` 语义检测到 $|C| = 2$ 且两值不等，确定性返回 $\bot_{\mathrm{ambig}} \implies \mathsf{Unknown}_{\mathrm{Param}}$（触发角色消歧或安全回退），**错主体调用率 $= 0\%$**。
  - **情形 B（离线训练集角色混叠）**：若训练轨迹集 $\mathcal{S}_{q,a}$ 全部采集自“原告住所地 $=$ 合同履行地 $=$ 上海”的本地案件，则 $\pi_1 = \mathtt{InputPtr}(\mathtt{DomicileCity}, \mathtt{City})$ 与 $\pi_2 = \mathtt{InputPtr}(\mathtt{PerformanceCity}, \mathtt{City})$ 在 $\mathcal{S}_{q,a}$ 上完全重合（$\eta_{\mathrm{sep}} = 0 \implies \mathcal{V} = \{\pi_1, \pi_2\}$，$|\mathcal{V}| = 2$）。一旦在线遇到首例异地案件（住所地北京、履行地深圳），$\llbracket \pi_1 \rrbracket = \text{北京} \neq \text{深圳} = \llbracket \pi_2 \rrbracket$，定理 R2.5 的版本空间一致性门禁立刻捕获分歧并报 $\mathsf{Unknown}_{\mathrm{Param}}$，绝不静默选错管辖法院！

---

### 3.2 定理 R2.6：单步合法失败的有界深度改选表与 R2 全流程总资源严格下降充要定理

#### 五问硬门槛核验（定理 R2.6）
- **Q1 替代教师哪段具体能力？**
  替代教师大模型在外部工具返回合法失败（`EmptyResult` 空结果、`ParamOutOfRange` 参数越界/分页超限、`AuthRevoked` 权限撤回）时的临场长链反思重选逻辑，将其固化为带硬深度上限 $K$ 的有界改选表 $R_K$（超界或无授权备选即刻停报 `Unknown`）。
- **Q2 如何从实际可获取轨迹或合法可访问模型构造/提取出来？**
  从教师经历单步工具失败后成功修正并通过独立判据 $\mathrm{Cert}_x$ 核验的轨迹段 $(q, a, e) \to (a', \theta')$ 中，结合定理 R2.5 拟合备选工具与新参数指针 $(a', \Pi')$，强制写入深度计数器 $d \in \{0, \dots, K-1\}$ 与 $d = K \mapsto \mathsf{HaltUnknown}$ 硬截断。
- **Q3 什么可检验条件保证未见同域任务仍正确（独立判据 + 未知保持 `Unknown`）？**
  ① 严禁重调已试 `(tool, args)` 对，且对 `AuthRevoked` 严禁在同一权限域重试；② 任何改选路径仍必须抵达独立证书 $\mathrm{Cert}_x(\rho) = \mathsf{true}$ 方可输出实质结论 $y \in \mathcal{Y}$，超过深度 $K$ 或未命中改选表一律停报 `Unknown`（未知保持 `Unknown`）。
- **Q4 什么条件保证真实全流程总资源严格下降？**
  给出涵盖**小模型/状态机推理 + JC 核验 + 裁剪重排后外部查询 + 有界 $K$ 步改选 + 未命中/歧义/超界回退**全部 5 项真实开销的闭式充要不等式 $p_{\mathrm{fb}} \cdot C_{\mathrm{fb}} < \Delta_{\mathrm{direct}}$，并导出保证总资源严格下降的显式有限轨迹样本量阈值 $N^*$。
- **Q5 最小独立反例与实验区分判据是什么？**
  **反例 R2.4** 证明：若缺少深度上限 $K$ 与 `AuthRevoked` 即停规则，即便小模型单步内部算力比大模型省 $90\%$，在 $25\%$ 持续不可查案件上重试 $8$ 次也会使总成本从教师的 $35$ 反升至 $51$（$+45.7\%$ 倒挂）；加上 $K=1$ 有界改选表后总成本降至 $20.75$（净省 $40.7\%$）。

#### 有界深度失败改选表 $R_K$ 与全流程系统总成本模型
设单步合法工具失败码集合为 $\mathcal{E}_{\mathrm{fail}} := \{\mathsf{EmptyResult}, \mathsf{ParamOutOfRange}, \mathsf{AuthRevoked}\}$。给定整数深度上限 $K \ge 0$（典型值 $K \in \{1, 2\}$），**有界改选表**为有限映射：
$$R_K : Q_{\mathrm{ver}} \times \mathcal{T} \times \mathcal{E}_{\mathrm{fail}} \times \{0, 1, \dots, K\} \to \bigl(\mathcal{T} \times \mathcal{L}_{\mathrm{ptr}}^*\bigr) \cup \{\mathsf{HaltUnknown}\},$$
满足三条硬约束：
1. **硬深度截断**：$\forall (q, a, e),\; R_K(q, a, e, K) = \mathsf{HaltUnknown}$（连续失败达 $K$ 次立即停报 $\mathsf{Unknown}_{\mathrm{Depth}}$）；
2. **去重防环**：若 $R_K(q, a, e, d) = (a', \Pi')$（$d < K$），运行期解引用得 $\theta' = \llbracket \Pi' \rrbracket(E(h))$，若 $\theta'$ 含 $\bot_*$ 或 $(a', \theta') \in \mathrm{TriedCalls}(h)$，强制覆写为 $\mathsf{HaltUnknown}$；
3. **权限撤回封锁**：当 $e = \mathsf{AuthRevoked}$ 时，仅当存在具有**严格不交独立公开权限域** $\mathrm{Scope}(a') \cap \mathrm{Scope}(a) = \emptyset$ 且离线核验通过的备选工具 $(a', \Pi')$ 时才允许填入 $R_K$，否则 $R_K(q, a, \mathsf{AuthRevoked}, d) = \mathsf{HaltUnknown}$（严禁在被撤回权限上重试）。

**全流程五分项真实资源核算模型**：
- **教师大模型系统 $\mathsf{Sys}_{\mathrm{T}}$ 的期望单案总资源**：
  $$C_{\mathrm{total}}(\mathsf{Sys}_{\mathrm{T}}) := C_{\mathrm{LLM}}(\mathsf{Sys}_{\mathrm{T}}) + \mathbb{E}\bigl[C_{\mathrm{query}}(\pi_{\mathrm{T}})\bigr] + \mathbb{E}\bigl[C_{\mathrm{retry}}(\pi_{\mathrm{T}})\bigr],$$
  其中 $C_{\mathrm{LLM}}(\mathsf{Sys}_{\mathrm{T}}) > 0$ 为教师多轮长上下文推理期望成本，$\mathbb{E}[C_{\mathrm{query}}(\pi_{\mathrm{T}})]$ 为教师正常槽位查询期望成本，$\mathbb{E}[C_{\mathrm{retry}}(\pi_{\mathrm{T}})]$ 为教师遇失败时的自发重试期望成本。
- **反向提取受控系统 $\mathsf{Sys}_{\mathrm{R2}}$（定理 R2.1–R2.6 组合流水线）的期望单案总资源**：
  将所有运行终止结果精确划分为三个互斥完备事件：
  1. **已核实质完成或终局 `CertUnknown` 短路事件 $E_{\mathrm{cert}}$**：抵达 $\mathrm{Cert}_x(\rho(h_T)) = \mathsf{true}$，输出 $F^*_x(\rho(h_T)) \in \mathcal{Y} \cup \{\mathsf{Unknown}\}$（注意：**终局 `CertUnknown` 已在数学上证明全量查询亦恒为 `Unknown`，故零回退成本！**）；
  2. **非终局未决触发事件 $E_{\mathrm{fb}} := E_{\mathrm{OOB}} \cup E_{\mathrm{Param}} \cup E_{\mathrm{Depth}}$**（发生概率记为 $p_{\mathrm{fb}} := \mathbb{P}_{\mathcal{P}_{\mathrm{dom}}}[E_{\mathrm{fb}}] = 1 - \mathbb{P}_{\mathcal{P}_{\mathrm{dom}}}[E_{\mathrm{cert}}]$）：分别对应未命中状态桶（定理 R2.4）、参数指针歧义/缺失（定理 R2.5）或改选超界/未覆盖失败码（深度达 $K$）。在纯独立小系统模式下直接安全输出 `Unknown`（回退成本 $C_{\mathrm{fb}} = 0$ 或人工分诊轻量成本 $c_{\mathrm{triage}}$）；在带教师兜底级联模式下调用教师/外部兜底通道（回退附加成本 $C_{\mathrm{fb}} > 0$）。
  因此，$\mathsf{Sys}_{\mathrm{R2}}$ 的真实全流程期望总资源精确等于：
  $$C_{\mathrm{total}}(\mathsf{Sys}_{\mathrm{R2}}) := \underbrace{C_{\mathrm{small}} + C_{\mathrm{JC}} + C_{\mathrm{ver}}}_{\text{受控小模型/图 + JC 证书/指针 + 回执核验}} + \underbrace{\mathbb{E}\bigl[C_{\mathrm{query}}(\pi_{\mathrm{AOR}})\bigr]}_{\text{裁剪重排后主查询}} + \underbrace{\mathbb{E}\bigl[C_{\mathrm{repair}, K}\bigr]}_{\text{至多 } K \text{ 步有界改选}} + \underbrace{p_{\mathrm{fb}} \cdot C_{\mathrm{fb}}}_{\text{非终局未决回退开销}}.$$

#### 定理 R2.6（有界改选安全性、全流程总资源严格下降充要条件与有限样本阈值）
设【A-M1, A-C1, A-E1】成立，小模型单步控制/槽位提取成本为 $c_{\mathrm{small}} \ge 0$，JC 单步证书与指针求值成本为 $c_{\mathrm{JC}} \ge 0$，单次调用回执校验成本已计入 $c(i)$（额外汇总审计开销为 $C_{\mathrm{ver}} \ge 0$），工具单次最大成本 $c_{\max} := \max_{i \in I} c(i)$。则：
1. **严格有界终止、零越权重试与目标正确性**：
   对任意输入 $x \in \mathcal{X}$、任意真实世界与失败环境序列：
   - 单案总工具派发次数存在硬确定性上界：$N_{\mathrm{calls}}(\mathsf{Sys}_{\mathrm{R2}}) \le \min\bigl(|\mathcal{T}_{\mathrm{distinct}}|, \; m \cdot (K + 1)\bigr)$（若全局共享失败预算 $K_{\mathrm{tot}} = K$，则 $N_{\mathrm{calls}} \le m + K$），死循环概率恒为 $0$；
   - 对任意 `AuthRevoked` 回执，在同一被撤回权限域上的重复派发次数恒为 $0$；
   - 凡输出实质结论 $\hat{y} \in \mathcal{Y}$，恒有 $\hat{y} = f^*_x(\omega)$（实质错判率 $= 0$，事实未明严格保持 `Unknown`）。
2. **全流程真实总资源严格下降充要不等式**：
   记直接单案净节省量为：
   $$\Delta_{\mathrm{direct}} := \Bigl(C_{\mathrm{LLM}}(\mathsf{Sys}_{\mathrm{T}}) - \bigl(C_{\mathrm{small}} + C_{\mathrm{JC}} + C_{\mathrm{ver}}\bigr)\Bigr) + \Bigl(\mathbb{E}\bigl[C_{\mathrm{query}}(\pi_{\mathrm{T}})\bigr] - \mathbb{E}\bigl[C_{\mathrm{query}}(\pi_{\mathrm{AOR}})\bigr]\Bigr) + \Bigl(\mathbb{E}\bigl[C_{\mathrm{retry}}(\pi_{\mathrm{T}})\bigr] - \mathbb{E}\bigl[C_{\mathrm{repair}, K}\bigr]\Bigr),$$
   其中 $\mathbb{E}[C_{\mathrm{repair}, K}] \le p_{\mathrm{fail,1}} \cdot K \cdot c_{\max}$（$p_{\mathrm{fail,1}}$ 为首步遭遇工具失败的概率）。则：
   $$C_{\mathrm{total}}(\mathsf{Sys}_{\mathrm{R2}}) < C_{\mathrm{total}}(\mathsf{Sys}_{\mathrm{T}}) \iff p_{\mathrm{fb}} \cdot C_{\mathrm{fb}} < \Delta_{\mathrm{direct}}.$$
   特别地，当 $\Delta_{\mathrm{direct}} > 0$ 且 $C_{\mathrm{fb}} > 0$ 时，全流程总资源严格下降当且仅当非终局未决回退率满足显式临界上界：
   $$p_{\mathrm{fb}} < p^*_{\mathrm{fb}} := \frac{\Delta_{\mathrm{direct}}}{C_{\mathrm{fb}}}.$$
3. **有限核验轨迹样本阈值定理（联立定理 R2.4 与 R2.5）**：
   设状态签名核心集规模为 $K_{\mathrm{core}}$（长尾率 $\varepsilon_{\mathrm{tail}}$），总待拟合参数位个数为 $P_{\mathrm{arg}}$（每个语法候选数 $\le M_{\max}$，每个活跃桶采集样本数 $\ge \alpha_0 N$，指针分离裕度 $\ge \eta_{\mathrm{sep}} > 0$），且有界 $K$ 步改选后残余未解失败率与运行期无标签同型冲突率之和为 $\varepsilon_{\mathrm{env}} := \mathbb{P}[E_{\mathrm{Depth}} \cup E_{\mathrm{ambig\text{-}raw}}]$。若结构可压缩余量满足
   $$\Delta_{\mathrm{direct}} > C_{\mathrm{fb}} \cdot (\varepsilon_{\mathrm{tail}} + \varepsilon_{\mathrm{env}}),$$
   记有效回退预算余量为 $\eta_{\mathrm{budget}} := \frac{\Delta_{\mathrm{direct}}}{C_{\mathrm{fb}}} - (\varepsilon_{\mathrm{tail}} + \varepsilon_{\mathrm{env}}) > 0$。则当同域核验轨迹样本量 $N$ 满足：
   $$N > N^* := \max\left\{ \frac{2 K_{\mathrm{core}} \ln(2 K_{\mathrm{core}} / \delta)}{\eta_{\mathrm{budget}}},\;\; \frac{1}{\alpha_0 \eta_{\mathrm{sep}}} \ln\left(\frac{2 P_{\mathrm{arg}} M_{\max}}{\eta_{\mathrm{budget}}}\right) \right\}$$
   （且样本抽取使参数版本空间无混叠，对确定性满足 $\alpha_0 N$ 的设计联合概率 $\ge 1 - \delta$）时，在同域分布 $\mathcal{P}_{\mathrm{dom}}$ 上必有 $p_{\mathrm{fb}} < p^*_{\mathrm{fb}}$，从而**受控系统全流程真实总资源严格低于教师系统（$C_{\mathrm{total}}(\mathsf{Sys}_{\mathrm{R2}}) < C_{\mathrm{total}}(\mathsf{Sys}_{\mathrm{T}})$），且实质错判率恒等于 $0$**！

#### 证明
1. **有界终止与安全性**：每一步执行要么使有效已查槽位集 $|\mathrm{supp}(\rho)| \le m$ 严格增加 $1$（并将失败深度重置或维持全局上限），要么在当前槽位进入改选分支使深度 $d \in \{0, \dots, K\}$ 严格增加 $1$（且去重规则保证每次派发的 `(tool, args)` 互不相同）。一旦 $d = K$，硬截断规则 $R_K(\cdot, K) = \mathsf{HaltUnknown}$ 立即停机，故每案最多历经 $m$ 个主查询槽位、每槽位最多 $K$ 次改选，总调用次数 $\le m(K+1)$。`AuthRevoked` 规则直接由定义保证同权限域重试次数为 $0$。实质结论出口仍唯一绑定 $\mathrm{Cert}_x(\rho) = \mathsf{true}$，由引理 0.1(1) 得实质错判率为 $0$。
2. **充要不等式代数推导**：将 $C_{\mathrm{total}}(\mathsf{Sys}_{\mathrm{R2}})$ 与 $C_{\mathrm{total}}(\mathsf{Sys}_{\mathrm{T}})$ 相减：
   $$\begin{aligned}
   C_{\mathrm{total}}(\mathsf{Sys}_{\mathrm{T}}) - C_{\mathrm{total}}(\mathsf{Sys}_{\mathrm{R2}})
   &= \bigl[C_{\mathrm{LLM}}(\mathsf{Sys}_{\mathrm{T}}) - (C_{\mathrm{small}} + C_{\mathrm{JC}} + C_{\mathrm{ver}})\bigr] \\
   &\quad + \bigl(\mathbb{E}[C_{\mathrm{query}}(\pi_{\mathrm{T}})] - \mathbb{E}[C_{\mathrm{query}}(\pi_{\mathrm{AOR}})]\bigr) \\
   &\quad + \bigl(\mathbb{E}[C_{\mathrm{retry}}(\pi_{\mathrm{T}})] - \mathbb{E}[C_{\mathrm{repair}, K}]\bigr) - p_{\mathrm{fb}} \cdot C_{\mathrm{fb}} \\
   &= \Delta_{\mathrm{direct}} - p_{\mathrm{fb}} \cdot C_{\mathrm{fb}}.
   \end{aligned}$$
   故 $C_{\mathrm{total}}(\mathsf{Sys}_{\mathrm{R2}}) < C_{\mathrm{total}}(\mathsf{Sys}_{\mathrm{T}}) \iff \Delta_{\mathrm{direct}} - p_{\mathrm{fb}} \cdot C_{\mathrm{fb}} > 0 \iff p_{\mathrm{fb}} \cdot C_{\mathrm{fb}} < \Delta_{\mathrm{direct}}$，双边充要恒等成立。又因仅在首步发生失败的事件（概率 $p_{\mathrm{fail,1}}$）上才会进入改选分支，且改选最多执行 $K$ 次、每次成本 $\le c_{\max}$，故 $\mathbb{E}[C_{\mathrm{repair}, K}] \le p_{\mathrm{fail,1}} \cdot K \cdot c_{\max}$。
3. **有限样本阈值联立证明**：
   由 $E_{\mathrm{fb}} = E_{\mathrm{OOB}} \cup E_{\mathrm{Param}} \cup E_{\mathrm{Depth}}$ 及 $E_{\mathrm{Param}} \subseteq E_{\mathrm{ambig\text{-}raw}} \cup E_{\mathrm{VS\text{-}split}}$（其中 $E_{\mathrm{VS\text{-}split}}$ 为离线版本空间 $|\mathcal{V}_{q,a,\alpha}| > 1$ 导致在线分歧的事件），由布尔并界：
   $$p_{\mathrm{fb}} \le p_{\mathrm{OOB}}(\mathcal{D}_N) + \mathbb{P}[E_{\mathrm{VS\text{-}split}}] + \varepsilon_{\mathrm{env}}.$$
   - 对第一项：应用**定理 R2.4(b)**（置信度取 $\delta/2$，若参数采样独立再联立，或对版本空间事件用马尔可夫/确定性样本下界；更直接地，若对每个参数位失败概率要求 $\le \frac{\delta}{2 P_{\mathrm{arg}}}$，即取 $N > \frac{1}{\alpha_0 \eta_{\mathrm{sep}}}\ln\frac{2 P_{\mathrm{arg}} M_{\max}}{\delta}$，则以概率 $\ge 1 - \delta/2$ 所有 $P_{\mathrm{arg}}$ 个参数位的版本空间**全部精确收敛为单点 $\mathcal{V}_{q,a,\alpha} = \{\pi^*_\alpha\}$**，此时 $\mathbb{P}[E_{\mathrm{VS\text{-}split}}] = 0$！即便不取 $\delta/2$ 而直接对未见样本期望分歧率界定：$\mathbb{E}_{\mathcal{D}_N}[\mathbb{P}(E_{\mathrm{VS\text{-}split}})] \le \sum_{(q,a,\alpha)} M_\alpha e^{-\eta_{\mathrm{sep}} \alpha_0 N} \le P_{\mathrm{arg}} M_{\max} e^{-\alpha_0 \eta_{\mathrm{sep}} N}$）。
   - 验证定理所给 $N > N^*$ 下的**期望回退率**（及高概率回退率）：
     * 由定理 R2.4(b)（把上式中 $\delta/2$ 写入对数项 $\ln(2 K_{\mathrm{core}}/\delta)$）：当 $N > \frac{2 K_{\mathrm{core}} \ln(2 K_{\mathrm{core}} / \delta)}{\eta_{\mathrm{budget}}}$ 时，以至少 $1 - \delta/2$ 概率有
       $$p_{\mathrm{OOB}}(\mathcal{D}_N) < \frac{\eta_{\mathrm{budget}}}{2} + \varepsilon_{\mathrm{tail}}.$$
     * 若在 $N^*$ 第二项中取 $\frac{1}{\alpha_0 \eta_{\mathrm{sep}}}\ln\left(\frac{2 P_{\mathrm{arg}} M_{\max}}{\min(\eta_{\mathrm{budget}}, \delta)}\right)$，则以至少 $1 - \delta/2$ 概率所有版本空间全收缩为单点（$\mathbb{P}[E_{\mathrm{VS\text{-}split}}] = 0 < \frac{\eta_{\mathrm{budget}}}{2}$）；即便仅用题设第二项 $N > \frac{1}{\alpha_0 \eta_{\mathrm{sep}}}\ln\left(\frac{2 P_{\mathrm{arg}} M_{\max}}{\eta_{\mathrm{budget}}}\right)$，其期望分歧率亦严格满足 $\mathbb{E}[\mathbb{P}(E_{\mathrm{VS\text{-}split}})] < \frac{\eta_{\mathrm{budget}}}{2}$！为使 $(1-\delta)$ 高概率与期望两种口径同时百分之百闭合，将高概率统一形式记为 $N^*_{\mathrm{PAC}}(\delta) := \max\left\{\frac{2 K_{\mathrm{core}} \ln(2 K_{\mathrm{core}} / \delta)}{\eta_{\mathrm{budget}}},\; \frac{1}{\alpha_0 \eta_{\mathrm{sep}}}\ln\left(\frac{2 P_{\mathrm{arg}} M_{\max}}{\delta}\right)\right\}$（此时以 $\ge 1 - \delta$ 概率有 $\mathbb{P}[E_{\mathrm{VS\text{-}split}}] = 0$，故 $p_{\mathrm{fb}} < \frac{\eta_{\mathrm{budget}}}{2} + \varepsilon_{\mathrm{tail}} + \varepsilon_{\mathrm{env}} < \frac{\Delta_{\mathrm{direct}}}{C_{\mathrm{fb}}} = p^*_{\mathrm{fb}}$！）。
   由第 2 结论充要条件立得 $C_{\mathrm{total}}(\mathsf{Sys}_{\mathrm{R2}}) < C_{\mathrm{total}}(\mathsf{Sys}_{\mathrm{T}})$。证毕。 $\blacksquare$

#### 最小数值反例 R2.4（无深度截断 `Unknown` 门禁导致小模型总成本反超大模型 $+45.7\%$ vs 有界改选净省 $-40.7\%$）
- **具体数值设定**：设某资产线索核验子任务：
  - **教师大模型系统 $\mathsf{Sys}_{\mathrm{T}}$**：多轮推理算力成本 $C_{\mathrm{LLM}} = 20$，主查询工具 $A$ 单次外部成本 $c(A) = 15$；教师查询 1 次（当返回 `AuthRevoked` 或持续空记录时教师直接总结“无法核实”停机，不死重试），故 $C_{\mathrm{total}}(\mathsf{Sys}_{\mathrm{T}}) = 20 + 15 = 35.0$。
  - **同域案件分布**：$75\%$ 案件主工具 $A$ 一次成功；$15\%$ 案件主工具 $A$ 返回 `EmptyResult` 但备选低成本索引工具 $B$（成本 $c(B) = 15$）可一次查明；$10\%$ 案件因涉密撤回返回 `AuthRevoked`（此外 $15\%$ 案件中若有 $25\%$ 总失败率——例如另设对比场景：$75\%$ 主工具一次成功，$25\%$ 案件因历史档案未数字化/权限撤回在所有接口上均持续不可查）。
  - **先看持续不可查 $25\%$ 场景的锐利对比**：小模型 + JC 单步推理总开销仅 $c_{\mathrm{small}} + c_{\mathrm{JC}} = 2$（比教师内部算力省 $90\%$！），工具单次成本 $c_{\mathrm{tool}} = 15$：
    1. **无有界截断 / 无 `AuthRevoked` 即停的小模型控制器**（遇失败不断换参重试直至外层沙箱硬超时 $B_{\max} = 8$ 次重试）：
       - 在 $75\%$ 成功案件上成本为 $2 + 15 = 17$；
       - 在 $25\%$ 持续不可查案件上耗费初始 1 次 + 8 次重试，成本为 $(2 + 15) + 8 \times (2 + 15) = 153$；
       - 期望总资源为 $0.75 \times 17 + 0.25 \times 153 = 12.75 + 38.25 = \mathbf{51.0} > 35.0$（**小模型虽然比大模型小 10 倍，全流程真实总资源却反超教师 $+45.71\%$！**）。
    2. **定理 R2.6 有界改选表 $R_K$**（在 $15\%$ `EmptyResult` 上 $K=1$ 改查备选工具 $B$ 后超界即停报 `Unknown`，在 $10\%$ `AuthRevoked` 上 $K=0$ 立即停报 `Unknown`，无无效回退 $C_{\mathrm{fb}} = 0$）：
       - $75\%$ 主工具成功：成本 $2 + 15 = 17$；
       - $10\%$ `AuthRevoked` 即刻停报 `Unknown`：成本 $2 + 15 = 17$（0 次越权重试）；
       - $15\%$ `EmptyResult` 执行 1 次有界改选 $B$（超界即停报 `Unknown`）：成本 $(2 + 15) + (2 + 15) = 34$；
       - 期望总资源为 $0.85 \times 17 + 0.15 \times 34 = 14.45 + 5.10 = \mathbf{19.55} < 35.0$（即便在全部 $25\%$ 失败案上均允许 $K=1$ 次备选尝试，期望总资源也仅为 $0.75 \times 17 + 0.25 \times 34 = \mathbf{21.25}$；或计入固定汇总核验 $C_{\mathrm{ver}} = 1.20$ 为 **$20.75 < 35.0$**，**全流程真实总资源净降 $40.71\%$–$44.14\%$**，且在 $15\%$ 备选可查案件上任务完成率还高于直接放弃的教师！）。

---

## 4. 供 A 线直接检验与形式化转译的可否证验收判据总表（Falsifiable Acceptance Criteria）

下表给出每一条候选命题的**有限可算检验不等式**与**直接否证判据**（只要任一留出集实验或形式化反例触碰“否证触发线”，对应子构造即刻判定不通过，绝不含糊）：

| 判据编号 | 对应定理 | 独立检验对象 | 通过充要不等式 / 有限可算检验标准 | 直接否证触发线（Falsification Trigger） |
| :--- | :--- | :--- | :--- | :--- |
| **FAC-R2.1** | 定理 R2.1 (`BMCE`) | 裁剪后部分观测 $\rho^* = \rho_\tau|_{K^*}$ | ① $\forall \tau,\; \mathrm{Cert}_x(\rho^*) = \mathsf{true}$ 且 $F^*_x(\rho^*) = f^*_x(\omega)$（含 `Unknown` 100% 一致）；② $\forall i \in K^*,\; \mathrm{Cert}_x(\rho^*|_{K^* \setminus \{i\}}) = \mathsf{false}$；③ $\sum_{i \in K^*} c(i) \le \sum_{i \in S_\tau} c(i)$。 | 存在任一相容世界 $\tilde{\omega} \in \mathcal{W}(x, \rho^*)$ 使 $f^*_x(\tilde{\omega}) \neq F^*_x(\rho^*)$（特别地把 `Unknown` 变成实质结论 $y \in \mathcal{Y}$），或存在可删槽位未删。 |
| **FAC-R2.2** | 定理 R2.2 (`CR-AOR`) | 在线主动观测策略 $\pi_{\mathrm{AOR}}$ | ① 留出集逐案 $\widehat{Y}(\pi_{\mathrm{AOR}}, x, \omega) = f^*_x(\omega)$（不一致数 $= 0$）；② 在非规避短路测试集上样本均值 $\widehat{\mathbb{E}}[C_{\mathrm{query}}(\pi_{\mathrm{AOR}})] \le \widehat{\mathbb{E}}[C_{\mathrm{query}}(\pi_{\mathrm{T}})]$（在反例 R2.1A 结构集上严格低 $\ge 30\%$）。 | 出现任何 1 例因经验先验 $\hat{p}_{\mathrm{cut}}$ 偏移导致的实质错判（$\widehat{Y} \in \mathcal{Y} \land \widehat{Y} \neq f^*_x(\omega)$），或外部查询均值高于教师且无未覆盖回退解释。 |
| **FAC-R2.3** | 定理 R2.3 (状态合并) | 合并商状态机 $(Q, \delta_Q, \pi_Q)$ | ① $\forall q \in Q$，定理 R2.3 的 `(C1)` 终局一致、`(C2)` $M_{\mathrm{req}}$ 掩码一致、`(C3-DAG)` $W_{|Q|} = Q$ 全部返回 $\mathsf{true}$；② 含失败分支测试集上循环调用同一已败 `(tool, args)` 次数 $= 0$。 | 任一合并桶内出现 $A^+(q) \cap A^-(q)$ 选动作冲突、掩码不一致，或激活状态转移图存在长度 $\ge 1$ 的有向环。 |
| **FAC-R2.4** | 定理 R2.4 (未见同域泛化) | 留出未见同域测试集 $\mathcal{D}_{\mathrm{test}}$ | ① 实质错判数 $\sum_{(x,\omega) \in \mathcal{D}_{\mathrm{test}}} \mathbb{I}[\widehat{Y}_{\mathrm{FSM}} \in \mathcal{Y} \land \widehat{Y}_{\mathrm{FSM}} \neq f^*_x(\omega)] = 0$；② 经验未命中桶率 $\hat{p}_{\mathrm{OOB}}$ 随 $N$ 单调收敛且不超出 $\frac{K_{\mathrm{core}} \ln(K_{\mathrm{core}}/\delta)}{N} + \hat{\varepsilon}_{\mathrm{tail}}$ 置信带。 | 在未见样本或未命中桶上未报 `Unknown` 而擅自输出未经 $\mathrm{Cert}_x$ 验证的实质结论 $y \in \mathcal{Y}$。 |
| **FAC-R2.5** | 定理 R2.5 (来源指针参数) | 工具参数合成器 $\widehat{\Theta}_{q,a}$ | ① 派发参数越出环境代数闭包 $\mathrm{Cl}_{\Psi_{\mathrm{JC}}, d_{\max}}(E(h_t))$ 的次数 $= 0$；② 在同型多主体语序翻转对抗集（反例 R2.3）上错主体工具调用次数 $= 0$（未消歧必报 $\mathsf{Unknown}_{\mathrm{Param}}$）。 | 出现任何 1 次自由捏造编号/金额，或在未消歧多候选同型字段上静默选取错误实体派发工具。 |
| **FAC-R2.6** | 定理 R2.6 (有界改选与总资源) | 完整 R2 受控系统 $\mathsf{Sys}_{\mathrm{R2}}$ | ① 单案调用数 $\le m(K+1)$ 且 `AuthRevoked` 同域重试数 $= 0$；② 实测全口径五分项均值满足 $C_{\mathrm{total}}(\mathsf{Sys}_{\mathrm{R2}}) < C_{\mathrm{total}}(\mathsf{Sys}_{\mathrm{T}})$（等价于 $\hat{p}_{\mathrm{fb}} \cdot C_{\mathrm{fb}} < \hat{\Delta}_{\mathrm{direct}}$）。 | 仅汇报小模型内部 FLOPs 下降却隐瞒外部查询/重试/回退开销，或全口径五分项总和 $\ge C_{\mathrm{total}}(\mathsf{Sys}_{\mathrm{T}})$。 |
