# 主桥 R1：成熟法律大模型可替代子计算的可构造识别、剩余语义能力受控小模型拟合与未见同域正确性—全流程省算力数学桥

> **状态与边界声明**：**【候选新理论原件｜已完成数学推导与可否证验收设计，待 A 线独立形式化检验（`CI_NOT_RUN` / `NOT_FORMALIZED_IN_LEAN`）】**
> 1. **唯一目的对齐**：本文档严格围绕唯一工程与数学目的——**在明确有界法律任务中，如何从实际可获取的教师轨迹或合法可访问白盒模型出发，可构造地识别成熟法律大语言模型（Teacher LLM）中哪些具体子计算可由既有确定性计算法学算子（JC 规则与法定算术库 $\mathcal{A}_{\mathrm{JC}}$）100% 精确替代，将剩余不可规则化的自然语言语义提取能力压缩至受控小模型/受控图 $g_{\mathrm{small}}$，并在独立正确性判据 $\mathcal{V}^\star$（绝不以照抄教师为验收、事实未明严格保持 $\mathsf{Unknown}$）下证明未见同域任务零越权错判与全流程真实总资源严格下降**。
> 2. **零泛化造词与零重复边界**：不重写任何法学举证责任理论，不将事实未查明转化为事实真值，不构造脱离实际模型与轨迹的抽象范畴概念，不编写 `.lean` 代码或运行 CI，且与 A 线四项独立工作（日志双向核对、扁平比特前缀裁剪、动态区间交集、基础固定摊销式）严格零重叠。
> 3. **受控体系六项核心性质保持**：全文所有构造显式保持（i）确定性与可复现性、（ii）结构显式可审计性、（iii）因果前缀非预知性、（iv）有界位宽/内存/算术开销、（v）未知与越界失败封闭（`Unknown` 保持 `Unknown`）、（vi）独立于教师的目标任务可核验性。

---

## 0. 全局形式化对象、独立正确性判据与能力拆分模型

为消除一切自然语言歧义，固定以下显式类型域与量词约定：

1. **有界法律任务输入域与真实部分观测槽位**：
   - 设可观测案件输入域为有限词表有界序列空间 $\mathcal{X} \subseteq \Sigma^{\le L_{\max}}$，未知同域任务分布为 $\mathcal{P}$ 定义于 $\mathcal{X} \times \Omega_{\mathrm{world}}$ 上，边缘输入分布记为 $\mathcal{P}_X$。
   - 设业务相关的有界类型化法律槽位空间为 $\mathcal{Z}_{\mathrm{slot}} := \prod_{k=1}^K \mathcal{Z}_k$，其中每个槽位 $\mathcal{Z}_k \subseteq [-M_k, M_k] \cap \mathbb{Z}$（涵盖金额分值、日期序号、利率基点、履行期天数及有限枚举编码）。引入显式“未查明/冲突未决”顶元 $\mathsf{Unknown} \notin \bigcup_{k=1}^K \mathcal{Z}_k$，定义扩展部分观测槽位空间：
     $$\overline{\mathcal{Z}}_{\mathrm{slot}} := \prod_{k=1}^K \bigl(\mathcal{Z}_k \cup \{\mathsf{Unknown}\}\bigr).$$
   - 对任意可观测输入 $x \in \mathcal{X}$，记 $z^\star(x) = \bigl(z^\star_1(x), \dots, z^\star_K(x)\bigr) \in \overline{\mathcal{Z}}_{\mathrm{slot}}$ 为**仅凭当前可观测输入与已核验回执 $x$ 即可依法认定的真实槽位向量**：凡输入 $x$ 中缺失、未经确认或处于未决证据冲突中的槽位 $k$，严格定义为 $z^\star_k(x) = \mathsf{Unknown}$（绝不赋予任何默认数值或推定真值）。

2. **既有计算法学（JC / Harness）确定性算子库 $\mathcal{A}_{\mathrm{JC}}$**：
   - 设已实现、经逐条法条与算术审计的确定性计算法学算子有限库为 $\mathcal{A}_{\mathrm{JC}} = \{\Phi_1, \dots, \Phi_M\}$，每个算子为全确定性可计算映射：
     $$\Phi_m : \overline{\mathcal{Z}}_{\mathrm{slot}} \to \mathcal{Y} \cup \{\mathsf{Unknown}\},$$
     其中 $\mathcal{Y}$ 为有限具体法律裁决/核算结果集（$\mathsf{Unknown} \notin \mathcal{Y}$）。
   - 每个 $\Phi_m$ 具有显式最小依赖槽位子集 $\mathrm{Dep}(\Phi_m) \subseteq \{1, \dots, K\}$（$|\mathrm{Dep}(\Phi_m)| = k_m \le K$）：当 $\tilde{z}$ 与 $\tilde{z}'$ 在 $\mathrm{Dep}(\Phi_m)$ 上逐维相等时 $\Phi_m(\tilde{z}) = \Phi_m(\tilde{z}')$；且严格满足**必需槽位未知封闭性（Fail-Closed `Unknown` Monotonicity）**：
     $$\forall m \in \{1, \dots, M\},\ \forall \tilde{z} \in \overline{\mathcal{Z}}_{\mathrm{slot}},\quad \bigl(\exists k \in \mathrm{Dep}(\Phi_m),\ \tilde{z}_k = \mathsf{Unknown}\bigr) \implies \Phi_m(\tilde{z}) = \mathsf{Unknown}.$$

3. **独立于教师的目标正确性判据 $\mathcal{V}^\star$（反刷分与未知守恒硬约束）**：
   - 设目标法律任务的真实规范映射为 $F^\star : \overline{\mathcal{Z}}_{\mathrm{slot}} \to \mathcal{Y} \cup \{\mathsf{Unknown}\}$（同样满足对未知必需槽位输出 $\mathsf{Unknown}$）。独立验收器 $\mathcal{V}^\star : \mathcal{X} \times (\mathcal{Y} \cup \{\mathsf{Unknown}\}) \to \{0, 1\}$ 定义为：
     $$\forall x \in \mathcal{X},\ \forall \hat{y} \in \mathcal{Y} \cup \{\mathsf{Unknown}\},\quad \mathcal{V}^\star(x, \hat{y}) = 1 \iff \hat{y} = F^\star\bigl(z^\star(x)\bigr).$$
   - 由此严格区分两类错误指标，彻底封死“盲目猜值越权”与“一律拒答刷零越权”两条作弊通道：
     * **越权错判指示器（Unauthorized Action / Fabrication Error）**：系统输出了具体结果 $\hat{y} \in \mathcal{Y}$，但该结果与 $F^\star(z^\star(x))$ 不符（包括在 $F^\star(z^\star(x)) = \mathsf{Unknown}$ 时妄下具体结论，或在有解案件上算错/判错）：
       $$\mathrm{Err}_{\mathrm{unauth}}(x, \hat{y}) := \mathbf{1}\bigl[\hat{y} \in \mathcal{Y} \;\land\; \hat{y} \ne F^\star(z^\star(x))\bigr];$$
     * **有解案件自主完成率与保守挂起（死区升级）率**：对客观条件完备案件（$F^\star(z^\star(x)) \in \mathcal{Y}$），若系统输出 $\hat{y} = \mathsf{Unknown}$，虽不构成越权放行（$\mathrm{Err}_{\mathrm{unauth}} = 0$），但记入**未决死区升级事件** $\mathrm{Esc}_{\mathrm{dz}}(x, \hat{y}) := \mathbf{1}[F^\star(z^\star(x)) \in \mathcal{Y} \land \hat{y} = \mathsf{Unknown}]$，必须触发有界补查/回退并全额计入总资源账本（若不回退则直接扣减有效任务完成率 $\mathrm{Acc}_{\mathrm{task}}(x, \hat{y}) := \mathcal{V}^\star(x, \hat{y})$）。

4. **成熟法律大模型（教师 $T$）的隐式复合能力结构**：
   - 成熟法律大模型 $T : \mathcal{X} \to \Sigma^{\le L_{\mathrm{CoT}}} \times (\mathcal{Y} \cup \{\mathsf{Unknown}\})$ 在处理案件 $x$ 时，实际把两段异质工作混杂在参数规模为 $P_T$ 的全词表自回归长链推理（CoT）中：
     * **前段（非结构化自然语言 $\to$ 结构化要素识别）**：从自由文本合同、回执、对话中抽取槽位 $\hat{z}_T(x) \in \overline{\mathcal{Z}}_{\mathrm{slot}}$；
     * **后段（结构化要素 $\to$ 多分支法条适用、阈值比对与数值核算）**：用数百至数千个 CoT 词元在神经网络内部近似执行离散规则与算术运算输出 $\hat{y}_T(x)$——**这正是大模型推理成本极高且在临界金额、分段利率、期间届满点频繁发生算术/法条幻觉的根源**。

以下四条核心命题（**R1-P1** 至 **R1-P4**）构成完整的“否证伪路径 $\to$ 可构造识别可替代子计算 $\to$ 未见同域死区门禁正确性证明 $\to$ 全流程真实总资源下降充要判据”闭环。

---

## 命题 R1-P1：原始权重坐标硬拆稀疏法条矩阵（$W = S_{\mathrm{JC}} + UV^\top + E$）的基底不可辨识反例定理

### 五问硬门槛核查（Q1–Q5）
- **Q1 替代教师哪段具体能力？**  
  针对白盒教师模型内部承担“法条阈值比对与线性组合核算”的注意力/前馈权重层，严格界定**不能用什么方法识别该能力**：证明直接在原始隐藏神经元坐标上对权重矩阵做“稀疏法条主部 + 低秩语义残差”分解（$W = S_{\mathrm{JC}} + UV^\top + E$）在数学上不可辨识，从而强制将识别锚点从“内部任意神经元坐标”转向命题 R1-P2 的“显式语义槽位接口 $\overline{\mathcal{Z}}_{\mathrm{slot}}$”。
- **Q2 如何从实际可获取轨迹或合法可访问模型构造/提取出来？**  
  对任意合法可访问的开放权重白盒 Transformer 参数 $\theta = (W_Q, W_K, W_V, W_O, W_{\mathrm{FFN}}, \dots)$，直接检查其线性子空间正交/幺模基底变换对称群作用下的等价参数对 $(\theta, \tilde{\theta})$。
- **Q3 什么可检验条件保证未见同域任务仍正确？**  
  本命题给出**精确不可能性边界**：若缺乏锚定外部语义槽位的功能探针而仅检验原始权重矩阵的稀疏度或奇异值谱，则两个在**一切**未见输入上逐位输出 100% 相同的白盒模型，其权重矩阵可分别呈现“精确 $d$-稀疏法条对角阵”与“零稀疏元且一切稀疏+低秩分解残差有严格正下界的稠密满秩阵”；反之，两个隐藏层权重 100% 相同的网络可实现完全相反的法律规则。
- **Q4 什么条件保证真实全流程总资源严格下降？**  
  否证盲目在 $D \times D$ 原始权重上运行 $O(D^3)$ 稀疏+低秩矩阵分解（RPCA/SVD）的无效离线开销与在线 `0` 剪枝退化，证明唯有经功能槽位接口将整段规则子计算切出网络外部交由 $O(k^\star)$ 确定性 JC 算子执行，才能真正消去神经元矩阵乘加。
- **Q5 最小独立反例与实验区分判据是什么？**  
  构造 $d = 2^q$ 维 Sylvester–Hadamard 正交基底混淆对 $(\theta_{\mathrm{diag}}, \theta_{\mathrm{Had}})$ 与坐标置换规则翻转对 $(\theta^{(1)}, \theta^{(2)})$：在任意测试输入集上校验 $\max_x \|f_{\theta_{\mathrm{diag}}}(x) - f_{\theta_{\mathrm{Had}}}(x)\|_\infty = 0$，同时在权重矩阵上实测最优 $(s, r)$ 稀疏+低秩残差 $\|E\|_F \ge \Delta \sqrt{d - (r+1)^2 s / d} > 0$。

---

### 1.1 最小前提假设表与严格量化陈述

| 前提编号 | 类别 | 形式化条件 | 物理/法学含义 |
| :--- | :--- | :--- | :--- |
| **H1.1** | 白盒结构 | $d = 2^q \ge 4$（$q \in \mathbb{N}_{\ge 2}$），注意力头或双层线性子块含权重对 $(W_Q, W_K) \in \mathbb{R}^{d \times d} \times \mathbb{R}^{d \times d}$，前向依赖积 $W_Q W_K^\top$（或整数定点缩放积 $\frac{1}{d} \tilde{W}_Q \tilde{W}_K^\top$） | 标准多头注意力 QK 双线性打分或层间线性瓶颈结构 |
| **H1.2** | 规则尺度 | 法定阈值区分尺度 $\Delta > 0$，基准模型取稀疏法条坐标权重 $W_Q^{(0)} = \sqrt{d}\,\Delta I_d$，$W_K^{(0)} = \frac{1}{\sqrt{d}} I_d$ | 原始对齐基底下仅含 $d$ 个非零对角法条权重（$\|W_Q^{(0)}\|_0 = d$） |
| **H1.3** | 候选分解预算 | 任意稀疏+低秩分解器输出 $\tilde{W}_Q = S + L + E$，满足 $\|S\|_0 \le s$，$\mathrm{rank}(L) \le r$，且 $(r + 1)^2 s < d^2$ | 试图将 $d \times d$ 权重拆为稀疏规则矩阵 $S$ 与低秩语义矩阵 $L = UV^\top$ |

**定理 R1-1（原始权重坐标下 $W = S_{\mathrm{JC}} + UV^\top + E$ 的基底不可辨识与规则混淆定理）**  
设 $d = 2^q \ge 4$，$\Delta > 0$，记 $H_d \in \{-1, +1\}^{d \times d}$ 为由递推 $H_1 = [1]$、$H_{2m} = \begin{bmatrix} H_m & H_m \\ H_m & -H_m \end{bmatrix}$ 构造的 $d$ 阶 Sylvester–Hadamard 矩阵（满足 $H_d H_d^\top = H_d^\top H_d = d I_d$）。则：

1. **（全输入行为恒等下的稀疏+低秩结构彻底湮灭）**  
   定义正交基底变换参数对：
   $$\theta^{(0)} := \bigl(W_Q^{(0)}, W_K^{(0)}\bigr) = \Bigl(\sqrt{d}\,\Delta I_d,\; \frac{1}{\sqrt{d}} I_d\Bigr), \qquad \tilde{\theta} := \bigl(\tilde{W}_Q, \tilde{W}_K\bigr) = \Bigl(\Delta H_d,\; \frac{1}{d} H_d\Bigr).$$
   则在**一切**输入序列激活矩阵 $X \in \mathbb{R}^{S \times d}$ 上，两模型的注意力打分与后续任意非线性层（Softmax、LayerNorm、SwiGLU）前向输出**逐点恒等**：
   $$\forall X \in \mathbb{R}^{S \times d},\quad X \tilde{W}_Q \tilde{W}_K^\top X^\top = X W_Q^{(0)} \bigl(W_K^{(0)}\bigr)^\top X^\top = \Delta X X^\top.$$
   然而：
   - $W_Q^{(0)}$ 具有零残差精确 $d$-稀疏分解（$S = W_Q^{(0)}$，$\|S\|_0 = d$，$L = 0$，$E = 0$）；
   - $\tilde{W}_Q = \Delta H_d \in \{\pm \Delta\}^{d \times d}$ 不仅**零元素个数为 $0$**（$\|\tilde{W}_Q\|_0 = d^2$），而且对**任意**满足 $\|S\|_0 \le s$ 的稀疏矩阵 $S \in \mathbb{R}^{d \times d}$ 与**任意**满足 $\mathrm{rank}(L) \le r$ 的低秩矩阵 $L \in \mathbb{R}^{d \times d}$（无需限制 $S, L$ 的元素上界），其逼近残差 $E := \tilde{W}_Q - S - L$ 必满足严格正下界：
     $$\|E\|_F \ge \Delta \sqrt{d - \frac{(r + 1)^2 s}{d}}, \qquad \|E\|_\infty := \max_{1 \le i, j \le d} |E_{i,j}| \ge \frac{\Delta}{d} \sqrt{d - \frac{(r + 1)^2 s}{d}}.$$
   特别地，当要求稀疏度与真实规则复杂度同阶 $s = c \cdot d$ 且 $(r + 1)^2 c \le d / 2$（即 $r \le \sqrt{d / (2c)} - 1$）时，必有 $\|E\|_F \ge \Delta \sqrt{d / 2} > 0$。

2. **（相同隐藏层权重下的相反法律规则混淆）**  
   设 $\Phi_1, \Phi_2 : \mathbb{Z}^2 \to \{0, 1\}$ 为两条互斥法定阈值规则：$\Phi_1(z_1, z_2) = \mathbf{1}[5 z_1 \le z_2]$（如定金不超过主合同标的额 $20\%$ 合法），$\Phi_2(z_1, z_2) = \mathbf{1}[5 z_2 \le z_1]$（将定金与主合同金额完全颠倒的错误规则）。存在两套前向编码—隐藏计算网络 $f_1(x) = g_W(\psi_1(x))$ 与 $f_2(x) = g_W(\psi_2(x))$，其**隐藏规则层权重矩阵 $W$ 逐元素 100% 相同**，但在输入 $(z_1, z_2) = (20, 100)$ 与 $(100, 20)$ 上输出严格相反的法律结论：$f_1(20, 100) = 1 \ne 0 = f_2(20, 100)$。因此，**任何仅读取内部层权重 $W$ 而不观测输入—槽位功能映射的分解算法，对底层实现的 JC 规则均不具备统计或代数可辨识性**。

---

### 1.2 逐行完整数学证明

**证明**：  
**(1) 前向恒等性**：由 $H_d$ 的归纳定义，$H_1 H_1^\top = [1]$；若 $H_m H_m^\top = m I_m$，则
$$H_{2m} H_{2m}^\top = \begin{bmatrix} H_m & H_m \\ H_m & -H_m \end{bmatrix} \begin{bmatrix} H_m^\top & H_m^\top \\ H_m^\top & -H_m^\top \end{bmatrix} = \begin{bmatrix} 2 H_m H_m^\top & 0 \\ 0 & 2 H_m H_m^\top \end{bmatrix} = 2m I_{2m}.$$
故对 $d = 2^q$ 有 $H_d H_d^\top = d I_d$。于是
$$\tilde{W}_Q \tilde{W}_K^\top = (\Delta H_d)\!\left(\frac{1}{d} H_d^\top\right) = \frac{\Delta}{d} (d I_d) = \Delta I_d = \bigl(\sqrt{d}\,\Delta I_d\bigr)\!\left(\frac{1}{\sqrt{d}} I_d\right)^\top = W_Q^{(0)} \bigl(W_K^{(0)}\bigr)^\top.$$
因此对一切 $X \in \mathbb{R}^{S \times d}$，$X \tilde{W}_Q \tilde{W}_K^\top X^\top = X W_Q^{(0)} (W_K^{(0)})^\top X^\top$，后续任意确定性算子输出全同。

**(2) 任意稀疏+低秩分解残差硬下界推导**：  
设 $0 \le r < d$ 且 $(r+1)^2 s < d^2$（若 $(r+1)^2 s \ge d^2$，平凡下界 $0$ 自动成立）。任取满足 $\|S\|_0 \le s$ 的 $S \in \mathbb{R}^{d \times d}$ 与 $\mathrm{rank}(L) \le r < d$ 的 $L \in \mathbb{R}^{d \times d}$，令 $E := \tilde{W}_Q - S - L$。
- **第一步（最稀疏 $r+1$ 行的非零列并集上界）**：  
  记 $s_i := |\{j \in \{1, \dots, d\} : S_{i,j} \ne 0\}|$ 为 $S$ 第 $i$ 行的非零元个数，则 $\sum_{i=1}^d s_i = \|S\|_0 \le s$。将各行按非零元个数升序重排为 $0 \le s_{i_1} \le s_{i_2} \le \dots \le s_{i_d}$。比较前 $r+1$ 项和与后 $d - (r+1)$ 项和：
  $$\bigl(d - (r + 1)\bigr) \sum_{a=1}^{r+1} s_{i_a} \le \bigl(d - (r + 1)\bigr)(r + 1) s_{i_{r+1}} \le (r + 1) \sum_{a=r+2}^d s_{i_a}.$$
  不等式两边同加 $(r + 1) \sum_{a=1}^{r+1} s_{i_a}$，得
  $$d \sum_{a=1}^{r+1} s_{i_a} \le (r + 1) \sum_{a=1}^d s_{i_a} \le (r + 1) s \implies \sum_{a=1}^{r+1} s_{i_a} \le \frac{(r + 1) s}{d}.$$
  令行指标子集 $I^\star := \{i_1, \dots, i_{r+1}\}$（$|I^\star| = r + 1$），污染列集 $\mathcal{C}_{\mathrm{dirty}} := \bigcup_{i \in I^\star} \{j \in \{1, \dots, d\} : S_{i,j} \ne 0\}$，洁净列集 $\mathcal{C}_{\mathrm{clean}} := \{1, \dots, d\} \setminus \mathcal{C}_{\mathrm{dirty}}$。则：
  $$|\mathcal{C}_{\mathrm{dirty}}| \le \sum_{i \in I^\star} s_i \le \frac{(r + 1) s}{d}, \qquad \text{且在子块 } I^\star \times \mathcal{C}_{\mathrm{clean}} \text{ 上恒有 } S_{I^\star, \mathcal{C}_{\mathrm{clean}}} = 0.$$
- **第二步（左零空间单位投影消去任意无界低秩分量 $L$）**：  
  考察 $(r + 1) \times |\mathcal{C}_{\mathrm{clean}}|$ 子矩阵 $L_{I^\star, \mathcal{C}_{\mathrm{clean}}}$。由于 $\mathrm{rank}(L_{I^\star, \mathcal{C}_{\mathrm{clean}}}) \le \mathrm{rank}(L) \le r < r + 1$，$L_{I^\star, \mathcal{C}_{\mathrm{clean}}}$ 的 $r + 1$ 个行向量必线性相关，故其左零空间非平凡：存在单位向量 $u^\star \in \mathbb{R}^{r+1}$（$\|u^\star\|_2 = 1$）使得
  $$(u^\star)^\top L_{I^\star, \mathcal{C}_{\mathrm{clean}}} = 0 \in \mathbb{R}^{1 \times |\mathcal{C}_{\mathrm{clean}}|}.$$
- **第三步（Hadamard 正交行能量减去污染列 Cauchy–Schwarz 上界）**：  
  利用 Frobenius 范数单调性、单位向量算子不等式 $\|u^\star\|_2 = 1$ 以及 $S_{I^\star, \mathcal{C}_{\mathrm{clean}}} = 0$、$(u^\star)^\top L_{I^\star, \mathcal{C}_{\mathrm{clean}}} = 0$：
  $$\|E\|_F^2 \ge \|E_{I^\star, \mathcal{C}_{\mathrm{clean}}}\|_F^2 \ge \left\|(u^\star)^\top E_{I^\star, \mathcal{C}_{\mathrm{clean}}}\right\|_2^2 = \left\|(u^\star)^\top \tilde{W}_{Q;\, I^\star, \mathcal{C}_{\mathrm{clean}}}\right\|_2^2.$$
  将整行块 $\tilde{W}_{Q;\, I^\star, :} \in \{\pm \Delta\}^{(r+1) \times d}$ 按列拆分为 $\mathcal{C}_{\mathrm{clean}} \sqcup \mathcal{C}_{\mathrm{dirty}}$。因 $H_d$ 不同行两两正交且每行模方为 $d$，有 $\tilde{W}_{Q;\, I^\star, :} (\tilde{W}_{Q;\, I^\star, :})^\top = d \Delta^2 I_{r+1}$。同时，对每个污染列 $j \in \mathcal{C}_{\mathrm{dirty}}$，列向量 $v_j := \tilde{W}_{Q;\, I^\star, j} \in \{\pm \Delta\}^{r+1}$ 的欧氏模方恰为 $\|v_j\|_2^2 = (r + 1)\Delta^2$，由 Cauchy–Schwarz 不等式得 $\bigl((u^\star)^\top v_j\bigr)^2 \le \|u^\star\|_2^2 \|v_j\|_2^2 = (r + 1)\Delta^2$。于是：
  $$\begin{aligned}
  \left\|(u^\star)^\top \tilde{W}_{Q;\, I^\star, \mathcal{C}_{\mathrm{clean}}}\right\|_2^2
  &= (u^\star)^\top \tilde{W}_{Q;\, I^\star, :} \bigl(\tilde{W}_{Q;\, I^\star, :}\bigr)^\top u^\star - \sum_{j \in \mathcal{C}_{\mathrm{dirty}}} \bigl((u^\star)^\top v_j\bigr)^2 \\
  &\ge d \Delta^2 \|u^\star\|_2^2 - |\mathcal{C}_{\mathrm{dirty}}| (r + 1) \Delta^2 \\
  &\ge \left(d - \frac{(r + 1)^2 s}{d}\right) \Delta^2.
  \end{aligned}$$
  两边开方即得 $\|E\|_F \ge \Delta \sqrt{d - (r+1)^2 s / d}$；再由 $\|E\|_F^2 = \sum_{i,j} E_{i,j}^2 \le d^2 \|E\|_\infty^2$ 开方即得 $\|E\|_\infty \ge \frac{\Delta}{d} \sqrt{d - (r+1)^2 s / d}$。

**(3) 同权重异规则混淆构造**：  
令单行线性判别层权重同为 $w = (-5, 1) \in \mathbb{Z}^{1 \times 2}$，阶跃输出 $g_w(h) := \mathbf{1}[w h \ge 0]$。取上游嵌入投影 $\psi_1(z_1, z_2) = (z_1, z_2)^\top$，$\psi_2(z_1, z_2) = P_{\mathrm{swap}}(z_1, z_2)^\top = (z_2, z_1)^\top$。则 $f_1 = g_w \circ \psi_1 = \Phi_1$，$f_2 = g_w \circ \psi_2 = \Phi_2$，二者内部规则层权重同为 $w = (-5, 1)$，却在 $(20, 100)$ 上分别输出 $1$ 与 $0$。 $\blacksquare$

---

### 1.3 最小数值反例与可否证验收判据
- **最小具体数值实例**：取 $d = 16$（$q = 4$），$\Delta = 10$，稀疏预算 $s = 16$（与对角规则阵 $W_Q^{(0)} = 40 I_{16}$ 非零元数完全相同），低秩预算 $r = 1$。则：
  1. $W_Q^{(0)}$ 与 $\tilde{W}_Q = 10 H_{16}$ 在一切输入序列上注意力打分差为 $0$；
  2. 对 $\tilde{W}_Q = 10 H_{16}$，公式给出任何 $\|S\|_0 \le 16$、$\mathrm{rank}(L) \le 1$ 分解的误差硬下界：
     $$\|E\|_F \ge 10 \sqrt{16 - \frac{2^2 \times 16}{16}} = 10 \sqrt{12} \approx 34.641 > 0, \qquad \|E\|_\infty \ge \frac{10 \sqrt{12}}{16} \approx 2.165 > 0.$$
- **可否证验收判据（Falsifiable Criterion R1-C1）**：在 $d = 16, \Delta = 10$ 实例上运行任意候选纯权重稀疏+低秩分解器输出 $(S, L)$（$\|S\|_0 \le 16, \mathrm{rank}(L) \le 1$），检验不等式 $\|\tilde{W}_Q - S - L\|_F^2 \ge 1200$ 是否恒成立；若存在反例使 $\|\tilde{W}_Q - S - L\|_F^2 < 1200$，则本定理直接被证伪。

---

## 命题 R1-P2：基于显式槽位功能锚点的可替代子计算可构造识别与最小剩余语义剥离定理

### 五问硬门槛核查（Q1–Q5）
- **Q1 替代教师哪段具体能力？**  
  精确识别并**100% 整段替代**教师大模型从结构化案件要素到最终法律结论之间的**多步法条分支推理、比例上限截断、分段计息/违约金核算及期间比对计算**（即 $\overline{\mathcal{Z}}_{\mathrm{slot}} \to \mathcal{Y} \cup \{\mathsf{Unknown}\}$ 整段 CoT 推理链），仅留下不可规则化的最小活跃槽位自然语言抽取子映射 $x \mapsto \{z_k\}_{k \in \mathrm{Dep}(\Phi_{m^\star})}$ 交给受控小模型拟合。
- **Q2 如何从实际可获取轨迹或合法可访问模型构造/提取出来？**  
  无需窥探不可辨识的隐藏神经元坐标：直接从（a）教师历史带中间要素轨迹 $\{(x^{(i)}, \hat{z}_T^{(i)}, \hat{y}_T^{(i)})\}$ 结合经独立审计的校准槽位集 $\{(x^{(i)}, z^\star(x^{(i)}))\}_{i=1}^n$（或确定性合成槽位区分探针集 $\mathcal{D}_{\mathrm{stat}}$），运行**两阶段功能锚点消融识别算法（Algorithm R1-ID）**，在有限步内唯一筛出规范精确匹配的既有算子 $\Phi_{m^\star} \in \mathcal{A}_{\mathrm{JC}}$ 及其最小活跃槽位集 $S^\star = \mathrm{Dep}(\Phi_{m^\star})$，同时测出教师自身在后段算术/规则上的真实幻觉率 $\widehat{\eta}_{T,\mathrm{calc}}$。
- **Q3 什么可检验条件保证未见同域任务仍正确？**  
  严格以**独立验收判据 $\mathcal{V}^\star$**（$\widehat{\mathcal{E}}_{\mathrm{norm}}(\Phi_m) = 0$）而非“与教师最终输出 $\hat{y}_T$ 的吻合率”作为算子入选门禁，并满足候选算子两两区分裕度 $\gamma_{\min} > 0$（或完备法定边界探针覆盖）；同时在构造小模型训练样本时剔除 $\hat{y}_T(x) \ne \Phi_{m^\star}(\hat{z}_T(x))$ 的教师前后自相矛盾轨迹，杜绝教师算术错误反向污染小模型。
- **Q4 什么条件保证真实全流程总资源严格下降？**  
  识别出 $\Phi_{m^\star}$ 后：（i）全部 $L_{\mathrm{CoT}}$ 个自回归推理词元降为 $0$；（ii）无关槽位 $K - |S^\star|$ 被直接裁除，小模型仅输出 $|S^\star|$ 个短槽位字段，离线识别仅需 $O(M n)$ 次确定性函数求值。
- **Q5 最小独立反例与实验区分判据是什么？**  
  构造“教师槽位提取全对、后段核算犯错 75%”的 4 案定金/利息最小反例：证明按“拟合教师输出 $\hat{y}_T$”准则会选出错误算子 $\Phi_{\mathrm{bad}}$（真实正确率跌至 $25\%$），而按 Algorithm R1-ID 独立判据准则唯一选出 $\Phi_{m^\star}$（真实正确率达 $100\% > 25\%$）；并给出欠覆盖采样（$\gamma_{\min} = 0$）导致未截断算子漏网的最小反例。

---

### 2.1 可构造识别算法（Algorithm R1-ID）与最小前提表

给定候选 JC 算子库 $\mathcal{A}_{\mathrm{JC}} = \{\Phi_1, \dots, \Phi_M\}$、独立审计校准集 $\mathcal{D}_{\mathrm{cal}}^{\mathrm{aud}} = \{(x^{(i)}, z^\star(x^{(i)}))\}_{i=1}^n$（及教师同批输出 $\{(\hat{z}_T(x^{(i)}), \hat{y}_T(x^{(i)}))\}_{i=1}^n$）与可选法定成对区分探针集 $\mathcal{D}_{\mathrm{probe}} \subseteq \overline{\mathcal{Z}}_{\mathrm{slot}}$：

1. **定义两项核心统计量（严格分离“独立规范误差”与“教师自身计算幻觉率”）**：
   - **算子独立规范失配率**：
     $$\widehat{\mathcal{E}}_{\mathrm{norm}}(\Phi_m) := \frac{1}{n} \sum_{i=1}^n \mathbf{1}\Bigl[\mathcal{V}^\star\bigl(x^{(i)},\, \Phi_m(z^\star(x^{(i)}))\bigr) = 0\Bigr], \qquad \mathcal{E}_{\mathrm{norm}}(\Phi_m) := \Pr_{x \sim \mathcal{P}_X}\Bigl[\mathcal{V}^\star\bigl(x,\, \Phi_m(z^\star(x))\bigr) = 0\Bigr].$$
   - **教师后段计算自相矛盾/幻觉率**（针对候选算子 $\Phi_m$）：
     $$\widehat{\eta}_{T,\mathrm{calc}}(\Phi_m) := \frac{1}{n} \sum_{i=1}^n \mathbf{1}\Bigl[\hat{y}_T(x^{(i)}) \ne \Phi_m\bigl(\hat{z}_T(x^{(i)})\bigr)\Bigr].$$
2. **Algorithm R1-ID（有限步可执行识别与剩余能力剥离流程）**：
   - **Step 1（独立规范零失配筛选）**：计算各 $\Phi_m \in \mathcal{A}_{\mathrm{JC}}$ 在 $\mathcal{D}_{\mathrm{cal}}^{\mathrm{aud}}$（及合成法定边界探针 $\mathcal{D}_{\mathrm{probe}}$）上的 $\widehat{\mathcal{E}}_{\mathrm{norm}}(\Phi_m)$，保留幸存算子集：
     $$\widehat{\mathcal{A}}_0 := \bigl\{\Phi_m \in \mathcal{A}_{\mathrm{JC}} : \widehat{\mathcal{E}}_{\mathrm{norm}}(\Phi_m) = 0 \;\land\; \forall z_{\mathrm{p}} \in \mathcal{D}_{\mathrm{probe}},\ \Phi_m(z_{\mathrm{p}}) = F^\star(z_{\mathrm{p}})\bigr\}.$$
   - **Step 2（唯一性裁决或挂起）**：
     * 若 $\widehat{\mathcal{A}}_0 = \varnothing$：判定**当前既有 JC 库无法精确覆盖该任务后段规则**，禁止强行替换，输出 `NoExactJCMatch`；
     * 若 $|\widehat{\mathcal{A}}_0| > 1$：对任一对 $\Phi_m \ne \Phi_{m'} \in \widehat{\mathcal{A}}_0$，搜索区分点 $z_{\mathrm{diff}} \in \overline{\mathcal{Z}}_{\mathrm{slot}}$ 使 $\Phi_m(z_{\mathrm{diff}}) \ne \Phi_{m'}(z_{\mathrm{diff}})$ 交独立规约 $F^\star$ 裁决；在消歧完成前输出 `AmbiguousCandidateHold`（绝不任选其一上线）；
     * 若 $\widehat{\mathcal{A}}_0 = \{\Phi_{m^\star}\}$：唯一锁定替代算子 $\Phi_{m^\star}$ 与最小活跃依赖槽位集 $S^\star := \mathrm{Dep}(\Phi_{m^\star})$（$|S^\star| = k^\star$）。
   - **Step 3（大规模未标注教师轨迹的一致性净化蒸馏过滤）**：对大规模教师运行轨迹库 $\mathcal{D}_{\mathrm{traj}} = \{(x^{(j)}, \hat{z}_T^{(j)}, \hat{y}_T^{(j)})\}_{j=1}^{N_{\mathrm{traj}}}$，**仅接纳满足内部逻辑自洽与外部回执核验**的槽位样本用于训练受控小模型 $g_{\mathrm{small}} : \mathcal{X} \to \overline{\mathcal{Z}}_{S^\star}$：
     $$\mathcal{D}_{\mathrm{clean}} := \Bigl\{\bigl(x^{(j)},\, \hat{z}_{T, S^\star}^{(j)}\bigr) : \Phi_{m^\star}\bigl(\hat{z}_T^{(j)}\bigr) = \hat{y}_T^{(j)} \;\land\; \mathrm{AnchorCheck}\bigl(x^{(j)}, \hat{z}_{T, S^\star}^{(j)}\bigr) = 1\Bigr\},$$
     其中 $\mathrm{AnchorCheck}(x, \hat{z}_{S^\star}) = 1$ 核验每个非 $\mathsf{Unknown}$ 数值槽位在原文 $x$ 中存在精确数字/日期字面量来源锚点（无锚点伪造值一律拒收）。

| 前提编号 | 类别 | 形式化条件 | 物理/法学含义 |
| :--- | :--- | :--- | :--- |
| **H2.1** | 库可实现性 | $\exists !\, m^\star \in \{1, \dots, M\}$，使得 $\forall x \in \mathrm{supp}(\mathcal{P}_X),\ \Phi_{m^\star}(z^\star(x)) = F^\star(z^\star(x))$ | 既有 JC 算子库中存在对目标法律子任务精确合规的确定性算子 |
| **H2.2** | 分布/探针可分性 | $\forall m \ne m^\star$，$\mathcal{E}_{\mathrm{norm}}(\Phi_m) \ge \gamma_{\min} > 0$（或 $\exists z_{\mathrm{p}} \in \mathcal{D}_{\mathrm{probe}},\ \Phi_m(z_{\mathrm{p}}) \ne F^\star(z_{\mathrm{p}})$） | 任何有缺陷候选规则在同域分布或法定边界探针集上与真规则存在可测差异 |
| **H2.3** | 样本独立性 | $\mathcal{D}_{\mathrm{cal}}^{\mathrm{aud}}$ 为从 $\mathcal{P}_X$ 独立同分布抽取的 $n$ 个经独立判据 $\mathcal{V}^\star$ 核验的样本，置信水平 $\alpha \in (0, 1)$ | 标准离线审计校准集（无需大模型内部梯度或权重） |

**定理 R1-2（功能锚点可替代算子唯一识别、样本复杂度与教师幻觉剥离定理）**  
1. **（有限样本唯一识别保证）** 在前提 **H2.1–H2.3** 下：
   - 若法定边界探针集 $\mathcal{D}_{\mathrm{probe}}$ 覆盖每对不等价算子对 $\{(\Phi_m, \Phi_{m'})\}$ 的至少一个区分槽位点（至多 $|\mathcal{D}_{\mathrm{probe}}| \le \min\bigl(M - 1, \binom{M}{2}\bigr)$ 个探针点），则 Algorithm R1-ID 以**概率 $1$（零统计误差）**唯一输出 $\widehat{\mathcal{A}}_0 = \{\Phi_{m^\star}\}$；
   - 若无合成探针（$\mathcal{D}_{\mathrm{probe}} = \varnothing$），仅依赖同域随机审计样本 $\mathcal{D}_{\mathrm{cal}}^{\mathrm{aud}}$，则只要样本量满足
     $$n \ge \frac{1}{\gamma_{\min}} \ln\!\left(\frac{M}{\alpha}\right),$$
     即有 $\Pr\bigl[\widehat{\mathcal{A}}_0 = \{\Phi_{m^\star}\}\bigr] \ge 1 - \alpha$。
2. **（后段零近似误差替代与教师计算幻觉净收益）** 记教师在真实案件槽位已正确提取（$\hat{z}_{T, S^\star}(x) = z^\star_{S^\star}(x)$）条件下仍因 CoT 算术/规则幻觉导致的独立判据失败概率为
   $$\eta_{T,\mathrm{calc}}^\star := \Pr_{x \sim \mathcal{P}_X}\Bigl[\hat{z}_{T, S^\star}(x) = z^\star_{S^\star}(x) \;\land\; \mathcal{V}^\star\bigl(x, \hat{y}_T(x)\bigr) = 0\Bigr].$$
   若仅将教师的后段推理替换为 $\Phi_{m^\star}$（即组合映射 $x \mapsto \Phi_{m^\star}(\hat{z}_T(x))$），其在同域分布 $\mathcal{P}_X$ 上的真实任务准确率已经满足严格单调提升：
   $$\Pr_{x \sim \mathcal{P}_X}\Bigl[\mathcal{V}^\star\bigl(x,\, \Phi_{m^\star}(\hat{z}_T(x))\bigr) = 1\Bigr] - \Pr_{x \sim \mathcal{P}_X}\Bigl[\mathcal{V}^\star\bigl(x,\, \hat{y}_T(x)\bigr) = 1\Bigr] \ge \eta_{T,\mathrm{calc}}^\star - \Pr_{x \sim \mathcal{P}_X}\Bigl[\hat{z}_{T, S^\star}(x) \ne z^\star_{S^\star}(x) \;\land\; \hat{y}_T(x) = F^\star(z^\star(x))\Bigr],$$
   且在一切槽位提取正确事件 $\{\hat{z}_{T, S^\star}(x) = z^\star_{S^\star}(x)\}$ 上，$\Phi_{m^\star}(\hat{z}_T(x))$ 达成 **$100\%$ 零计算误差**（消去全部 $\eta_{T,\mathrm{calc}}^\star$ 后段幻觉）。
3. **（时间与空间复杂度闭式界）** 设单次评估任意 $\Phi_m$ 的最坏算术步数为 $T_{\mathrm{JC}}$，则 Algorithm R1-ID 离线识别总时间为 $O\bigl(M (n + |\mathcal{D}_{\mathrm{probe}}|) T_{\mathrm{JC}}\bigr)$，额外工作空间为 $O(M + K)$，**零矩阵分解、零反向传播开销**。

---

### 2.2 逐行完整数学证明

**证明**：  
**(1) 唯一识别概率下界**：由 **H2.1**，$\forall x \in \mathrm{supp}(\mathcal{P}_X)$，$\mathcal{V}^\star(x, \Phi_{m^\star}(z^\star(x))) = 1$，故在一切样本实现上恒有 $\widehat{\mathcal{E}}_{\mathrm{norm}}(\Phi_{m^\star}) = 0$，且在一切探针 $z_{\mathrm{p}} \in \mathcal{D}_{\mathrm{probe}}$ 上 $\Phi_{m^\star}(z_{\mathrm{p}}) = F^\star(z_{\mathrm{p}})$，从而 $\Phi_{m^\star} \in \widehat{\mathcal{A}}_0$ 恒成立。  
若 $\mathcal{D}_{\mathrm{probe}}$ 对每个 $m \ne m^\star$ 含区分点 $z_{\mathrm{p}}^{(m)}$ 使 $\Phi_m(z_{\mathrm{p}}^{(m)}) \ne F^\star(z_{\mathrm{p}}^{(m)})$，则每个 $m \ne m^\star$ 在 Step 1 被确定性剔除，故 $\widehat{\mathcal{A}}_0 = \{\Phi_{m^\star}\}$ 恒成立。  
当 $\mathcal{D}_{\mathrm{probe}} = \varnothing$ 时，任取 $m \in \{1, \dots, M\} \setminus \{m^\star\}$。因 $x^{(1)}, \dots, x^{(n)}$ 独立同分布于 $\mathcal{P}_X$，单样本未暴露 $\Phi_m$ 规范错误的概率为 $1 - \mathcal{E}_{\mathrm{norm}}(\Phi_m) \le 1 - \gamma_{\min}$。利用基本不等式 $\forall u \in \mathbb{R},\ 1 - u \le e^{-u}$，$\Phi_m$ 在全部 $n$ 个样本上均侥幸零错误的概率为：
$$\Pr\bigl[\Phi_m \in \widehat{\mathcal{A}}_0\bigr] = \bigl(1 - \mathcal{E}_{\mathrm{norm}}(\Phi_m)\bigr)^n \le (1 - \gamma_{\min})^n \le e^{-n \gamma_{\min}}.$$
对至多 $M - 1$ 个错误候选算子应用 Boole 联合界，并代入 $n \ge \frac{1}{\gamma_{\min}} \ln \frac{M}{\alpha}$：
$$\Pr\bigl[\widehat{\mathcal{A}}_0 \ne \{\Phi_{m^\star}\}\bigr] = \Pr\Bigl[\exists m \ne m^\star,\ \Phi_m \in \widehat{\mathcal{A}}_0\Bigr] \le \sum_{m \ne m^\star} e^{-n \gamma_{\min}} = (M - 1) e^{-n \gamma_{\min}} < M \cdot \frac{\alpha}{M} = \alpha.$$
故 $\Pr[\widehat{\mathcal{A}}_0 = \{\Phi_{m^\star}\}] \ge 1 - \alpha$。

**(2) 后段替代准确率增益分解**：令事件 $A := \{\hat{z}_{T, S^\star}(x) = z^\star_{S^\star}(x)\}$。在事件 $A$ 上，因 $\Phi_{m^\star}$ 仅依赖 $S^\star = \mathrm{Dep}(\Phi_{m^\star})$ 且满足 **H2.1**，有 $\Phi_{m^\star}(\hat{z}_T(x)) = \Phi_{m^\star}(z^\star(x)) = F^\star(z^\star(x))$，即 $\mathbf{1}[\mathcal{V}^\star(x, \Phi_{m^\star}(\hat{z}_T(x))) = 1] \ge \mathbf{1}_A$。将教师正确事件按 $A$ 与 $A^c$ 互斥分解：
$$\begin{aligned}
\mathbf{1}\bigl[\mathcal{V}^\star(x, \hat{y}_T(x)) = 1\bigr]
&= \mathbf{1}_A \cdot \mathbf{1}\bigl[\mathcal{V}^\star(x, \hat{y}_T(x)) = 1\bigr] + \mathbf{1}_{A^c} \cdot \mathbf{1}\bigl[\hat{y}_T(x) = F^\star(z^\star(x))\bigr] \\
&= \mathbf{1}_A - \mathbf{1}\bigl[A \land \mathcal{V}^\star(x, \hat{y}_T(x)) = 0\bigr] + \mathbf{1}\bigl[A^c \land \hat{y}_T(x) = F^\star(z^\star(x))\bigr].
\end{aligned}$$
两边用 $\mathbf{1}[\mathcal{V}^\star(x, \Phi_{m^\star}(\hat{z}_T(x))) = 1] \ge \mathbf{1}_A$ 相减并对 $x \sim \mathcal{P}_X$ 取期望，即得定理第 2 款不等式。

**(3) 复杂度核计**：Step 1 对 $M$ 个算子分别在 $n + |\mathcal{D}_{\mathrm{probe}}|$ 个槽位向量上求值一次，每次耗时 $\le T_{\mathrm{JC}}$，总步数 $\le M(n + |\mathcal{D}_{\mathrm{probe}}|) T_{\mathrm{JC}}$；仅需维护长度 $M$ 的布尔存活位图与长度 $K$ 的当前槽位缓冲，空间 $O(M + K)$。 $\blacksquare$

---

### 2.3 最小数值反例与可否证验收判据
- **反例 2A（以“拟合教师最终输出 $\hat{y}_T$”代替独立判据 $\mathcal{V}^\star$ 导致选错规则并暴跌至 $25\%$ 准确率）**：  
  考察法定定金双倍返还上限规则（主合同标的额 $C$，实际已付定金 $d$，法定真规则 $\Phi_1(d, C) = d + \min(d, \lfloor 0.2 C \rfloor)$；错误无上限规则 $\Phi_2(d, C) = 2 d$）。设 4 案校准集真实槽位依次为：
  - $x^{(1)}: (d, C) = (10, 100) \Rightarrow F^\star = 20$；教师提取 $\hat{z}_T = (10, 100)$，输出 $\hat{y}_T = 20$；
  - $x^{(2)}: (d, C) = (30, 100) \Rightarrow F^\star = 50$；教师提取 $\hat{z}_T = (30, 100)$，忽略 $20\%$ 法定封顶输出 $\hat{y}_T = 60$；
  - $x^{(3)}: (d, C) = (40, 100) \Rightarrow F^\star = 60$；教师提取 $\hat{z}_T = (40, 100)$，忽略封顶输出 $\hat{y}_T = 80$；
  - $x^{(4)}: (d, C) = (50, 100) \Rightarrow F^\star = 70$；教师提取 $\hat{z}_T = (50, 100)$，忽略封顶输出 $\hat{y}_T = 100$。  
  若按传统知识蒸馏“最匹配教师输出 $\arg\min_{\Phi} \frac{1}{4}\sum_i \mathbf{1}[\Phi(\hat{z}_T^{(i)}) \ne \hat{y}_T^{(i)}]$”选算子，则 $\Phi_2$ 与教师 100% 吻合（失配率 $0$），$\Phi_1$ 与教师失配率 $75\%$，蒸馏器必选错误算子 $\Phi_2$，在真实法律判据 $\mathcal{V}^\star$ 下准确率仅为 **$1/4 = 25\%$**！而 Algorithm R1-ID 用独立判据 $\mathcal{V}^\star$ 核验得 $\widehat{\mathcal{E}}_{\mathrm{norm}}(\Phi_1) = 0$、$\widehat{\mathcal{E}}_{\mathrm{norm}}(\Phi_2) = 3/4 > 0$，唯一锁定 $\Phi_1$，在同批案件上达成 **$4/4 = 100\%$ 真实准确率（严格超越教师的 $25\%$）**。
- **反例 2B（缺少边界区分度 $\gamma_{\min} = 0$ 的不可分反例）**：若校准集仅含未超上限样本 $(d, C) \in \{(10, 100), (15, 100), (20, 100)\}$，则 $\Phi_1$ 与 $\Phi_2$ 在该子域上恒等（$\gamma_{1,2} = 0$），$\widehat{\mathcal{A}}_0 = \{\Phi_1, \Phi_2\}$，Algorithm R1-ID 触发 Step 2 `AmbiguousCandidateHold` 并注入单个超上限区分探针 $z_{\mathrm{diff}} = (30, 100)$ 即立刻唯一消歧。
- **可否证验收判据（Falsifiable Criterion R1-C2）**：对任何宣称可由 $\Phi_{m^\star}$ 替代的法律子任务，在独立抽样审计集（规模 $n \ge \lceil \gamma_{\min}^{-1} \ln(M / 0.01) \rceil$）与全部成对算子边界区分探针集 $\mathcal{D}_{\mathrm{probe}}$ 上必须同时通过：（1）$\widehat{\mathcal{E}}_{\mathrm{norm}}(\Phi_{m^\star}) = 0$；（2）$|\widehat{\mathcal{A}}_0| = 1$。任一条件违背即判定替换不成立。

---

## 命题 R1-P3：小模型剩余语义拟合的跳变边界不确定度死区门禁（`Unknown` 守恒）与未见同域零越权泛化定理

### 五问硬门槛核查（Q1–Q5）
- **Q1 替代教师哪段具体能力？**  
  用参数量极小的受控提取器/小模型 $g_{\mathrm{small}}$ 替代教师大模型**前段的自然语言活跃槽位提取能力** $x \mapsto \{z_k\}_{k \in S^\star}$，并与命题 R1-P2 识别出的确定性算子 $\Phi_{m^\star}$ 串联成完整端到端替代系统 $\widehat{F}_{\mathrm{R1}}$。
- **Q2 如何从实际可获取轨迹或合法可访问模型构造/提取出来？**  
  在 Algorithm R1-ID Step 3 净化后的轨迹槽位集 $\mathcal{D}_{\mathrm{clean}}$ 上训练小模型预测活跃槽位点估计与局部尺度 $(\hat{z}_k(x), \sigma_k(x))$ 及缺失检测标记 $\hat{u}_k(x) \in \{0, 1\}$；随后在独立同分布审计校准集 $\mathcal{D}_{\mathrm{conf}}$（规模 $n_{\mathrm{cal}}$）上通过**无分布假设分裂共形分位数（Split-Conformal Order Statistic）**直接算出整数误差包络半径 $\hat{\delta}_k(x)$，无需任何高斯或参数分布假设。
- **Q3 什么可检验条件保证未见同域任务仍正确（基于独立正确性判据而非照抄教师，未知保持 `Unknown`）？**  
  由于法律规则 $\Phi_{m^\star}$ 含法定阈值跳变超平面，小模型哪怕出现 $\pm 1$ 整数提取误差，直接代入 $\Phi_{m^\star}(\hat{z}(x))$ 也会在临界点发生错误跳变！我们构造**区间恒值死区门禁 $\widehat{F}_{\mathrm{R1}}(x)$**：（1）凡小模型检出任一必需槽位缺失/未确认，直接输出 $\mathsf{Unknown}$；（2）凡不确定度盒 $\mathcal{B}(x) = \prod_{k \in S^\star} [\hat{z}_k(x) - \hat{\delta}_k(x), \hat{z}_k(x) + \hat{\delta}_k(x)]$ **跨越 $\Phi_{m^\star}$ 的任何有效决策跳变面或改变输出值**（即 $\Phi_{m^\star}$ 在 $\mathcal{B}(x)$ 上非常值），**强制输出 $\mathsf{Unknown}$**（绝不硬猜真值！）；仅当 $\Phi_{m^\star}$ 在整个盒 $\mathcal{B}(x)$ 上恒取同一值时才放行 $\Phi_{m^\star}(\hat{z}(x))$。在可检验的缺失检出漏报界 $\varepsilon_{\mathrm{miss}}$ 与共形覆盖水平 $1 - \alpha$ 下，严格证明未见同域分布上越权错判率 $\le \varepsilon_{\mathrm{miss}} + \alpha$，且在教师计算幻觉率较高的任务上端到端准确率严格超越教师。
- **Q4 什么条件保证真实全流程总资源严格下降？**  
  对线性阈值分段仿射 JC 算子（共 $J$ 个阈值面），盒恒值死区检验可通过对偶 $\ell_1$ 裕度公式在 **$O(J \cdot k^\star)$ 次整数乘加**内精确完成（无需遍历盒内格点！）；且非绑定槽位（如远高于实际定金 5 倍的争议合同总额 $C$）即使存在较大不确定度 $\hat{\delta}_C > 0$，只要不跨越跳变面仍能一次性自主放行，最大化主路径直通率。
- **Q5 最小独立反例与实验区分判据是什么？**  
  构造诉讼时效 $1095$ 天法定临界值最小反例：去掉死区 `Unknown` 门禁的小模型在 $\pm 1$ 天提取抖动下发生 **$100\%$ 越权驳回错判**，而带死区门禁系统越权错判率为 **$0\%$**（输出 `Unknown` 触发精确文书核对）。

---

### 3.1 跳变边界死区门禁构造与线性时间 $O(J k^\star)$ 精确判别式

设已识别的确定性 JC 算子 $\Phi_{m^\star}$ 依赖活跃槽位集 $S^\star = \{1, \dots, k^\star\}$，在全观测子域 $\mathcal{Z}_{S^\star} = \prod_{k=1}^{k^\star} \mathcal{Z}_k \subseteq \mathbb{Z}^{k^\star}$ 上由 $J$ 个整数线性法定阈值守卫超平面
$$h_j(z) := \sum_{k=1}^{k^\star} a_{j,k} z_k - b_j \ge 0 \qquad \bigl(a_{j,k}, b_j \in \mathbb{Z},\; j \in \{1, \dots, J\}\bigr)$$
划分为有限个法定决策胞腔 $\{R_\sigma\}_{\sigma \in \{0,1\}^J}$，在每个非空胞腔 $R_\sigma$ 上具有确定性仿射或常值输出 $\Phi_{m^\star}(z) = \sum_{k=1}^{k^\star} c_{\sigma, k} z_k + d_\sigma$（纯分类/路由裁决对应 $c_{\sigma, k} = 0$；精确金额核算对应 $c_{\sigma, k} \in \mathbb{Z}$）。

1. **受控小模型输出接口与无分布分裂共形校准（Algorithm R1-Calib）**：
   - 小模型 $g_{\mathrm{small}}$ 对输入 $x \in \mathcal{X}$ 和每个活跃槽位 $k \in S^\star$ 输出三元组 $\bigl(\hat{u}_k(x),\, \hat{z}_k(x),\, \sigma_k(x)\bigr) \in \{0, 1\} \times \mathcal{Z}_k \times \mathbb{N}_{\ge 1}$：
     * $\hat{u}_k(x) = 1$ 表示槽位 $k$ 在 $x$ 中缺失、无原文锚点或证据冲突未决（此时强制置槽位为 $\mathsf{Unknown}$）；
     * $\hat{u}_k(x) = 0$ 时，$\hat{z}_k(x)$ 为整数点估计，$\sigma_k(x) \ge 1$ 为不确定度尺度（如精确正则/指针字面量匹配位取 $\sigma_k = 1$，模糊语义推断位取预测残差尺度）。
   - 在与测试样本独立同分布的 $n_{\mathrm{cal}}$ 个审计校准样本 $\mathcal{D}_{\mathrm{conf}} = \{(x^{(i)}, z^\star(x^{(i)}))\}_{i=1}^{n_{\mathrm{cal}}}$ 上，对每个样本计算最大归一化观测槽位偏差（若全槽位均真未知则记 $R_i := 0$）：
     $$R_i := \max\Bigl(\{0\} \cup \Bigl\{\frac{|z^\star_k(x^{(i)}) - \hat{z}_k(x^{(i)})|}{\sigma_k(x^{(i)})} : k \in S^\star,\ z^\star_k(x^{(i)}) \ne \mathsf{Unknown}\Bigr\}\Bigr).$$
   - 给定目标显著性水平 $\alpha \in \bigl[\frac{1}{n_{\mathrm{cal}} + 1}, 1\bigr)$，令 $r_{\mathrm{idx}} := \bigl\lceil (n_{\mathrm{cal}} + 1)(1 - \alpha) \bigr\rceil \in \{1, \dots, n_{\mathrm{cal}}\}$，取排序分位数 $\hat{q}_{1-\alpha} := R_{(r_{\mathrm{idx}})}$（$R_{(1)} \le \dots \le R_{(n_{\mathrm{cal}})}$），定义在线整数不确定度半径与认证盒：
     $$\hat{\delta}_k(x) := \bigl\lceil \hat{q}_{1-\alpha} \cdot \sigma_k(x) \bigr\rceil \in \mathbb{Z}_{\ge 0}, \qquad \mathcal{B}(x) := \prod_{k=1}^{k^\star} \Bigl(\bigl[\hat{z}_k(x) - \hat{\delta}_k(x),\, \hat{z}_k(x) + \hat{\delta}_k(x)\bigr] \cap \mathcal{Z}_k\Bigr).$$

2. **带跳变死区 `Unknown` 门禁的组合决策算子 $\widehat{F}_{\mathrm{R1}}(x)$ 及 $O(J k^\star)$ 精确判据**：
   定义端到端替代算子：
   $$\widehat{F}_{\mathrm{R1}}(x) := \begin{cases}
   \mathsf{Unknown}, & \text{若 } \exists k \in S^\star,\ \hat{u}_k(x) = 1, \\
   \mathsf{Unknown}, & \text{若 } \forall k \in S^\star,\ \hat{u}_k(x) = 0 \text{ 但 } \exists z \in \mathcal{B}(x),\ \Phi_{m^\star}(z) \ne \Phi_{m^\star}(\hat{z}(x)), \\
   \Phi_{m^\star}\bigl(\hat{z}(x)\bigr), & \text{其他情形（即 } \forall k,\ \hat{u}_k(x)=0 \text{ 且 } \forall z \in \mathcal{B}(x),\ \Phi_{m^\star}(z) = \Phi_{m^\star}(\hat{z}(x))\text{）}.
   \end{cases}$$
   **引理 R1-3.0（对偶 $\ell_1$ 盒死区 $O(J k^\star)$ 可计算充分测试）**：记当前点估计落入的符号区域为 $\hat{\sigma} := \bigl(\mathbf{1}[h_1(\hat{z}(x)) \ge 0], \dots, \mathbf{1}[h_J(\hat{z}(x)) \ge 0]\bigr)$。定义双侧盒极值算子（假设 $\hat{z}_k(x) \pm \hat{\delta}_k(x) \in \mathcal{Z}_k$，否则截断至边界 $[\underline{Z}_k, \overline{Z}_k]$ 同样在 $O(k^\star)$ 内精确求极值）：
   $$h_j^{\min}(x) := h_j(\hat{z}(x)) - \sum_{k=1}^{k^\star} |a_{j,k}| \hat{\delta}_k(x), \qquad h_j^{\max}(x) := h_j(\hat{z}(x)) + \sum_{k=1}^{k^\star} |a_{j,k}| \hat{\delta}_k(x).$$
   只要满足以下 $O(J k^\star)$ 整数不等式组：
   $$\Bigl(\forall j \in \{1, \dots, J\},\ h_j^{\min}(x) \ge 0 \;\lor\; h_j^{\max}(x) \le -1\Bigr) \;\land\; \Bigl(\forall k \in S^\star,\ c_{\hat{\sigma}, k} \ne 0 \implies \hat{\delta}_k(x) = 0\Bigr),$$
   则必有 $\forall z \in \mathcal{B}(x),\ \Phi_{m^\star}(z) = \Phi_{m^\star}(\hat{z}(x))$（安全放行）；反之则保守判入死区输出 $\mathsf{Unknown}$。

---

### 3.2 未见同域任务正确性主定理与逐行证明

| 前提编号 | 类别 | 形式化条件 | 物理/法学含义 |
| :--- | :--- | :--- | :--- |
| **H3.1** | 算子合规性 | $\Phi_{m^\star}$ 对一切 $x \in \mathrm{supp}(\mathcal{P}_X)$ 满足 $\Phi_{m^\star}(z^\star(x)) = F^\star(z^\star(x))$ 及必需槽位未知封闭性 | 已由 R1-P2 验收通过的确定性 JC 算子 |
| **H3.2** | 缺失漏报界 | $\Pr_{x \sim \mathcal{P}_X}\bigl[\exists k \in S^\star : z^\star_k(x) = \mathsf{Unknown} \land \hat{u}_k(x) = 0\bigr] \le \varepsilon_{\mathrm{miss}}$ | 原文锚点缺失/未确认检测器的假阴性率上界（强制原文指针对齐时可令 $\varepsilon_{\mathrm{miss}} = 0$） |
| **H3.3** | 同域可交换性 | 校准集 $\{(x^{(i)}, z^\star(x^{(i)}))\}_{i=1}^{n_{\mathrm{cal}}}$ 与未见同域测试样本 $(x_{\mathrm{new}}, z^\star(x_{\mathrm{new}}))$ 独立同分布（或可交换）抽自 $\mathcal{P}$ | 标准未见同域泛化设定（零参数分布假设） |

**定理 R1-3（未见同域任务 `Unknown` 守恒、零越权误差上界与超越有瑕疵教师定理）**  
在前提 **H3.1–H3.3** 下，对未见同域测试样本 $x_{\mathrm{new}} \sim \mathcal{P}_X$：

1. **（逐样本确定性安全与 `Unknown` 守恒）** 在任一测试样本 $x_{\mathrm{new}}$ 上，只要缺失检测未漏报（$\forall k \in S^\star, z^\star_k = \mathsf{Unknown} \Rightarrow \hat{u}_k = 1$）且真实观测值落入认证盒（$\forall k \in S^\star, z^\star_k \ne \mathsf{Unknown} \Rightarrow z^\star_k \in [\hat{z}_k - \hat{\delta}_k, \hat{z}_k + \hat{\delta}_k]$）：
   - 若真实规范结论为未知 $F^\star(z^\star(x_{\mathrm{new}})) = \mathsf{Unknown}$（至少一个必需槽位未查明），则 $\widehat{F}_{\mathrm{R1}}(x_{\mathrm{new}}) = \mathsf{Unknown}$（**`Unknown` 100% 保持为 `Unknown`**）；
   - 若 $\widehat{F}_{\mathrm{R1}}(x_{\mathrm{new}}) = \hat{y} \in \mathcal{Y}$（系统自主输出具体法律结论），则必有 $\hat{y} = F^\star(z^\star(x_{\mathrm{new}}))$，即 $\mathcal{V}^\star(x_{\mathrm{new}}, \hat{y}) = 1$ 且 $\mathrm{Err}_{\mathrm{unauth}}(x_{\mathrm{new}}, \hat{y}) = 0$。
2. **（无分布有限样本未见同域越权错判率硬上界）** 对联合校准集与未见测试样本的概率测度，有精确有限样本覆盖界：
   $$\Pr\Bigl[\forall k \in S^\star,\ z^\star_k(x_{\mathrm{new}}) \ne \mathsf{Unknown} \implies z^\star_k(x_{\mathrm{new}}) \in \bigl[\hat{z}_k(x_{\mathrm{new}}) - \hat{\delta}_k(x_{\mathrm{new}}),\, \hat{z}_k(x_{\mathrm{new}}) + \hat{\delta}_k(x_{\mathrm{new}})\bigr]\Bigr] \ge 1 - \alpha,$$
   从而未见同域任务上的**越权错判概率**满足无条件上界：
   $$\Pr\Bigl[\mathrm{Err}_{\mathrm{unauth}}\bigl(x_{\mathrm{new}},\, \widehat{F}_{\mathrm{R1}}(x_{\mathrm{new}})\bigr) = 1\Bigr] \le \varepsilon_{\mathrm{miss}} + \alpha.$$
3. **（配合死区有界回退时的全样本真实任务超越教师判据）** 设在有解案件死区事件 $\{F^\star(z^\star(x)) \in \mathcal{Y} \land \widehat{F}_{\mathrm{R1}}(x) = \mathsf{Unknown}\}$（发生概率记为 $p_{\mathrm{dz}}$）上触发定向核验/回退过程 $R_{\mathrm{fb}}(x)$（其失误率为 $\varepsilon_{\mathrm{fb}}$），形成闭环输出 $\widehat{F}_{\mathrm{R1}}^{\mathrm{full}}(x)$；而对真正客观缺失必需事实的案件（$\exists k \in S^\star, z^\star_k(x) = \mathsf{Unknown}$），核验确认无原文依据后严格维持输出 $\mathsf{Unknown}$。只要未见同域上教师总错误率 $\mathcal{E}_T^\star := \Pr[\mathcal{V}^\star(x_{\mathrm{new}}, \hat{y}_T(x_{\mathrm{new}})) = 0]$ 满足：
   $$\varepsilon_{\mathrm{miss}} + \alpha + p_{\mathrm{dz}} \cdot \varepsilon_{\mathrm{fb}} < \mathcal{E}_T^\star,$$
   则替代体系在独立正确性判据 $\mathcal{V}^\star$ 下的未见同域总准确率**严格高于**成熟法律大模型教师 $T$：
   $$\Pr\Bigl[\mathcal{V}^\star\bigl(x_{\mathrm{new}},\, \widehat{F}_{\mathrm{R1}}^{\mathrm{full}}(x_{\mathrm{new}})\bigr) = 1\Bigr] > \Pr\Bigl[\mathcal{V}^\star\bigl(x_{\mathrm{new}},\, \hat{y}_T(x_{\mathrm{new}})\bigr) = 1\Bigr].$$

---

### 3.3 逐行完整数学证明

**证明**：  
**(0) 引理 R1-3.0 的核证**：对任意 $z \in \mathcal{B}(x)$，因 $|z_k - \hat{z}_k(x)| \le \hat{\delta}_k(x)$，有
$$-\sum_{k=1}^{k^\star} |a_{j,k}| \hat{\delta}_k(x) \le \sum_{k=1}^{k^\star} a_{j,k} (z_k - \hat{z}_k(x)) \le \sum_{k=1}^{k^\star} |a_{j,k}| \hat{\delta}_k(x),$$
故 $h_j^{\min}(x) \le h_j(z) \le h_j^{\max}(x)$。若 $h_j^{\min}(x) \ge 0$，则 $\forall z \in \mathcal{B}(x),\ h_j(z) \ge 0$（且 $h_j(\hat{z}(x)) \ge h_j^{\min}(x) \ge 0$）；若 $h_j^{\max}(x) \le -1$，因 $h_j(z) \in \mathbb{Z}$，有 $\forall z \in \mathcal{B}(x),\ h_j(z) < 0$（且 $h_j(\hat{z}(x)) < 0$）。故所有 $z \in \mathcal{B}(x)$ 均落入与 $\hat{z}(x)$ 完全相同的胞腔 $R_{\hat{\sigma}}$。又对 $c_{\hat{\sigma}, k} \ne 0$ 的坐标有 $\hat{\delta}_k(x) = 0 \Rightarrow z_k = \hat{z}_k(x)$，故 $\sum_{k=1}^{k^\star} c_{\hat{\sigma}, k} z_k + d_{\hat{\sigma}} = \sum_{k=1}^{k^\star} c_{\hat{\sigma}, k} \hat{z}_k(x) + d_{\hat{\sigma}}$，即 $\Phi_{m^\star}(z) = \Phi_{m^\star}(\hat{z}(x))$。每对 $(j, k)$ 仅做一次绝对值乘法与累加，共 $O(J k^\star)$ 步。

**(1) 逐样本安全性与 `Unknown` 守恒**：固定满足未漏报事件 $G_{\mathrm{miss}}$ 与盒覆盖事件 $G_{\mathrm{box}}$ 的测试样本 $x = x_{\mathrm{new}}$。
- **情形 A（存在未查明必需槽位：$\exists k_0 \in S^\star,\ z^\star_{k_0}(x) = \mathsf{Unknown}$）**：由 $\Phi_{m^\star}$ 未知封闭性与 **H3.1**，$F^\star(z^\star(x)) = \Phi_{m^\star}(z^\star(x)) = \mathsf{Unknown}$。同时由事件 $G_{\mathrm{miss}}$ 成立，必有 $\hat{u}_{k_0}(x) = 1$，按 $\widehat{F}_{\mathrm{R1}}$ 第一分支直接得 $\widehat{F}_{\mathrm{R1}}(x) = \mathsf{Unknown} = F^\star(z^\star(x))$。
- **情形 B（全部活跃槽位在 $x$ 中均已查明：$\forall k \in S^\star,\ z^\star_k(x) \in \mathcal{Z}_k$）**：由事件 $G_{\mathrm{box}}$ 成立，真实向量 $z^\star_{S^\star}(x) \in \mathcal{B}(x)$。若 $\widehat{F}_{\mathrm{R1}}(x) = \hat{y} \in \mathcal{Y}$（未触发第一、二分支的 $\mathsf{Unknown}$），则必处于第三分支：$\forall z \in \mathcal{B}(x),\ \Phi_{m^\star}(z) = \Phi_{m^\star}(\hat{z}(x)) = \hat{y}$。特别取 $z = z^\star_{S^\star}(x) \in \mathcal{B}(x)$，结合 **H3.1** 立得：
  $$\hat{y} = \Phi_{m^\star}\bigl(\hat{z}(x)\bigr) = \Phi_{m^\star}\bigl(z^\star(x)\bigr) = F^\star\bigl(z^\star(x)\bigr) \implies \mathcal{V}^\star(x, \hat{y}) = 1 \;\land\; \mathrm{Err}_{\mathrm{unauth}}(x, \hat{y}) = 0.$$
注意：若存在 $k$ 使 $F^\star(z^\star(x)) = \mathsf{Unknown}$，则因一切 $\Phi_{m^\star}(z^\star(x)) = \mathsf{Unknown}$ 必然来自某 $z^\star_{k_0}(x) = \mathsf{Unknown}$（否则若所有活跃槽位已查明而业务规定本身为待定/不予受理，同样由第三分支 $\Phi_{m^\star}(\hat{z}) = \Phi_{m^\star}(z^\star) = \mathsf{Unknown}$ 输出 $\mathsf{Unknown}$），故在 $G_{\mathrm{miss}} \cap G_{\mathrm{box}}$ 下决不可能发生 $\mathrm{Err}_{\mathrm{unauth}}(x, \widehat{F}_{\mathrm{R1}}(x)) = 1$！

**(2) 无分布有限样本共形覆盖与越权误差界**：  
令 $R_{n_{\mathrm{cal}}+1} := \max\bigl(\{0\} \cup \{|z^\star_k(x_{\mathrm{new}}) - \hat{z}_k(x_{\mathrm{new}})| / \sigma_k(x_{\mathrm{new}}) : k \in S^\star, z^\star_k(x_{\mathrm{new}}) \ne \mathsf{Unknown}\}\bigr)$。由于小模型 $(\hat{z}, \sigma)$ 在校准集与测试样本之前已固定，且 $\{(x^{(1)}, z^\star(x^{(1)})), \dots, (x^{(n_{\mathrm{cal}})}, z^\star(x^{(n_{\mathrm{cal}})})), (x_{\mathrm{new}}, z^\star(x_{\mathrm{new}}))\}$ 满足可交换性（**H3.3**），非负实随机变量组 $(R_1, \dots, R_{n_{\mathrm{cal}}}, R_{n_{\mathrm{cal}}+1})$ 亦满足全排列可交换性。  
记全样本 $(n_{\mathrm{cal}} + 1)$ 个元素的升序统计量为 $\tilde{R}_{(1)} \le \tilde{R}_{(2)} \le \dots \le \tilde{R}_{(n_{\mathrm{cal}}+1)}$。由于并入 $R_{n_{\mathrm{cal}}+1}$ 后的 $(n_{\mathrm{cal}} + 1)$ 元多重集中，原有的 $r_{\mathrm{idx}}$ 个校准统计量 $R_{(1)}, \dots, R_{(r_{\mathrm{idx}})}$ 全部满足 $\le R_{(r_{\mathrm{idx}})}$，故合并多重集中满足 $\le R_{(r_{\mathrm{idx}})}$ 的元素个数至少为 $r_{\mathrm{idx}}$，从而合并后的第 $r_{\mathrm{idx}}$ 小统计量恒满足确定性序不等式：
$$\tilde{R}_{(r_{\mathrm{idx}})} \le R_{(r_{\mathrm{idx}})} = \hat{q}_{1-\alpha}, \qquad \text{故 } R_{n_{\mathrm{cal}}+1} \le \tilde{R}_{(r_{\mathrm{idx}})} \implies R_{n_{\mathrm{cal}}+1} \le R_{(r_{\mathrm{idx}})}.$$
由该无条件蕴含关系及 $(R_1, \dots, R_{n_{\mathrm{cal}}+1})$ 的可交换对称性：给定无序多重集 $\{R_1, \dots, R_{n_{\mathrm{cal}}+1}\}$（此时阈值 $\tilde{R}_{(r_{\mathrm{idx}})}$ 完全确定），集合 $M_{\le} := \{m \in \{1, \dots, n_{\mathrm{cal}}+1\} : R_m \le \tilde{R}_{(r_{\mathrm{idx}})}\}$ 的基数恒满足 $|M_{\le}| \ge r_{\mathrm{idx}}$，而测试下标 $n_{\mathrm{cal}}+1$ 等概率对应 $\{1, \dots, n_{\mathrm{cal}}+1\}$ 中的任一位置，故条件概率满足
$$\Pr\bigl[R_{n_{\mathrm{cal}}+1} \le R_{(r_{\mathrm{idx}})} \;\big|\; \{R_1, \dots, R_{n_{\mathrm{cal}}+1}\}\bigr] \ge \Pr\bigl[R_{n_{\mathrm{cal}}+1} \le \tilde{R}_{(r_{\mathrm{idx}})} \;\big|\; \{R_1, \dots, R_{n_{\mathrm{cal}}+1}\}\bigr] = \frac{|M_{\le}|}{n_{\mathrm{cal}} + 1} \ge \frac{r_{\mathrm{idx}}}{n_{\mathrm{cal}} + 1} \ge 1 - \alpha.$$
对多重集取全期望得 $\Pr[R_{n_{\mathrm{cal}}+1} \le \hat{q}_{1-\alpha}] \ge 1 - \alpha$。而在事件 $\{R_{n_{\mathrm{cal}}+1} \le \hat{q}_{1-\alpha}\}$ 上，对一切 $z^\star_k(x_{\mathrm{new}}) \ne \mathsf{Unknown}$ 均有
$$\bigl|z^\star_k(x_{\mathrm{new}}) - \hat{z}_k(x_{\mathrm{new}})\bigr| \le \hat{q}_{1-\alpha} \sigma_k(x_{\mathrm{new}}) \le \bigl\lceil \hat{q}_{1-\alpha} \sigma_k(x_{\mathrm{new}}) \bigr\rceil = \hat{\delta}_k(x_{\mathrm{new}}),$$
即事件 $G_{\mathrm{box}}$ 以概率 $\ge 1 - \alpha$ 成立（$\Pr[G_{\mathrm{box}}^c] \le \alpha$）。由第 (1) 款，$\{\mathrm{Err}_{\mathrm{unauth}} = 1\} \subseteq G_{\mathrm{miss}}^c \cup G_{\mathrm{box}}^c$，应用联合界立得 $\Pr[\mathrm{Err}_{\mathrm{unauth}} = 1] \le \Pr[G_{\mathrm{miss}}^c] + \Pr[G_{\mathrm{box}}^c] \le \varepsilon_{\mathrm{miss}} + \alpha$。

**(3) 闭环准确率超越教师推导**：闭环输出 $\widehat{F}_{\mathrm{R1}}^{\mathrm{full}}(x_{\mathrm{new}})$ 违反 $\mathcal{V}^\star$ 仅可能发生在两类互斥路径之一：（i）未进入有解死区时发生越权错误或误漏报（受限于 $G_{\mathrm{miss}}^c \cup G_{\mathrm{box}}^c$，概率 $\le \varepsilon_{\mathrm{miss}} + \alpha$）；（ii）落入有解案件死区事件 $\{F^\star(z^\star(x_{\mathrm{new}})) \in \mathcal{Y} \land \widehat{F}_{\mathrm{R1}}(x_{\mathrm{new}}) = \mathsf{Unknown}\}$（概率为 $p_{\mathrm{dz}}$）且回退过程 $R_{\mathrm{fb}}$ 发生错误（条件概率 $\le \varepsilon_{\mathrm{fb}}$）。故总错误率满足
$$\Pr\Bigl[\mathcal{V}^\star\bigl(x_{\mathrm{new}},\, \widehat{F}_{\mathrm{R1}}^{\mathrm{full}}(x_{\mathrm{new}})\bigr) = 0\Bigr] \le \varepsilon_{\mathrm{miss}} + \alpha + p_{\mathrm{dz}} \cdot \varepsilon_{\mathrm{fb}} < \mathcal{E}_T^\star,$$
两边用 $1$ 相减即得严格超越不等式。 $\blacksquare$

---

### 3.4 最小数值反例与可否证验收判据
- **反例 3A（去掉死区 `Unknown` 门禁在法定临界点发生 $100\%$ 越权错判）**：  
  考察三年普通诉讼时效核定规则 $\Phi_{\mathrm{lim}}(t_{\mathrm{elapsed}}) := \mathbf{1}[t_{\mathrm{elapsed}} \le 1095]$（$1 =$ 未过时效实体审理，$0 =$ 届满驳回）。设真实案件经过天数为法定临界值 $t^\star = 1095$ 天（真结论 $F^\star(1095) = 1$）。小模型因扫描件日期跨月换算存在有界偏差 $+1$ 天，输出点估计 $\hat{t} = 1096$，共形半径 $\hat{\delta} = 1$（真实值 $1095 \in [1095, 1097]$ 100% 满足盒覆盖！）：
  - **无死区门禁直连系统** $\Phi_{\mathrm{lim}}(\hat{t}) = \Phi_{\mathrm{lim}}(1096) = 0$：直接输出“过诉讼时效驳回”，**越权错判率 $100\%$**；
  - **带死区 `Unknown` 门禁系统** $\widehat{F}_{\mathrm{R1}}$：检测到区间 $[1095, 1097]$ 上 $\Phi_{\mathrm{lim}}(1095) = 1 \ne 0 = \Phi_{\mathrm{lim}}(1097)$（$h^{\min} = 1095 - 1096 - 1 = -2 < 0$ 且 $h^{\max} = 1095 - 1096 + 1 = 0 > -1$），**确定性输出 $\mathsf{Unknown}$**（越权错判率 **$0\%$**），转交精确日历原文复核后得出正确结论 $1$。
- **可否证验收判据（Falsifiable Criterion R1-C3）**：在独立留出未见同域测试集 $\mathcal{D}_{\mathrm{test}}$（规模 $N_{\mathrm{test}}$，独立于训练与共形校准集）上实测经验越权错判率 $\widehat{\mathrm{Err}}_{\mathrm{unauth}} := \frac{1}{N_{\mathrm{test}}}\sum_{x \in \mathcal{D}_{\mathrm{test}}} \mathrm{Err}_{\mathrm{unauth}}(x, \widehat{F}_{\mathrm{R1}}(x))$ 与 `Unknown` 伪造率；在二项精确单侧检验（置信度 $99\%$）下若拒绝假设 $\mathrm{Err}_{\mathrm{unauth}} \le \varepsilon_{\mathrm{miss}} + \alpha$，或闭环准确率不大于教师准确率且 $\varepsilon_{\mathrm{miss}} + \alpha + p_{\mathrm{dz}}\varepsilon_{\mathrm{fb}} < \mathcal{E}_T^\star$，则判定未见泛化验收失败。

---

## 命题 R1-P4：全流程真实总资源严格下降充要不等式与死区触发率显式几何上界

### 五问硬门槛核查（Q1–Q5）
- **Q1 替代教师哪段具体能力？**  
  对“小模型活跃槽位提取 $g_{\mathrm{small}}$ + 确定性 JC 算子 $\Phi_{m^\star}$ + $O(J k^\star)$ 死区检验 + 外部工具查询 + 独立验收 + 死区回退 + 离线识别摊销”构成的**完整替代流水线**与**原生教师大模型长链推理全流程**进行同口径总资源结算。
- **Q2 如何从实际可获取轨迹或合法可访问模型构造/提取出来？**  
  各项成本参数 $(C_{T,\mathrm{pre}}, C_{T,\mathrm{dec}}, C_{\mathrm{small}}, C_{\mathrm{JC}}, C_{\mathrm{dz\text{-}chk}}, C_{\mathrm{tool}}, C_{\mathrm{ver}}, C_{\mathrm{fb}}, C_{\mathrm{off, id}})$ 与死区触发率 $q_{\mathrm{fb}}$、跳变边界裕度分布参数 $(\kappa_j, \beta)$ 全部可直接从校准批次轨迹长度、参数字节量、工具调用日志与分位数分布中实测读取，零主观拍脑袋系数。
- **Q3 什么可检验条件保证未见同域任务仍正确？**  
  在死区触发回退时**全额计入沉没小模型提取开销 + 全量回退开销 $C_{\mathrm{fb}}$**（绝不漏记沉没成本，也绝不允许为省算力而降低共形覆盖水平 $1 - \alpha$ 或关闭 `Unknown` 门禁），确保省算力完全建立在定理 R1-3 的正确性保证之上。
- **Q4 什么条件保证真实全流程总资源（小模型/受控图 + JC 算法 + 外部查询 + 验证 + 回退）严格下降？**  
  导出全流程期望总资源严格下降的**精确充要三联不等式（`↔`）**：主路径净省 $\Delta_{\mathrm{prim}} > 0$、死区回退率 $q_{\mathrm{fb}} < \Delta_{\mathrm{prim}} / C_{\mathrm{fb}}$、部署批次规模 $N_{\mathrm{dep}} > C_{\mathrm{off, id}} / (\Delta_{\mathrm{prim}} - q_{\mathrm{fb}} C_{\mathrm{fb}})$；并进一步由法定跳变面反集中（Tsybakov 裕度）条件导出死区率显式闭式上界 $p_{\mathrm{dz}} \le \alpha + \sum_{j=1}^J (\xi_j + \kappa_j (2\bar{w}_j)^\beta)$。
- **Q5 最小独立反例与实验区分判据是什么？**  
  构造“正常业务分布下总成本 $260 < 1000$（省 $74\%$）”与“临界点扎堆分布（$q_{\mathrm{fb}} = 80\% > 77.27\%$）下总成本 $1030 > 1000$ 发生资源倒挂”的同参数对照最小反例，严格证明死区率门槛不可删除。

---

### 4.1 全流程七分项同口径成本账本与死区几何前提表

对单案输入长度上界 $L_{\mathrm{in}}$、教师平均 CoT 推理与输出词元长 $L_{\mathrm{CoT}} + L_{\mathrm{out}}$、小模型活跃槽位输出词元长 $L_{\mathrm{slot}} = O(k^\star) \ll L_{\mathrm{CoT}}$ 及部署总案件数 $N_{\mathrm{dep}} \in \mathbb{N}_{\ge 1}$，定义统一物理度量（硬件墙钟周期或带宽加权算术—访存—查询复合代价）下的双侧全口径账本：

1. **原生教师大模型单案总成本下界 $\underline{C}_{\mathrm{teacher}}$**：
   $$\underline{C}_{\mathrm{teacher}} := \underbrace{C_{T,\mathrm{pre}}(L_{\mathrm{in}}, P_T)}_{\text{大模型输入预填充}} + \underbrace{C_{T,\mathrm{dec}}(L_{\mathrm{CoT}} + L_{\mathrm{out}}, P_T)}_{\text{长链 CoT 自回归解码（每词元搬运 } P_T \text{ 权重）}} + \underbrace{C_{T,\mathrm{tool}}}_{\text{教师期望外部查询}} + \underbrace{C_{\mathrm{ver}}}_{\text{独立结果校验}}.$$
2. **替代体系单案均摊总成本上界 $\overline{C}_{\mathrm{R1}}(N_{\mathrm{dep}})$**：
   $$\overline{C}_{\mathrm{R1}}(N_{\mathrm{dep}}) := \frac{C_{\mathrm{off, id}}}{N_{\mathrm{dep}}} + \underbrace{C_{\mathrm{small}}(L_{\mathrm{in}}, L_{\mathrm{slot}}, P_{\mathrm{small}})}_{\text{小模型槽位提取（沉没必付）}} + \underbrace{C_{\mathrm{JC}}(\Phi_{m^\star})}_{\text{JC 精确算法}} + \underbrace{C_{\mathrm{dz\text{-}chk}}(J, k^\star)}_{\text{盒死区检验}} + \underbrace{C_{\mathrm{R1,tool}}}_{\text{主路外部查询}} + \underbrace{C_{\mathrm{ver}}}_{\text{独立校验}} + \underbrace{q_{\mathrm{fb}} \cdot C_{\mathrm{fb}}}_{\text{死区回退全额追加开销}},$$
   其中 $q_{\mathrm{fb}} \in [0, 1]$ 为在线触发昂贵回退的真实概率（注意：对小模型已凭借高置信锚点缺失标记 $\hat{u}_k = 1$ 直接识别为客观事实缺失的依法挂起案件，无需调用生成式大模型回退，故 $q_{\mathrm{fb}} \le p_{\mathrm{dz}} + \Pr[\text{false hold rescue}]$；即便对一切盒非常值死区均触发回退，亦有 $q_{\mathrm{fb}} = p_{\mathrm{dz}}$），$C_{\mathrm{fb}} > 0$ 为单次完整回退上界开销（含定向重读或调用全量原生求解器及二次校验）。

| 前提编号 | 类别 | 形式化条件 | 物理/法学含义 |
| :--- | :--- | :--- | :--- |
| **H4.1** | 全分项非负正性 | 所有成本分项 $\ge 0$，$C_{\mathrm{fb}} > 0$，$N_{\mathrm{dep}} \ge 1$ | 真实物理算力、内存搬运、外部查询与回退开销非负且回退有严格正代价 |
| **H4.2** | 法定边界反集中 | 对每个跳变超平面 $j \in \{1,\dots,J\}$（仅涉常值输出无连续依赖的纯阈值路由情形，即 $c_{\sigma, k} \equiv 0$；对数值核算槽位要求字面量精确指针 $\hat{\delta}_k = 0$），真实裕度 $M_j(x) := |a_j^\top z^\star(x) - b_j|$ 满足 $\forall t \ge 0,\ \Pr_{x \sim \mathcal{P}_X}[z^\star \in \mathcal{Z}_{S^\star} \land M_j(x) \le t] \le \kappa_j t^\beta$（$\kappa_j \ge 0, \beta > 0$） | 正常法律案件分布不会 100% 退化聚集在法定分界线单点上（Tsybakov 边界裕度条件） |
| **H4.3** | 小模型盒宽度界 | 对每个超平面 $j$，存在有界宽度 $\bar{w}_j \ge 0$ 与尾部概率 $\xi_j \ge 0$，使得 $\Pr_{x \sim \mathcal{P}_X}\bigl[\sum_{k=1}^{k^\star} |a_{j,k}| \hat{\delta}_k(x) > \bar{w}_j\bigr] \le \xi_j$ | 小模型共形不确定度半径在绝大多数同域输入上有界 |

**定理 R1-4（全流程真实总资源严格下降充要条件与死区率显式上界定理）**  
1. **（全流程总资源严格下降充要三联判据 `↔`）** 在前提 **H4.1** 下，记单案主路径净省算力为
   $$\Delta_{\mathrm{prim}} := \Bigl(C_{T,\mathrm{pre}} + C_{T,\mathrm{dec}} + C_{T,\mathrm{tool}}\Bigr) - \Bigl(C_{\mathrm{small}} + C_{\mathrm{JC}} + C_{\mathrm{dz\text{-}chk}} + C_{\mathrm{R1,tool}}\Bigr)$$
   （同批独立校验项 $C_{\mathrm{ver}}$ 在不等式两侧精确对消；若替代体系因确定性结构证明省去在线重复算术审计使 $C_{\mathrm{R1,ver}} \le C_{T,\mathrm{ver}}$，只需将 $C_{T,\mathrm{ver}} - C_{\mathrm{R1,ver}} \ge 0$ 并入 $\Delta_{\mathrm{prim}}$）。则当 $C_{\mathrm{off, id}} > 0$ 时，替代体系均摊总资源严格低于教师大模型（$\overline{C}_{\mathrm{R1}}(N_{\mathrm{dep}}) < \underline{C}_{\mathrm{teacher}}$）**当且仅当（`↔`）**以下三条可检验不等式同时成立：
   $$(\text{i})\;\; \Delta_{\mathrm{prim}} > 0, \qquad (\text{ii})\;\; q_{\mathrm{fb}} < \frac{\Delta_{\mathrm{prim}}}{C_{\mathrm{fb}}} =: q_{\mathrm{fb}}^{\max}, \qquad (\text{iii})\;\; N_{\mathrm{dep}} > \frac{C_{\mathrm{off, id}}}{\Delta_{\mathrm{prim}} - q_{\mathrm{fb}} C_{\mathrm{fb}}} =: N_{\mathrm{dep}}^{\min}.$$
   （当使用既有现成绑定接口使 $C_{\mathrm{off, id}} = 0$ 时，对任意 $N_{\mathrm{dep}} \ge 1$ 充要条件简化为 $\Delta_{\mathrm{prim}} > 0 \land q_{\mathrm{fb}} < \Delta_{\mathrm{prim}} / C_{\mathrm{fb}}$。）
2. **（死区触发率 $p_{\mathrm{dz}}$ 的显式几何上界）** 在定理 R1-3 及前提 **H4.2–H4.3** 下（对数值输出系数 $c_{\sigma, k} \ne 0$ 的金额/天数槽位采用原文精确数字字面量复制使 $\hat{\delta}_k(x) = 0$），有解案件落入跳变死区的概率 $p_{\mathrm{dz}}$ 满足闭式上界：
   $$p_{\mathrm{dz}} \le \alpha + \sum_{j=1}^J \Bigl(\xi_j + \kappa_j (2 \bar{w}_j)^\beta\Bigr).$$
   特别地，当 $q_{\mathrm{fb}} \le p_{\mathrm{dz}}$ 时，只要小模型校准盒半宽 $\bar{w}_j$ 压缩至满足
   $$\alpha + \sum_{j=1}^J \Bigl(\xi_j + \kappa_j (2 \bar{w}_j)^\beta\Bigr) < \frac{\Delta_{\mathrm{prim}}}{C_{\mathrm{fb}}},$$
   即在部署前**从数学上保证在线全流程总资源严格下降**。

---

### 4.2 逐行完整数学证明

**证明**：  
**(1) 充要三联不等式（`↔`）**：由 $\underline{C}_{\mathrm{teacher}}$ 与 $\overline{C}_{\mathrm{R1}}(N_{\mathrm{dep}})$ 的定义作差（两边消去公共项 $C_{\mathrm{ver}}$）：
$$\underline{C}_{\mathrm{teacher}} - \overline{C}_{\mathrm{R1}}(N_{\mathrm{dep}}) = \Delta_{\mathrm{prim}} - q_{\mathrm{fb}} C_{\mathrm{fb}} - \frac{C_{\mathrm{off, id}}}{N_{\mathrm{dep}}}.$$
- **必要性（$\Rightarrow$）**：设 $\overline{C}_{\mathrm{R1}}(N_{\mathrm{dep}}) < \underline{C}_{\mathrm{teacher}}$，即 $\Delta_{\mathrm{prim}} - q_{\mathrm{fb}} C_{\mathrm{fb}} > \frac{C_{\mathrm{off, id}}}{N_{\mathrm{dep}}}$。因 $C_{\mathrm{off, id}} > 0$ 且 $N_{\mathrm{dep}} \ge 1$，右端 $> 0$，故必有 $\Delta_{\mathrm{prim}} - q_{\mathrm{fb}} C_{\mathrm{fb}} > 0$。又因 $q_{\mathrm{fb}} \ge 0$ 且 $C_{\mathrm{fb}} > 0$，有 $\Delta_{\mathrm{prim}} > q_{\mathrm{fb}} C_{\mathrm{fb}} \ge 0$，得 (i) $\Delta_{\mathrm{prim}} > 0$ 及 (ii) $q_{\mathrm{fb}} < \Delta_{\mathrm{prim}} / C_{\mathrm{fb}}$。再将 $\Delta_{\mathrm{prim}} - q_{\mathrm{fb}} C_{\mathrm{fb}} > \frac{C_{\mathrm{off, id}}}{N_{\mathrm{dep}}}$ 两边同乘正数 $\frac{N_{\mathrm{dep}}}{\Delta_{\mathrm{prim}} - q_{\mathrm{fb}} C_{\mathrm{fb}}}$，即得 (iii) $N_{\mathrm{dep}} > \frac{C_{\mathrm{off, id}}}{\Delta_{\mathrm{prim}} - q_{\mathrm{fb}} C_{\mathrm{fb}}}$。
- **充分性（$\Leftarrow$）**：设 (i)–(iii) 同时成立。由 (ii) 及 $C_{\mathrm{fb}} > 0$ 知分母 $\Delta_{\mathrm{prim}} - q_{\mathrm{fb}} C_{\mathrm{fb}} > 0$；对 (iii) 两边同乘正数 $\frac{\Delta_{\mathrm{prim}} - q_{\mathrm{fb}} C_{\mathrm{fb}}}{N_{\mathrm{dep}}}$ 得 $\Delta_{\mathrm{prim}} - q_{\mathrm{fb}} C_{\mathrm{fb}} > \frac{C_{\mathrm{off, id}}}{N_{\mathrm{dep}}}$，即 $\overline{C}_{\mathrm{R1}}(N_{\mathrm{dep}}) < \underline{C}_{\mathrm{teacher}}$。

**(2) 死区触发率 $p_{\mathrm{dz}}$ 的精确几何三角不等式上界**：  
考察任一客观有解案件（$\forall k \in S^\star,\ z^\star_k(x) \in \mathcal{Z}_k$）。若该样本未触发引理 R1-3.0 的安全放行条件（由于数值输出槽位满足 $\hat{\delta}_k(x) = 0$ 且缺失未误报），则必存在某个阈值面 $j \in \{1, \dots, J\}$ 违背整数同号判据 $\bigl(h_j^{\min}(x) \ge 0 \lor h_j^{\max}(x) \le -1\bigr)$，即：
$$h_j^{\min}(x) \le -1 \quad \land \quad h_j^{\max}(x) \ge 0.$$
令 $W_j(x) := \sum_{k=1}^{k^\star} |a_{j,k}| \hat{\delta}_k(x) \ge 0$。代入 $h_j^{\min}(x) = h_j(\hat{z}(x)) - W_j(x)$ 与 $h_j^{\max}(x) = h_j(\hat{z}(x)) + W_j(x)$，上述两式等价于：
$$-W_j(x) \le h_j\bigl(\hat{z}(x)\bigr) \le W_j(x) - 1$$
（注：当 $W_j(x) = 0$ 时区间 $[0, -1]$ 为空集，绝无可能违背同号判据）。  
现假设盒覆盖事件 $G_{\mathrm{box}}$ 成立（由定理 R1-3 知 $\Pr[G_{\mathrm{box}}^c] \le \alpha$），即 $\forall k \in S^\star,\ |z^\star_k(x) - \hat{z}_k(x)| \le \hat{\delta}_k(x)$。则真实超平面有向值 $h_j(z^\star(x))$ 与点估计值 $h_j(\hat{z}(x))$ 之差满足：
$$\bigl|h_j(z^\star(x)) - h_j(\hat{z}(x))\bigr| = \left|\sum_{k=1}^{k^\star} a_{j,k} \bigl(z^\star_k(x) - \hat{z}_k(x)\bigr)\right| \le \sum_{k=1}^{k^\star} |a_{j,k}| \hat{\delta}_k(x) = W_j(x).$$
将该双侧偏差与 $-W_j(x) \le h_j(\hat{z}(x)) \le W_j(x) - 1$ 相加，得：
$$-2 W_j(x) \le h_j\bigl(z^\star(x)\bigr) \le 2 W_j(x) - 1 \le 2 W_j(x) \quad \Longrightarrow \quad M_j(x) = \bigl|h_j(z^\star(x))\bigr| \le 2 W_j(x).$$
在事件 $G_{\mathrm{box}}$ 内，若第 $j$ 个超平面满足 $M_j(x) \le 2 W_j(x)$，则必然发生 $\{W_j(x) > \bar{w}_j\}$ 或 $\{W_j(x) \le \bar{w}_j \land M_j(x) \le 2 \bar{w}_j\}$ 二者之一。对 $G_{\mathrm{box}}^c$ 及 $j = 1, \dots, J$ 应用 Boole 联合界：
$$p_{\mathrm{dz}} \le \Pr[G_{\mathrm{box}}^c] + \sum_{j=1}^J \Bigl(\Pr\bigl[W_j(x) > \bar{w}_j\bigr] + \Pr\bigl[z^\star \in \mathcal{Z}_{S^\star} \land M_j(x) \le 2 \bar{w}_j\bigr]\Bigr) \le \alpha + \sum_{j=1}^J \Bigl(\xi_j + \kappa_j (2 \bar{w}_j)^\beta\Bigr). \quad \blacksquare$$

---

### 4.3 最小数值反例与可否证验收判据
- **反例 4A（死区率跨过临界阈值 $q_{\mathrm{fb}}^{\max}$ 导致全流程总资源严格倒挂）**：  
  固定全流程实测单案成本参数（单位：标准化毫秒成本）：
  - 原生教师大模型：预填充 $C_{T,\mathrm{pre}} = 120$，长链 CoT 解码（$600$ 词元）$C_{T,\mathrm{dec}} = 830$，工具与校验 $C_{T,\mathrm{tool}} + C_{\mathrm{ver}} = 50$，总计 $\underline{C}_{\mathrm{teacher}} = 1000$；
  - 替代体系：小模型短槽位提取（$16$ 词元）$C_{\mathrm{small}} = 95$，JC 算法与死区检验 $C_{\mathrm{JC}} + C_{\mathrm{dz\text{-}chk}} = 5$，工具与校验 $C_{\mathrm{R1,tool}} + C_{\mathrm{ver}} = 50$（主路合计 $150$，故主路净省 $\Delta_{\mathrm{prim}} = 1000 - 150 = 850 > 0$）；单次完整回退成本（调用原生大模型重跑并二次核对）$C_{\mathrm{fb}} = 1100$，离线识别与校准总成本 $C_{\mathrm{off, id}} = 74{,}000$。
  - 计算临界回退率门槛：$q_{\mathrm{fb}}^{\max} = \frac{\Delta_{\mathrm{prim}}}{C_{\mathrm{fb}}} = \frac{850}{1100} = \frac{17}{22} \approx 77.27\%$。
    1. **常规业务分布（$q_{\mathrm{fb}} = 10\% < 77.27\%$，部署批次 $N_{\mathrm{dep}} = 1000 > N_{\mathrm{dep}}^{\min} = \frac{74000}{850 - 110} = 100$）**：  
       单案均摊总成本 $\overline{C}_{\mathrm{R1}}(1000) = \frac{74000}{1000} + 150 + 0.10 \times 1100 = 74 + 150 + 110 = \mathbf{334 < 1000}$（**含离线摊销与回退全额成本后仍实现 $66.6\%$ 真实总资源下降**；稳态单案在线成本 $260 < 1000$，下降 $74\%$）。
    2. **临界争议扎堆/小模型未校准分布（$q_{\mathrm{fb}} = 80\% > 77.27\%$）**：  
       即便忽略离线摊销（$N_{\mathrm{dep}} \to \infty$），仅在线单案成本已达 $150 + 0.80 \times 1100 = \mathbf{1030 > 1000}$，发生**全流程总资源倒挂**（同时支付了小模型沉没提取成本 $95$ 与 $80\%$ 的大模型回退成本）。这证明定理 R1-4 的门槛 $q_{\mathrm{fb}} < \Delta_{\mathrm{prim}} / C_{\mathrm{fb}}$ 缺一不可。
- **可否证验收判据（Falsifiable Criterion R1-C4）**：在目标部署硬件与未见同域测试批次 $N_{\mathrm{test}}$ 上同步实测七分项全口径总耗时/总字节流量 $\widehat{C}_{\mathrm{R1}}$ 与教师基线 $\widehat{C}_{\mathrm{teacher}}$，以及经验回退率 $\hat{q}_{\mathrm{fb}}$：必须同时满足（1）$\hat{q}_{\mathrm{fb}}$ 的 $95\%$ 置信上限 $< \Delta_{\mathrm{prim}} / C_{\mathrm{fb}}$；（2）计入全部回退与离线校准摊销后 $\widehat{C}_{\mathrm{R1}} < \widehat{C}_{\mathrm{teacher}}$；（3）定理 R1-3 的独立正确性指标不退化（$\widehat{\mathrm{Acc}}_{\mathrm{R1}} \ge \widehat{\mathrm{Acc}}_T$ 且教师有算术错误时严格 $>$）。三者缺一即判定替代方案工程与理论验收不通过。

---

## 5. R1 主桥一页执行摘要表（供 A 线独立核验与工程转译）

| 命题编号 | 核心解决缺口 | 替代段 vs 小模型保留段 | 独立正确性与 `Unknown` 边界条件 | 最小独立反例 | 可否证验收不等式 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **R1-P1** | 否证在原始隐藏神经元权重上硬拆 $W = S_{\mathrm{JC}} + UV^\top + E$ | 证明纯权重坐标不可辨识，必须锚定显式槽位接口 $\overline{\mathcal{Z}}_{\mathrm{slot}}$ | 同输出模型经 Hadamard 正交变换后零稀疏元；同权重模型经输入置换后规则相反 | $d=16, \Delta=10$ Hadamard 混淆对 $(\theta^{(0)}, \tilde{\theta})$ 与双槽位置换翻转对 | $\forall \|S\|_0 \le s, \mathrm{rank}(L) \le r$: $\|\tilde{W}_Q - S - L\|_F \ge \Delta\sqrt{d - \frac{(r+1)^2 s}{d}}$ |
| **R1-P2** | 从实际轨迹/探针可构造识别可由既有 JC 算法替代的子计算 | **JC 100% 替代**：后段法条分支与算术推理；**小模型仅拟合**：最小活跃槽位 $S^\star = \mathrm{Dep}(\Phi_{m^\star})$ | 以独立判据 $\widehat{\mathcal{E}}_{\mathrm{norm}}(\Phi_m) = 0$（而非匹配 $\hat{y}_T$）筛选，并用自洽锚点过滤脏轨迹 | 教师提取全对但算术错 $75\%$ 的 4 案反例（模仿教师仅 $25\%$ 对，R1-ID $100\%$ 对） | $n \ge \gamma_{\min}^{-1} \ln(M/\alpha)$ 下 $\widehat{\mathcal{A}}_0 = \{\Phi_{m^\star}\}$ 且 $\widehat{\mathcal{E}}_{\mathrm{norm}}(\Phi_{m^\star}) = 0$ |
| **R1-P3** | 克服精确 JC 算子跳变面导致小模型微小提取误差引发越权错判 | 小模型输出共形校准盒 $[\hat{z}-\hat{\delta}, \hat{z}+\hat{\delta}]$ + $O(J k^\star)$ 对偶 $\ell_1$ 跳变死区门禁 | 缺失或盒跨跳变面**强制输出 `Unknown`**（绝不猜真值）；放行必等于真值 | $1095$ 天诉讼时效临界点 $\pm 1$ 天抖动：无死区门禁 $100\%$ 越权错判，有门禁 $0\%$ 越权 | $\Pr[\mathrm{Err}_{\mathrm{unauth}} = 1] \le \varepsilon_{\mathrm{miss}} + \alpha$，且 $\varepsilon_{\mathrm{miss}} + \alpha + p_{\mathrm{dz}}\varepsilon_{\mathrm{fb}} < \mathcal{E}_T^\star \Rightarrow \mathrm{Acc}_{\mathrm{R1}} > \mathrm{Acc}_T$ |
| **R1-P4** | 含小模型沉没开销、JC、查询、校验、回退与离线摊销的全流程省资源条件 | 消去全部 $L_{\mathrm{CoT}}$ 长链推理词元，仅在死区概率 $q_{\mathrm{fb}}$ 下支付回退 $C_{\mathrm{fb}}$ | 绝不靠牺牲覆盖度 $1-\alpha$ 省算力；由 Tsybakov 边界裕度给出死区率几何上界 | $q_{\mathrm{fb}}=10\%$ 时 $334 < 1000$ 省耗；$q_{\mathrm{fb}}=80\% > 77.27\%$ 时 $1030 > 1000$ 倒挂 | $\Delta_{\mathrm{prim}} > 0 \land q_{\mathrm{fb}} < \frac{\Delta_{\mathrm{prim}}}{C_{\mathrm{fb}}} \land N_{\mathrm{dep}} > \frac{C_{\mathrm{off, id}}}{\Delta_{\mathrm{prim}} - q_{\mathrm{fb}} C_{\mathrm{fb}}}$，其中 $p_{\mathrm{dz}} \le \alpha + \sum_{j=1}^J (\xi_j + \kappa_j (2\bar{w}_j)^\beta)$ |

---

## 6. 接班人直通线索（Successor Takeover Blueprint — 供 A 线直接接入形式化与实验检验）

本节专为接班团队（含 A 线形式化验证与工程接入）提供零歧义的输入输出类型接口、与既有已证模块（`Spine19` / `GroupA19` / `GroupB19` / `Closure19` 及候选 `Transport20` / `GeneralizationCost20` / `TransferA`）的精确接线槽位、下一步待机证定理签名草案以及三步直接核验清单。

### 6.1 已有计算接替大模型计算的最小标准接口（可直接转译为纯 `Init` 类型）

1. **槽位包络输出载体（受控小模型/前端唯一允许的软侧输出）**：
   - `SlotEnvelope`（单槽位）：`inductive SlotVal where | unknown | interval (center : Int) (radius : Nat)`
   - 不变量：`interval c r` 表示真实槽位值被认证在整数闭区间 $[c - r,\, c + r]$ 内；凡原文无字面量锚点、未确认或存在证据冲突，前端必须输出 `.unknown`（直接对应 `Spine19.DetStatus19.missingRequired` / `.conflictUnresolved`）。
2. **既有计算法学确定性算子载体（硬侧现成计算 $F_{\mathrm{JC}}$）**：
   - `PiecewiseLinearJCOp`（覆盖定金封顶、分段违约金/利息、诉讼时效、管辖标的额分级等现成算子）：
     * 活跃依赖槽位列表 `activeSlots : List Nat`（长度 $k^\star$）；
     * 法定跳变超平面表 `guards : List (List Int × Int)`，每项 $(a_j, b_j)$ 表示整数阈值判据 $\sum_{k=1}^{k^\star} a_{j,k} z_k - b_j \ge 0$；
     * 分支执行函数 `evalExact : List Int → Option Result`（或返回 `Result ⊕ Unknown`）及分支活跃数值系数掩码 `activeLinearMask : List Bool`（标记当前分支输出是否连续依赖第 $k$ 个槽位的精确数值）。
3. **软硬交界防跳变接线门禁 `evalGuardedJCSeam`（$O(J \cdot k^\star)$ 整数可执行函数）**：
   - 输入：`op : PiecewiseLinearJCOp` 与小模型输出 `env : List SlotVal`（长度 $k^\star$）。
   - 执行逻辑：
     1) 若 `env` 中存在任一 `.unknown`，直接返回 `.unknownHold`（保持未知，不猜默认值）；
     2) 提取中心向量 $\hat{z}$ 与半径向量 $\hat{\delta}$；对每个守卫 $(a_j, b_j) \in \mathrm{guards}$，计算 $W_j = \sum_{k=1}^{k^\star} |a_{j,k}| \hat{\delta}_k$ 以及 $h_j(\hat{z}) = \sum_{k=1}^{k^\star} a_{j,k} \hat{z}_k - b_j$；
     3) 若存在某个 $j$ 使 $\neg\bigl(h_j(\hat{z}) - W_j \ge 0 \lor h_j(\hat{z}) + W_j \le -1\bigr)$（包络跨越法定跳变面），或存在 `activeLinearMask[k] = true` 但 $\hat{\delta}_k > 0$（金额核算位非精确字面量），直接返回 `.deadzoneEscalation`（输出 `Unknown` 转定向补查或回退）；
     4) 否则直接返回 `.certifiedPass (op.evalExact \hat{z})`（整段跳过大模型 CoT 推理！）。

### 6.2 与既有已过 CI 基座及 A 线模块的精确对接点

| 既有模块声明 | 在 R1 软硬接线体系中的直接复用槽位 | 接班人无需重写的现成结论 |
| :--- | :--- | :--- |
| `GroupA19.TrueTaskSpec19` / `SatisfiesTrueTask19` | 作为本文独立正确性判据 $\mathcal{V}^\star$ 的内核级载体 | `GroupA19.teacher_match_fails_true_task` 已提供单点“照抄犯错教师必败”基座；接上 `Transport20.studentExceedsImperfectTeacherOnTrueTask20` 即得批量达标严格超越 |
| `GroupA19.determine19` / `Spine19.DetStatus19` | 承接 `SlotVal.unknown` 与 `.deadzoneEscalation` 的规范挂起状态 | 凡 `evalGuardedJCSeam` 返回 `.unknownHold` 或 `.deadzoneEscalation`，直接映射为非 `.determined` 状态进入 `Closure19` 的 `.lawfulHoldOrReview` 或受控 `.fallback` |
| `GroupB19.layerwiseErrorBudgetDecisionStability19` | 承接受控图内部量化误差 $\sum_\ell S_\ell \delta_\ell$ 到槽位半径 $\hat{\delta}_k$ 的上界传递 | 若前端小模型本身编译为 `MultiDAG19`，可将受控图层间量化误差预算直接叠加至共形半径：$\hat{\delta}_k^{\mathrm{total}} = \hat{\delta}_k^{\mathrm{sem}} + \Delta_k^{\mathrm{DAG}}$，无缝复用引理 R1-3.0 |
| `GeneralizationCost20.compiledBatchOutcomeConservation20` & A 线 `DynamicA` / `ResourceA` | 承接四桶分母守恒（主路直通 + 死区回退完成 + 依法 `Unknown` 挂起 + 失败 $= N$）与总成本结算 | R1-P3 的区间包络 `[c - r, c + r]` 与 A 线 `DynamicA` 的区间交集原语天然同构；将 R1-P4 的 $\Delta_{\mathrm{prim}} - q_{\mathrm{fb}} C_{\mathrm{fb}} > C_{\mathrm{off,id}} / N_{\mathrm{dep}}$ 代入 `ResourceA` 即可从固定常数摊销升级为带跳变死区率的真实全流程资源定理 |

### 6.3 建议接班人优先完成的 3 条核心形式化命题与实验检验步骤

1. **优先形式化命题 A（纯整数零外部依赖，约 80–120 行 Lean 即可在 `Init` 内闭环）——`guardedJCSeam_boxConstancy_zeroUnauth`**：
   - **待证目标**：形式化 `evalGuardedJCSeam`（§6.1），证明引理 R1-3.0 与定理 R1-3(1)：只要真实槽位满足缺失不漏报且观测值落入 $[\hat{z}_k - \hat{\delta}_k, \hat{z}_k + \hat{\delta}_k]$，则 `evalGuardedJCSeam` 绝不发生越权错判（返回 `.certifiedPass y` 时必有 $y = F^\star(z^\star)$，且真值为 `Unknown` 时必返回 `.unknownHold`），并同时形式化反例 3A（$t^\star = 1095, \hat{t} = 1096, \hat{\delta} = 1$ 无门禁必错、有门禁零越权）。
2. **优先形式化命题 B（有限样本算子筛选与脏轨迹净化）——`functionalAnchorUniqueJCFilter`**：
   - **待证目标**：在有限算子列表 `ops : List PiecewiseLinearJCOp` 与区分探针集 `probes` 上形式化 Algorithm R1-ID 的确定性筛选器，证明反例 2A（按教师输出 $\hat{y}_T$ 最小失配选出错误无封顶算子 $\Phi_2$，按独立规约 `TrueTaskSpec19` 零失配唯一选出法定封顶算子 $\Phi_1$ 并严格超越教师批量达标数）。
3. **优先形式化命题 C（带死区回退率的全流程净省充要定理）——`fullPipelineDeadzoneResourceIff`**：
   - **待证目标**：在自然数/有理数交叉相乘形式下（`qFbNum * cFb < qFbDen * deltaPrim`）证明定理 R1-4(1) 的充要等价（`↔`）及反例 4A（$q_{\mathrm{fb}} = 1/10$ 净省 vs $q_{\mathrm{fb}} = 4/5$ 倒挂）。
4. **实测落地三步最小实验（无需重训大模型）**：
   - **第 1 步**：取现有业务中已有确定性代码的 1–2 个高频模块（如定金/违约金封顶核算、诉讼时效/期间核计），采集教师大模型 $200$ 条带 CoT 轨迹，运行 Algorithm R1-ID 统计教师后段自相矛盾率 $\widehat{\eta}_{T,\mathrm{calc}}$ 与独立判据失配率；
   - **第 2 步**：用轻量小模型（或受控槽位抽取器）仅输出 $k^\star$ 个活跃槽位 JSON（禁输出 CoT），在 $100$ 条校准样本上取分裂共形半径 $\hat{\delta}_k$，接上 `evalGuardedJCSeam`；
   - **第 3 步**：在留出 $100$ 条未见同域样本上同步对比“原生教师长链 CoT”与“小模型抽槽位 + `evalGuardedJCSeam` + 死区回退”的三项硬指标：（a）越权错判率 $\widehat{\mathrm{Err}}_{\mathrm{unauth}}$、（b）`Unknown` 保持准确率与总任务准确率 $\widehat{\mathrm{Acc}}$、（c）包含全部死区回退在内的端到端总词元数与总墙钟耗时，按判据 R1-C2/C3/C4 直接裁决放行或否决。
