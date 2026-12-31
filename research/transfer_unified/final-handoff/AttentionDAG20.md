# 多头平移 Softmax 注意力与结构化窗口地标算子到有界 `MultiDAG19` 的可执行编译及尖峰检索下界（`AttentionDAG20`）

> **候选源码状态说明（`CI_NOT_RUN`）**：本说明文档对应增量模块 `AttentionDAG20.lean`（仅 `import Closure19`，不修改既有 8 个已冻结模块任何字节）。当前状态为候选源码与形式化静态预检交付（`CI_NOT_RUN`），尚未在远端 `lean-4.30.0-linux` 环境执行内核编译复核。

---

## 一、行最大值平移 Softmax 参考语义、分母恒正不变量与紧区间 $[-R_{\exp}, 0]$ 构造性折线核

### 1.1 非空可见掩码行最大值平移与分母严格恒正不变量（根除 $0/0$ 奇异）
设序列长度为 $S$，查询位置 $i \in \{0, \dots, S-1\}$ 的可见键索引集合为 $\mathcal{M}(i) = \{j < S \mid \mathrm{allowMask}(i, j) = \mathrm{true}\} \neq \varnothing$，对应可见缩放点积得分列表 $\mathbf{s}_i = [s_{i, j_0}, \dots, s_{i, j_{m-1}}]$（$m = |\mathcal{M}(i)| \ge 1$）。定义左折叠行最大值算子（与有界图中 3 结点精确 ReLU 最大值电路 $\mathrm{cur} + \mathrm{ReLU}(s - \mathrm{cur})$ 逐位同构，`L223–L232`）：
$$s_i^\star := \mathrm{listMaxNonEmpty20}(\mathbf{s}_i) = \max_{r \in \{0, \dots, m-1\}} s_{i, j_r}.$$

对任意满足非正域非负性（$\forall z \le 0,\ \widehat{\exp}(z) \ge 0$）且零点标定 $\widehat{\exp}(0) \ge S_{\mathrm{scale}} \ge 1$ 的平移指数核 $\widehat{\exp} : \mathbb{Z} \to \mathbb{Z}$，定理 `shiftedSoftmaxDenominatorStrictlyPositive20`（`L376`）无条件证明（无需任何外部分母下界假设）：
1. **平移量恒非正**：$\forall s \in \mathbf{s}_i,\ s - s_i^\star \le 0$；
2. **零平移必可达**：$\exists s^\star \in \mathbf{s}_i,\ s^\star - s_i^\star = 0$（由最大值属于非空列表 `listMaxNonEmpty20_mem` `L292` 直接导出）；
3. **权重非负与分母恒正下界**：
   $$\hat{w}_{i, r} := \widehat{\exp}(s_{i, j_r} - s_i^\star) \ge 0, \qquad \hat{Z}_i := \sum_{r=0}^{m-1} \hat{w}_{i, r} \ge \widehat{\exp}(0) \ge S_{\mathrm{scale}} \ge 1 > 0;$$
4. **受检归一化算子零截断精确吻合**：在 `Spine19.MultiOp19` 中取 `.layerNorm 1 S_scale 1 0` 作用于双父结点 $[\hat{N}_{i,d}, \hat{Z}_i]$，因 $|\hat{Z}_i| = \hat{Z}_i \ge S_{\mathrm{scale}}$，守护下界夹持分支恒不触发：
   $$\mathrm{layerNormDenom19}(1, S_{\mathrm{scale}}, [\hat{N}_{i,d}, \hat{Z}_i]) = \hat{Z}_i, \qquad \mathrm{evalMultiOp19}(\varnothing, \mathrm{layerNorm}(1, S_{\mathrm{scale}}, 1, 0), [\hat{N}_{i,d}, \hat{Z}_i]) = \mathrm{nearest}(\hat{Z}_i, \hat{N}_{i,d}).$$
此外，定理 `listMaxNonEmpty20_lipschitz`（`L321`）证明行最大值满足精确 $\ell_\infty$ 1-Lipschitz 收缩：$\|\hat{\mathbf{s}}_i - \mathbf{s}_i\|_\infty \le E \implies |\hat{s}_i^\star - s_i^\star| \le E$，故平移得分扰动恒受控于 $|(\hat{s}_{i,j} - \hat{s}_i^\star) - (s_{i,j} - s_i^\star)| \le 2E$。

### 1.2 紧区间 $[-R_{\exp}, 0]$ 构造性折线（PWL）指数表与全非正域 $(-\infty, 0]$ 统一误差闭合
取网格步长 $d_{\exp} = \mathrm{Cell18.den}(\mathrm{stepPred}) = \mathrm{stepPred} + 1 \ge 1$，分段数 $m_{\exp} \in \mathbb{N}$，左端点 $a_{\exp} = -R_{\exp} = -d_{\exp} \cdot m_{\exp} \le 0$（`expLeftEndpoint20` `L435`）。由格点采样函数 `expSample` 直接构造 `Cell18.Knots` 折点表 `compileExpKnots20`（`L440`）、偏置 `compileExpBias20`（`L446`）与求值算子 `evalExpPWL20`（`L452`），并给出纯整数自包含有理衰减采样器 `concreteDecayingExpSample20`（`L459`，性质定理 `L468`）。

- **值域保持、左尾平坦钳位与分母上下包络（`constructiveExpPWL20_range_and_zero_exact` `L634`）**：当 $\mathrm{expSample}(0) = S_{\mathrm{scale}} \ge 1$ 且 $\forall z \le 0,\ 0 \le \mathrm{expSample}(z) \le S_{\mathrm{scale}}$ 时：
  1. 折点表长度精确等于 $m_{\exp}$；
  2. 峰值精确标定：$\mathrm{evalExpPWL20}(0) = S_{\mathrm{scale}}$；
  3. 左尾自动平坦钳位：对一切 $u \le -R_{\exp}$，所有铰链项 $\mathrm{ReLU}(u - x_k) = 0$，故 $\mathrm{evalExpPWL20}(u) = \mathrm{expSample}(-R_{\exp})$；
  4. 全非正域凸包保界：$\forall u \le 0,\ 0 \le \mathrm{evalExpPWL20}(u) \le S_{\mathrm{scale}}$，从而对任意非空可见集 $\mathcal{M}(i)$ 恒有 $S_{\mathrm{scale}} \le \hat{Z}_i \le |\mathcal{M}(i)| \cdot S_{\mathrm{scale}}$。
- **全非正域 $(-\infty, 0]$ 步长 + 采样量化 + 尾截断统一误差界（`constructiveExpPWL20_global_nonpos_error_bound` `L775`）**：若参考核 $\mathrm{expTrue}$ 在整数格上满足 $L_{\exp}$-Lipschitz、格点采样量化误差 $\le \eta_{\exp}$、且远尾 $u \le -R_{\exp}$ 满足 $0 \le \mathrm{expTrue}(u) \le \varepsilon_{\mathrm{tail}}$，则对**全体** $u \le 0$ 成立闭式误差上界（`closedFormExpPWLError20` `L768`）：
  $$\left|\mathrm{evalExpPWL20}(u) - \mathrm{expTrue}(u)\right| \le \varepsilon_{\mathrm{pwl}}(d_{\exp}, L_{\exp}, \eta_{\exp}, \varepsilon_{\mathrm{tail}}) := \max\!\left(\left\lceil \frac{d_{\exp} + 2 d_{\exp} \eta_{\exp} + L_{\exp} d_{\exp}^2}{2 d_{\exp}} \right\rceil,\ \eta_{\exp} + \varepsilon_{\mathrm{tail}}\right).$$

---

## 二、多头平移 Softmax 注意力到 `Spine19.MultiDAG19` 的可执行有限编译器与复杂度定界

### 2.1 可重定位子图拼接接口与独立全图编译（零新增原语，纯 `MultiOp19` 静态拓扑）
给定白盒配置 `MultiHeadAttnConfig20`（`L862`：词数 $S$、模型维 $D$、头数 $H$、头维 $D_h$、投影/RoPE/缩放点积/输出除数、指数刻度 $S_{\mathrm{scale}}$、PWL 参数 $(\mathrm{expStepPred}, m_{\exp})$、各头 $Q/K/V$ 权重 `HeadWeights20` `L849`、2D RoPE 三角表、输出矩阵 $(W_O, b_O)$ 及可见掩码 `allowMask`）与盒包络 `AttnBoxes20`（`L881`）：
1. **线性投影与固定位置 2D RoPE 静态展开**：`compileLinearRowsNodes20`（`L1075`）与 `compileRoPEVecNodes20`（`L1088`）将 $Q, K, V$ 投影及相邻坐标对旋转 $(c x - s y, s x + c y)$ 编译为精确 `.affineDot` 结点；
2. **动态 $Q \cdot K^\top$ 缩放点积静态化**：`compileScaledScoreBlock20`（`L1126`）用 $D_h$ 个双父 `.elemMul 1` 结点计算逐坐标动态乘积 $q_d \cdot k_d$，接 $1$ 个全 $1$ 权重 `.affineDot scoreScaleDiv 0 [1,...,1]` 结点完成求和与缩放舍入；仅对可见键 $j \in \mathcal{M}(i)$ 发射边与结点（被掩码位置零结点、零边、零泄漏）；
3. **有界图内精确行最大值电路**：`compileRowMaxNodes20`（`L1186`）通过 $3(m_i - 1)$ 个结点（差值 `.affineDot 1 0 [1, -1]` $\to$ 单折点 ReLU `.pwlUnary 1 0 [(0,1)]` $\to$ `.residualAdd`）在 DAG 内部零误差算出 $s_i^\star$；
4. **平移指数、正分母与受检归一化商**：`compileShiftedSoftmaxRowNodes20`（`L1234`）发射 $m_i$ 个平移结点、$m_i$ 个 `mExp`-折点 `.pwlUnary` 指数结点、$1$ 个 `.residualAdd` 分母结点 $\hat{Z}_i \ge S_{\mathrm{scale}}$，以及每维 $m_i$ 个加权值 `.elemMul 1` 结点、$1$ 个分子 `.residualAdd` 结点和 $1$ 个 `.layerNorm 1 S_scale 1 0` 受检商结点；
5. **多头拼接与输出投影**：`compileMultiHeadAttentionSubgraph20`（`L1374`）支持任意起始偏移 `baseIdx` 与任意上游父槽列表 `inParents`，供多层全栈编译器直接串联；`compileMultiHeadAttentionToDAG20`（`L1394`）生成带显式输入槽的完整独立 `MultiDAG19`。

- **可重定位子图拼接定理 `compileMultiHeadAttentionSubgraph20_wellFormed_and_seam`（`L4227`）**：只要 `ValidMultiHeadAttnConfig20 cfg = true`（`L1062`）且 `inParents` 长度为 $S \cdot D$、所有父索引 $< \mathrm{baseIdx}$，编译子图必满足 `wellFormedDAGFrom19 numInputs baseIdx subNodes = true`，全部 $S \cdot D$ 个输出索引及任意单步词切片 `attnTokenOutSlotIds20`（`L1387`）严格落于 $[\mathrm{baseIdx}, \mathrm{baseIdx} + |\mathrm{subNodes}|)$，且 `evalMultiLoop19` 输出与函数式参考语义 `evalMultiHeadAttentionCompiledRef20`（`L1029`）逐位全同。
- **独立 DAG 良构性与受检数组执行等价定理 `compileMultiHeadAttentionToDAG20_wellFormed_and_semantics`（`L4442`）**：独立编译图满足 `WellFormedDAG19 (S * D) dag = true`、`IsTopologicalDAG19 dag = true`，输出索引长度 $= S \cdot D$ 且严格 $< |\mathrm{dag}|$，在 `evalMulti19`、`evalMultiArray19` 及盒内受检零默认执行器 `evalMultiArrayChecked19` 下与参考语义完全一致。

### 2.2 精确结点数、LUT 字节账本与拓宽累加器防溢出位宽（`L4685`）
记活跃可见对总数 $P_{\mathrm{vis}} := \sum_{i=0}^{S-1} |\mathcal{M}(i)| \ge S$（`totalVisiblePairs20` `L4620`）。定理 `compileMultiHeadAttentionToDAG20_exact_complexity_and_accBits`（`L4685`）给出闭式精确复杂度与位宽包络：
1. **精确结点总数**：
   $$|V_{\mathrm{dag}}| = 2 S D + H \Bigl(7 S D_h + 2 P_{\mathrm{vis}} D_h + 4 P_{\mathrm{vis}} + 2 (P_{\mathrm{vis}} - S)\Bigr);$$
2. **精确 LUT 字节账本**（`dagArrayExecCost19_lutBytes_eq20` `L4584`）：设字宽字节 $\mathrm{wordBytes} = \lfloor \max(1, \mathrm{accBits}) / 8 \rfloor + 1$，总折点数 $K_{\mathrm{LUT}} = \mathrm{dagLutKnotCount20}(\mathrm{dag})$（`L4568`），则 `dagArrayExecCost19` 计入的 LUT 字节精确为 $2 K_{\mathrm{LUT}} \cdot \mathrm{wordBytes}$；
3. **拓宽多精度累加器位宽包络**：当操作数/权重受限于 $2^{\mathrm{bw}}$、线性扇入 $\le 2^{\mathrm{dimBits}}$、可见序列长度 $\le 2^{\mathrm{seqBits}}$ 时，取
   $$\mathrm{attnAccBits20}(\mathrm{bw}, \mathrm{dimBits}, \mathrm{seqBits}) := 2\,\mathrm{bw} + \mathrm{dimBits} + \mathrm{seqBits} + 2 \quad (\text{`L4627`}),$$
   则所有 `affineDot` 乘加累加器、分母和 $\sum \hat{w}_r$ 及加权值分子和 $\sum \hat{w}_r \hat{v}_{r,d}$ 的绝对值均严格 $\le 2^{\mathrm{attnAccBits20}}$，零定宽回绕溢出。

---

## 三、闭式逐点局部与多头输出误差闭合（零“假设残差足够小”前提）

定理 `compiledAttentionPointwiseErrorBound20`（`L5083`）从 $Q/K/V$ 量化偏差 $(\delta_Q, \delta_K, \delta_V)$、盒幅值 $(B_Q, B_K, B_V)$、PWL 步长 $d_{\exp}$、采样误差 $\eta_{\exp}$、尾截断 $\varepsilon_{\mathrm{tail}}(-R_{\exp})$、指数核斜率 $L_{\exp}$ 及输出层 $W_O$ 的 $\ell_1$ 范数 $L_{1, W_O}$ 与权重量化误差 $\delta_{W_O}$，纯构造性递推导出闭式整数误差上界：
1. **缩放点积得分误差**（`closedFormScoreError20` `L4857`）：
   $$\delta_{\mathrm{score}} := \left\lceil \frac{D_h (B_Q \delta_K + \delta_Q B_K)}{S_{\mathrm{score}}} \right\rceil;$$
2. **行最大值平移复合指数权重误差**（`closedFormWeightError20` `L4863`）：
   $$\delta_w := \varepsilon_{\mathrm{pwl}}(d_{\exp}, L_{\exp}, \eta_{\exp}, \varepsilon_{\mathrm{tail}}) + 2 L_{\exp} \delta_{\mathrm{score}};$$
3. **单头凸包保界与归一化商误差**（`closedFormHeadRowError20` `L4871`，由 `Interval.ratio` 在正分母下界 $\hat{Z}, Z \ge S_{\mathrm{scale}}$ 与上界 $\hat{Z}, Z \le m S_{\mathrm{scale}}$ 上消去一切运行态变量）：
   $$|\hat{y}_{\mathrm{head}, d}| \le B_V, \quad |y_{\mathrm{head}, d}| \le B_V, \quad |\hat{y}_{\mathrm{head}, d} - y_{\mathrm{head}, d}| \le \delta_{\mathrm{head}} := \left\lceil \frac{m \bigl(S_{\mathrm{scale}}(1 + \delta_V) + 2 B_V \delta_w\bigr)}{S_{\mathrm{scale}}} \right\rceil;$$
4. **多头拼接经 $W_O$ 投影后的输出坐标闭式误差**（`closedFormMultiHeadOutError20` `L4880`）：
   $$|\hat{y}_{\mathrm{out}, c} - y_{\mathrm{out}, c}| \le \left\lceil \frac{L_{1, W_O} \cdot \delta_{\mathrm{head}} + (H \cdot D_h) B_V \delta_{W_O}}{S_{\mathrm{out}}} \right\rceil.$$

---

## 四、长序列窗口+法定地标线性编译 vs 一般任意位置尖峰检索下界反例

### 4.1 正向构造：`compileWindowLandmarkAttentionToDAG20` 线性降阶与远尾截断误差界
定义因果局部条款窗口（半径 $w_{\mathrm{win}}$）加全局法定抬头/主体地标集 $\mathcal{L}$（$r_{\mathrm{land}} = |\mathcal{L}|$）的结构化掩码 `windowLandmarkMask20`（`L5417`）：
$$j \in \mathcal{M}_{\mathrm{wl}}(i) \iff (j \le i) \land \bigl((i \le j + w_{\mathrm{win}}) \lor (j \in \mathcal{L})\bigr).$$

- **平方到线性活跃对严格降阶定理 `causalVsWindowLandmarkActivePairs20`（`L5783`）**：
  1. 全因果掩码 `causalMask20`（`L5412`）活跃对满足精确二次恒等式 $2 P_{\mathrm{causal}}(S) = S(S+1) = \Theta(S^2)$；
  2. 对每个 $i < S$，自注意项 $i \in \mathcal{M}_{\mathrm{wl}}(i)$ 恒成立，故 $1 \le |\mathcal{M}_{\mathrm{wl}}(i)| \le (w_{\mathrm{win}} + 1) + r_{\mathrm{land}}$ **无条件非空**，总活跃对 $P_{\mathrm{wl}}(S) \le S(w_{\mathrm{win}} + 1 + r_{\mathrm{land}}) = O(S(w_{\mathrm{win}} + r_{\mathrm{land}}))$；
  3. 只要 $S > 0$ 且 $2(w_{\mathrm{win}} + 1 + r_{\mathrm{land}}) < S + 1$，即严格成立 $P_{\mathrm{wl}}(S) < P_{\mathrm{causal}}(S)$。
- **线性规模良构编译与远距截断误差闭合定理 `compileWindowLandmarkAttentionToDAG20_linear_scale_and_truncation_bound`（`L5857`）**：
  1. 无需任何外部掩码非空前提，`compileWindowLandmarkAttentionToDAG20`（`L5438`）产出的 `dagWL` 恒满足 `WellFormedDAG19 (S * D) dagWL = true`、`IsTopologicalDAG19 dagWL = true`，结点总数受线性上界 $2SD + H\bigl(7 S D_h + 2 S k_{\mathrm{wl}} D_h + 6 S k_{\mathrm{wl}}\bigr)$（$k_{\mathrm{wl}} = w_{\mathrm{win}} + 1 + r_{\mathrm{land}}$）控制，且当 $2 k_{\mathrm{wl}} < S + 1$ 时 $|V_{\mathrm{wl}}| < |V_{\mathrm{causal}}|$；
  2. 当被裁去的非地标远距位置集 $\mathcal{M}_{\mathrm{far}}(i) = \mathcal{M}_{\mathrm{causal}}(i) \setminus \mathcal{M}_{\mathrm{wl}}(i)$ 每项未归一化注意力质量 $\le \eta_{\mathrm{far}}$（总远尾质量 $z_{\mathrm{far}} \le m_{\mathrm{far}} \eta_{\mathrm{far}}$、分子 $|n_{\mathrm{far}}| \le z_{\mathrm{far}} B_V$）时，清分母交叉偏差 $\le 2 z_{\mathrm{wl}} (m_{\mathrm{far}} \eta_{\mathrm{far}}) B_V$，舍入商偏差满足：
     $$\left|\mathrm{nearest}(z_{\mathrm{wl}} + z_{\mathrm{far}}, n_{\mathrm{wl}} + n_{\mathrm{far}}) - \mathrm{nearest}(z_{\mathrm{wl}}, n_{\mathrm{wl}})\right| \le \left\lceil \frac{\lfloor (z_{\mathrm{wl}} + z_{\mathrm{far}})/2 \rfloor + z_{\mathrm{far}} B_V + \lfloor z_{\mathrm{wl}}/2 \rfloor + |\mathrm{nearest}(z_{\mathrm{wl}}, n_{\mathrm{wl}})| z_{\mathrm{far}}}{S_{\mathrm{scale}}} \right\rceil;$$
     特别地，当非地标远距得分落入 PWL 零尾截断区（$\eta_{\mathrm{far}} = 0$）时，裁剪前后舍入整数输出**零误差完全相等**。

### 4.2 反向不可能定理：一般无结构任意位置高对比尖峰检索下界（`longSequenceArbitraryNeedleLowerBound20` `L6278`）
对无先验位置约束的 $S$ 词高对比尖峰检索（载荷幅值 $B_V \ge 1$，目标尖峰位置得分为 $\Delta_{\mathrm{spike}} > 0$、背景得分为 $0$，$\widehat{\exp}(0) = S_{\mathrm{scale}} \ge 1,\ \widehat{\exp}(-\Delta_{\mathrm{spike}}) = 0$），完整平移 Softmax 注意力 `evalShiftedSoftmaxRowCoord20` 在任意位置 $p < S$ 与任意二值载荷配置 $\sigma \in \{0, \dots, 2^S - 1\}$ 上均精确恢复真实载荷 $\pm B_V$。反之，定理 `longSequenceArbitraryNeedleLowerBound20`（`L6278`）同时机证三类亚线性/欠容量受控图的必然失败与二值法律决策翻转（$\mathrm{decide}(0 < y_{\mathrm{cand}}) \neq \mathrm{decide}(0 < y_{\mathrm{true}})$）：
1. **固定亚线性槽位预算（$|\mathrm{keptSlots}| < S$）**：对任意只读取固定槽位子集 `keptSlots` 的静态稀疏图/算子 `fixedSlotEval`，必存在显式遗漏位置 $p^\star \notin \mathrm{keptSlots}$ 及正负载荷实例，使其产生 $\ge B_V \ge \lfloor B_V / 2 \rfloor$ 的输出误差并翻转决策；
2. **欠对数位置状态容量（$2^{k_{\mathrm{pos}} b_{\mathrm{pos}}} < S$，即位容量 $< \lceil \log_2 S \rceil$）**：对任意经 `CutRepresentation19`（维度 $k_{\mathrm{pos}}$、位宽 $b_{\mathrm{pos}}$）压缩前缀的编码—查询解码器 `(encPos, decPos)`，由有符号割集基数界必发生不同尖峰位置碰撞 $p_1 \neq p_2$，在查询 $q = p_1$ 上产生 $\ge B_V \ge \lfloor B_V / 2 \rfloor$ 的输出误差并翻转决策；
3. **欠线性二值载荷状态容量（$k_{\mathrm{pay}} b_{\mathrm{pay}} < S$，$2^S$ 愚弄集）**：对任意编码 $2^S$ 种二值条款载荷序列的 $k_{\mathrm{pay}} b_{\mathrm{pay}}$ 位 `CutRepresentation19` 编码—查询解码器 `(encPay, decPay)`，必存在两个在某位置 $q^\star < S$ 载荷相反的合法输入碰撞，产生 $\ge B_V \ge \lfloor B_V / 2 \rfloor$ 的输出误差并翻转决策。

---

## 五、非空具体编译与受检执行见证（`concreteCompiledMultiHeadAttentionWitness20` `L6562`）

第 5 节构造具体 $S = 2, D = 2, H = 1, D_h = 2$ 的因果多头注意力实例 `miniLegalAttnConfig20`（`L6531`，含非平凡 2D RoPE 旋转表 `miniLegalRoPETable20` `L6527`、区间 $[-4, 0]$ 上的有理衰减采样 `miniLegalExpSample20` `L6549` 与统一认证盒 `AttnBoxes20.uniform 64`）。定理 `concreteCompiledMultiHeadAttentionWitness20`（`L6562`）机证该实例编译出精确 $62$ 结点的 `miniLegalAttnDAG20`（`L6552`），同时通过 `ValidMultiHeadAttnConfig20 = true`、`WellFormedDAG19 4 = true`、`IsTopologicalDAG19 = true`、`checkDAGBoxesAndParamsBounded19 7 = true`、`AllNodesInDomainBox19 = true`，并在严格零默认数组求值器 `evalMultiArrayChecked19` 上成功返回与函数式参考语义完全一致的输出向量。

---

## 六、`AttentionDAG20.lean` 公开声明与源码行号精确对照表

| 章节 | Lean 公开声明名称 | 类别 | 源码行号 | 数学职责摘要 |
| :--- | :--- | :--- | :--- | :--- |
| §0 | `maxInt20` | `def` | `L9` | 整数二元最大值辅助函数 |
| §1 | `listMaxAux20` / `listMaxNonEmpty20` | `def` | `L223`, `L228` | 与 3 结点 ReLU 最大值电路同构的非空列表最大值 |
| §1 | `reluMaxStep20_eq` | `theorem` | `L232` | 恒等式 $\mathrm{cur} + \mathrm{ReLU}(s - \mathrm{cur}) = \max(\mathrm{cur}, s)$ |
| §1 | `listMaxNonEmpty20_ge_all` | `theorem` | `L263` | 可见行最大值上界性质 $\forall s \in \mathrm{vis},\ s \le s^\star$ |
| §1 | `listMaxNonEmpty20_mem` | `theorem` | `L292` | 非空可见列表最大值可达性 $s^\star \in \mathrm{vis}$ |
| §1 | `listMaxNonEmpty20_lipschitz` | `theorem` | `L321` | 行最大值算子 $\ell_\infty$ 1-Lipschitz 扰动界 |
| §1 | `shiftedSoftmaxDenominatorStrictlyPositive20` | `theorem` | `L376` | **核心不变量**：平移指数和分母 $\hat{Z}_i \ge S_{\mathrm{scale}} \ge 1$ 与 `layerNorm` 精确除数吻合 |
| §1 | `expLeftEndpoint20` / `compileExpKnots20` / `compileExpBias20` / `evalExpPWL20` | `def` | `L435`, `L440`, `L446`, `L452` | $[-R_{\exp}, 0]$ 构造性折线指数左端点、折点表、偏置与求值器 |
| §1 | `concreteDecayingExpSample20` / `concreteDecayingExpSample20_spec` | `def` / `theorem` | `L459`, `L468` | 自包含整数衰减指数格点采样器及其零点峰值、尾零点与 $[0, S_{\mathrm{scale}}]$ 值域证明 |
| §1 | `constructiveExpPWL20_range_and_zero_exact` | `theorem` | `L634` | 构造性 PWL 指数折点数、零点精确性、左尾平坦钳位、凸包值域及分母双边包络 |
| §1 | `closedFormExpPWLError20` / `constructiveExpPWL20_global_nonpos_error_bound` | `def` / `theorem` | `L768`, `L775` | 全非正域 $(-\infty, 0]$ 步长 + 采样量化 + 远尾截断统一闭式误差界 |
| §1 | `HeadWeights20` / `MultiHeadAttnConfig20` / `AttnBoxes20` / `AttnBoxes20.uniform` | `structure` / `def` | `L849`, `L862`, `L881`, `L897` | 白盒多头注意力参数结构与认证域盒包络 |
| §1 | `visibleKeyIndices20` / `evalLinearRows20` / `evalLinearRows20_length` | `def` / `theorem` | `L913`, `L917`, `L926` | 可见键索引过滤、线性投影求值与维度保持 |
| §1 | `applyRoPEVec20` / `applyRoPEVec20_length` | `def` / `theorem` | `L940`, `L948` | 2D RoPE 向量旋转算子与长度保持 |
| §1 | `evalScaledScore20` / `weightedCoordSum20` | `def` | `L958`, `L962` | 缩放点积得分与加权值坐标求和 |
| §1 | `evalShiftedSoftmaxRowCoord20` / `evalShiftedSoftmaxRowVec20` / `evalShiftedSoftmaxRowVec20_length` | `def` / `theorem` | `L969`, `L978`, `L983` | 单行平移 Softmax 归一化值聚合参考语义与维度定理 |
| §1 | `evalSingleHeadRef20` / `concatHeadsAtToken20` / `evalMultiHeadAttentionRef20` / `evalMultiHeadAttentionCompiledRef20` | `def` | `L990`, `L1015`, `L1021`, `L1029` | 单头与完整多头缩放点积掩码注意力参考语义 |
| §2 | `sliceToken20` / `unflattenTokens20` / `flattenVecs20` | `def` | `L1036`, `L1040`, `L1044` | 扁平槽带与词向量序列双向切片/展平变换 |
| §2 | `validMatrixAndBias20` / `validHeadWeights20` / `ValidMultiHeadAttnConfig20` | `def` | `L1049`, `L1054`, `L1062` | 可计算矩阵形状、正除数与非空可见掩码结构守卫 |
| §2 | `compileLinearRowsNodes20` / `compileRoPEVecNodes20` / `compilePairwiseMulNodes20` | `def` | `L1075`, `L1088`, `L1113` | 线性层、2D RoPE 与逐坐标动态乘法微块编译器 |
| §2 | `compileScaledScoreBlock20` / `compileVisibleScoresNodes20` | `def` | `L1126`, `L1143` | 动态 $Q \cdot K^\top$ 缩放点积得分微块编译器 |
| §2 | `compileRowMaxAuxNodes20` / `compileRowMaxNodes20` | `def` | `L1156`, `L1186` | 3 结点 ReLU 折叠精确行最大值微块编译器 |
| §2 | `compileWeightedCoordQuotient20` / `compileAllCoordsQuotient20` / `compileShiftedSoftmaxRowNodes20` | `def` | `L1194`, `L1218`, `L1234` | 平移 PWL 指数、正分母与受检 `layerNorm` 商微块编译器 |
| §2 | `compileHeadTokenQKV20` / `compileHeadAllTokensQKV20` / `compileHeadAllQueryRows20` / `compileSingleHeadNodes20` / `compileAllHeadsNodes20` | `def` | `L1273`, `L1292`, `L1303`, `L1329`, `L1341` | 单头与多头全序列 `Q/K/V + RoPE + Attention` 子图编译器 |
| §2 | `concatHeadSlotsAtToken20` / `compileOutputProjAllTokens20` | `def` | `L1354`, `L1358` | 多头槽位拼接与输出投影 $W_O$ 子图编译器 |
| §2 | `compileMultiHeadAttentionSubgraph20` / `attnTokenOutSlotIds20` | `def` | `L1374`, `L1387` | **可重定位注意力子图编译器**与单步词输出索引提取器 |
| §2 | `compileMultiHeadAttentionToDAG20` / `compiledAttentionOutNodeIds20` | `def` | `L1394`, `L1402` | **多头平移 Softmax 注意力到 `MultiDAG19` 独立可执行编译器** |
| §2 | `rowAttnNodeCount20` / `sumQueryRowAttnNodes20` | `def` | `L2811`, `L3460` | 单行与全序列注意力交互子图精确结点数公式 |
| §2 | `compileMultiHeadAttentionSubgraph20_wellFormed_and_seam` | `theorem` | `L4227` | **可重定位拼接定理**：`wellFormedDAGFrom19 = true`、输出索引越界保护与语义等价 |
| §2 | `compileMultiHeadAttentionToDAG20_wellFormed_and_semantics` | `theorem` | `L4442` | **独立编译健全性定理**：`WellFormedDAG19`、`IsTopologicalDAG19` 与 `evalMultiArrayChecked19` 等价 |
| §2 | `dagEdgeCount20` / `dagEdgeCount20_append` / `dagLutKnotCount20` / `dagLutKnotCount20_append` / `dagArrayExecCost19_lutBytes_eq20` | `def` / `theorem` | `L4553`, `L4558`, `L4568`, `L4575`, `L4584` | 有向边数、总折点数可加性及 `dagArrayExecCost19` 精确 LUT 字节恒等式 |
| §2 | `totalVisiblePairs20` / `attnAccBits20` / `compileMultiHeadAttentionToDAG20_exact_complexity_and_accBits` | `def` / `theorem` | `L4620`, `L4627`, `L4685` | **精确复杂度与防溢出位宽定理**：闭式结点数、LUT 字节账本与 `attnAccBits20` 累加器包络 |
| §3 | `closedFormScoreError20` / `closedFormWeightError20` / `closedFormHeadRowError20` / `closedFormMultiHeadOutError20` | `def` | `L4857`, `L4863`, `L4871`, `L4880` | 得分、指数权重、单头商与多头输出投影闭式误差上界函数 |
| §3 | `MatrixClose20` / `compiledAttentionPointwiseErrorBound20` | `inductive` / `theorem` | `L4940`, `L5083` | **局部与多头逐点误差闭合定理**（凸包保界 $[-B_V, B_V]$ + 闭式误差合成，零小残差预设） |
| §4 | `causalMask20` / `windowLandmarkMask20` / `withWindowLandmarkMask20` / `withCausalMask20` | `def` | `L5412`, `L5417`, `L5421`, `L5426` | 全因果掩码与局部条款窗口 + 法定全局地标结构化掩码 |
| §4 | `compileWindowLandmarkAttentionSubgraph20` / `compileWindowLandmarkAttentionToDAG20` | `def` | `L5430`, `L5438` | **结构化窗口+地标线性注意力可执行编译器** |
| §4 | `causalVsWindowLandmarkActivePairs20` | `theorem` | `L5783` | $2 P_{\mathrm{causal}} = S(S+1)$ 二次增长 vs $P_{\mathrm{wl}} \le S(w_{\mathrm{win}}+1+r_{\mathrm{land}})$ 线性降阶与严格缩减定理 |
| §4 | `ValidAttnWeightsAndScales20` / `compileWindowLandmarkAttentionToDAG20_linear_scale_and_truncation_bound` | `def` / `theorem` | `L5840`, `L5857` | **窗口+地标线性编译与远尾截断误差定理**（无条件良构 + 线性结点上界 + 远尾截断界 + 零尾精确相等） |
| §4 | `testBitNat20` / `needleSpikeScores20` / `needleSignedSingleValues20` / `needlePosVsBackgroundValues20` / `needleBinaryPayloadValues20` / `needleSlotObs20` | `def` | `L6071`, `L6077`, `L6081`, `L6086`, `L6090`, `L6094` | 长序列任意位置高对比尖峰检索（Needle）得分、载荷族与固定槽观测投影 |
| §4 | `longSequenceArbitraryNeedleLowerBound20` | `theorem` | `L6278` | **尖峰检索下界与决策翻转反例定理**：覆盖固定槽预算 $w < S$、位置位容量 $2^{kb} < S$ 与二值载荷愚弄集 $kb < S$ |
| §5 | `miniLegalAttnHeadWeights20` / `miniLegalRoPETable20` / `miniLegalAttnConfig20` / `miniLegalExpSample20` / `miniLegalAttnDAG20` | `def` | `L6519`, `L6527`, `L6531`, `L6549`, `L6552` | 具体 2 词 2 维带 2D RoPE 与 PWL 指数的因果注意力编译实例（$62$ 结点） |
| §5 | `concreteCompiledMultiHeadAttentionWitness20` | `theorem` | `L6562` | 具体实例良构性、盒参数有界性及 `evalMultiArrayChecked19` 受检执行非空见证定理 |
