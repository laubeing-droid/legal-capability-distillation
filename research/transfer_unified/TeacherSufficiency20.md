# `TeacherSufficiency20`：开放白盒文本 Transformer 限定法律输出子空间精确切片、低秩分解可算残差证书与黑盒/满秩不可压缩反例理论

## 0. 问题设定、白盒开放算子前提与诚实边界声明

在面向明确法律任务规范（`TrueTaskSpec19`）的受控算法编译中，源模型并非不可观测的任意黑盒预言机，而是参数显式可读的**开放授权白盒文本 Transformer**。设词表规模为 $V \in \mathbb{N}$、最大上下文长度为 $S_{\max} \in \mathbb{N}$、隐藏层维数为 $D \in \mathbb{N}$、堆叠层数为 $L \in \mathbb{N}$，全模型白盒参数由结构体 `TransformerLayerWeights20`（`L36`）与 `OpenTextTransformerSpec20`（`L60`）完整刻画：
- **词嵌入表与层内参数**：词嵌入矩阵 $E \in \mathbb{Z}^{V \times D}$（`tokenEmbedTable`）、$L$ 层注意力/归一化/前馈网络整数权重 `layers : List TransformerLayerWeights20` 及终态层归一化参数 $(\gamma_{\mathrm{final}}, \beta_{\mathrm{final}}, \varepsilon_{\mathrm{floor}})$；
- **全词表仿射读出头**：输出投影矩阵 $W_{\mathrm{out}} \in \mathbb{Z}^{V \times D}$、偏置向量 $b_{\mathrm{out}} \in \mathbb{Z}^V$ 与定点舍入正除数 $s_{\mathrm{out}} = \mathrm{scaleDivOut} \in \mathbb{N}_{>0}$；
- **结构良构性谓词 `WellFormedOpenTransformer20`（`L76`）**：可判定地核验 $s_{\mathrm{out}} > 0$、$|E| = V$、$\forall e \in E,\ |e| = D$、`layers.length = L`、$|W_{\mathrm{out}}| = V$、$\forall w \in W_{\mathrm{out}},\ |w| = D$ 且 $|b_{\mathrm{out}}| = V$。

给定终态隐藏向量 $h \in \mathbb{Z}^D$，白盒教师在词表下标 $t \in \{0, \dots, V-1\}$ 处的整数读出对数分（`evalAffineReadoutRow20` `L86`、`evalFullTeacherLogitAt20` `L98`）与 `Spine19.evalMultiOp19 (.affineDot scaleDiv bias row)` 算子语义严格一致：
$$z_{\mathrm{full}}(h)_t := \mathrm{nearest}\!\left(\mathrm{effScale}_{19}(s_{\mathrm{out}}),\; b_{\mathrm{out}, t} + \langle W_{\mathrm{out}, t,:},\, h \rangle\right), \qquad t \in \{0, \dots, V - 1\}.$$

**范围与诚实边界声明**：
1. 本模块严禁追求“任意无约束模型的通用无损压缩”或“从权重逆向复原训练语料”；所有降维与残差证书均严格限定于明确给定的有限法律有效动作子空间 $U_{\mathrm{law}} \subset \{0, \dots, V-1\}$（$|U_{\mathrm{law}}| = u_{\mathrm{act}} < V$）与认证输入盒 $[-M, M]^n$。
2. 第 1 节（精确输出子空间切片）与第 2 节（低秩分解确定性 $\ell_\infty \to \ell_\infty$ 算子范数残差检验器）均为白盒权重上的可执行有限算法，残差上界由算法直接算出，不依赖外部未证小残差假设；第 3 节与第 4 节分别给出多项式/亚指数黑盒查询不可辨识硬反例与任意秩 $r < m$ 下满秩正交/对角任务矩阵不可低秩压缩硬反例，划定白盒提取的精确适用边界。
3. 第 5 节的迷你白盒见证 `syntheticMiniWhiteBoxSpec20`（`L1766`）纯属数学定义非空性与编译管道自洽性的定金合成见证，不代表真实大模型权重下载、训练实验或实机墙钟测量。
4. 本模块仅导入 `Closure19`（运行于裸 Lean 4.30.0 `Init` 内核），零外部数学库依赖、零未证公理或占位符；本地静态预检与证明体逐行审计已通过，形式化内核机证状态以远端 `lean-4.30.0-linux` CI 实测日志为准（远端 CI 完结前记为候选源码/CI待验）。

---

## 1. 可执行算法 1：限定法律输出子空间 $O(u_{\mathrm{act}} D)$ 精确切片与 `MultiDAG19` 编译

### 1.1 算法定义、无条件零结构残差与乘加/访存消除守恒

在限定法律裁决、合规分流或受控工具调用槽位选择任务中，合法动作词元列表 $U_{\mathrm{law}} = [t_0, t_1, \dots, t_{u_{\mathrm{act}}-1}]$ 满足可判定合法性条件 `ValidLegalTokenSlice20`（`L107`）：
$$u_{\mathrm{act}} := |U_{\mathrm{law}}| < V \quad \land \quad \forall t \in U_{\mathrm{law}},\ t < V.$$

**算法 1（白盒法律读出子空间精确提取器 `extractLegalReadoutSlice20` `L129`，输出载体 `LegalReadoutSlice20` `L113`）**  
输入白盒规范 $\mathrm{spec}$ 与有效法律词元表 $U_{\mathrm{law}}$，仅按索引顺序读取 $U_{\mathrm{law}}$ 对应的 $u_{\mathrm{act}}$ 行权重与偏置：
$$W_{U_{\mathrm{law}}} := \bigl[W_{\mathrm{out}, t_0, :},\; \dots,\; W_{\mathrm{out}, t_{u_{\mathrm{act}}-1}, :}\bigr] \in \mathbb{Z}^{u_{\mathrm{act}} \times D}, \qquad b_{U_{\mathrm{law}}} := \bigl[b_{\mathrm{out}, t_0},\; \dots,\; b_{\mathrm{out}, t_{u_{\mathrm{act}}-1}}\bigr] \in \mathbb{Z}^{u_{\mathrm{act}}}.$$
其第 $k$ 个合法槽位读出函数 `evalSlicedLegalLogitAt20`（`L144`）定义为：
$$z_{\mathrm{slice}}(h)_k := \mathrm{nearest}\!\left(\mathrm{effScale}_{19}(s_{\mathrm{out}}),\; b_{U_{\mathrm{law}}, k} + \langle W_{U_{\mathrm{law}}, k, :},\, h \rangle\right).$$

**定理 1.1（法律输出子空间无条件零结构残差与算术/访存消除定理，`extractLegalReadoutSlice20_zeroResidualAndSavings` `L182`）**  
若 `ValidLegalTokenSlice20 spec.vocabSize uLaw = true`，令 $\mathrm{slice} := \mathrm{extractLegalReadoutSlice20}(\mathrm{spec}, U_{\mathrm{law}})$，则对任意隐藏状态 $h \in \mathbb{Z}^D$：
1. **（无条件零结构残差，由构造直接导出而非外部假设）** 对任意槽位 $(k, t)$ 满足 `uLaw[k]? = some t`，有逐点恒等与绝对残差恒零：
   $$z_{\mathrm{slice}}(h)_k = z_{\mathrm{full}}(h)_t, \qquad \bigl|z_{\mathrm{slice}}(h)_k - z_{\mathrm{full}}(h)_t\bigr| = 0.$$
2. **（离线提取复杂度与在线资源精确守恒）** 离线提取读取权重字数恰为 $u_{\mathrm{act}} D$；在线活跃乘加数 $u_{\mathrm{act}} D$ 与被消除乘加数 $(V - u_{\mathrm{act}}) D$ 满足精确守恒：
   $$u_{\mathrm{act}} D + (V - u_{\mathrm{act}}) D = V D;$$
   且只要 $D > 0$，由 $u_{\mathrm{act}} < V$ 严格导出被消除的在线乘加数与权重读取字数均严格为正：
   $$(V - u_{\mathrm{act}}) D > 0.$$

*证明*：由列表映射索引引理 `(xs.map f)[k]? = (xs[k]?).map f`（源码内由 `getElem?_map_local20` `L150` 递归证明），当 `uLaw[k]? = some t` 时，`slice.slicedWeights[k]? = some (fullReadoutRowWeights20 spec t)` 且 `slice.slicedBiases[k]? = some (fullReadoutRowBias20 spec t)`。代入 `evalSlicedLegalLogitAt20` 与 `evalFullTeacherLogitAt20` 定义即得两式在语法归约下全同，故差值为 $0$。又因 $u_{\mathrm{act}} < V$，自然数减法满足 $u_{\mathrm{act}} + (V - u_{\mathrm{act}}) = V$，右乘 $D$ 得守恒等式；当 $D > 0$ 时由 $V - u_{\mathrm{act}} > 0$ 及 `Spine19.scale_mul_pos` 得 $(V - u_{\mathrm{act}}) D > 0$。 $\square$

**定理 1.2（限定法律动作菜单上的贪心 `argmax` 充要等价定理，`extractLegalReadoutSlice20_preservesLegalArgmax` `L224`）**  
设候选法律动作槽位菜单 $\mathrm{menu} \subseteq \{0, \dots, u_{\mathrm{act}}-1\}$，且 $\mathrm{winIdx} \in \mathrm{menu}$。则在 $u_{\mathrm{act}}$ 维切片算子上 $\mathrm{winIdx}$ 取得贪心最大分，**当且仅当（`↔`）** 对应词元 $t_{\mathrm{win}} = U_{\mathrm{law}}[\mathrm{winIdx}]$ 在原始 $V$ 维白盒教师全词表对数分中支配菜单内全部候选词元：
$$\bigl(\forall k \in \mathrm{menu},\; z_{\mathrm{slice}}(h)_k \le z_{\mathrm{slice}}(h)_{\mathrm{winIdx}}\bigr) \iff \bigl(\forall k \in \mathrm{menu},\; z_{\mathrm{full}}(h)_{U_{\mathrm{law}}[k]} \le z_{\mathrm{full}}(h)_{U_{\mathrm{law}}[\mathrm{winIdx}]}\bigr).$$

*证明*：对任意 $k \in \mathrm{menu}$，由 $k < u_{\mathrm{act}}$ 得存在 $t_k$ 使 `uLaw[k]? = some t_k`（`getElem?_some_of_lt_local20` `L167`）。应用定理 1.1 的逐点等式将不等式两端在 $z_{\mathrm{slice}}(h)_k$ 与 $z_{\mathrm{full}}(h)_{t_k}$ 之间双向改写即证。 $\square$

---

### 1.2 向可组合受控有向无环图（`MultiDAG19`）的节点发射与良构健全性

为将切片后的法律读出头直接嫁接于上游 Transformer 主干受控图末端，`mkSlicedReadoutNode20`（`L276`）、`compileReadoutRowsAux20`（`L286`）与 `compileSlicedReadoutToDAG20`（`L298`）将每行 $(W_{U_{\mathrm{law}}, k, :}, b_{U_{\mathrm{law}}, k})$ 发射为父节点索引为 $\mathrm{inParents}$（长度 $D$，均严格小于基址 $\mathrm{baseIdx}$）、算子为 `.affineDot scaleDivOut b row` 的 `MultiNode19` 节点序列 $\mathrm{headNodes}$。

**定理 1.3（切片读出头 `MultiDAG19` 局部拓扑良构与算子求值健全性，`compileSlicedReadoutToDAG20_wellFormed_and_sound` `L373`）**  
若 `WellFormedOpenTransformer20 spec = true`、`ValidLegalTokenSlice20 spec.vocabSize uLaw = true`，且上游隐藏层接口满足 $|\mathrm{inParents}| = D$、$|\mathrm{inBoxes}| = D$ 及 $\forall p \in \mathrm{inParents},\ p < \mathrm{baseIdx}$，则编译产物 $\mathrm{headNodes}$ 满足：
1. 节点总数精确等于有效法律动作数：`headNodes.length = uLaw.length`；
2. 可组合拓扑与元数良构性：`wellFormedDAGFrom19 numInputs baseIdx headNodes = true`；
3. 逐槽位算子求值一致性：对任意 `uLaw[k]? = some tok`，第 $k$ 个受控图节点满足 `node.parents = inParents` 且
   $$\mathrm{evalMultiOp19}(\mathrm{inputs},\; \mathrm{node.op},\; h) = z_{\mathrm{full}}(h)_{\mathrm{tok}}.$$

*证明*：由 `WellFormedOpenTransformer20` 提取 $s_{\mathrm{out}} > 0$ 与 $W_{\mathrm{out}}$ 每行长度均为 $D$；对任意 $t \in U_{\mathrm{law}}$，由 $t < V = |W_{\mathrm{out}}|$ 知提取行 `fullReadoutRowWeights20 spec t` 长度恰为 $D = |\mathrm{inParents}| = |\mathrm{inBoxes}|$。沿列表归纳（`compileReadoutRowsAux20_wellFormed` `L314`）：当前节点所有父索引 $< \mathrm{baseIdx}$，故 `WellFormedNode19 numInputs baseIdx node = true`，且在步进至 $\mathrm{baseIdx}+1$ 时父索引上界单调保持，得 `wellFormedDAGFrom19 = true`。第 $k$ 个节点的算子语义展开后与 `evalFullTeacherLogitAt20` 定义恒等。 $\square$

---

## 2. 可执行算法 2：低秩分解 $O(m n r)$ 确定性算子范数残差证书编译器与充要紧界

在提取任务子空间或审视层内稠密投影矩阵 $W \in \mathbb{Z}^{m \times n}$（类型载体 `MatInt20 m n` `L425`）时，若采用秩-$r$ 整数因子对 $(A \in \mathbb{Z}^{m \times r},\; B \in \mathbb{Z}^{r \times n})$ 进行两阶段低秩执行 $x \mapsto A(Bx)$，决不能直接假设“低秩近似误差 $\varepsilon_{\mathrm{unreal}}$ 足够小”。在白盒权重已知且上游特征落入认证有界盒 $\mathcal{B}_M^n := [-M, M]^n \cap \mathbb{Z}^n$ 时，最坏情况残差可以由有限算法在 $O(m n r)$ 步内**精确算出**。

### 2.1 两阶段结合律、$\ell_\infty \to \ell_\infty$ 算子范数证书与健全性

记矩阵-向量积 `matVecMul20`（`L626`）为 $(Wx)_i = \sum_{j=0}^{n-1} W_{i,j} x_j$，矩阵乘法 `matMul20`（`L630`）为 $(AB)_{i,j} = \sum_{q=0}^{r-1} A_{i,q} B_{q,j}$（基于有限和 `finSumInt20` `L432` 与有限最大值 `finMaxInt20` `L437`）。

**引理 2.1（整数低秩两阶段执行结合律，`matMul20_assoc_vec` `L634`）**  
对任意 $A \in \mathbb{Z}^{m \times r}$、$B \in \mathbb{Z}^{r \times n}$、$x \in \mathbb{Z}^n$ 及输出坐标 $i \in \mathrm{Fin}\,m$，恒有：
$$\bigl((AB)x\bigr)_i = \bigl(A(Bx)\bigr)_i.$$

**算法 2（可执行 $O(m n r)$ 低秩残差证书编译器 `certifyLowRankFactorization20` `L685`，输出结构体 `LowRankFactorCert20` `L667`）**  
给定白盒整数矩阵 $W \in \mathbb{Z}^{m \times n}$、候选因子 $(A \in \mathbb{Z}^{m \times r}, B \in \mathbb{Z}^{r \times n})$ 与盒半径 $M \in \mathbb{N}$：
1. 对每行 $i \in \mathrm{Fin}\,m$，计算精确 $\ell_1$ 行残差范数（`rowResidualL1_20` `L652`）：
   $$\rho_i(W, A, B) := \sum_{j=0}^{n-1} \bigl|W_{i,j} - (AB)_{i,j}\bigr| = \sum_{j=0}^{n-1} \left|W_{i,j} - \sum_{q=0}^{r-1} A_{i,q} B_{q,j}\right|;$$
2. 取全行最大值 $\rho_{\max}(W, A, B) := \max_{i \in \mathrm{Fin}\,m} \rho_i(W, A, B)$，输出确定性盒残差上界：
   $$\Delta_{\mathrm{lr}}(W, A, B, M) := \rho_{\max}(W, A, B) \cdot M,$$
   并同时记录离线核验步数 `certifyOps := m * n * (r + 2)`、稠密在线乘加数 `denseMacs := m * n` 与分解后两阶段在线乘加数 `factoredMacs := r * (m + n)`。

**定理 2.2（白盒低秩残差证书健全性定理，`certifyLowRankFactorization20_sound` `L704`）**  
对任意输入向量 $x \in \mathbb{Z}^n$，若 $\forall j \in \mathrm{Fin}\,n,\ |x_j| \le M$，则 $\Delta_{\mathrm{lr}}(W, A, B, M) \ge 0$，且对所有输出维 $i \in \mathrm{Fin}\,m$：
$$\bigl|(Wx)_i - (A(Bx))_i\bigr| \le \Delta_{\mathrm{lr}}(W, A, B, M).$$

*证明*：由引理 2.1 将 $(A(Bx))_i$ 改写为 $((AB)x)_i$，利用有限和线性性与三角不等式：
$$\bigl|(Wx)_i - ((AB)x)_i\bigr| = \left|\sum_{j=0}^{n-1} \bigl(W_{i,j} - (AB)_{i,j}\bigr) x_j\right| \le \sum_{j=0}^{n-1} \bigl|W_{i,j} - (AB)_{i,j}\bigr| \cdot |x_j| \le \left(\sum_{j=0}^{n-1} \bigl|W_{i,j} - (AB)_{i,j}\bigr|\right) M = \rho_i(W, A, B) M \le \rho_{\max} M = \Delta_{\mathrm{lr}}. \quad \square$$

---

### 2.2 极值符号向量达界与盒上一致误差充要刻画（`↔`）

$\Delta_{\mathrm{lr}}(W, A, B, M)$ 绝非松弛虚高的保守上界，而是整数盒 $[-M, M]^n \cap \mathbb{Z}^n$ 上**精确可达的紧上确界**：

**定理 2.3（低秩残差证书极值精确达界与充要判定定理，`certifyLowRankFactorization20_exactBoxIff` `L781`）**  
当输出维非空（$1 \le m$）时，定义第 $i$ 行极值符号输入向量 `extremalBoxVector20`（`L740`）为：
$$x^{\mathrm{ext}}(i)_j := \begin{cases} +M, & \text{若 } W_{i,j} - (AB)_{i,j} \ge 0, \\ -M, & \text{若 } W_{i,j} - (AB)_{i,j} < 0. \end{cases}$$
则：
1. **（精确达界）** 存在极值行 $i_{\mathrm{ext}} \in \mathrm{Fin}\,m$ 与合法盒内输入 $x_{\mathrm{ext}} = x^{\mathrm{ext}}(i_{\mathrm{ext}}) \in [-M, M]^n \cap \mathbb{Z}^n$，使得误差取精确等号：
   $$\bigl|(W x_{\mathrm{ext}})_{i_{\mathrm{ext}}} - \bigl(A(B x_{\mathrm{ext}})\bigr)_{i_{\mathrm{ext}}}\bigr| = \Delta_{\mathrm{lr}}(W, A, B, M);$$
2. **（一致容差充要条件 `↔`）** 对任意误差容限 $\tau \in \mathbb{Z}$，两阶段低秩算子在 $[-M, M]^n \cap \mathbb{Z}^n$ 上一致满足误差 $\le \tau$，**当且仅当** 白盒证书值满足 $\Delta_{\mathrm{lr}}(W, A, B, M) \le \tau$：
   $$\Bigl(\forall x \in [-M, M]^n \cap \mathbb{Z}^n,\; \forall i \in \mathrm{Fin}\,m,\; \bigl|(Wx)_i - (A(Bx))_i\bigr| \le \tau\Bigr) \iff \Delta_{\mathrm{lr}}(W, A, B, M) \le \tau.$$

*证明*：对每一项 $j$，无论 $d_{i,j} := W_{i,j} - (AB)_{i,j} \ge 0$ 或 $< 0$，均有 $d_{i,j} \cdot x^{\mathrm{ext}}(i)_j = |d_{i,j}| \cdot M$。对 $j$ 求和得 $(W x^{\mathrm{ext}}(i))_i - ((AB) x^{\mathrm{ext}}(i))_i = \rho_i(W, A, B) M \ge 0$。因 $m \ge 1$，非负函数 $\rho_i$ 在有限集 $\mathrm{Fin}\,m$ 上必在某点 $i_{\mathrm{ext}}$ 取得最大值 $\rho_{\max}$（`finMaxInt20_attained` `L605`），代入即得精确达界等式。由此，“$\Rightarrow$”方向代入 $x_{\mathrm{ext}}, i_{\mathrm{ext}}$ 即得 $\Delta_{\mathrm{lr}} \le \tau$；“$\Leftarrow$”方向由定理 2.2 结合传递性即得。 $\square$

---

### 2.3 低秩资源削减条件与半裕度法律决策零翻转衔接

**定理 2.4（低秩乘加/参数字节严格缩减与半裕度决策稳定性定理，`certifyLowRankFactorization20_savingsAndMarginStability` `L828`）**  
设秩参数满足 $r(m + n) < m n$ 且每字字节数 $b_{\mathrm{word}} > 0$。若真实目标打分 $W x$ 在候选法律动作集 $\mathrm{menu} \subseteq \mathrm{Fin}\,m$ 上对可接受集 $\mathrm{acceptable} \subseteq \mathrm{menu}$ 具有裕度 $\Delta_{\mathrm{margin}}$，下游量化受控图输出 $\hat{\mu}$ 相对理想两阶段低秩输出 $A(Bx)$ 的逐层量化扰动受控于 $\sum_\ell S_\ell \delta_\ell = \mathrm{layerErrorBudget19}(\mathrm{sens}, \mathrm{deltas})$，且白盒证书满足严格半裕度安全条件：
$$2 \Bigl(\Delta_{\mathrm{lr}}(W, A, B, M) + \sum_\ell S_\ell \delta_\ell\Bigr) < \Delta_{\mathrm{margin}},$$
则：
1. 在线乘加数严格减少 `factoredMacs < denseMacs`，净省乘加数精确等于 $m n - r(m + n) > 0$；
2. 存储参数总字节数严格减少：$r(m + n) b_{\mathrm{word}} < m n \, b_{\mathrm{word}}$；
3. 对任意盒内输入 $x \in [-M, M]^n \cap \mathbb{Z}^n$，在量化低秩分数 $\hat{\mu}$ 上取贪心最大值的任意胜出动作 $\hat{u} \in \mathrm{menu}$ 必属于合法可接受集 $\mathrm{acceptable}$（**零法律裁决违规翻转**）。

*证明*：(1)–(2) 由 $r(m+n) + 1 \le m n$ 右乘 $b_{\mathrm{word}} > 0$ 直接导出。(3) 由定理 2.2 及绝对值对称性 `iabs_sub_comm` 知，对任意 $u \in \mathrm{menu}$，架构近似残差 $|(A(Bx))_u - (Wx)_u| \le \Delta_{\mathrm{lr}}(W, A, B, M)$。将该白盒计算值作为具体实证残差上界代入 `GroupB19.layerwiseErrorBudgetDecisionStability19`，在 $2(\Delta_{\mathrm{lr}} + \sum_\ell S_\ell \delta_\ell) < \Delta_{\mathrm{margin}}$ 下直接推出任何贪心极大动作必属 $\mathrm{acceptable}$。 $\square$

---

## 3. 硬反例 1：亚指数/多项式黑盒查询下的稀疏法条触发器不可辨识定理

本节严格证明：若放弃白盒权重读取，仅允许通过有界次黑盒输入—输出查询 $Q < V^S$（涵盖一切关于上下文长度 $S$ 与词表大小 $V$ 的多项式查询预算 $Q = \mathrm{poly}(S, V) < V^S$）观测教师行为，则任何黑盒提取/蒸馏编译器均无法辨识隐藏的法定例外触发短语。

### 3.1 $S$ 维词表超立方体双射与单层 ReLU-FFN 法条触发 Transformer 构造

利用构造性 $V$ 进制编码/解码双射 `unpackCube20`（`L910`）与 `packCube20`（`L919`），建立有限指标集 $\mathrm{Fin}(V^S)$ 与全部长度-$S$ 词元序列空间 $\mathrm{Fin}\,S \to \mathrm{Fin}\,V$ 之间的精确互逆映射。

对任意目标触发短语 $x_{\mathrm{trig}} : \mathrm{Fin}\,S \to \mathrm{Fin}\,V$、正裕度 $\Delta = \mathrm{margin} > 0$ 与门控权重 $w_{\mathrm{spike}} \in \mathbb{Z}$，定义显式单层 ReLU-FFN 文本 Transformer 前向模型 `evalWhiteBoxTriggerTransformer20`（`L1164`，配合位置匹配计数 `matchedTokenCount20` `L1104` 与二元贪心裁决器 `greedyBinaryDecision20` `L1170`）：
$$c(x; x_{\mathrm{trig}}) := \sum_{p=0}^{S-1} \mathbf{1}\bigl[x_p = x_{\mathrm{trig}, p}\bigr], \qquad h_{\mathrm{ffn}}(x) := \mathrm{ReLU}\!\bigl(c(x; x_{\mathrm{trig}}) - (S - 1)\bigr),$$
$$T_{w_{\mathrm{spike}}}(x) := \bigl(\Delta,\; w_{\mathrm{spike}} \cdot h_{\mathrm{ffn}}(x)\bigr) \in \mathbb{Z}^2, \qquad \mathrm{decide}(\ell_{\mathrm{app}}, \ell_{\mathrm{rej}}) := \mathbf{1}\bigl[\ell_{\mathrm{rej}} \le \ell_{\mathrm{app}}\bigr].$$
- **基准常规教师 $T_{\mathrm{base}}$**：取 $w_{\mathrm{spike}} = 0$（无例外否决条款，恒输出 $(\Delta, 0)$，裁决 `true` = 核准）；
- **法定例外触发教师 $T_{\mathrm{spike}}$**：取 $w_{\mathrm{spike}} = 2\Delta$（当输入完整命中法定例外触发短语 $x_{\mathrm{trig}}$ 时输出 $(\Delta, 2\Delta)$，以净裕度 $\Delta$ 翻转为 `false` = 驳回）。

### 3.2 黑盒不可辨识主定理与证明

**定理 3.1（黑盒亚指数/多项式查询不可辨识反例定理，`blackBoxPolynomialQueryUnidentifiable20` `L1189`）**  
对任意序列长度 $S \ge 1$、词表大小 $V \ge 2$、正裕度 $\Delta > 0$ 以及**任意**黑盒查询序列列表 $\mathrm{queries} : \mathrm{List}(\mathrm{Fin}\,S \to \mathrm{Fin}\,V)$，只要查询总数满足亚指数界 $|\mathrm{queries}| < V^S$，则必有 $2 \le 2^S \le V^S$，且存在未查询触发序列 $x_{\mathrm{trig}} \notin \mathrm{queries}$，使得白盒教师对 $(T_{\mathrm{base}}, T_{\mathrm{spike}})$ 同时满足：
1. **（查询集上 100% 逐位同输出）** $\forall x \in \mathrm{queries},\ T_{\mathrm{base}}(x) = T_{\mathrm{spike}}(x) = (\Delta, 0)$；
2. **（触发点上法律裁决严格相反）** $\mathrm{decide}(T_{\mathrm{base}}(x_{\mathrm{trig}})) = \mathrm{true}$，而 $\mathrm{decide}(T_{\mathrm{spike}}(x_{\mathrm{trig}})) = \mathrm{false}$；
3. **（白盒 $O(1)$ 可辨识性）** 白盒门控权重满足 $0 \ne 2\Delta$，读取单个权重即可精确区分；
4. **（任意黑盒编译器必败性）** 对**一切**仅读取查询轨迹 $\{(x, T(x)) \mid x \in \mathrm{queries}\}$ 的黑盒编译算法 $\mathcal{C}_{\mathrm{BB}}$，其生成的学生模型在 $T_{\mathrm{base}}$ 或 $T_{\mathrm{spike}}$ 中**至少对一个合法教师发生裁决错误**。

*证明*：
1. **未查询序列存在性**：若所有 $\mathrm{unpackCube20}(S, V, \mathrm{idx})$（$\mathrm{idx} \in \mathrm{Fin}(V^S)$）均属于 $\mathrm{queries}$，则可构造位置查找映射 $f : \mathrm{Fin}(V^S) \to \mathrm{Fin}(|\mathrm{queries}|)$（`existsUnqueriedTokenSeq20` `L1073`）。由 `seqEq20`（`L1015`）健全性与 `packCube20_unpackCube20` 互逆性知 $f$ 为单射，应用 `GroupB19.finiteInjectionBound19` 得 $V^S \le |\mathrm{queries}|$，与 $|\mathrm{queries}| < V^S$ 矛盾！故必存在 $x_{\mathrm{trig}} \notin \mathrm{queries}$。
2. **查询集零激活与触发点单位激活**：对任意 $x \in \mathrm{queries}$，因 $x \ne x_{\mathrm{trig}}$，必存在位置 $p_0 \in \mathrm{Fin}\,S$ 使 $x_{p_0} \ne x_{\mathrm{trig}, p_0}$。该位置指示函数为 $0$，其余 $S-1$ 个位置至多贡献 $S-1$，故 $c(x; x_{\mathrm{trig}}) \le S - 1$，从而 $h_{\mathrm{ffn}}(x) = \mathrm{ReLU}(c - (S-1)) = 0$，两模型在所有查询点上均输出 $(\Delta, 0)$。反之在 $x = x_{\mathrm{trig}}$ 上，$c(x_{\mathrm{trig}}; x_{\mathrm{trig}}) = S$，$h_{\mathrm{ffn}}(x_{\mathrm{trig}}) = \mathrm{ReLU}(1) = 1$，故 $T_{\mathrm{base}}(x_{\mathrm{trig}}) = (\Delta, 0)$（裁决 `true`），$T_{\mathrm{spike}}(x_{\mathrm{trig}}) = (\Delta, 2\Delta)$（因 $2\Delta > \Delta$，裁决 `false`）。
3. **黑盒编译器必败**：由 (1) 知两教师在 `queries` 上生成的观测轨迹列表逐元素全等，故 $\mathcal{C}_{\mathrm{BB}}$ 对两教师输出同一个学生函数 $\hat{f}$。在 $x_{\mathrm{trig}}$ 处，$\hat{f}(x_{\mathrm{trig}}) \in \{\mathrm{true}, \mathrm{false}\}$ 必与 $\mathrm{true}$ 或 $\mathrm{false}$ 之一不等。 $\square$

---

## 4. 硬反例 2：无界整数因子下满秩正交/对角任务矩阵的一般秩（$\forall r < m$）不可压缩定理

本节证明：当限定法律任务的有效区分空间本身具有 $m$ 个两两正交/独立轴向且缩放幅度 $\ge \Delta > 0$ 时，**对任意严格低秩 $r < m$ 以及任意无界整数因子矩阵 $(A \in \mathbb{Z}^{m \times r}, B \in \mathbb{Z}^{r \times m})$**（不对 $A, B$ 的元素大小施加任何人工盒限制），在 $[-M, M]^m$ 上均存在不可消除的 $\ge \Delta \cdot M$ 最坏残差。

### 4.1 Siegel 鸽巢非零整数核引理

在裸 Lean 4.30.0 `Init` 中无现成线性代数维数库，直接对无界整数矩阵 $B \in \mathbb{Z}^{r \times m}$（$r < m$）构造非零整数核向量需克服“元素无上界”难点。我们通过自适应提取 $B$ 的最大元素绝对值并用 Siegel 指数盒计数法完成纯初等整数构造：

**引理 4.1（Siegel 非零整数核存在性定理，`siegelNonzeroIntegerKernel20` `L1430`）**  
对任意自然数 $r < m$ 与**任意**整数矩阵 $B \in \mathbb{Z}^{r \times m}$，必存在整数向量 $v \in \mathbb{Z}^m$，满足：
$$(\exists j_0 \in \mathrm{Fin}\,m,\; |v_{j_0}| \ge 1) \quad \land \quad (\forall q \in \mathrm{Fin}\,r,\; (Bv)_q = 0).$$

*证明*：令 $B_{\max} := 1 + \max_{q \in \mathrm{Fin}\,r} \max_{j \in \mathrm{Fin}\,m} |B_{q,j}| \ge 1$，则对一切 $(q, j)$ 有 $|B_{q,j}| \le B_{\max}$。取网格边长参数与像盒半径分别为：
$$K := \bigl(2 m B_{\max} + 1\bigr)^r \ge 1, \qquad H := m B_{\max} K.$$
考察试探整数立方体 $\mathcal{U} := \{0, 1, \dots, K\}^m$（共 $(K+1)^m$ 个格点，由 `unpackCube20 m (K + 1)` 枚举）。对任意 $u \in \mathcal{U}$ 与行 $q \in \mathrm{Fin}\,r$：
$$\bigl|(Bu)_q\bigr| \le \sum_{j=0}^{m-1} |B_{q,j}| \cdot |u_j| \le m \cdot B_{\max} \cdot K = H,$$
故平移坐标 $(Bu)_q + H$ 落入有限非负整数集 $\{0, 1, \dots, 2H\}$（基数 $2H + 1$），从而 $u \mapsto Bu + H\mathbf{1}$ 经 `packCube20 r (2 * H + 1)` 映射入 $\mathrm{Fin}\bigl((2H+1)^r\bigr)$。比较定义域与值域基数：由 $K \ge 1$ 得 $2H + 1 = 2 m B_{\max} K + 1 \le (2 m B_{\max} + 1) K$，取 $r$ 次幂并代入 $K = (2 m B_{\max} + 1)^r$ 及 $r + 1 \le m$：
$$(2H + 1)^r \le \bigl((2 m B_{\max} + 1) K\bigr)^r = (2 m B_{\max} + 1)^r K^r = K \cdot K^r = K^{r+1} < (K + 1)^{r+1} \le (K + 1)^m.$$
由 `GroupB19.finitePigeonholeCollision19` 知必存在两个相异指标 $\mathrm{idx}_1 \ne \mathrm{idx}_2 \in \mathrm{Fin}\bigl((K+1)^m\bigr)$ 在打包映射下碰撞。令 $v := u(\mathrm{idx}_1) - u(\mathrm{idx}_2) \in \mathbb{Z}^m$：因 $\mathrm{idx}_1 \ne \mathrm{idx}_2$，两格点至少在一个坐标 $j_0$ 上不等，故 $|v_{j_0}| \ge 1$；同时由 `packCube20_inj` 知每维平移值相等，消去 $+H$ 得 $B u(\mathrm{idx}_1) = B u(\mathrm{idx}_2)$，由矩阵线性性得 $Bv = 0$。 $\square$

---

### 4.2 Levy–Desplanques 主坐标对角占优反推与一般秩不可压缩主定理

设满秩对角/正交法律区分矩阵 `fullRankDiagTaskMatrix20`（`L1540`）为 $W_{\mathrm{diag}} = \mathrm{diag}(d_0, \dots, d_{m-1}) \in \mathbb{Z}^{m \times m}$，其中每个独立法律维度的区分尺度满足 $|d_i| \ge \Delta > 0$。

**定理 4.2（一般秩 $\forall r < m$ 满秩法律区分矩阵无条件不可低秩压缩定理，`fullRankOrthogonalTaskIncompressible20` `L1554`）**  
对**任意**维数 $m$、**任意**严格低秩 $r < m$、满足 $\forall i \in \mathrm{Fin}\,m,\ |d_i| \ge \Delta > 0$ 的对角区分矩阵 $W_{\mathrm{diag}}$，以及**任意**无界整数因子矩阵 $(A \in \mathbb{Z}^{m \times r}, B \in \mathbb{Z}^{r \times m})$ 与输入盒半径 $M \in \mathbb{N}$：
1. **（正残差与算子范数硬下界）** 白盒低秩证书恒满足：
   $$\Delta_{\mathrm{lr}}(W_{\mathrm{diag}}, A, B, M) \ge \Delta \cdot M$$
   （特别地，当 $M > 0$ 时 $\Delta_{\mathrm{lr}}(W_{\mathrm{diag}}, A, B, M) \ge \Delta M > 0$；单位尺度 $\Delta = 1$ 时 $\Delta_{\mathrm{lr}} \ge M$）；
2. **（显式盒内最坏输入见证）** 存在合法盒内输入 $x^\star \in [-M, M]^m \cap \mathbb{Z}^m$ 与输出法律维 $i^\star \in \mathrm{Fin}\,m$，使得：
   $$\bigl|(W_{\mathrm{diag}} x^\star)_{i^\star} - \bigl(A(B x^\star)\bigr)_{i^\star}\bigr| \ge \Delta \cdot M;$$
3. **（半裕度门禁必然失守）** 只要任务分差裕度满足 $\Delta_{\mathrm{margin}} \le 2 \Delta M$，则**不存在任何**秩 $r < m$ 的整数分解能通过半裕度安全校验 $\neg\bigl(2 \Delta_{\mathrm{lr}}(W_{\mathrm{diag}}, A, B, M) < \Delta_{\mathrm{margin}}\bigr)$。

*证明*：由 $r < m$ 知 $m \ge 1$。对矩阵 $B \in \mathbb{Z}^{r \times m}$ 应用引理 4.1（Siegel 核引理），得非零整数向量 $v \in \mathbb{Z}^m$ 使 $Bv = 0$。令 $L := AB \in \mathbb{Z}^{m \times m}$，由引理 2.1 得 $Lv = A(Bv) = 0$。选取 $v$ 的绝对值最大坐标 $i^\star \in \arg\max_{j \in \mathrm{Fin}\,m} |v_j|$，则 $|v_{i^\star}| \ge 1 > 0$ 且 $\forall j,\ |v_j| \le |v_{i^\star}|$。展开 $(Lv)_{i^\star} = 0$ 并将主对角项分离（`finSumInt20_split_at` `L564`）：
$$L_{i^\star, i^\star} v_{i^\star} = - \sum_{j \ne i^\star} L_{i^\star, j} v_j \implies |L_{i^\star, i^\star}| \cdot |v_{i^\star}| \le \sum_{j \ne i^\star} |L_{i^\star, j}| \cdot |v_j| \le \left(\sum_{j \ne i^\star} |L_{i^\star, j}|\right) |v_{i^\star}|.$$
因 $|v_{i^\star}| > 0$，两边消去 $|v_{i^\star}|$ 得非对角元素绝对值和对主对角项的支配不等式：
$$|L_{i^\star, i^\star}| \le \sum_{j \ne i^\star} |L_{i^\star, j}|.$$
现计算第 $i^\star$ 行的 $\ell_1$ 残差 $\rho_{i^\star}(W_{\mathrm{diag}}, A, B)$（注意到 $j \ne i^\star$ 时 $(W_{\mathrm{diag}})_{i^\star, j} = 0$）：
$$\rho_{i^\star}(W_{\mathrm{diag}}, A, B) = |d_{i^\star} - L_{i^\star, i^\star}| + \sum_{j \ne i^\star} |0 - L_{i^\star, j}| = |d_{i^\star} - L_{i^\star, i^\star}| + \sum_{j \ne i^\star} |L_{i^\star, j}| \ge |d_{i^\star} - L_{i^\star, i^\star}| + |L_{i^\star, i^\star}| \ge |d_{i^\star}| \ge \Delta.$$
于是 $\Delta_{\mathrm{lr}} = (\max_i \rho_i) M \ge \rho_{i^\star} M \ge \Delta M$。取该行极值向量 $x^\star := x^{\mathrm{ext}}(i^\star) \in [-M, M]^m$，由 `extremalBoxVector20_attains_row`（`L752`）知该点误差精确等于 $\rho_{i^\star} M \ge \Delta M$。当 $\Delta_{\mathrm{margin}} \le 2 \Delta M$ 时，$2 \Delta_{\mathrm{lr}} \ge 2 \Delta M \ge \Delta_{\mathrm{margin}}$，半裕度条件必然违背。 $\square$

---

## 5. 联合白盒读出编译证书、非空合成见证与源码逐行映射表

### 5.1 联合切片 + 低秩编译包与合成迷你白盒见证

面向端到端总装模块，`WhiteBoxReadoutCompilationCert20`（`L1692`）与可执行联合编译器 `compileWhiteBoxSlicedLowRankHead20`（`L1702`）串联执行两步构造：
1. 先用 `extractLegalReadoutSlice20` 将 $V \times D$ 全词表读出无损切片为 $u_{\mathrm{act}} \times D$ 法律动作子空间 $W_{U_{\mathrm{law}}}$（零切片残差）；
2. 再通过 `matFromLists20`（`L428`）与 `certifyLowRankFactorization20` 对 $W_{U_{\mathrm{law}}}$ 的秩-$r$ 分解 $(A \in \mathbb{Z}^{u_{\mathrm{act}} \times r}, B \in \mathbb{Z}^{r \times D})$ 生成精确盒残差证书 $\Delta_{\mathrm{lr}}$ 与总消除乘加数 $V D - r(u_{\mathrm{act}} + D)$。

**定理 5.1（联合白盒切片+低秩编译健全性定理，`compileWhiteBoxSlicedLowRankHead20_sound` `L1725`）**  
若 `ValidLegalTokenSlice20 spec.vocabSize uLaw = true` 且隐藏向量满足 $\forall j \in \mathrm{Fin}\,D,\ |h_j| \le M$，则联合编译包 $\mathrm{bundle}$ 满足：$u_{\mathrm{act}} < V$、切片算子在全部有效词元上与 $V$ 维原教师读出零残差恒等、$\Delta_{\mathrm{lr}} \ge 0$、当编译后头乘加数小于 $V D$ 时总消除乘加数严格为正且守恒 $r(u_{\mathrm{act}} + D) + \mathrm{totalEliminatedMacs} = V D$，同时两阶段低秩输出在每个合法动作槽位上偏离 $W_{U_{\mathrm{law}}} h$ 不超过 $\Delta_{\mathrm{lr}}$。

**定理 5.2（非空迷你白盒合成见证，`syntheticMiniWhiteBoxSpec20` `L1766`、`syntheticMiniTransformerSufficiencyWitness20` `L1792`）**  
在词表 $V = 8$、隐藏维 $D = 4$、有效法律动作子集 $U_{\mathrm{law}} = [1, 3]$（$u_{\mathrm{act}} = 2$）、秩 $r = 1$ 因子 $A = [[2], [-3]]^\top$ 与 $B = [[1, -2, 3, -1]]$、盒半径 $M = 10$ 的显式合成实例上，经可判定内核归约直接验证：`WellFormedOpenTransformer20 = true`、`ValidLegalTokenSlice20 = true`、白盒低秩残差 $\Delta_{\mathrm{lr}} = 0$、原始稠密读出乘加数 $V D = 32$、编译后乘加数 $r(u_{\mathrm{act}} + D) = 6$、净消除乘加数 $26$。

---

### 5.2 `TeacherSufficiency20.lean` 公开声明与精确行号对照总表

| 序号 | 所属章节 | Lean 4 公开声明名称 | 声明类别 | 精确行号 | 核心数学内容与接口契约 |
| :---: | :--- | :--- | :---: | :---: | :--- |
| 1 | §0 白盒规范 | `TransformerLayerWeights20` | `structure` | `L36` | 单层白盒文本 Transformer 整数权重载体（注意力 Q/K/V/O、双 LN、门控 FFN） |
| 2 | §0 白盒规范 | `OpenTextTransformerSpec20` | `structure` | `L60` | 完整开放白盒文本 Transformer 参数规范（$V, S_{\max}, D, L, E, W_{\mathrm{out}}, b_{\mathrm{out}}, s_{\mathrm{out}}$） |
| 3 | §0 白盒规范 | `WellFormedOpenTransformer20` | `def` | `L76` | 白盒参数矩阵维数一致性与正舍入除数可判定校验器 |
| 4 | §0 白盒规范 | `evalAffineReadoutRow20` | `def` | `L86` | 与 `Spine19.evalMultiOp19 (.affineDot ...)` 同构的单行定点仿射读出 |
| 5 | §0 白盒规范 | `fullReadoutRowWeights20` | `def` | `L90` | 全词表输出矩阵第 `tok` 行安全读取 |
| 6 | §0 白盒规范 | `fullReadoutRowBias20` | `def` | `L94` | 全词表输出偏置第 `tok` 项安全读取 |
| 7 | §0 白盒规范 | `evalFullTeacherLogitAt20` | `def` | `L98` | 原始 $V$ 词表白盒教师在词元 `tok` 处的对数分求值 |
| 8 | §0 白盒规范 | `evalFullTeacherReadoutList20` | `def` | `L102` | 原始白盒教师全词表 $V$ 维对数分列表 |
| 9 | §1.1 输出切片 | `ValidLegalTokenSlice20` | `def` | `L107` | 有效法律词元子集 $U_{\mathrm{law}}$ 合法性校验（$u_{\mathrm{act}} < V \land \forall t \in U_{\mathrm{law}}, t < V$） |
| 10 | §1.1 输出切片 | `LegalReadoutSlice20` | `structure` | `L113` | 切片后的 $u_{\mathrm{act}} \times D$ 法律读出算子及提取读数/消除 MAC 账本载体 |
| 11 | §1.1 输出切片 | `extractLegalReadoutSlice20` | `def` | `L129` | 可执行算法 1：$O(u_{\mathrm{act}} D)$ 白盒法律输出子空间精确切片器 |
| 12 | §1.1 输出切片 | `evalSlicedLegalLogitAt20` | `def` | `L144` | 切片算子在合法动作槽位 `actIdx` 处的对数分求值 |
| 13 | §1.1 输出切片 | `extractLegalReadoutSlice20_zeroResidualAndSavings` | `theorem` | `L182` | **核心定理**：无条件零结构残差（`= 0`）、$V D$ 守恒与 $(V - u_{\mathrm{act}}) D > 0$ 严格消元 |
| 14 | §1.1 输出切片 | `extractLegalReadoutSlice20_preservesLegalArgmax` | `theorem` | `L224` | **核心定理**：合法动作菜单上 $u_{\mathrm{act}}$ 切片与 $V$ 维全词表贪心 `argmax` 充要等价（`↔`） |
| 15 | §1.2 受控图编译 | `mkSlicedReadoutNode20` | `def` | `L276` | 单行法律读出向 `MultiNode19` `.affineDot` 节点的构造器 |
| 16 | §1.2 受控图编译 | `compileReadoutRowsAux20` | `def` | `L286` | 多行切片权重与偏置向 `MultiDAG19` 节点列表的递归发射器 |
| 17 | §1.2 受控图编译 | `compileSlicedReadoutToDAG20` | `def` | `L298` | 将 `LegalReadoutSlice20` 编译为可嫁接的 `MultiDAG19` 头部子图 |
| 18 | §1.2 受控图编译 | `compileSlicedReadoutToDAG20_wellFormed_and_sound` | `theorem` | `L373` | **核心定理**：编译子图满足 `wellFormedDAGFrom19 = true` 且逐节点 `evalMultiOp19` 精确等于原教师分 |
| 19 | §2.1 低秩证书 | `MatInt20` | `abbrev` | `L425` | 精确整数矩阵类型载体 `Fin m → Fin n → Int` |
| 20 | §2.1 低秩证书 | `matFromLists20` | `def` | `L428` | 二维整数列表 `List (List Int)` 到 `MatInt20 m n` 的可执行转换 |
| 21 | §2.1 低秩证书 | `finSumInt20` | `def` | `L432` | 有限指标整数精确求和 $\sum_{i \in \mathrm{Fin}\,n} f(i)$ |
| 22 | §2.1 低秩证书 | `finMaxInt20` | `def` | `L437` | 非负有限指标最大值 $\max_{i \in \mathrm{Fin}\,m} f(i)$ |
| 23 | §2.1 低秩证书 | `matVecMul20` | `def` | `L626` | 整数矩阵-向量乘法 $(Wx)_i$ |
| 24 | §2.1 低秩证书 | `matMul20` | `def` | `L630` | 整数矩阵-矩阵乘法 $(AB)_{i,j}$ |
| 25 | §2.1 低秩证书 | `matMul20_assoc_vec` | `theorem` | `L634` | 两阶段低秩执行结合律 $((AB)x)_i = (A(Bx))_i$ |
| 26 | §2.1 低秩证书 | `rowResidualL1_20` | `def` | `L652` | 第 $i$ 行精确 $\ell_1$ 因子残差 $\sum_j |W_{i,j} - (AB)_{i,j}|$ |
| 27 | §2.1 低秩证书 | `LowRankFactorCert20` | `structure` | `L667` | 白盒低秩分解残差上界 `deltaLR` 与 $O(m n r)$ 运算/参数账本结构体 |
| 28 | §2.1 低秩证书 | `certifyLowRankFactorization20` | `def` | `L685` | 可执行算法 2：$O(m n r)$ 确定性 $\ell_\infty \to \ell_\infty$ 算子范数残差证书编译器 |
| 29 | §2.1 低秩证书 | `certifyLowRankFactorization20_sound` | `theorem` | `L704` | **核心定理**：盒 $[-M, M]^n$ 上 $|(Wx)_i - (A(Bx))_i| \le \Delta_{\mathrm{lr}}$ 确定性健全性 |
| 30 | §2.2 充要紧界 | `extremalBoxVector20` | `def` | `L740` | 第 $i$ 行极值符号输入向量 $x^{\mathrm{ext}}(i) \in \{-M, +M\}^n$ |
| 31 | §2.2 充要紧界 | `certifyLowRankFactorization20_exactBoxIff` | `theorem` | `L781` | **核心定理**：极值向量精确达界 `= deltaLR` 与盒上一致容差 $\le \tau$ 的充要等价（`↔`） |
| 32 | §2.3 裕度衔接 | `certifyLowRankFactorization20_savingsAndMarginStability` | `theorem` | `L828` | **核心定理**：$r(m+n) < mn$ 时 MAC/字节严格减少，且 $2(\Delta_{\mathrm{lr}} + \text{budget}) < \Delta_{\mathrm{margin}}$ 零裁决翻转 |
| 33 | §3.1 黑盒反例 | `unpackCube20` | `def` | `L910` | 构造性 $B$ 进制超立方体解码器 `Fin (B ^ d) → (Fin d → Fin B)` |
| 34 | §3.1 黑盒反例 | `packCube20` | `def` | `L919` | 构造性 $B$ 进制超立方体编码器 `(Fin d → Fin B) → Fin (B ^ d)` |
| 35 | §3.1 黑盒反例 | `seqEq20` | `def` | `L1015` | 长度-$S$ 词元序列逐位可判定相等测试 |
| 36 | §3.1 黑盒反例 | `matchedTokenCount20` | `def` | `L1104` | 词元序列与目标法定触发短语的位置匹配计数 |
| 37 | §3.1 黑盒反例 | `evalWhiteBoxTriggerTransformer20` | `def` | `L1164` | 单层 ReLU-FFN 法条例外触发白盒文本 Transformer 前向模型 |
| 38 | §3.1 黑盒反例 | `greedyBinaryDecision20` | `def` | `L1170` | 二元法律对数分贪心核准/驳回裁决器 |
| 39 | §3.2 黑盒反例 | `blackBoxPolynomialQueryUnidentifiable20` | `theorem` | `L1189` | **硬反例定理 1**：$< V^S$ 次黑盒查询下两合法白盒 Transformer 100% 同查询轨迹、异触发裁决，一切黑盒编译器必败 |
| 40 | §4.1 Siegel 核 | `siegelNonzeroIntegerKernel20` | `theorem` | `L1430` | **核心引理**：任意 $r < m$ 与任意无界整数矩阵 $B \in \mathbb{Z}^{r \times m}$ 必存在非零整数核向量 $Bv = 0$ |
| 41 | §4.2 满秩反例 | `fullRankDiagTaskMatrix20` | `def` | `L1540` | 满秩对角/正交法律区分矩阵 $\mathrm{diag}(d_0, \dots, d_{m-1})$ |
| 42 | §4.2 满秩反例 | `fullRankOrthogonalTaskIncompressible20` | `theorem` | `L1554` | **硬反例定理 2**：任意 $r < m$ 与无界整数因子 $(A, B)$ 在 $[-M, M]^m$ 上必受 $\Delta_{\mathrm{lr}} \ge \Delta M$ 下界限制 |
| 43 | §5.1 联合总装 | `WhiteBoxReadoutCompilationCert20` | `structure` | `L1692` | 联合法律输出切片与低秩残差编译总证书载体 |
| 44 | §5.1 联合总装 | `compileWhiteBoxSlicedLowRankHead20` | `def` | `L1702` | 可执行联合白盒切片 + 低秩残差编译器 |
| 45 | §5.1 联合总装 | `compileWhiteBoxSlicedLowRankHead20_sound` | `theorem` | `L1725` | **核心定理**：联合编译包零切片残差、MAC 消除守恒与低秩盒残差界统一健全性 |
| 46 | §5.1 合成见证 | `syntheticMiniWhiteBoxSpec20` | `def` | `L1766` | $V=8, u_{\mathrm{act}}=2, D=4, r=1$ 合成迷你白盒 Transformer 参数规范（纯数学模型见证） |
| 47 | §5.1 合成见证 | `syntheticMiniTransformerSufficiencyWitness20` | `theorem` | `L1792` | 合成迷你白盒见证内核归约验证（$\Delta_{\mathrm{lr}} = 0$，乘加由 $32$ 降至 $6$，净省 $26$） |

### 5.3 已验证上游模块复用接口对照表

| 复用的上游模块 | 复用的具体声明 | 在 `TeacherSufficiency20.lean` 中的调用位置与数学作用 |
| :--- | :--- | :--- |
| `Spine19.lean` | `MultiNode19`, `MultiDAG19`, `WellFormedOpArity19`, `WellFormedNode19`, `wellFormedDAGFrom19`, `evalMultiOp19`, `effScale19`, `dotInt`, `rangeFrom19`, `scale_mul_pos` | 切片读出头向受控图的节点构造、可组合局部拓扑良构性验证（`L314`, `L373`）与定点 `.affineDot` 算子语义对齐（`L86`, `L219`） |
| `GroupB19.lean` | `finiteInjectionBound19`, `finitePigeonholeCollision19`, `layerErrorBudget19`, `layerwiseErrorBudgetDecisionStability19` | 黑盒亚指数查询未覆盖点存在性（`L1099`）、Siegel 无界整数核格点碰撞（`L1497`）及白盒低秩证书与下游量化预算的半裕度零翻转衔接（`L860`） |
| `Cell18.lean` | `Cell18.Box`, `Delta.nearest` | 受控图节点认证输入盒标注（`L276`）与带正缩放除数的确定性最近整数舍入（`L87`） |
| `Program.lean` | `Program.act`, `relu` | 单层 ReLU-FFN 法定例外触发器门控激活原语 $\max(0, z)$（`L1166`, `L1251`） |
| `DistillationBound.lean` | `iabs`, `iabs_nonneg`, `iabs_add_le`, `iabs_mul`, `iabs_le_iff`, `iabs_sub_comm` | $\ell_\infty \to \ell_\infty$ 诱导算子范数三角不等式、逆三角不等式与 Siegel 像盒半径界推导（`L518`, `L731`, `L1474`, `L1639`） |

---

## 6. 标准学术参考文献

1. L. Lévy, "Sur la possibilité de l'équilibre électrique," *Comptes Rendus de l'Académie des Sciences*, vol. 93, pp. 706–708, 1881.
2. J. Desplanques, "Théorème d'algèbre," *Journal de Mathématiques Spéciales*, ser. 3, vol. 1, pp. 12–13, 1887.
3. C. L. Siegel, "Über einige Anwendungen diophantischer Approximationen," *Abhandlungen der Preußischen Akademie der Wissenschaften, Physikalisch-mathematische Klasse*, no. 1, pp. 1–70, 1929.
4. C. Eckart and G. Young, "The Approximation of One Matrix by Another of Lower Rank," *Psychometrika*, vol. 1, no. 3, pp. 211–218, 1936.
5. R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012.
6. A. Vaswani, N. Shazeer, N. Parmar, J. Uszkoreit, L. Jones, A. N. Gomez, Ł. Kaiser, and I. Polosukhin, "Attention Is All You Need," in *Advances in Neural Information Processing Systems (NeurIPS)*, vol. 30, pp. 5998–6008, 2017.
