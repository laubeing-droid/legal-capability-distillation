# 开放输入越盒泛化率、分块硬件常数反转边界与白盒编译受控图同批次全口径资源占优（`GeneralizationCost20` 数学规范与形式化候选证明）

本文档给出统一计算与条件迁移形式化体系第二阶段扩展模块 **`GeneralizationCost20`（开放输入越盒泛化界、重尾分布漂移反例、硬件吞吐常数反转边界及白盒编译受控图同任务同批次全口径资源占优）** 的完整数学定义、定理推导、三类硬反例定量审计、认识论与外部硅片校准边界说明，以及与 `GeneralizationCost20.lean`（裸 Lean `4.30.0` `Init` + `Closure19` 候选形式化源码，共 `2,137` 行、`18` 条顶层公开候选定理声明，零外部库依赖；本地静态预检已核查，形式化内核验证状态以远端 `lean-4.30.0-linux` CI 实测日志为准，远端 CI 完结前记为候选源码/CI待验）的一一映射表。

---

## 1. 开放输入分布下的越盒回退率泛化上界、无独立性期望成本证书与重尾漂移翻转反例

### 1.1 对称整数工作盒与单维/多维越盒判据等价性

在第一阶段 `Spine19`–`Closure19` 中，受检数组执行器 `Spine19.evalMultiArrayChecked19` 通过节点工作域盒检查 `Spine19.checkDomainBoxes19` 将盒内主路径求值（返回 `some outArr`）与越盒确定性拦截（返回 `none` 并转入原生全额救援或合法挂起）严格分离，但尚未给出开放输入分布下越盒频率的显式矩包络上界。

给定中心 $c \in \mathbb{Z}$ 与非负整数半径 $R \in \mathbb{N}$，定义对称整数工作盒 `centeredBox20`（`L9`）与单维越盒指示函数 `boxCenteredBreach20`（`L13`）：

$$
B(c, R) = [c - R,\; c + R] \subset \mathbb{Z}, \qquad \mathbf{1}_{\mathrm{breach}}(c, R, x) = \mathbb{I}\bigl(|x - c| > R\bigr),
$$

以及多维联合规格列表 $\mathcal{S} = [(c_1, R_1), \dots, (c_K, R_K)]$ 上的联合越盒布尔析取 `multiCoordBoxBreach20`（`L18`）。

- **候选定理 1.1（单维受检域盒与无越盒精确等价，`centeredBoxCheckIffNoBreach20` `L26`）**：对任意 $c, x \in \mathbb{Z}$ 与 $R \in \mathbb{N}$，
  $$
  \operatorname{checkDomainBoxes19}\bigl([B(c, R)], [x]\bigr) = \mathrm{true} \iff \operatorname{boxCenteredBreach20}(c, R, x) = \mathrm{false}.
  $$
- **候选定理 1.2（多维受检域盒与零联合越盒精确等价，`multiCoordBoxCheckIffNoBreach20` `L35`）**：对任意规格表 $\mathcal{S}$ 与整数向量 $\mathbf{x} \in \mathbb{Z}^*$，
  $$
  \operatorname{checkDomainBoxes19}\bigl(\operatorname{map}(B, \mathcal{S}), \mathbf{x}\bigr) = \mathrm{true} \iff \operatorname{multiCoordBoxBreach20}(\mathcal{S}, \mathbf{x}) = \mathrm{false}.
  $$

### 1.2 清分母离散 Markov/Chebyshev 二阶矩越盒率上界与协方差安全期望成本证书

设有限样本支撑集 $D$ 上赋有非负整数分布权重 $w : U \to \mathbb{N}$（总权重 $W_P = \sum_{u \in D} w(u)$），特征观测映射为 $X : U \to \mathbb{Z}$。定义清分母加权二阶中心矩和 `weightedSqDevSum20`（`L77`，其非负性由候选定理 `weightedSqDevSumNonneg20` `L107` 给出）：

$$
M_2(D; w, c, X) = \sum_{u \in D} w(u)\,\bigl(X(u) - c\bigr)^2 \ge 0.
$$

由于离散整数上 $|X(u) - c| > R$ 等价于 $|X(u) - c| \ge R + 1$，每个越盒样本必贡献 $(X(u) - c)^2 \ge (R + 1)^2$。令越盒事件集合 $F = \{u \in D : |X(u) - c| > R\}$，其加权越盒质量为 $W_F = \sum_{u \in F} w(u)$（`GroupE19.eventWeight19`）。

为严格规避独立乘积近似在重尾正相关回退下的伪节省漏洞（参见 `GroupE19.fallbackCovarianceIdentity19` 与 `{1, 100}` 反例），我们将 Chebyshev 越盒质量上界直接代入**无需独立性假设的协方差安全最坏回退罚金包络模型** `GroupE19.candDecompCostInt19`：

$$
C_{\mathrm{cand}}(u) = C_{\mathrm{fast}}(u) + \mathbf{1}_{u \in F}\,P_{\mathrm{fb}}(u),
$$

其中对一切越盒样本 $u \in F$，条件回退附加罚金受包络常数 $P_{\max} \ge 0$ 控制（$P_{\mathrm{fb}}(u) \le P_{\max}$）。

**候选定理 1.3（开放输入二阶矩越盒率上界与协方差安全期望节算定理，`openInputBoxBreachRateBound20` `L194`）**：若二阶矩满足 $M_2(D; w, c, X) \le \overline{M}_2$，且对所有越盒样本 $u \in F$ 有 $P_{\mathrm{fb}}(u) \le P_{\max}$（$P_{\max} \ge 0$），则当盒半径 $R$ 与主路径期望毛节省满足清分母判据
$$
\overline{M}_2 \cdot P_{\max} < (R + 1)^2 \sum_{u \in D} w(u)\,\bigl(C_{\mathrm{nat}}(u) - C_{\mathrm{fast}}(u)\bigr)
$$
时，同时成立：
1. **紧致离散二阶矩越盒界**：$W_F \cdot (R + 1)^2 \le M_2(D; w, c, X) \le \overline{M}_2$；
2. **连续型 Chebyshev 形式兼容界**：$W_F \cdot R^2 \le \overline{M}_2$；
3. **最坏相关回退总罚金严格受控**：$W_F \cdot P_{\max} < \sum_{u \in D} w(u)\bigl(C_{\mathrm{nat}}(u) - C_{\mathrm{fast}}(u)\bigr)$；
4. **无独立性假设下的期望总资源严格占优**：
   $$
   \sum_{u \in D} w(u)\,C_{\mathrm{cand}}(u) < \sum_{u \in D} w(u)\,C_{\mathrm{nat}}(u).
   $$

进一步地，针对多维特征割集与校准分位数包络场景，本模块导出两项推论定理：
- **多特征联合越盒二阶矩上界与期望节算定理 `multiCoordUnionChebyshevExpectedSaving20`（`L341`）**：在 $K$ 维特征提取器列表 `feats`（联合越盒指示 `anyFeatureBreach20` `L262`，各维二阶矩总和 `multiFeatureSqDevSum20` `L268`）上，证明 $W_{F_{\cup}} \cdot (R + 1)^2 \le \overline{M}_{2,\mathrm{tot}}$，并在 $\overline{M}_{2,\mathrm{tot}} \cdot P_{\max} < (R + 1)^2 \sum_{u \in D} w(u)(C_{\mathrm{nat}}(u) - C_{\mathrm{fast}}(u))$ 下导出严格期望资源节省；
- **有理分位数越盒包络期望节算定理 `calibratedQuantileEnvelopeExpectedSaving20`（`L390`）**：当越盒概率满足清分母分位数包络 $q_{\mathrm{den}} W_F \le q_{\mathrm{num}} W_P$（$q_{\mathrm{den}} > 0$）且 $(q_{\mathrm{num}} W_P)\,P_{\max} < q_{\mathrm{den}} \sum_{u \in D} w(u)(C_{\mathrm{nat}}(u) - C_{\mathrm{fast}}(u))$ 时，直接导出期望总成本严格占优。

### 1.3 具体受检 `MultiDAG19` 上的重尾协变量漂移资源翻转与零误判安全反例

为严格界定上述泛化成本定理的分布边界，本模块在真实可执行的 2 节点受检图 `shiftCalibratedDAG20`（`L419`，节点 0 为 `inputSlot 0`，节点 1 为带工作域盒 `[-100, 100]` 的 `affineDot 1 5 [2]`）与独立双层法律规范 `shiftTwoTierLegalSpec20 : GroupA19.TrueTaskSpec19 Nat Nat Int`（`L437`：常规标的状态 `0` 须执行标准裁决动作 `1 -> 10`；高额重尾标的状态 `1` 须执行升级审查动作 `2 -> 10`，若在状态 `1` 误执动作 `1` 则违背 `stepLegal` 并落入非法状态 `99`）上构造调度器 `shiftGuardedSelectedAction20`（`L457`）。

**候选定理 1.4（重尾协变量漂移翻转期望资源占优但保持零误判安全反例，`heavyTailCovariateShiftFlipsResourceCounterexample20` `L476`）**：在常规样本 `#[10]`（原生成本 $100$，候选主路径快算成本 $30$）与重尾越盒样本 `#[500]`（原生高复杂度成本 $200$，候选越盒沉没快算加全额原生救援成本 $30 + 200 = 230$）构成的支撑集 $D = [\mathrm{false}, \mathrm{true}]$ 上：
1. **盒内主路径成功与重尾越盒确定性拦截**：
   `evalMultiArrayChecked19 shiftCalibratedDAG20 #[10] = some #[10, 25]`（`classifyCheckedArrayRun19 = .primarySuccess`），而 `evalMultiArrayChecked19 shiftCalibratedDAG20 #[500] = none`（`classifyCheckedArrayRun19 = .fallbackSuccess`）；
2. **无守卫强推主路径必致法律误判，受检回退守卫保持 $100\%$ 零误判安全**：
   在重尾状态 `1` 直接采取主路径动作 `1` 满足 `SatisfiesTrueTask19 shiftTwoTierLegalSpec20 1 [1] = false`；而受检 `none -> fallback` 调度器对 $D$ 中一切样本均满足 `SatisfiesTrueTask19 = true`；
3. **校准分布 $w_{\mathrm{cal}} = (19, 1)$（$5\%$ 越盒率）下严格期望节算**：
   $$
   \sum_{b \in D} w_{\mathrm{cal}}(b)\,C_{\mathrm{cand}}(b) = 19 \times 30 + 1 \times 230 = 800 < 2100 = 19 \times 100 + 1 \times 200 = \sum_{b \in D} w_{\mathrm{cal}}(b)\,C_{\mathrm{nat}}(b),
   $$
   故 `GroupE19.ExpectedDominance19` 成立；
4. **重尾协变量漂移分布 $w_{\mathrm{shift}} = (1, 19)$（$95\%$ 越盒率）下期望成本严格恶化翻转**：
   $$
   \sum_{b \in D} w_{\mathrm{shift}}(b)\,C_{\mathrm{cand}}(b) = 1 \times 30 + 19 \times 230 = 4400 > 3900 = 1 \times 100 + 19 \times 200 = \sum_{b \in D} w_{\mathrm{shift}}(b)\,C_{\mathrm{nat}}(b),
   $$
   `ExpectedDominance19` 被严格证伪（$\neg \mathrm{ExpectedDominance19}$）。该定理在数学上严格确立：**受检域盒与回退架构将分布外风险从“静默法律误判”完全转化为“可量化资源退化”，但期望资源占优绝非脱离输入分布矩条件的全域性质**。

---

## 2. 两类硬资源与硬件吞吐常数反转反例

### 2.1 无结构裁剪密集受控图严格更贵反例（对偶慢化方向 `natModelUB < candModelLB`）

若将密集神经网络原封不动改写为受控图而不做词表输出行语法切片（$u_{\mathrm{act}} = V$）、不做主干低秩或序列裁剪（$\Delta \mathrm{MAC}_{\mathrm{body}} = 0$，$\Delta W_{\mathrm{body}} = 0$），且不降低位宽与存储字宽（$w_{\mathrm{nat}} \le w_{\mathrm{cand}}$，$\mathrm{bytes}_{\mathrm{nat}} \le \mathrm{bytes}_{\mathrm{cand}}$），定义候选下界向量 `denseUnprunedCandCostLB20`（`L626`）、原生零重叠串行批次上界 `denseNativeSerialBatchUB20`（`L639`）与候选批次下界 `denseControlledBatchLB20`（`L646`）。

**候选定理 2.1（无结构裁剪密集受控图全批次严格更贵定理，`denseUnprunedControlledGraphStrictlyCostlier20` `L662`）**：在上述无裁剪、非缩窄精度及非优费率（$\theta_{\mathrm{bit}}^{\mathrm{nat}} \le \theta_{\mathrm{bit}}^{\mathrm{cand}}$，$\theta_{\mathrm{mem}}^{\mathrm{nat}} \le \theta_{\mathrm{dram}}^{\mathrm{cand}}$，$\theta_{\mathrm{fast}}^{\mathrm{cand}} \le \theta_{\mathrm{dram}}^{\mathrm{cand}}$）条件下，只要受控图引入非零分段线性查表或在线域盒/数组核验开销
$$
\theta_{\mathrm{fast}}^{\mathrm{cand}} \cdot \bigl(K \cdot W_{\mathrm{lut}} \cdot \mathrm{bytes}_{\mathrm{cand}}\bigr) + \theta_{\mathrm{cert}} \cdot C_{\mathrm{cert}}^{\mathrm{cand}} > 0,
$$
则对一切批规模 $N \ge 1$ 同时成立：
1. 结构消元单元恒为零：$\operatorname{eliminatedStepUnits19}(a) = 0$ 且 $\operatorname{retainedStepUnits19}(a) = \operatorname{natStepUnits19}(a)$；
2. 位运算与访存字节均不减少：$C_{\mathrm{bit}}^{\mathrm{nat}} \le C_{\mathrm{bit}}^{\mathrm{cand,LB}}$，$C_{\mathrm{mem}}^{\mathrm{nat}} \le C_{\mathrm{mem}}^{\mathrm{cand,LB}}$；
3. **严格对偶慢化不等式**（以原生**上界**严格小于候选**下界**，杜绝错向比较）：
   $$
   \operatorname{denseNativeSerialBatchUB20}(\theta, N, C^{\mathrm{nat}}) < \operatorname{denseControlledBatchLB20}(\theta, M_{\mathrm{fast}}, N, C^{\mathrm{cand,LB}}).
   $$
具体非空参数见证由候选定理 `denseUnprunedConcreteDAGCostlierWitness20`（`L757`：$V = u_{\mathrm{act}} = 4$，`int16`，`256` 字 LUT + `32` 次盒核验，$N = 4$ 时原生串行上界 `304,072` < 候选下界 `312,904`）给出。

### 2.2 分块密集矩阵乘（Tiled GEMM）吞吐常数 $\kappa_{\mathrm{tile}} > 1$ 墙钟反转反例

现代 CPU SIMD / GPU Tensor Core 在连续对齐密集分块矩阵乘（Tiled GEMM）上的有效吞吐率通常是不规则指针跳转 DAG 加离散查表算子的 $\kappa_{\mathrm{tile}} > 1$ 倍（即候选单位位运算与单位字节物理耗时为原生分块核的 $\kappa_{\mathrm{tile}}$ 倍）。结构体 `TiledGemmHardwareConstant20`（`L782`）显式建模该硬件常数比，并定义原生双缓冲重叠墙钟上界 `natTiledOverlapWallClockUB20`（`L792`）、原生零重叠串行墙钟上界 `natTiledSerialWallClockUB20`（`L798`）及候选并发 Roofline 墙钟下界 `candIrregularRooflineWallClockLB20`（`L803`）。

- **候选定理 2.2（算术/位操作/访存字节全面降至 $60\%$ 仍发生全批次物理墙钟倒挂反例，`tiledGemmThroughputConstantInversionCounterexample20` `L821`）**：取 $C^{\mathrm{nat}} = (100, 100, 100, 0, 0, 0, 0)$，$C^{\mathrm{cand}} = (60, 60, 60, 0, 0, 0, 0)$，分块吞吐优势常数 $\kappa_{\mathrm{tile}} = 4$（$\theta_{\mathrm{bit}}^{\mathrm{nat}} = \theta_{\mathrm{mem}}^{\mathrm{nat}} = 1$，$\theta_{\mathrm{bit}}^{\mathrm{cand}} = \theta_{\mathrm{mem}}^{\mathrm{cand}} = 4$）。尽管候选同时严格降低算术步数（$60 < 100$）、位操作数（$60 < 100$）与总访存字节（$60 + 0 < 100$），单次执行的候选物理墙钟**下界**为 $240$，严格高于原生双缓冲墙钟**上界** $100$（慢 $2.4\times$）及原生零重叠串行墙钟**上界** $200$（慢 $1.2\times$）；且对任意批规模 $N \ge 1$ 恒有：
  $$
  \operatorname{natTiledOverlapWallClockUB20}(\mathrm{hw}, 0, N, C^{\mathrm{nat}}) < \operatorname{candIrregularRooflineWallClockLB20}(\mathrm{hw}, N, C^{\mathrm{cand}}),
  $$
  $$
  \operatorname{natTiledSerialWallClockUB20}(\mathrm{hw}, N, C^{\mathrm{nat}}) < \operatorname{candIrregularRooflineWallClockLB20}(\mathrm{hw}, N, C^{\mathrm{cand}}).
  $$
- **候选定理 2.3（硬件常数门槛充要刻画，`tiledThroughputBarrierIff20` `L881`）**：当 $\theta_{\mathrm{cand}} = \kappa_{\mathrm{tile}}\,\theta_{\mathrm{nat}}$（$\theta_{\mathrm{nat}} > 0$）时，候选计算时间优于原生当且仅当结构消元突破分块常数门槛 $\kappa_{\mathrm{tile}}\,C_{\mathrm{cand}} < C_{\mathrm{nat}}$；凡落入反转带 $C_{\mathrm{cand}} < C_{\mathrm{nat}} < \kappa_{\mathrm{tile}}\,C_{\mathrm{cand}}$ 的编译图必然呈现“抽象算力节省但物理墙钟退化”。

---

## 3. 白盒编译受控图的同任务成功率不退化与同批次十项全口径严格资源占优

### 3.1 十项全口径白盒编译成本规格与回退全词表救援防漏计定理

结构体 `WhiteBoxCompiledCostSpec20`（`L924`）及其架构投影 `toPrimaryGrammarArch20`（`L975`）对白盒编译受控系统在同一任务批次上的 **10 项线上线下资源分量** 实施零遗漏核算：
1. 受控前端特征提取与有界量化开销（`frontAndOpReceiptStepCost20` `L1015`）；
2. `evalMultiArrayChecked19` 有界数组槽位读写与逐步域盒在线核验；
3. 拓宽点积累加器 `dotWidenedAccBits19` 与二分整数开方共享归一化 `layerNormWidenedAccBits19` 多精度位运算及单次舍入；
4. 片上快存常驻一维分段线性（PWL）查找表读取（受 `effLutMemUnit19` 缓存溢出相变约束）；
5. 绑定唯一派发标识、动作码与参数摘要（`dispatchUid + actionCode + paramDigest`）的操作级回执核验；
6. 终态因果日志重放与法定目标检验（`terminalReplayCheckCost20` `L1025`）；
7. 共享外部工具派发（`sharedToolCalls`）；
8. 越盒/修复失败时的**全词表 $V$ 行未剪枝原生回退全额救援** `fallbackFullRescueCaseCostUB20`（`L1089`，累加已沉没的主路径尝试 `primaryCompiledCaseCostUB20` `L1037`、内部修复路由 `repairStepCost`、$K$ 步全词表原生精度救援 `fullVocabNativeRescueStepUB20` `L1059` 与终态重放核验）；
9. 未决案件合法人工挂起检查成本 `holdInspectionCost`；
10. 一次性白盒编译、低秩残差认证、折线结点合成与静态 `WellFormedDAG19` 核验离线成本 `whiteBoxOfflineCostUB20`（`L1050`）与模型刻度 `whiteBoxOfflineTicksUB20`（`L1054`）。

**候选定理 3.1（回退全额救援上界恒支配原生教师下界，`nativeTeacherLB_le_fallbackFullRescueUB20` `L1098`）**：只要 $K = \mathrm{stepsK} > 0$，在全部 7 个资源维度上恒有偏序支配
$$
\operatorname{leCostVec19}\bigl(\operatorname{nativeTeacherCaseCostLB20}(\mathrm{sp}),\; \operatorname{fallbackFullRescueCaseCostUB20}(\mathrm{sp})\bigr),
$$
从代数结构上彻底封死以较低下界冒充回退成本上界的漏计漏洞。

### 3.2 同批次三分支守恒、真实任务成功率支配与白盒消元主定理

定义同批次非中止案件结局类型 `CompiledBatchCaseKind20`（`L1159`：`primaryInBox`、`fallbackFullRescue`、`lawfulHold`）、分类计数器 `countCompiledKind20`（`L1166`）与独立 `TrueTaskSpec19` 达标计数器 `countTrueTaskSuccess20`（`L1174`）：
- **候选定理 3.2（同批次结局分母精确守恒，`compiledBatchOutcomeConservation20` `L1179`）**：
  $$
  N_{\mathrm{prim}}(\mathrm{batch}) + N_{\mathrm{fb}}(\mathrm{batch}) + N_{\mathrm{hold}}(\mathrm{batch}) = |\mathrm{batch}|.
  $$
- **候选定理 3.3（受控学生真实法律任务达标数不低于教师且纠错时严格占优，`studentTrueTaskSuccessDominatesTeacher20` `L1209`）**：若逐案满足 $\mathrm{teacherOk}(c) \implies \mathrm{studentOk}(c)$，则同批次达标总数满足 $\operatorname{countTrueTaskSuccess20}(\mathrm{teacherOk}, \mathrm{batch}) \le \operatorname{countTrueTaskSuccess20}(\mathrm{studentOk}, \mathrm{batch})$；一旦批次内存在至少一例教师违规而被学生合法性守卫/回退纠正（$\mathrm{teacherOk}(c) = \mathrm{false} \land \mathrm{studentOk}(c) = \mathrm{true}$），学生同批次任务成功率严格高于教师（$<$）。
- **候选定理 3.4（白盒结构消元导出单案主路径净收益，`whiteBoxStructuralEliminationClearsPrimaryGain20` `L1377`）**：绝不在前提中预假设候选成本更低，而是纯粹从白盒结构参数——词表输出头切片 $u_{\mathrm{act}} < V$（$D_{\mathrm{hidden}} > 0, K > 0$）、主干低秩/窗口裁剪（$\mathrm{compiledBodyMAC} \le \mathrm{denseBodyMAC}$，$\mathrm{compiledWeightWords} \le \mathrm{denseWeightWords}$）、位宽与字宽不扩张（$w_{\mathrm{cand}} \le w_{\mathrm{nat}}$，$0 < \mathrm{bytes}_{\mathrm{cand}} \le \mathrm{bytes}_{\mathrm{nat}}$）、LUT 装入片上快存（$C_{\mathrm{lut}} \le M_{\mathrm{fast}}$）以及分块吞吐保持比 $\gamma_{\mathrm{num}} \theta_{\mathrm{bit,max}}^{\mathrm{cand}} \le \gamma_{\mathrm{den}} \theta_{\mathrm{bit,min}}^{\mathrm{nat}}$（$0 < \gamma_{\mathrm{num}} \le \gamma_{\mathrm{den}}$）且消元位操作覆盖分块吞吐折损、拓宽累加器附加位、访存/核验/调度开销与目标单案净收益 $G_{\mathrm{prim}} > 0$——代数推导出：
  1. $0 < K \cdot \operatorname{eliminatedStepUnits19}(a)$；
  2. 主路径位运算严格降低：$C_{\mathrm{bit}}^{\mathrm{prim,UB}} < C_{\mathrm{bit}}^{\mathrm{nat,LB}}$；
  3. 常驻离线资产字节严格缩减：$A_{\mathrm{asset}}^{\mathrm{UB}} < C_{\mathrm{mem}}^{\mathrm{nat,LB}}$；
  4. 单案模型刻度净节省：$\operatorname{costVecCandModelTicksUB19}(b, C^{\mathrm{prim,UB}}) + G_{\mathrm{prim}} \le \operatorname{costVecNatModelTicksLB19}(b, C^{\mathrm{nat,LB}})$。

### 3.3 同任务同批次端到端全口径资源严格占优总定理与 `EXT-5` 分块硅片校准桥接

为诚实连接模型刻度不等式与物理硬件墙钟耗时，外部命题结构体 `CalibratedTiledSiliconObligations20`（`L1355`，`: Prop`，源码中零伪造实例化）在 `GroupE19.ExternalHardwareObligations19` 基础上显式增加目标硬件上分块 GEMM 与编译受控核的实测单位位耗时比核验义务：

$$
\gamma_{\mathrm{num}} \cdot \theta_{\mathrm{bit,measured}}^{\mathrm{cand}} \le \gamma_{\mathrm{den}} \cdot \theta_{\mathrm{bit,measured}}^{\mathrm{nat}}.
$$

**候选定理 3.5（白盒编译受控图同任务成功率与同批次全口径资源严格占优定理，`compiledControlledSameBatchResourceDominance20` `L1608`）**：在任意非空批次 `batch : List Case`（$|\mathrm{batch}| > 0$）与具体拼接编译受控图 `gCompiled = gTrunk ++ mkGrammarHeadNodes19 ...` 上，当上述白盒结构消元前提、内存容量前提及批次摊销条件
$$
T_{\mathrm{off}}^{\mathrm{UB}}(\mathrm{sp}, b) + N_{\mathrm{fb}}(\mathrm{batch}) \cdot P_{\mathrm{fb}}^{\mathrm{excess}} + N_{\mathrm{hold}}(\mathrm{batch}) \cdot P_{\mathrm{hold}}^{\mathrm{net}} < N_{\mathrm{prim}}(\mathrm{batch}) \cdot G_{\mathrm{prim}}
$$
（可由候选定理 `chebyshevDischargesBatchAmortization20` `L1847` 直接经二阶矩越盒上界 $N_{\mathrm{fb}}(R+1)^2 \le M_{2,\mathrm{batch}}$ 消解）成立时，在同一批次上同时保证：
1. **受检数组盒内执行健全性**：批次内每例主路径案件满足 `WellFormedDAG19 = true`、`AllNodesInDomainBox19 = true`，且数组输出与参考语义 `evalMulti19` 逐点一致；
2. **同批次三分支分母守恒与真实任务达标数不退化**：$N_{\mathrm{prim}} + N_{\mathrm{fb}} + N_{\mathrm{hold}} = |\mathrm{batch}|$，且 $\mathrm{teacherSuccess} \le \mathrm{studentSuccess}$；
3. **偏序硬门禁与防漏计保证**：`MemGate19`、`HumanNonIncrease19` 及 `leCostVec19 nativeTeacherCaseCostLB20 fallbackFullRescueCaseCostUB20` 同时成立；
4. **同批次十项全口径模型总成本严格占优**：
   $$
   T_{\mathrm{off}}^{\mathrm{UB}}(\mathrm{sp}, b) + \sum_{c \in \mathrm{batch}} \operatorname{costVecCandModelTicksUB19}\bigl(b, C_{\mathrm{incurred}}(c)\bigr) < \sum_{c \in \mathrm{batch}} \operatorname{caseNativeTicksLB20}(\mathrm{sp}, b, c);
   $$
5. **有条件目标硅片墙钟严格占优（`EXT-5` 条件蕴涵）**：对任意满足 `CalibratedTiledSiliconObligations20 b gammaNum gammaDen obs` 及单案包络夹逼的目标硬件实测记录 `obs`，必有 `obs.layerTag = .engineeringEmpirical`、分块吞吐比受控，且实测总耗时（含一次性离线编译摊销）严格低于原生教师实测总耗时。

### 3.4 显式标记 `.syntheticModelWitness` 的 16 案非空编译见证及其认识论边界

候选定理 `compiledControlledResourceDominanceWitness20`（`L2042`，基于案例归纳类型 `WitnessCase20` `L1909`）在具体 4 节点受检编译图 `witnessCompiledDAG20`（词表从 $V = 256$ 切片至 $u_{\mathrm{act}} = 2$，主干乘加从 $16$ 裁剪至 $4$，`int16` 精度，工作盒 `[-1024, 1024]`）与 16 案批次（`14` 例盒内主路径 `#[10, -5] -> some #[10, -5, 35, -39]`，其中 `1` 例纠正教师错误使达标数满足 `14 < 15`；`1` 例重尾越盒 `#[5000, -5] -> none` 承担全额 256 行原生回退救援 `1,666,168` 刻度；`1` 例未决合法挂起）上完成全前提相容性实例化：候选离线加 16 案总模型成本上界为 `2,946,524` 刻度，严格低于原生教师 16 案总成本下界 `4,147,446` 刻度。

**严格认识论边界声明**：该见证显式携带 `GroupE19.SyntheticModelTag19.syntheticModelWitness` 标签，仅用于证明 `compiledControlledSameBatchResourceDominance20` 的全部结构、数值与批次摊销前提在数学上非空相容，**绝不冒充真实业务案件分布频率或目标物理硅片实测基准**；真实硬件墙钟加速仍严格以目标机器满足 `CalibratedTiledSiliconObligations20`（`EXT-5`）实测核验为前提。

---

## 4. `GeneralizationCost20.lean` 公开声明与候选定理逐行映射表

以下映射表精确对应 `GeneralizationCost20.lean`（共 `2,137` 行，含 `18` 条顶层第 0 列公开 `theorem` 声明及全部配套公开结构体/归纳类型/计算定义）：

| 章节 | Lean 声明名称 | 类别 | 行号 | 核心数学内容 |
|---|---|---|---|---|
| §1 | `centeredBox20` | `def` | `L9` | 对称整数域盒 $[c - R, c + R]$ 构造 |
| §1 | `boxCenteredBreach20` | `def` | `L13` | 单维越盒布尔指示 $\mathbb{I}(\|x - c\| > R)$ |
| §1 | `multiCoordBoxBreach20` | `def` | `L18` | 多维规格列表联合越盒布尔指示 |
| §1 | `centeredBoxCheckIffNoBreach20` | `theorem` | `L26` | `checkDomainBoxes19` 单盒通过与零越盒精确等价 |
| §1 | `multiCoordBoxCheckIffNoBreach20` | `theorem` | `L35` | 多维 `checkDomainBoxes19` 通过与零联合越盒精确等价 |
| §1 | `weightedSqDevSum20` | `def` | `L77` | 有限分布清分母加权二阶中心矩 $\sum w(u)(X(u)-c)^2$ |
| §1 | `weightedSqDevSumNonneg20` | `theorem` | `L107` | 加权二阶中心矩恒非负 |
| §1 | `openInputBoxBreachRateBound20` | `theorem` | `L194` | 开放输入离散/连续 Chebyshev 越盒率上界与无独立性期望成本严格占优 |
| §1 | `anyFeatureBreach20` | `def` | `L262` | 多特征同半径底界联合越盒指示 |
| §1 | `multiFeatureSqDevSum20` | `def` | `L268` | 多特征加权二阶中心矩总和 |
| §1 | `multiCoordUnionChebyshevExpectedSaving20` | `theorem` | `L341` | 多维联合 Chebyshev 越盒上界与协方差安全期望资源占优 |
| §1 | `calibratedQuantileEnvelopeExpectedSaving20` | `theorem` | `L390` | 清分母有理分位数越盒包络下的期望资源占优 |
| §1 | `shiftCalibratedDAG20` | `def` | `L419` | 校准于 `[-100, 100]` 的 2 节点受检 `MultiDAG19` 实例 |
| §1 | `shiftTwoTierLegalSpec20` | `def` | `L437` | 常规/重尾双层法定审查独立规范 `TrueTaskSpec19` |
| §1 | `shiftGuardedSelectedAction20` | `def` | `L457` | 基于 `evalMultiArrayChecked19` `some/none` 的守卫回退动作分派器 |
| §1 | `heavyTailCovariateShiftFlipsResourceCounterexample20` | `theorem` | `L476` | 重尾协变量漂移使期望成本从 `800 < 2100` 翻转为 `4400 > 3900` 且保持 $100\%$ 零误判安全 |
| §2 | `denseUnprunedCandCostLB20` | `def` | `L626` | 无词表切片、无主干裁剪密集受控图七分量成本下界 |
| §2 | `denseNativeSerialBatchUB20` | `def` | `L639` | 原生零重叠串行批次模型刻度上界 |
| §2 | `denseControlledBatchLB20` | `def` | `L646` | 密集受控图含缓存感知 LUT 与盒核验的批次模型刻度下界 |
| §2 | `denseUnprunedControlledGraphStrictlyCostlier20` | `theorem` | `L662` | 无结构裁剪密集受控图在一切 $N \ge 1$ 上满足对偶严格慢化 `natUB < candLB` |
| §2 | `denseUnprunedConcreteDAGCostlierWitness20` | `theorem` | `L757` | 无裁剪 `int16` 密集受控图具体退化见证（`304,072 < 312,904`） |
| §2 | `TiledGemmHardwareConstant20` | `structure` | `L782` | 密集分块 GEMM 与不规则 DAG/LUT 硬件吞吐常数比 $\kappa_{\mathrm{tile}}$ 模型 |
| §2 | `natTiledOverlapWallClockUB20` | `def` | `L792` | 原生分块 GEMM 双缓冲重叠墙钟上界 |
| §2 | `natTiledSerialWallClockUB20` | `def` | `L798` | 原生分块 GEMM 零重叠串行墙钟上界 |
| §2 | `candIrregularRooflineWallClockLB20` | `def` | `L803` | 候选不规则 DAG 并发 Roofline 墙钟下界 |
| §2 | `tiledGemmThroughputConstantInversionCounterexample20` | `theorem` | `L821` | 算术/位操作/访存字节全降至 $60\%$ 在 $\kappa_{\mathrm{tile}} = 4$ 下仍全批次墙钟倒挂（`100 < 200 < 240`） |
| §2 | `tiledThroughputBarrierIff20` | `theorem` | `L881` | 分块硬件吞吐常数门槛 $\kappa_{\mathrm{tile}} C_{\mathrm{cand}} < C_{\mathrm{nat}}$ 充要刻画与反转区定理 |
| §3 | `WhiteBoxCompiledCostSpec20` | `structure` | `L924` | 白盒编译受控图结构消元与十项线上线下全口径成本规格 |
| §3 | `WhiteBoxCompiledCostSpec20.toPrimaryGrammarArch20` | `def` | `L975` | 白盒编译规格向 `GroupE19.GrammarDotArch19` 主路径架构投影 |
| §3 | `frontAndOpReceiptStepCost20` | `def` | `L1015` | 单步前端量化与操作绑定回执核验成本向量 |
| §3 | `terminalReplayCheckCost20` | `def` | `L1025` | 单案终态因果重放与法定目标检验成本向量 |
| §3 | `primaryCompiledCaseCostUB20` | `def` | `L1037` | 白盒编译主路径单案全口径 `CostVec19` 上界 |
| §3 | `nativeTeacherCaseCostLB20` | `def` | `L1045` | 原生教师单案不可约 `CostVec19` 下界 |
| §3 | `whiteBoxOfflineCostUB20` | `def` | `L1050` | 一次性白盒编译与静态核验离线成本 `OfflineCost19` 上界 |
| §3 | `whiteBoxOfflineTicksUB20` | `def` | `L1054` | 一次性白盒编译离线模型刻度上界 |
| §3 | `fullVocabNativeRescueStepUB20` | `def` | `L1059` | 回退路径全词表 $V$ 行未剪枝原生精度单步救援成本上界 |
| §3 | `fallbackFullRescueCaseCostUB20` | `def` | `L1089` | 含沉没主路径尝试、修复路由、$K$ 步全词表救援与重放的回退单案全额上界 |
| §3 | `nativeTeacherLB_le_fallbackFullRescueUB20` | `theorem` | `L1098` | $K > 0$ 时回退全额救援上界在全部 7 维上恒支配原生教师下界 |
| §3 | `CompiledBatchCaseKind20` | `inductive` | `L1159` | 同批次三类有效结局分类（盒内主路径 / 全额回退救援 / 合法人工挂起） |
| §3 | `countCompiledKind20` | `def` | `L1166` | 批次按结局类别计数函数 |
| §3 | `countTrueTaskSuccess20` | `def` | `L1174` | 批次独立法律任务 `TrueTaskSpec19` 达标案件计数函数 |
| §3 | `compiledBatchOutcomeConservation20` | `theorem` | `L1179` | 同批次三结局计数精确守恒等于 `batch.length` |
| §3 | `studentTrueTaskSuccessDominatesTeacher20` | `theorem` | `L1209` | 同批次学生真实任务达标数不低于教师，且纠正任意教师违规时严格更高 |
| §3 | `caseNativeTicksLB20` | `def` | `L1265` | 按案件类别计取的原生基线单案模型刻度下界 |
| §3 | `caseCandEnvelopeTicksUB20` | `def` | `L1274` | 按案件类别计取的候选单案包络模型刻度上界 |
| §3 | `CalibratedTiledSiliconObligations20` | `structure` | `L1355` | 扩展 `EXT-5` 外部目标硅片与分块 GEMM 吞吐常数比实测校准义务（`: Prop`） |
| §3 | `whiteBoxStructuralEliminationClearsPrimaryGain20` | `theorem` | `L1377` | 由词表切片与低秩/窗口裁剪纯代数导出位操作缩减、资产缩减与单案模型净收益 |
| §3 | `compiledControlledSameBatchResourceDominance20` | `theorem` | `L1608` | 白盒编译受控图同任务成功率不退化、同批次十项全口径成本严格占优及 `EXT-5` 实机条件占优总定理 |
| §3 | `chebyshevDischargesBatchAmortization20` | `theorem` | `L1847` | 由二阶矩 Chebyshev 越盒计数上界直接消解批次摊销不等式 |
| §3 | `WitnessCase20` | `inductive` | `L1909` | 16 案合成编译见证案件原型载体 |
| §3 | `compiledControlledResourceDominanceWitness20` | `theorem` | `L2042` | 显式标记 `.syntheticModelWitness` 的 16 案具体编译见证（达标数 `14 < 15`，总成本 `2,946,524 < 4,147,446`） |
