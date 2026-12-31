# `TransformerStackDAG20`：白盒文本 Transformer 全栈到有界多父图 `MultiDAG19` 的可执行有限编译、门控前馈交叉扰动包络与跨层裕度衔接理论

- **模块文件**：`research/transfer_unified/TransformerStackDAG20.lean`（共 `5067` 行，`73` 项公开声明，含 `15` 条公开定理声明）
- **前置导入**：`import Closure19`（传递承接 `Spine19`、`GroupA19`–`GroupF19` 及既有基线模块）
- **下游消费模块**：`Closure20`
- **候选源码与验证门禁口径**：纯 Lean `4.30.0` `Init` 核心库候选形式化源码；单一顶层 `namespace TransformerStackDAG20 .. end TransformerStackDAG20`；零外部库导入，零未证占位前提，全部 `15` 条公开定理声明、可执行有限构造、手算正反例与闭式复杂度界均附自包含候选证明项（本地静态门禁预检已验；形式化内核机证状态以远端 `lean-4.30.0-linux` CI 实测日志为准，远端 CI 完结前记为候选源码/CI待验 `not_run`）。

---

## 一、理论定位与白盒全栈编译缺口闭合综述

在既有有界转移网络基座（`Spine19`、`GroupA19`–`GroupF19`、`Closure19`）中，端到端联合证书将候选多父有向无环图 `g : MultiDAG19` 与结构逼近残差上界作为外部传入参数，尚未给出从完整白盒授权文本 Transformer（含词嵌入投影、二维旋转位置编码 RoPE、单次共享二分开方 LayerNorm、多头/窗口地标平移 Softmax 注意力、残差连接、SwiGLU/GeLU 门控前馈子网、末层归一化及限定法律任务输出切片头 $W_{U_{\mathrm{law}}}$）到单一良构拓扑图 `MultiDAG19` 的可执行有限编译器，亦未将各层白盒权重与折线网格算出的局部算子偏差经跨词、跨层耦合递推直接衔接至独立法律任务裕度 $\Delta_{\mathrm{margin}}$。`TransformerStackDAG20.lean` 从四个层面闭合该构造链：

1. **模块化多父图拼接代数与独立子图无损嵌入器（§1，`L400`–`L884`）**：
   证明 `wellFormedDAGFrom19`、`allStepsInBoxLoop19`、`totalParentEdges19`、`totalKnots19` 与 `dagArrayExecCost19.lutBytes` 在子图拼接 `g1 ++ g2` 下的同态可加律（`modularDAGBlockComposition20`）；构造前端词嵌入投影编译器 `compileEmbeddingStage20`（`L450`）以及通用独立子图嵌入器 `spliceSubDAGNodes20`（`L623`），将任意独立良构注意力子图无损重定位至全栈偏移 `baseIdx` 且逐节点保持精确求值语义。
2. **SwiGLU / GeLU 门控前馈子网有限编译、域盒驻留与双线性交叉 Lipschitz 包络（§2，`L936`–`L2031`）**：
   给出白盒矩阵分解残差核验器 `certifyMatrixResidualLinf20`（精确矩阵自身残差恒为 $0$，低秩近似 $AB$ 给出闭式 $\ell_\infty$ 算子残差界）；将门控前馈算子 $W_{\mathrm{down}}(\phi_{\mathrm{act}}(W_{\mathrm{gate}} h) \odot (W_{\mathrm{up}} h))$ 精确编译为 5 级原始 `MultiNode19` 序列 `compileSwiGLUFFNToDAG20`（`L1138`），证明其良构性、精确规模 $(4D_{\mathrm{ff}}+D_{\mathrm{out}}, (2D_{\mathrm{in}}+D_{\mathrm{out}}+3)D_{\mathrm{ff}}, D_{\mathrm{ff}}|\mathcal{K}_{\mathrm{act}}|)$、域盒保持与双父 Hadamard 乘积交叉扰动界 $|g^\star u^\star - \hat{g}\hat{u}| \le |\hat{g}|\delta_u + |\hat{u}|\delta_g + \delta_g\delta_u \le M_g\delta_u + M_u\delta_g + \delta_g\delta_u$。
3. **二维平面 RoPE 子图、共享二分开方 LayerNorm 桥接与全栈 $L$ 层 $S$ 词有限编译器（§3–§4，`L2495`–`L4184`）**：
   构造跨 $S$ 词二维旋转位置编码编译器 `compileSeqRoPE20`（衔接 `GroupC19.RoPE2D19` 三角量化漂移界）、跨 $S$ 词 LayerNorm 子图编译器 `compileSeqLayerNorm20`（衔接拓宽位宽 `layerNormAccBits19 bw kBits` 下单次共享 $O(D + \mathrm{accBits})$ 二分整数开方 `Spine19.fullLayerNormVecFast19`）、模块化注意力子图契约 `AttnSubgraphCert20`（同时支持 `mkSplicedAttnSubgraph20` 外部注意力子图嵌入与内置分母恒正平移 Softmax 注意力构造器 `mkBuiltinShiftedSoftmaxAttnBuilder20`），以及全栈编译器 `compileFullTransformerStackToMultiDAG20`（`L3890`），并在 `compiledStackIsWellFormedDAG20`（`L4184`）中推导 `WellFormedDAG19 = true`、`IsTopologicalDAG19 = true` 与 $(|V|, |E|, K_{\mathrm{LUT}}, B_{\mathrm{LUT}}, \mathrm{stackAccBits20})$ 精确闭式公式。
4. **跨词跨层误差递推衔接任务裕度定理与深层增益指数爆炸反例（§5–§6，`L4336`–`L4951`）**：
   由各层白盒参数直接算出块增益与局部偏差 $(\Lambda_\ell, \delta_\ell) = \operatorname{computeLayerGainAndDefect20}(\mathrm{layer}_\ell, e_{\mathrm{cap}})$ 及总输出头误差界 $E_{\mathrm{stack}} = \operatorname{computeStackTotalError20}(\mathrm{spec}, e_{\mathrm{front}}, e_{\mathrm{cap}})$（零黑盒 `epsUnreal` 假设），证明当 $2(E_{\mathrm{stack}} + \varepsilon_{\mathrm{src}\to G^\star}) < \Delta_{\mathrm{margin}}$ 时，零默认受检数组求值 `evalMultiArrayChecked19` 的 `argmaxMenu19` 必命中 `GroupA19.TrueTaskSpec19` 可行动作集；反之，构造每层局部偏差极小（$\delta_\ell = 1$）但跨层残差增益 $\Lambda = 2$ 的 $L$ 层受检 `MultiDAG19` 反例 `uncontrolledDepthGainBlowsUpMarginCounterexample20`（`L4951`），证明终端误差 $\sum_{\ell=0}^{L-1} 2^\ell = 2^L - 1$ 随层数指数爆炸并击穿任意给定正任务裕度、翻转最终法律动作。

---

## 二、核心数学公式、严格定理推导、手算正反例与复杂度分析

### 2.1 SwiGLU / GeLU 门控前馈编译与双线性交叉扰动包络（§2）

对输入维数 $D_{\mathrm{in}}$、中间门控维数 $D_{\mathrm{ff}}$、输出维数 $D_{\mathrm{out}}$ 的门控前馈子网：
$$\operatorname{FFN}(h) = \Delta.\mathrm{nearest}_{S_{\mathrm{down}}}\Bigl(b_{\mathrm{down}} + W_{\mathrm{down}} \bigl(\hat{\phi}_{\mathrm{act}}(\Delta.\mathrm{nearest}_{S_{\mathrm{gate}}}(b_{\mathrm{gate}} + W_{\mathrm{gate}} h)) \odot_{S_{\mathrm{mul}}} \Delta.\mathrm{nearest}_{S_{\mathrm{up}}}(b_{\mathrm{up}} + W_{\mathrm{up}} h)\bigr)\Bigr).$$
- **五级拓扑图展开（`compileSwiGLUFFNToDAG20`，`L1138`）**：
  1. `gateProj`：$D_{\mathrm{ff}}$ 个 `.affineDot` 节点（偏移 `baseIdx .. baseIdx + dFF - 1`）；
  2. `gateAct`：$D_{\mathrm{ff}}$ 个构造性折线 `.pwlUnary` 节点（偏移 `baseIdx + dFF .. baseIdx + 2*dFF - 1`，折点表 $\mathcal{K}_{\mathrm{act}}$）；
  3. `upProj`：$D_{\mathrm{ff}}$ 个 `.affineDot` 节点（偏移 `baseIdx + 2*dFF .. baseIdx + 3*dFF - 1`）；
  4. `hadamardMul`：$D_{\mathrm{ff}}$ 个双父 `.elemMul` 节点（偏移 `baseIdx + 3*dFF .. baseIdx + 4*dFF - 1`）；
  5. `downProj`：$D_{\mathrm{out}}$ 个 `.affineDot` 节点（偏移 `baseIdx + 4*dFF .. baseIdx + 4*dFF + dOut - 1`）。
  精确图规模（`compileSwiGLUFFNToDAG20_wellFormed_and_complexity`，`L1205`）：
  $$|V_{\mathrm{FFN}}| = 4 D_{\mathrm{ff}} + D_{\mathrm{out}}, \qquad |E_{\mathrm{FFN}}| = (2 D_{\mathrm{in}} + D_{\mathrm{out}} + 3) D_{\mathrm{ff}}, \qquad K_{\mathrm{FFN}} = D_{\mathrm{ff}} |\mathcal{K}_{\mathrm{act}}|.$$
- **双线性交叉 Lipschitz 分解（`swiGLUHadamardCrossLipschitzBound20`，`L1886`）**：
  由二阶精确恒等式 $g^\star u^\star - \hat{g}\hat{u} = \hat{g}(u^\star - \hat{u}) + \hat{u}(g^\star - \hat{g}) + (g^\star - \hat{g})(u^\star - \hat{u})$，当 $|g^\star - \hat{g}| \le \delta_g$、$|u^\star - \hat{u}| \le \delta_u$ 且候选激活驻留于认证盒 $|\hat{g}| \le M_g,\ |\hat{u}| \le M_u$ 时：
  $$|g^\star u^\star - \hat{g}\hat{u}| \le |\hat{g}|\,\delta_u + |\hat{u}|\,\delta_g + \delta_g \delta_u \le M_g \delta_u + M_u \delta_g + \delta_g \delta_u.$$
  进一步在输入扰动包络 $0 \le e_{\mathrm{in}} \le e_{\mathrm{cap}}$ 下，将二次项 $(\Lambda_{\mathrm{act}} e_{\mathrm{in}} + \delta_{\mathrm{act}})(\Lambda_{\mathrm{up}} e_{\mathrm{in}} + \delta_{\mathrm{up}})$ 上界化为一次仿射包络，导出闭式整数增益 $\Lambda_{\mathrm{ffn}} = \operatorname{swiGLUFFNGainLambda20}(\mathrm{spec}, e_{\mathrm{cap}})$ 与局部偏差 $\delta_{\mathrm{ffn}} = \operatorname{swiGLUFFNLocalDelta20}(\dots)$（`compiledSwiGLUFFNLocalPerturbationBound20`，`L2031`）。

### 2.2 全栈 $L$ 层 $S$ 词编译闭式复杂度与拓宽累加器位宽（§3–§4）

对序列长度 $S = \mathrm{seqLen}$、隐藏维数 $D = \mathrm{dModel}$、前馈维数 $D_{\mathrm{ff}} = \mathrm{dFF}$、前端输入槽数 $N_{\mathrm{in}}$、层数 $L$ 及法律任务活跃动作数 $u_{\mathrm{act}} = |U_{\mathrm{law}}|$，`compileFullTransformerStackToMultiDAG20`（`L3890`）产出的单一拓扑图满足（`compiledStackIsWellFormedDAG20`，`L4184`）：
$$|V| = (N_{\mathrm{in}} + SD) + \sum_{\ell=0}^{L-1} \bigl(S(10D + 4D_{\mathrm{ff}} + 4) + V_{\mathrm{attn},\ell}\bigr) + (3D + 2) + u_{\mathrm{act}},$$
$$|E| = SD \cdot N_{\mathrm{in}} + \sum_{\ell=0}^{L-1} \Bigl(2S(D^2 + 5D + 1) + S(4\lfloor D/2\rfloor + (D \bmod 2)) + 4SD + S(3D+3)D_{\mathrm{ff}} + E_{\mathrm{attn},\ell}\Bigr) + (D^2 + 5D + 1) + u_{\mathrm{act}} D,$$
$$K_{\mathrm{LUT}} = \sum_{\ell=0}^{L-1} \Bigl(S(|\mathcal{K}_{\mathrm{LN1},\ell}| + |\mathcal{K}_{\mathrm{LN2},\ell}| + D_{\mathrm{ff}}|\mathcal{K}_{\mathrm{FFN},\ell}|) + K_{\mathrm{attn},\ell}\Bigr) + |\mathcal{K}_{\mathrm{LN,final}}|, \qquad B_{\mathrm{LUT}} = 2 K_{\mathrm{LUT}} (\lfloor \mathrm{accBits}/8 \rfloor + 1),$$
其中统一多精度拓宽累加器位宽：
$$\operatorname{stackAccBits20}(\mathrm{bw}, \mathrm{fanBits}, \mathrm{kBits}) := \max(2\,\mathrm{bw} + \mathrm{fanBits} + 1,\ \mathrm{bw} + 2\,\mathrm{kBits} + 2) > \mathrm{bw},$$
同时覆盖全体点积/乘法累加器防溢出位宽 `dotAccBits19` 与共享二分开方 LayerNorm 方差被开方数防溢出位宽 `layerNormAccBits19`。

### 2.3 跨层跨词误差传播衔接法律任务裕度与深层指数爆炸手算反例（§5–§6）

1. **正向裕度衔接主定理（`compiledStackCrossLayerErrorMeetsMargin20`，`L4495`）**：
   设第 $\ell$ 层两部分残差子块（`LN1 -> RoPE -> Attention -> Res1` 与 `LN2 -> SwiGLU -> Res2`）由白盒参数算出 $(\Lambda_\ell, \delta_\ell) = \operatorname{computeLayerGainAndDefect20}(\mathrm{layer}_\ell, e_{\mathrm{cap}})$，满足跨 $S$ 词耦合递推 $E_{\ell+1} = \Lambda_\ell E_\ell + \delta_\ell$，并经末层 LayerNorm 与法律任务输出切片头 $W_{U_{\mathrm{law}}}$ 汇聚为闭式可算总误差 $E_{\mathrm{stack}} = \operatorname{computeStackTotalError20}(\mathrm{spec}, e_{\mathrm{front}}, e_{\mathrm{cap}})$。当受检数组求值 `evalMultiArrayChecked19 fullDAG inputs = some outArr` 成功且可检验算术条件
   $$2\bigl(E_{\mathrm{stack}} + \varepsilon_{\mathrm{src}\to G^\star}\bigr) < \Delta_{\mathrm{margin}}$$
   成立时，编译后图在每个活跃法律动作头 $a \in U_{\mathrm{law}}$ 上的得分偏差恒 $\le E_{\mathrm{stack}}$，与真实规范效用 `muTrue` 的偏差恒 $\le E_{\mathrm{stack}} + \varepsilon_{\mathrm{src}\to G^\star}$，故 `Closure19.argmaxMenu19` 必落入可行集 `viable` 并满足 `GroupA19.SatisfiesTrueTask19 = true`。
2. **手算深层增益指数爆炸反例（`uncontrolledDepthGainBlowsUpMarginCounterexample20`，`L4951`）**：
   构造 $L$ 层受控图 `compileGain2BlowupDAG20 L`：节点 `0` 为常数局部偏差源 $1$，节点 `1` 为初值 $\hat{x}_0 = x_0^\star = 0$，第 $\ell$ 层汇聚节点 `2 + l` 计算 `.residualAdd [1+l, 1+l, 0]`（即每层局部偏差极小 $\delta_\ell = 1$，跨层残差雅可比增益 $\Lambda = 2$，真实零偏差网络输出恒为 $x_L^\star = 0$）。
   - **手算数值（以 $\Delta_{\mathrm{margin}} = 10,\ L = 4$ 为例）**：
     * 单层局部偏差仅 $\delta_\ell = 1 \ll 10$；若误按无增益线性累加估计 $L \cdot \delta = 4 \times 1 = 4 < 10$，会误判裕度安全；
     * 实际受检数组求值轨迹为 $\hat{x}_0 = 0 \to \hat{x}_1 = 1 \to \hat{x}_2 = 3 \to \hat{x}_3 = 7 \to \hat{x}_4 = 2^4 - 1 = 15 > 10$；
     * 在双动作法律菜单 $\{0 = \text{合规动作} (\mu^\star = 10),\ 1 = \text{违规动作} (\mu^\star = 0)\}$ 上，候选得分变为 $(\hat{\mu}(0), \hat{\mu}(1)) = (10, 15)$，`argmaxMenu19` 由动作 `0` 翻转为违规动作 `1`，导致 `SatisfiesTrueTask19 Closure19.twoActionCouplingSpec19 true [1] = false`；
   - 一般地，对**任意**正任务裕度 $\Delta_{\mathrm{margin}} > 0$，取深度 $L = \Delta_{\mathrm{margin}} + 1$ 即可严格证明 $\Delta_{\mathrm{margin}} < 2^{\Delta_{\mathrm{margin}}+1} - 1$，在 `WellFormedDAG19 = true` 且 `evalMultiArrayChecked19` 全部通过的前提下击穿裕度并翻转动作，从而证伪“单层局部近似误差小即代表深层整网保真”。

---

## 三、`TransformerStackDAG20.lean` 公开声明逐行对照表（共 `73` 项）

| 公开声明名称 | 声明类别 | 精确行号 |
| :--- | :--- | :--- |
| `modularDAGBlockComposition20` | `theorem` | `L400` |
| `lookupTokenEmbeddingTable20` | `def` | `L425` |
| `EmbeddingStageSpec20` | `structure` | `L433` |
| `ValidEmbeddingStageSpec20` | `def` | `L443` |
| `compileEmbeddingStage20` | `def` | `L450` |
| `compileEmbeddingStage20_wellFormed_and_complexity` | `theorem` | `L537` |
| `spliceSingleNode20` | `def` | `L609` |
| `spliceSubDAGNodes20` | `def` | `L623` |
| `spliceSubDAGNodes20_wellFormed_and_eval_eq` | `theorem` | `L884` |
| `rowDiffL120` | `def` | `L936` |
| `maxMatrixRowDiffL120` | `def` | `L942` |
| `certifyMatrixResidualLinf20` | `def` | `L957` |
| `certifyMatrixResidualLinf20_sound_and_zero_self` | `theorem` | `L1008` |
| `maxAffineRowL120` | `def` | `L1056` |
| `SwiGLUFFNSpec20` | `structure` | `L1094` |
| `ValidSwiGLUFFNSpec20` | `def` | `L1116` |
| `compileSwiGLUFFNToDAG20` | `def` | `L1138` |
| `evalSwiGLUFFNRef20` | `def` | `L1187` |
| `compileSwiGLUFFNToDAG20_wellFormed_and_complexity` | `theorem` | `L1205` |
| `compileSwiGLUFFNToDAG20_domainBox_and_semantics` | `theorem` | `L1553` |
| `swiGLUHadamardCrossLipschitzBound20` | `theorem` | `L1886` |
| `swiGLUFFNGainLambda20` | `def` | `L1947` |
| `swiGLUFFNLocalDelta20` | `def` | `L1961` |
| `evalSwiGLUFFNIdeal20` | `def` | `L1983` |
| `compiledSwiGLUFFNLocalPerturbationBound20` | `theorem` | `L2031` |
| `sliceTokenChunk20` | `def` | `L2495` |
| `compileRoPEPairsAux20` | `def` | `L2519` |
| `RoPELayerSpec20` | `structure` | `L2545` |
| `ValidRoPELayerSpec20` | `def` | `L2554` |
| `compileSeqRoPE20` | `def` | `L2671` |
| `compileSeqRoPE20_wellFormed_and_perturbation` | `theorem` | `L2684` |
| `LayerNormBlockSpec20` | `structure` | `L2850` |
| `ValidLayerNormBlockSpec20` | `def` | `L2867` |
| `compileSeqLayerNorm20` | `def` | `L3050` |
| `seqLayerNorm_fastBinarySqrt_bridge20` | `theorem` | `L3061` |
| `AttnSubgraphBuilder20` | `structure` | `L3150` |
| `AttnSubgraphCert20` | `def` | `L3158` |
| `splicedEdgeCount20` | `def` | `L3174` |
| `mkSplicedAttnSubgraph20` | `def` | `L3182` |
| `mkSplicedAttnSubgraph20_cert` | `theorem` | `L3196` |
| `compileBuiltinShiftedAttnAt20` | `def` | `L3253` |
| `mkBuiltinShiftedSoftmaxAttnBuilder20` | `def` | `L3317` |
| `mkBuiltinShiftedSoftmaxAttnBuilder20_cert` | `theorem` | `L3335` |
| `compileResidualAddVec20` | `def` | `L3591` |
| `compileSeqSwiGLUFFN20` | `def` | `L3700` |
| `TransformerLayerSpec20` | `structure` | `L3778` |
| `LegalReadoutHeadSpec20` | `structure` | `L3792` |
| `ValidLegalReadoutHeadSpec20` | `def` | `L3799` |
| `FullTransformerStackSpec20` | `structure` | `L3806` |
| `ValidTransformerLayerSpec20` | `def` | `L3816` |
| `ValidFullTransformerStackSpec20` | `def` | `L3831` |
| `compileTransformerLayer20` | `def` | `L3844` |
| `compileLegalReadoutHead20` | `def` | `L3872` |
| `compileFullTransformerStackToMultiDAG20` | `def` | `L3890` |
| `expectedLayerNodeCount20` | `def` | `L3908` |
| `expectedLayerEdgeCount20` | `def` | `L3912` |
| `expectedLayerKnotCount20` | `def` | `L3920` |
| `expectedStackNodeCount20` | `def` | `L3926` |
| `expectedStackEdgeCount20` | `def` | `L3933` |
| `expectedStackKnotCount20` | `def` | `L3940` |
| `expectedStackLutBytes20` | `def` | `L3945` |
| `stackAccBits20` | `def` | `L3953` |
| `compiledStackIsWellFormedDAG20` | `theorem` | `L4184` |
| `maxTrigListL120` | `def` | `L4336` |
| `maxRoPEPairL120` | `def` | `L4344` |
| `computeLayerGainAndDefect20` | `def` | `L4356` |
| `propagateCrossLayerErrors20` | `def` | `L4377` |
| `computeStackTotalError20` | `def` | `L4385` |
| `CrossLayerCoupledTrace20` | `inductive` | `L4398` |
| `compiledStackCrossLayerErrorMeetsMargin20` | `theorem` | `L4495` |
| `compileGain2BlowupLayersAux20` | `def` | `L4819` |
| `compileGain2BlowupDAG20` | `def` | `L4830` |
| `uncontrolledDepthGainBlowsUpMarginCounterexample20` | `theorem` | `L4951` |
