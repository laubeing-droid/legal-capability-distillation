# Rattle 数值证明的可移用部分

只读锁定 [ZW471/ml-with-rattle 的 main 提交](https://github.com/ZW471/ml-with-rattle/tree/cef6386097e3af175ee212f036ddc4ec6e397e0b) `cef6386097e3af175ee212f036ddc4ec6e397e0b`，按提交读取原文件并逐件计算 SHA-256。根目录 [LICENSE](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/LICENSE) 为 Apache-2.0。这里只比对公开源码中的 Rattle 合同和 AnTT 命题，未运行其构建或导入它的证明项。以下内容不计入本仓 Lean 机检。

## 1　先分清三个命题

**实数导数。** [Attention.antt 216、243、288、324 行](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/crates/rt_tensor/specs/Calculus/Attention.antt#L216-L336) 给出单头实数注意力对值、查询、键的偏导及可微曲线上的联合导数。曲线要求各坐标的变化有相应导数，归一化需要非空可见行。从这些公式可以定位误差传播的读边。不能由导数正确直接推出机器计算接近实数结果。

**局部核的实际计算。** [cpu.rt 1468–1478、1522–1563 行](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/crates/rt_tensor/src/cpu.rt#L1468-L1563) 对打包 QKV 使用正头数、总宽度整除、三类缓冲长度条件。每头按行点积后乘缩放，减最大值、指数、求和、取一次倒数再乘，最后累加值向量。下三角前缀或全行可见。这里的 QKV 打包与 Qwen 分组键值、外部填充掩码及多模态分段没有自动等价关系。

[AttentionFwd.antt 42–104、109–155 行](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/crates/rt_tensor/specs/Calculus/AttentionFwd.antt#L42-L155) 区分整核的总通道上限和行引理的头宽上限。整核要求词元数和总通道各至多 $2^{20}$，QKV 有限且绝对值至多 $2^{15}$，缩放有限且绝对值至多 $2^{10}$。行输出保证要求可见数 $n>0$。设 $h$ 为头宽， $u=2^{-24}$， $M$ 逐键上界取缩放绝对值乘点积各项绝对值之和，不能只看相消之后的分数。写 $G=(2h+7)u(1+M)$， $P_j$ 为精确概率。按[前向规格说明 517–536 行](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/docs/PROVING.md#L517-L536)，列 $c$ 的一条局部绝对误差界为

$$
(30h+11n+128)u(1+M)\sum_jP_j|V_{jc}|
+(2^{11}G^2+2^{-124})\sum_j|V_{jc}|+2^{-128}.
$$

这项只覆盖以已输入 QKV 为起点的核残差。该核把不可见权重写为零，单靠数值很小的有限负掩码不能保证同一语义。前序投影和位置误差还要沿输入扰动传播。

**全图条件定理。** [FloatFinal.antt 664–706 行](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/crates/rt_nn/specs/FloatFinal.antt#L664-L706) 的 `ConcreteHyps` 要求节点顺序、标记、尺寸和值关系，CPU、标量损失、尚无梯度、未释放，叶在 CPU、有限且列表长度吻合，曲线在给定时点遵守前向公式、叶值相符、范围与正余量、算子覆盖以及有向累积界不超过 $2^{125}$。[895–952 行](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/crates/rt_nn/specs/FloatFinal.antt#L895-L952) 的 `graph_float_bound_concrete` 和 `graph_float_chain_concrete` 还要求 `BackwardRan`。结论针对反向后各坐标的梯度误差，链式版本另要求 `needs_below`、`leaves_below`、参数导数、非参数叶不变及各有输入节点沿曲线持续按公式求值，导数误差按速度绝对值加权。该结论没有给出推理 logits 的实际失真，也不证明任意设备上的量化成功。

## 2　接入本仓第 4 项的方法

[表述扰动的记录 14–48 行](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/crates/rt_tensor/specs/Calculus/Perturb.antt#L14-L48) 以逐坐标绝对差为准。给定幅度 $B$、余量 $m>0$，输入差 $d<m$ 时，范围扩大到 $B+d$，余量降至 $m-d$。前向 Lipschitz 结论另要求 $0\le d$、 $2d\le m$ 和相应定义域。取前向项 FB、LF。反向的 JB、LJ 不能代为前向费用。

* 内维 $K$ 的[矩阵乘 371–379 行](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/crates/rt_tensor/specs/Calculus/PerturbMatMul.antt#L371-L379) 给出 $KB^2$ 和 $K(2B+m)$。该常数也能直接复算。单个乘积在两输入均扰动至多 $d$ 时，交叉项界为 $d^2$，两线性项各至多 $Bd$。用 $d\le m$ 并求和即得。若权重固定，可与原稿的具体行绝对和界比较。转用 [cpu.rt 503–516 行](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/crates/rt_tensor/src/cpu.rt#L503-L516) 的 GEMM 残差还须核其打包、顺序、融合乘加、跳过零因子及 `CellHyp`。
* [融合注意力 1235–1251 行](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/crates/rt_tensor/specs/Calculus/PerturbFlow.antt#L1235-L1251) 在尺寸、节点公式及 VJP 等接线条件下，前向常数为 $1+18|s|h(B+m)^2$。这里 $s$ 是缩放。与原稿比较前先统一范数。坐标半径 $d$ 换为 $h$ 维二范数半径可取 $\sqrt h\thinspace d$。
* [逐元素规格 110–126、199–213 行](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/crates/rt_tensor/specs/Calculus.antt#L110-L213) 与 [cpu.rt 195–235 行](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/crates/rt_tensor/src/cpu.rt#L195-L235) 中 sigmoid 与 SiLU 需有限输入且 $x\ge-64$。倒平方根要求正输入。[说明 304–315 行](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/docs/PROVING.md#L304-L315) 的 `RoundsWithin` 指先有一个接近实数的有理数，再舍入到 binary32。例如指数的 52 不能解释为最终 f32 具有 52 位精度。对相对误差 $\eta$、真值绝对值上界 $H$，在渐进下溢且无溢出时，一项保守费为 $\eta H+2^{-24}(1+\eta)H+2^{-150}$，由中间量幅度和两次三角界得到。
* [行运算 603、1299 行](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/crates/rt_tensor/specs/Calculus/PerturbRows.antt#L603-L614) 区分 softmax 和 LayerNorm。[CPU 行规格](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/crates/rt_tensor/src/cpu.rt#L898-L924) 使用固定列序及归一化次序。[LayerNorm](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/crates/rt_tensor/src/cpu.rt#L963-L987) 涉及去均值和正稳定项。其结论不能直接搬给 RMSNorm。原仓明确限制组合定理中的稳定项为正规正数且在 $[2^{-126},2^{20}]$ 内。

## 3　联合误差的新增检查点

可复用的前向原型是 [Compose.antt 395–411、542–544 行](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/crates/rt_tensor/specs/Calculus/Compose.antt#L395-L411) 的 `Exact`、`Computed` 与 [`fwd_close`](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/crates/rt_tensor/specs/Calculus/Compose.antt#L542-L544)。它要求上游位置更早、尺寸和公式一致、范围合格、叶精确和核残差已证。[逐节点递推 745–755 行](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/docs/PROVING.md#L745-L755) 用父项误差最大值 $d_i$，本节点支出 $L_i d_i+\kappa_i(d_i)$。只在相同数学算子、相同单位、覆盖两路的有效范围上才能据此给出本项目的条件推论。

把该接口与 [Interval 第 5–6 节](Interval.md) 对齐。在已核定的公共输入上，令 $r_j$ 覆盖每个父节点两路物理值的差，叶不相同时单列该差。取 $d_i=\max_j r_j$，逐点验证 $2d_i\le m_i$。将实际核与细格核各自在其本地输入处的残差记为 $\rho_i,\sigma_i$。两边各插入一次理想公式得

$$
r_i=L_i d_i+\rho_i+\sigma_i.
$$

由拓扑次序归纳，这一值覆盖该位置差。它是坐标口径的另一种上界，可与原逐边和式在两者都合法时取较小者，不能把两种界重复收费。实际浮点结果须先独立确认为有限值，数值投影有界不充分，见[原说明 725–737 行](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/docs/PROVING.md#L725-L737)。

若末端使用本仓分数单位，接口费为 $r_{\rm out}+\lfloor q/2\rfloor/q$。再加 `Interval.floatBound` 的 `fradius` 和原联合链的 $A+\operatorname{radiusAt}$。这里必须对应同一图、同一前缀及同一候选。若具体算子的核残差已用于 $\sigma_i$，不另作一次本地舍入重复收取。当前 Lean 证明涵盖从模拟的格式读写与定点到混合分数的部分。真实实现至模拟格式的这条前向界仍属条件纸证。

**剩余边界。** [PROVING 1012–1052 行](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/docs/PROVING.md#L1012-L1052) 明列 CUDA 与 cuBLAS 不在该 CPU 证明范围，真实模型的幅度、余量、叶数据、设备和形状须另核，最坏界随深度指数增长。作者明确列出 mnist_mlp、mnist_flow 和 tiny_shakespeare 在现实权重下难以满足所列假设。即使在同样标称的 binary32 上，也不能从规格一致推断另一库采用同一初等函数、归约或冲零策略。本文未找到能覆盖本项目门控递归状态写回、分块次序、异构格式及外部回执的一条现成原定理。应保留本仓的逐拍写回费与证据契约，禁止把原仓梯度结论直接当作本仓模型的验收结果。

## 4　原件指纹

按下列相对路径，以冻结提交的 GitHub 原始文件字节计算 SHA-256。这里只保存标识和校验值。

~~~text
727f32d994b24fa93c4f391b4b74cd873da5771cd5defed11dec134f3129d992  LICENSE
7a6832e2b4fe9a76f2708a2b0df669465180b1867e39218d9ae44189c314638a  crates/rt_nn/specs/FloatFinal.antt
619a39b3f6f448e3194e4934b5ffd73276899bcff17e6ffdc4fa0f6f4f69ae03  crates/rt_tensor/specs/Calculus/Attention.antt
158ad1cb3373ab0419234893cfa68bf3055c25a0a0cd8164e3dbf59e8b35b541  crates/rt_tensor/specs/Calculus/AttentionBwd.antt
0220af9b4dd6a9f4e3abf4e2839c287c2490db7ca459193870086e3d13754a90  crates/rt_tensor/specs/Calculus/AttentionFwd.antt
d75a04507d9681cdc4c22e289426c3fa872b286ecf96c845140a4ef9e0199b35  crates/rt_tensor/specs/Calculus/Compose.antt
614114265e68254e78f179617a9d69f53750e815c08833cf772ea39fe0795176  crates/rt_tensor/specs/Calculus/FloatFlow.antt
884e5f7a2dfb6643276f9a597f0973b3bccabcea6db7bf9363bfa783a2e0452a  crates/rt_tensor/specs/Calculus/LayerNormFwd.antt
b95f4c6a3351d8ff612ff7e0c625a21a914788b404d71f125477d0f7ed04be24  crates/rt_tensor/specs/Calculus/NodesCausal/Perturb.antt
b85ef0d3ff9e5f6ae8255c00905d17c2d0a1420f2a3953f0503827d5c2d662bb  crates/rt_tensor/specs/Calculus/NodesCausal.antt
20cb2f0e69e75da68e8ec90e568890ee27f7050309aa9e4bd286927a9d28dcac  crates/rt_tensor/specs/Calculus/NodesFlow/FloatAttn.antt
55c11219f2e3767cf86049f30bb872ab3215ec8a81293f738a3b062718e0e7bd  crates/rt_tensor/specs/Calculus/NodesFlow/Perturb.antt
f24105f2404ab8aa734b2d229da09aebb5bd5fcce04fbf8e4aec5ddf72438ab4  crates/rt_tensor/specs/Calculus/NodesPermute/Perturb.antt
3c927e9f6693c8e54749dab3f8fae714e22a218825f75067455cd0f552666cc0  crates/rt_tensor/specs/Calculus/Perturb.antt
c3e325d28014cba943accbc271a58021791386e30b443441bbca38d0d70884bb  crates/rt_tensor/specs/Calculus/PerturbBinary.antt
08e868fce882a213e296b00de9e4d618ee84b613019f04a814f9aca26dc926a5  crates/rt_tensor/specs/Calculus/PerturbBinaryLemmas.antt
e4a1c24c03d51c935757c84039701526c57f1de4fe372bd30cd6c27ef3c1558a  crates/rt_tensor/specs/Calculus/PerturbFlow.antt
c881c7f214e50a57dd3d31dbf218aab51719112649d30e581b5c46989582f058  crates/rt_tensor/specs/Calculus/PerturbLinear.antt
57e0e1e8f7c6201fa45e703bfc150f396495580a1d1dde0c91b239ee7b6da13c  crates/rt_tensor/specs/Calculus/PerturbMatMul.antt
eb2838450d5e195fdb864cb30bba0eec69fb40a1e70c3c885d0d65b3fbe3c278  crates/rt_tensor/specs/Calculus/PerturbRows.antt
40e02dccb43a08e9c868875a350f37d6964b950a76e7027475b297b0fb95f7c7  crates/rt_tensor/specs/Calculus/PerturbRowsInst.antt
b4524fbe2560ff9d436e412df2419ea3f9b85f5e24f3e2062ba18a48e8e1b4e3  crates/rt_tensor/specs/Calculus/PerturbUnary.antt
00f1386f3f1db6e623a0b67d869576696e2f08204c80dda5b12322e5ca075cd4  crates/rt_tensor/specs/Calculus/PerturbUnaryReal.antt
d2b688fca498033b895056b489fdea05fa457a354919c4116eebd449d0d43174  crates/rt_tensor/specs/Calculus/Residual.antt
2d84383272df7540059c70885372de2d6fbd21711c3a40b2f09a98290eafbbca  crates/rt_tensor/specs/Calculus/SoftmaxFwd.antt
5a91a43b3a5a844f6839de38dc4971f6229f686150072ef40ed088b5136ca184  crates/rt_tensor/specs/Calculus.antt
cf5b2206623767561e8d036da9cdb1829fadcb1ccc363ce4185527cfd11a6532  crates/rt_tensor/src/cpu.rt
49be4602dcca4580ed97508aefefbdbca0e0385ecb0aae2ffdb6feec662e7a52  docs/PROVING.md
~~~
