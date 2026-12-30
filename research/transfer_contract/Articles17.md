# 十二篇原文的逐项核查和证明边界

范围限于有授权的有限任务和冻结计算图。下文的“原文”给出采用的版本、位置和量词，“本仓”指可以在相应 Lean 文件中核对的命题。文献定理、实数纸证和原文实验均不算本仓机证。上一轮的九篇资料沿用[原有核查](../transfer_sparse/METHOD.md)及[剪枝](../transfer_sparse/Prune.md)、[差分](../transfer_sparse/Pairwise.md)、[容量](../transfer_sparse/Capacity16.md)各节。下文保留重复出现的 2602.16823，说明本轮如何用到它。

## 一　从算子到受控计算

### 1　[Elbrächter 等，Deep Neural Network Approximation Theory，1901.02220v4](https://arxiv.org/pdf/1901.02220v4)

**原文**　第 8、11 页命题 III.2、III.3 先逼近平方，再用极化构造乘法。在 $D>0$、 $0<\epsilon<1/2$ 下，实数 ReLU 网络在 $[-D,D]^2$ 上的一致乘积误差至多 $\epsilon$，任一输入为零时精确输出零。宽度至多 5，深度 $O(\log\lceil D\rceil+\log(1/\epsilon))$，权重绝对值至多 1。定理 VI.4、命题 VI.7 的函数类和编码条件另见[算子核查](Kernel17.md)。

**本仓**　可移用的是先给范围、再给每次运算的误差。固定同一行同一可见集， $d$ 个乘积分别误差不超过 $\epsilon$ 且加法精确时，由三角不等式得点积误差至多 $d\epsilon$。若需保持舍入后的表地址，还要与最近分界的距离严格大于总误差，恰在分界处的微扰即可改址。这一段为纸证。[Kernel17](Kernel17.lean) 的 `scaledDot` 在位宽检查下走整数运算，`streamed`、`numerator`、`distortion` 检查受限行的实际分子、分母和输出误差，`masked` 处理全遮罩。没有以实数逼近替代整数相等，也没有从逐核模拟推出整网必然更小。指数表的内容、范围和资产仍要核验。

### 2　[Hadad、Katz、Bassan，Formal Mechanistic Interpretability，2602.16823v1](https://arxiv.org/html/2602.16823v1#S4.SS3)

**原文**　§3–4 命题 4–6 及附录 B.4–B.6。保真谓词单调时，贪心删除得到按包含关系极小的子图。输入域被干预域包含且激活集合在相应切口下对拼接封闭，可导出所需单调性。拼出的联合激活必须可取，逐列分别可取不够。

**本仓**　复用 [Prune](../transfer_sparse/Prune.lean) 的 `monotone`、`minimal`、`editFloor`。在本轮，[Kernel17](Kernel17.lean) 的 `apart`、`independent` 排除目标寄存器自读，其他寄存器相同则改写原目标值不改变该行输出。[Swap17](Swap17.lean) 的 `absent`、`fixed` 检查删除旧目标后其他头的读取，`order` 还要求严格排序得到保持。切换遮罩、改写其他头或并列分数均不能直接套用。即便保真族为“含 a 或同时含 b、c”，先删 a 得到的 {b,c} 也大于 {a}。故不以包含极小声称全局最少节点，也不免除干预验证费用。

## 二　任务保真与容量

### 3　[Yarotsky，Error bounds for approximations with deep ReLU networks，1610.01145v3](https://arxiv.org/pdf/1610.01145v3)

**原文**　第 9、20–21 页定理 1、3、4。对单位立方体上 $W^{s,\infty}$ 单位球作一致逼近，整类可用 $O(\epsilon^{-d/s}(1+\log(1/\epsilon)))$ 规模。连续选权的权重个数下界为 $\Omega(\epsilon^{-d/s})$，任意选权的定理 4a 为 $\Omega(\epsilon^{-d/(2s)})$。4b 还限制深度。整类最坏目标和单独指定的教师有不同量词。

**本仓**　[Bandwidth](Bandwidth.lean) 的 `lower`、`floorFromRows` 直接约束有限任务的读取。每次读一位，地址只依赖步号和此前读数，输出只由同一解码器读取记录。若有 $m$ 个点的教师同头分数两两相隔严格大于两倍校准误差，且读数实现通过该域的逐行检查，则读 $h$ 位须满足 $m\le 2^h$。否则两个点读数相同且两误差和不足以覆盖分差。恰等于两倍误差时可共用中点。这里约束最坏读数，未给任意硬件时延、模型文件字节或参数数目的下界。免费旁路直接给出样本身份会破坏读数前提。

### 4　[Busbridge 等，Distillation Scaling Laws，2502.08606v2](https://arxiv.org/pdf/2502.08606v2)

**原文**　§4.2–4.4 式 (8)、附录 A。英语 C4、Transformer 教师与学生、教师全分布监督，按教师交叉熵、学生规模和数据量拟合学生交叉熵，观察容量差距。交叉熵是分布平均量，同一平均误差可集中于一个受保护决策。

**本仓**　从该文保留“比较时固定任务、学生族和成本口径”。[Fitting](Fitting.lean) 的 `required` 给出另一条可核的必要条件。冻结字典、截距和每项价格 $\lambda$，最优证书目标为 $J$，在 $n$ 行上逐行误差至多 $b$ 的合法候选有 $m$ 项，则 $J\le nb^2+\lambda m$。仅 $\lambda>0$ 且 $J>nb^2$ 时产生正的项数下界。重复列按出现次数收费，改成共享存储后须重新定价。没有把经验曲线外推为法律任务的压缩比或 CPU 时间。

## 三　拟合条件与反例

### 5　[Pilanci、Ergen，Neural Networks are Convex Regularizers，2002.10553v2](https://arxiv.org/pdf/2002.10553v2)

**原文**　§2–3 式 (2)–(8)、定理 1、备注 3.1–3.2。双层标量 ReLU、平方损失、权衰减，用正齐次性重标度，枚举激活锥并施加符号约束。宽度至少为最优支持数 $m_\ast\le n+1$，数据秩固定才有相应的多项式模式上界。

**本仓**　[Fitting](Fitting.lean) 的 `passes`、`identity`、`optimal`、`certify` 取固定的有符号取整列，按非负整数次数相加。残差平方差展开后，若所有列的边际项非负且使用列的边际项为零，则任一合法替换的目标差非负。该条件充分，检验失败不能否定整数最优。`patterns` 说明独立坐标可要求 $2^n$ 个符号模式。重复或共线列也会造成参数不唯一。没有调用实数凸求解器，更未声称任意窄网可全局有效求解。

### 6　[Ergen、Pilanci，Global Optimality Beyond Two Layers，2110.05518v2](https://arxiv.org/pdf/2110.05518v2)

**原文**　§2 式 (5)、(9)、(13)，附录 A.4 第 14 页式 (18) 和[第 16 页式 (24)](https://arxiv.org/pdf/2110.05518v2#page=16)。考虑足够多并行三层子网，第一层 Frobenius 范数受限，后两层正则化，模式估计要固定数据秩和中间宽度。式 (18) 对带符号分量之和施加第二掩码，式 (24) 字面上对每个分量施加。分量 1、−2 的和可被负侧掩掉，逐项的正分量却不满足这一掩码。

**独立核查**　以该版逐项式为准，正分量保留整流值，负分量只能贡献零。无偏置时输出 $P$ 的差 $D(x)=P(x)-P(-x)$ 必为线性。取 $u=(2,0),v=(0,2)$ 及六点 $\pm u,\pm v,\pm(u+v)$，仅 $u$ 的标签为 1。 $D(u)+D(v)-D(u+v)$ 对候选为 0，对目标为 1，六个系数的平方和为 6，故半平方误差至少 $1/12$。式 (5) 取 $W_1=I/2,w_2=(1,-1),w_3=1$ 可精确拟合， $\beta=1/24$ 时目标 $1/16$。因此不能以该逐项等价为前提。[Fitting](Fitting.lean) 的 `column`、`six`、`maskGap`、`target` 覆盖离散代数，实数推广见[详细推导](Fitting.md)。反例不否定对总和判号、加偏置列等其他问题。

## 四　分词、字段和关系

### 7　[Erdogan 等，An Information-Theoretic Perspective on LLM Tokenizers，2601.09039v1](https://arxiv.org/pdf/2601.09039v1)

**原文**　§IV 图 4 用 UTF-8 字节与词元之比、一元熵及二至五元条件熵描述语料，§VI 式 (1) 用一元熵除以词表大小的对数。有限无噪声字母表的容量与实际可达字串要分别核对。NFKC 或空白预处理可能使不同原文得到同一正规形。

**本仓**　[Meaning](Meaning.lean) 的 `injectiveOn` 要求原始序列往返成功，`restored`、`sufficient` 在核准域内由保留键恢复选定字段状态和计算前端。[Schema17](Schema17.lean) 的 `liftRows` 检查登记的必填项与关系端点。[分文](Meaning.md) 区分有限马尔可夫链的数据处理关系和 `coarsening` 的平方损失陈述。若两个原件只差一处具有法律意义的字符而预处理抹平它，后续确定性解码不可能同时还原两份原件。字段是否完整刻画主体、时间、程序和关系，需要外部定义与证据，不能由语料熵、字节往返或非空检查推出。

## 五　选样和路径覆盖

### 8　[Dang、Just、Jia，Capacity-Dependent Effects of Data Selection for Reasoning，2608.13721v1](https://arxiv.org/pdf/2608.13721v1)

**原文**　§3 式 (4)、(5) 依初始学生似然选每题最高或最低的回答。§4 与表 1、2 在 MATH12K 上比较不同容量和检查点的 pass@1。另查[第 9 页定理 6.2 式 (10)](https://arxiv.org/pdf/2608.13721v1#page=9)、式 (7)、(13) 及附录 §A.3 定理 A.6 式 (49)–(51)、§A.4 定理 A.9 式 (66)。投影保持受限学生打分，未必保持原教师标签。

**独立核查**　单列 $(1,1)$，教师 $(0,1)$，学生只沿第一轴，保留原标签。零初始化下损失导数为 $\sigma(t)-\sigma(1)$，唯一驻点为 1，式 (10) 给 0。一般正列 $(a,b)$ 时驻点为 $b/a$，同一矛盾仍成立。原标签满足投影后的模型等式是额外条件。[Meaning](Meaning.lean) 的 `projectionGap` 仅证离散打分差，梯度流见[纸证](Meaning.md)。`thin`、`cover`、`once` 每个核准键取一份，`transfer` 还要求状态、前端和独立审定值通过检查。`missing` 限制域外推断。代表样本用于校准，完整历史仍在 `Journeys.collect` 中按分支保留，不能按似然丢弃成功路径。

## 六　推理的访存和计算费用

### 9　[Saha、Ye，The I/O Complexity of Attention, or How Optimal is Flash Attention?，2402.07443v1](https://arxiv.org/pdf/2402.07443v1)

**原文**　§2.1–2.3 及第 7 页定理 3.1。两级存储只在可容纳 $M$ 个元素的快层计算，标准矩阵乘法、精确稠密全注意力的主项为 $\Theta(\min(N^2d/\sqrt M,N^2d^2/M))$。第 17 页定理 4.8 在有限域 $q>N$ 等条件下给出更广矩阵乘法类的 $\Omega(\min(N^2d^2/M,N^2))$。不能将全序列精确求值的下界移给单行、稀疏、近似或仅需保序的计算。

**本仓**　[Kernel17](Kernel17.lean) 把 `assets`、`ops`、`fast`、`peak`、`traffic`、`work` 分列。`reuse`、`issuedTraffic` 比较同一布局连续 $n+1$ 次，能持续驻留时比每次重读减少 $n$ 份静态资产搬运。缓存失效或布局改变需重算。整树另由 [Costs17](Costs17.lean) 的 `bound`、`charge` 及 [Journeys](Journeys.lean) 的 `count` 计分支。该等式仅计发射。[Issue17](Issue17.lean) 的 `dotBill`、`metered`、`buildBound` 计入所有后缀、拒绝和证明构建，[Charge17](Charge17.lean) 的 `calibrate`、`pay` 加入删行校准至首个失败及总账。缓存收益不能抵消必须输出的全部历史。逻辑字宽和访问次数还缺物理布局、缓存命中、运行时开销和硬件测量，不能签收 32 GB 或 4 GB 实机。

## 七　真实回执与终态

### 10　[Yao 等，τ-bench，2406.12045v1](https://arxiv.org/pdf/2406.12045v1)

**原文**　§3 第 4–5 页图 2、Reward 与 Pass^k。按唯一目标数据库与必要答复内容的乘积判分，允许不同查询和对话。作者指出未确认便退货也可能得满分。独立重复 $k$ 次全部成功的 `pass^k` 与至少一次成功的 `pass@k` 分开统计。

**本仓**　[Journeys](Journeys.lean) 的 `offered` 要求业务尚可继续且动作合法。`collect` 在步数内按每个动作、每个回执和后继状态展开，保存完整三元组历史，首次满足验收便停止。给定有限接口与抽象转移对应的 `Finite.Link`，`sound`、`complete` 双向连接 `Done`，`terminal`、`includes` 对接终态与原有路径。终态相同不合并过程，动作相同也不合并不同回执。穷举可成功分支不能推出有一个策略能强迫成功，真实宿主还须证实前置许可、父证据、转移覆盖及终态义务。

### 11　[Alshiekh 等，Safe Reinforcement Learning via Shielding，1708.08611v2](https://arxiv.org/pdf/1708.08611v2)

**原文**　§4、§5 假设 1、§5.1–5.2、§6.1。环境服从 MDP，给定抽象，学习器接收含防护状态的输入。预先限制和事后替换有不同接口。安全博弈的获胜区域保证在抽象正确时留有可行动作。若环境脱离抽象，原保证不再覆盖。

**本仓**　[Repair](Repair.lean) 的 `test` 先以当前可见状态决定动作，再对该动作的非空回执分支逐一检查，停止或耗尽步数时要求验收成功。`feasible` 推出至少一条轨迹且该控制器的全部轨迹均在成功档案中。动作不能按未来回执分别挑选。若删除“非空”，无回执的动作会因空集全称而误过。[Regression](Regression.lean) 的 `preserve`、[Agreement](Agreement.lean) 的 `along` 在既有义务下连接回放与可达状态检查。这里不采纳在线强化学习或任意动作替换，不保证无限环境中的最小干预。

## 八　受控局部修订与回归

### 12　[Sotoudeh、Thakur，Provable Repair of Deep Neural Networks，2104.04413v2](https://arxiv.org/pdf/2104.04413v2)

**原文**　§4 定理 4.5–4.6、§5 算法 1 与定理 5.4–5.5。将激活和取值分离，冻结激活侧，仅改取值侧一层时，输出关于修改参数为仿射，有限点的线性约束及可线性化目标可用线性规划求解，运行时间论证还要求雅可比矩阵可在多项式时间内计算。§6 定理 6.4–6.5 对分段线性激活分区后查顶点，复杂度显含顶点数。分区本身可能很大，改激活分支也会破坏原仿射式。

**本仓**　[Repair](Repair.lean) 的 `frame`、`localOnly` 将改动限于批准状态、可写且未保护的单头和偏置半径。禁止改动时仍用原策略。[Guard17](Guard17.lean) 的 `accepted` 核对版本、有效性、签署标志、头、偏置、费用及非空指标集，重新计算相对允许动作集合的错误数。主项严格减少，其他登记指标均不增加。`changedOnHoldout` 证明主项中至少一个输出改变，`denied` 拒绝即回滚。总错误数不增仍可能让个别样例退化，必须保留逐项保护和原业务检查。[Recheck17](Recheck17.lean) 的 `reversal`、`revalidate` 处理换头后原偏置可能翻转动作的情形，针对新读数再验。没有求全网最小修复，也无法从一个布尔标志证明签署者身份、样本独立性或未来域提升。

## 复核入口与原件

[Closure17.joint](Closure17.lean) 同时引用原可达域、选定输入、目标行、拟合字典、成功路径与累计误差。检查总命题时应把该命题直接推出的结论、另有附加条件的局部定理、上文实数推导分别核对。一个局部引理存在并不自动说明所有配置通过其检查。资料仅用于核对公开数学结果，未复制模型、论文数据或代码，也未据论文推定任何模型许可。

第 1、2、9 篇原件 SHA-256 见 [Kernel17.md](Kernel17.md)，第 3–6 篇见 [Fitting.md](Fitting.md)，第 7–8 篇见 [Meaning.md](Meaning.md)。第 10 篇摘要页列出 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)，第 11、12 篇列出 [arXiv 非独占分发许可](https://arxiv.org/licenses/nonexclusive-distrib/1.0/)。后三篇的 PDF 字节摘要如下。

|原件|SHA-256|
|---|---|
|2406.12045v1|`0ce66a1763d698c61bb311c3c874bf593d1e9a5bfff11bb35f6f72b981f6da56`|
|1708.08611v2|`f8b87dcbd1932ffce5c2d6d2e84f788cc1d44dae3b1a4d001dbbee3c28567282`|
|2104.04413v2|`948b259ed6e359ad7926182ebce4f62a5a3c0c3c431f660687460abbdf8d2302`|
