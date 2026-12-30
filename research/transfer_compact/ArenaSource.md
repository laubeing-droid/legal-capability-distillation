# 把前缀、遍历位置和实际读写分开核验

对照 [ZW471/ml-with-rattle 的冻结提交](https://github.com/ZW471/ml-with-rattle/commit/cef6386097e3af175ee212f036ddc4ec6e397e0b)。只读核对 `main` 在此次取证时指向的 `cef6386097e3af175ee212f036ddc4ec6e397e0b`，所有后续文件均按该提交取原始字节。[许可证](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/LICENSE) 是 Apache License 2.0。这里移用的是证明的组织方法，没有移植源代码、引入该项目依赖或运行其构建。其 AnTT 声明与本仓 Lean 检查不互作证明。

## 1　原件实际约束哪一步

|接缝|上游原件|本研究的对应约束|
|---|---|---|
|图存储与有序引用|[Graph L62–100](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/crates/rt_nn/src/graph.rt#L62-L100) 保存节点数组与持久参数前缀。追加节点前检查输入、设备与大小。[Lib L32–77](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/crates/rt_nn/specs/Lib.antt#L32-L77) 按算子列出输入序号严格小于当前序号的条件，证明追加和同算子更新维持顺序|[Origin](Origin.lean) 的 `issued` 验版本和站点。第 $d$ 次写之前，只能按反向偏移 $j<d$ 读先前结果，实际读时还验生产者完整标签。外部材料和已见回执走不同地址类型|
|结构与值分开|[Values L726–740](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/crates/rt_nn/specs/Values.antt#L726-L740) 的 `NewValues`、`values_ok` 单列值关系。已释放节点或已释放的输入可令相应条件平凡成立。[PROVING L163–171](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/docs/PROVING.md#L163-L171) 还指出别名存活依赖使用协议，原地改值并不自动维持值关系|`Origin.sound` 从成功扫描导出逐读来源和受检数值，`extendsBank` 保留此前前缀。[Gate.executed 与 measured](Gate.lean) 从实际返回导出节点值与中间位宽。原件被替换须重验版本与数值|
|逻辑位置|[Arena L63–77](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/crates/rt_tensor/specs/Calculus/Arena.antt#L63-L77)、[L139–155](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/crates/rt_tensor/specs/Calculus/Arena.antt#L139-L155)、[L220–226](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/crates/rt_tensor/specs/Calculus/Arena.antt#L220-L226) 区分语义、长度、位置和状态。[Chain L212–254](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/crates/rt_nn/specs/Chain.antt#L212-L254) 将节点表变成 `arena_of`，用 `ChainAt` 在逆序游标 `id` 上用 $L+1-\mathrm{id}$ 计算已处理步数，`chain_init`、`chain_step` 给出初始化和推进|前向处理改用已处理词元数 $k$。先归纳每拍，再归纳全部词元，最后按表达式和已见外部回执分别归纳。三个游标不得混用|
|实际遍历|[graph.rt L817–858](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/crates/rt_nn/src/graph.rt#L817-L858) 从损失位置加一开始，先递减，再按标记、空状态、持久前缀或普通节点分支处理。[Walk L65–93](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/crates/rt_nn/specs/Walk.antt#L65-L93) 用 `FStep`、`FWalk`、`BackwardRan` 记录真实变更。[proofs/Chain L30–257](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/crates/rt_nn/proofs/Chain.antt#L30-L257) 在 L49、76、117、223 分别使用位置保持引理，L247–251 给出实际遍历见证|[Shared.tickEq、across、same](Shared.lean) 以可执行函数的成功结果为入口，约束下一代缓存、末次查询和计步。[Engine.simulate](Engine.lean) 将分支结果接回混合语义。外部失败和重试由 [Walk.history](Walk.lean) 沿已核历史计费，不能由图的拓扑假定成功|
|释放与持久项|[Graph L399–407](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/crates/rt_nn/src/graph.rt#L399-L407) 重置时截断到持久前缀。L852–856 仅在相应处理分支且不是损失节点时释放。它没有规定所有非持久项无条件释放|[Batch.parallel、retained](Batch.lean) 和 [Tariff.buffers、retention](Tariff.lean) 在纯数值作用域内保留旧列直至当拍新列全部写完。跨外部调用需要持久保存的回执、父证据和审计记录另付费用|

## 2　移用后的切点条件与证明

**前端切点。** 在第 $d$ 步，正向拓扑序号 $a$ 与倒排表偏移 $j$ 的换算为 $a=d-1-j$，定义域为 $0\le j<d$。初始空表不能引用自身。追加新值后旧偏移变为 $j+1$，此时 $(d+1)-1-(j+1)=a$。同一表达式若直接沿用未经换算的旧偏移，会读到另一个生产者。由 `Origin.checked` 取得完整来源轨迹及输出长度，对轨迹归纳，每次只在表首加一项，先前值与标签一并保留。该换算给出正向序号解释，实际读取仍由倒排访问和标签核验完成。

**词元切点。** 在输出列 $c$ 的第 $k$ 拍之前，要求旧表每个合法坐标的读数等于旧递归对前 $k$ 个词元的求值。起始表为完整零列。冻结旧表，一次物化该表与当前键的内积。所有行均只读该表、此内积及冻结端口。由 `Shared.innerEq`、`rowEq` 和 `Batch.parallel`，整批写出的列等于旧递归的一拍，故切点推进到 $k+1$。有序坐标表需覆盖全部坐标，同头多列还需共享键、门和查询。旧表只有在所有仍需读取它的消费者结束后才可释放。每列独立执行时此条件落在批末；若物理上跨列共享内存，则取全部消费者的最晚读点。头与词元边界另需真实来源映射。

**反例。** 若两次纯写的规格是交换旧值 $(u,v)$，取 $(1,2)$，先在原地写第一项再读取第一项会得到 $(2,2)$。两个节点即使编号有序也不能单凭顺序保证旧版本存活。隔离新旧两份存储可得 $(2,1)$。又如两个使用者分别在时点 1、3 读同一旧结果，时点 2 释放并复用地址即使换入相同数值也不能证明亲缘相同。必须保留原版本供最后读取，或在无副作用且能重建相同输入的条件下重新计算并收费。外部提交不能套用纯节点重算。

**两种位置关系必须同时成立。** 上游 [Walk L95–106](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/crates/rt_nn/specs/Walk.antt#L95-L106) 的 `WalkAt` 关联实际设备、持久前缀和已执行的节点步数。`InnerAt` 用已处理与待处理两段拼回原列表。两者补上仅凭数学位置无法证明物理遍历的缺口。本仓对应的联合检查以 [Bridge.certified](Bridge.lean) 为入口，固定同一数据包、头及数值侧。先由成功载入得到逐步来源，再由计算成功、网格覆盖、幅度、局部精度与预算检查取得成对实际返回、混合语义相等及费用支配。缺少任一返回时不具备该见证。外界回执推进后必须针对新包重建见证，[联合命题](Closure15.lean) 按处理后的同一条历史累计，不能沿用上一个包的 `graph_chain_rule` 结论。这里证明的是本仓抽象执行器的逐步关系，不保证真实宿主按同样顺序提交或释放。

**证据等级。** 上述前端序号换算由 [Cursor.registered 和 noAlias](Cursor.lean) 机证，物理释放解释为纸证，引用的 Lean 内容以原文件中逐条命题为限。上游 [PROVING L14–37](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/docs/PROVING.md#L14-L37) 解释了构建承诺及外部依赖。[L595–621](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/docs/PROVING.md#L595-L621) 和 [Chain L895–931](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/crates/rt_nn/specs/Chain.antt#L895-L931) 的 `graph_chain_rule` 结论依赖实数曲线、定义域、光滑性及单坐标损失。`ChainAt` 自身不能推出实际整数遍历结果，也不提供法律业务的权限、证据真实性、定点位宽、单路径成本或全树空间。其 [graph.rt L810–816](https://github.com/ZW471/ml-with-rattle/blob/cef6386097e3af175ee212f036ddc4ec6e397e0b/crates/rt_nn/src/graph.rt#L810-L816) 已明确列出具体浮点界的使用限制，不能移作本模型 CPU 或 GPU 实测。这里不另引入梯度研究。

## 3　读取记录

下列 SHA-256 基于上述固定提交的 GitHub Contents API 原始响应字节。原仓链接按提交锁定，避免默认分支移动。

~~~text
727f32d994b24fa93c4f391b4b74cd873da5771cd5defed11dec134f3129d992  LICENSE
df59cfacce3b1d51bddaf7e5d6d34d5627a8320143fd4624d995b3a02670cb46  crates/rt_nn/specs/Chain.antt
f37dce4408f63b4a39d06c3c132b1a4845f2bf2dda3fac61726deba85a36abb0  crates/rt_nn/specs/Lib.antt
0f17b05d44294e3d2d3cd151aea8deaf9b0474a49916c7484f0823f9891b7937  crates/rt_nn/specs/Walk.antt
f7076ca10e7dd76d7c5c0a838e961da67b8eae7629a56b88ffc98ac71d055af8  crates/rt_nn/specs/Values.antt
e7671ed448fa8182081b8b28585a3b4da0026ac1eb87ec91bf81d80e468b7953  crates/rt_nn/proofs/Chain.antt
92f053dfe676fd32d2febd57160c95b96f78ec9206ad2d9c9ee75ccc92b93755  crates/rt_nn/src/graph.rt
3e0228801646738deba1312e0e468570737744a40411b5186bdd4decf49afb7c  crates/rt_tensor/specs/Calculus/Arena.antt
49be4602dcca4580ed97508aefefbdbca0e0385ecb0aae2ffdb6feec662e7a52  docs/PROVING.md
~~~
