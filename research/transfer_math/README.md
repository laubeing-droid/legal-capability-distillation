# 条件化能力提取的数学验收稿

[从教师算子到回执驱动的受控计算](METHOD.md) 给出统一对象、端到端定理、证明和适用边界。[独立反审](REVIEW.md) 逐条记录哪些说法被反例推翻。[CI 记录](CI.md) 提供原始注解、依赖版本和复核命令。

- **主定理**见 [Release.endToEnd](Release.lean)。适用于同一固定语言、完整计费、可表示教师、有限可判支持、合法实参往返、有界观测误差和可核进展条件。涵盖经独立证据接纳的修订链。
- **失去成功条件时**见 [EndToEnd.pipeline](EndToEnd.lean) 与 [Interfaces.deliver](Interfaces.lean)。在相应基础合同下仍然有界停止，有证据才接受，否则保留判断。
- **可执行数学语义**见 [Finite.machine](Finite.lean)、[Interpreter.walk](Interpreter.lean)、[Total.semantics](Total.lean) 与 [Meter.meter](Meter.lean)。它们计算有限支持及逐轨迹费用，未对接实际宿主。

正文分册包括 [A 反求](A.md)、[算子证书](Teacher.md)、[B 容量](B.md)、[反求器](Compiler.md)、[资产](Assets.md)、[C 动态迁移](C.md)、[D 六项契约](D.md)。前一阶段的 [69 项证明](../controlled/CI.md) 保持不变。这里没有真实模型的提取率、实际轨迹验收或硬件结论。
