# 混合算子、条件反求与受控执行

[从联合论文开始](METHOD.md) · [联合 Lean 声明](Bounded.lean) · [反例与未证项](REVIEW.md) · [原始日志与复算](CI.md)

在原 182 项证明上，加入同一缓存头的定标读写、跨词元误差、逐拍符号编译和可干预图的直接反求。新命题将同一份恢复图接到原有合法动作、真实回执意义下的外界分支、终态核验、预算与修订链。保留原数学验收前提。

|阅读目的|正文|对应机证|
|---|---|---|
|看冻结教师实际做了什么|[算子接口与整体误差](Operators.md)、[线性注意力](Delta.md)、[来源](sources.json)|[Delta](Delta.lean)、[Kernel](Kernel.lean)、[Heads](Heads.lean)|
|看如何精化为受控表达式|[联合论文 §2](METHOD.md)|[Lattice](Lattice.lean)、[Stair](Stair.lean)、[Unroll](Unroll.lean)、[Seal](Seal.lean)、[Frozen](Frozen.lean)、[Mixed](Mixed.lean)|
|看反求算法、复杂度和反例|[内部可观测](Recover.md)、[仅有外部读数](Exterior.md)|[Recover](Recover.lean)、[Wiring](Wiring.lean)、[Fast](Fast.lean)。末端折面算法仅有纸证|
|看验收与完整计费|[联合论文 §3–5](METHOD.md)、[原研究](../transfer_math/METHOD.md)|[Cover](Cover.lean)、[Trials](Trials.lean)、[Bounded](Bounded.lean)|

**验收边界**　数学增量已提交，待业主验收。连续分析、格点机证与模型实测分开。尚未在完整原权重上证明或测得真实压缩、合法新业务成功率、时延或显存。未启动工程、训练或生产替换。
