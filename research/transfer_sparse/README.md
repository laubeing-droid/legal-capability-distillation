# 共享数值证书与受控整流头

[联合论文](METHOD.md) · [联合定理](Closure16.lean) · [独立反审与修订](REVIEW.md) · [复核](CI.md) · [证明目录](INDEX.md) · [前一阶段](../transfer_compact/METHOD.md)

给固定来源和有限支持的任务，怎样免去对每一个历史码的逐头校验？这里的解法先证明数值程序看不到某个截面以后的记录，再在截面上做可计算的闭包与后缀检查。完整历史、授权、证据和业务状态继续逐包办理。对完全不透明又允许单点失效的轴，零遗漏认证仍须逐点询问。

|关心的问题|正文与源码|
|---|---|
|代表集是否真的覆盖后继|[窗口](Window.md) · [构造与归纳](Window.lean) · [数值检查](Validate.lean)|
|查询有没有缺键或偷换包|[读数](Tickets.lean) · [授权与绑定](Scope.lean) · [独立响应核对](Replay.lean)|
|同一输出能否掩盖拒绝|[黑箱下界](Blind.md) · [显式除零](Blind.lean)|
|什么条件可以删，能删到哪一步|[拼接与极小性](Prune.md) · [真实图接口](Cut.lean)|
|输出如何变成小网络，失真多大|[容量](Capacity16.md) · [逐核差分](Pairwise.md) · [余量](Align.lean)|
|如何保持业务路径|[可达域](Panel.lean) · [受控派发](Attach.lean) · [联合证明](Closure16.lean)|
|一次性成本能否消除指数|[计费](Price.md) · [单路](Invoice.lean) · [基础账](Saving.lean) · [总账](Balance.lean) · [后验反例](Posterior.md)|

全部结论限于数学参考程序和列明的物理前提。未读取模型权重，未启动模型训练或业务工程。
