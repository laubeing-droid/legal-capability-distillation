# 语言模型与法律任务 · 接入前核验

**当前没有可核的完整工具语言教师。语言模型执行 0 次，同案总计算节省尚未建立。** 本档接续[第八包](../p8/README.md)。新增的是一段从注意力、门控、残差到逐词决策的条件证明，一件公开法律材料的双路径实录，以及同步核对终态和成本的程序。后两项使用人工对照。没有拿视觉模型或教师分数代替法律验收。

|可查实物|已核内容|仍有缺口|
|---|---|---|
|[库存](Models.md) · [固定版本与逐件文件](models.json)|两版 Qwen3 的官方元数据、Apache-2.0 声明、配置、原生工具模板和已装推理实现|完整权重、分词器及实际推理。旧 Qwen3.5 未齐件只核长度。|
|[数学推导](Proof.md) · [逐头误差](AttnBound.md) · [声明定位](PROOFS.md)|有理层栈内的门控删减、因果注意力、旧槽改写、残差、候选分差及逐步回退|真实浮点和缓存等价，能在新请求上廉价核实的证书|
|[独立反审](Adverse.md)|过期上界、掩码改变、通道抵消、回调或同错使结论失效|在线来源、权限和同一前缀必须分别取证|
|[提审核对卡](task/Case249.md) · [工具、拒绝和重放](task/README.md)|最高法指导性案例 249 号，两条人工路径核出相同的 15 项结果，另有一条撤权后转人工。22 项反例均未通过。|只核这一案，公开后不能作未知样本。真实模型的工具调用、纠错、独立成功和回调均无记录。|
|[计量公式](Price.md) · [前向账](price.py) · [逐次回执配对](task/ledger.py)|区分候选、教师与回调，保留工具、复验、存储和峰值缺项。[错账反例](task/cost_rejections.txt)只测试记录关联。|数学乘加位置不能折算成实际总时间。未知测量保留空值。|

## 业务核验与节省判据

法院在该案未支持以超过二十年为由提出的时效抗辩。提审撤销两审判决并发回重审，未直接判给款项。先读裁判理由的控制器遇到空引文和定位拒绝，换取证来源及参数后在第 12 步完成。先读法条的控制器用了 10 步。取消核定位权限时第 5 步转人工。独立核验通过和仅提交成功分开记录。两次运行的用时排序反转。详见[首轮与复跑原记录的汇总](task/summary.json)。

固定同一材料、目标、权限、工具、独立审查和终止预算，允许不同合法路径。两方均达到正确业务终态才比较同等完成的成本。若教师做错而候选做对，单报正确性改进。若任一方越权、漏证、漏记回调或退至未完成的人工处置，不能拿其低成本抵成功。证书保证的贪心一致只是一个充分条件，模仿教师错误不会通过独立验收。

对固定任务量，全程 CPU 合计包含实际构建、发证、主体、回调、工具和独立核验，互斥计入。将一次性开销摊到指定任务量必须用实际任务数。总差额取教师减候选，正值才支持该指标节省。另核墙钟、峰值、资产、读写、内存流量、人工与硬件预算。没有事前批准的跨指标换算时逐项报告。不将只改一个头、少几次工具调用、推导局部上限或把候选做完后再跑原网当作独立节省。

## 独立复验

以下命令从本目录执行。前三种核验只需 Python 标准库与同一提交的文件。完整原案重放另需授权快照，入口在[工具说明](task/README.md)。

```sh
sha256sum -c SHA256SUMS
python3 -IB verify.py | cmp - ci/result.txt
python3 -IB task/ledger.py | cmp - task/summary.json
python3 -IB price.py --example | cmp - price-counterexample.json
python3 -IB task/cost_rejections.py | cmp - task/cost_rejections.txt
```

[代码提交](https://github.com/laubeing-droid/legal-capability-distillation/commit/1246459fb66f89721f594ce80b4460276156cd97) 对既有批次追加两个入口。[远端 CI 53021389191](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/53021389191) 在 Lean 4.30.0 下 4 个作业、34 步通过。[构建](ci/logs/164175273376.log) 命中旧包，复用 18 批。原 2,551 项审计逐字节保留。[langattn](ci/logs/164175523388.log) 和 [language](ci/logs/164175523302.log) 分别进行一次独立 fresh 重放，新增 [20](ci/langattn.txt) 与 [11](ci/language.txt) 项。[汇总原行](ci/logs/164177405384.log)对应 [20 批输出摘要](ci/outputs.sha256) 与[新前缀](../verified-prefix.json)。[旧前缀](prior.json)与上一轮汇总原行逐字段相符。原批次的可变前缀须取其各自提交。

最终累计 2,582 个唯一声明，191,650 字节，SHA256 为 `39a54f5a4df2401ed2e53dc91e938614dc6bec4521994de1fe47acd0e05f42fb`。[verify.py](verify.py) 核对 9 个源文件、所有累计输出摘要、两批回执及累计声明的公理依赖。公理输出仅允许 Lean 标准 propext、Classical.choice 和 Quot.sound。没有补写旧证明，也未把 CI 结果当模型实测。

- [运行元数据](ci/run.json)和[作业记录](ci/jobs.json)来自该次远端实际运行。全部原始日志取回两次一致，合计 108,593 字节。[原件长度、摘要和摘录行号](ci/segments.json)可对公开的原行逐条回查。保留原件在授权位置，公共档排除运行环境细节。持有四份完整日志时以每个作业 ID 加 `.log` 命名，执行 `python3 -IB verify.py "$LOG_DIR"` 即另核整份摘要及摘录字节。
- 该次 compiled 归档 ID 18353037861，ZIP 共 84,237,632 字节，SHA256 为 `0d2d24bf0abcf48c9bc2bb4bd2d5a8c70bc73772f59031007f2c8e532acd3a5d`，内部 batch.tar.zst 的 SHA256 为 `8f9efcae45683e5ed2a6a01949fd4053b4174d4e282303a640804b503c0b4884`。包内 20 份累计输出已与本地审计逐字节核对。仓内不附可重建二进制。
- 工具和计量脚本在云端离线实跑，结果分别见 [task](task/README.md) 和[计价反例](price-counterexample.json)。这部分没有纳入 Lean CI。两侧真实模型的成对账因缺权重没有运行。没有上传原始案件文本、工具库、权重、私人回执或凭证。

**待裁决**　优先参考 [Qwen3-0.6B 固定版本](https://huggingface.co/Qwen/Qwen3-0.6B/tree/c1899de289a04d12100db370d81485cdf75e47ca)。正式核验还缺 model.safetensors 1,503,300,328 字节及 tokenizer.json 11,422,654 字节，合计 1,514,722,982 字节。未发起这些下载。1.7B 的备选成本和 4 GB 显存风险见[库存](Models.md)。
