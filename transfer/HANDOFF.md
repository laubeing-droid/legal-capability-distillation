# 家机与私有云的最小交接

## 现有原件

完整迁移 ZIP 为 39,643,447 B，SHA-256 为 8bdde518e09b30b03dceb3e855cf497d7ad607481b9dd52e85545a435afad310。无需再取 B1–B3。B4 归档包括教师动作、部分原始分数、模型清单及失败适配器。它没有完整原厂模型。最小补件取决于要复核的主张。

|要验证的主张|需要的本机原件|本轮已有及缺少的证据|
|---|---|---|
|新回执上重新观察工具和参数生成|优先取 Qwen/Qwen3.5-0.8B 目录 data/vlm，修订 2fc06364715b967f1860aea9cf38778875588b17，Apache-2.0|B4/vl.json.receipt 记录 9 件下载凭据，LICENSE 与 notices/Qwen3.5-LICENSE.txt 同 SHA。原档动作按禁用与启用适配器区分。9 个路径在当前 data/vlm 均缺，见 results/asset-check.json|
|验证 01 的逐分数与 03 的原始激活|Qwen/Qwen3-1.7B-Base，修订 ea980cb0a6c2ae4b936e82123acc929f1cec04c1，清单标 Apache-2.0|缺 config.json、tokenizer.json、model.safetensors。重演原始封装还要前行处理器模板与配置。现有输入摘要、绑定头状态、分数和归档表示可核。未独立取得这一版原厂许可证全文|
|重看失败干预|Qwen3.5-0.8B 上述快照加 B4/adapter|适配器已有，不需重训，权重 SHA-256 为 4eab362abe40a025d5b2395e38ad51a9e8baf0d30181f5a49269f5c238db5390。只允许作受控失败对照|
|证明原历史记录由特定教师生成|需当次运行元数据、加载权重或精确片段哈希、适配器、分词器、模板、解码和执行环境关联|B2 仅有模型标签和模型卡，未提供单条轨迹与发布权重绑定。B3 仅摘要。禁止由仓名推断身份|

逐件文件名、字节和完整 SHA-256 见 [assets.json](assets.json) 的 vl.files 与 base.files。前者主分片 model.safetensors-00001-of-00001.safetensors 是 1,746,942,600 B，摘要 04b1c301231dd422b8860db31311ab2721511346a32cb1e079c4c4e5f1fe4696。后者 model.safetensors 是 3,441,185,608 B，摘要 6df85b39330e5a425ee36253d0f894e4387e4f0a15b9c53cb467d668e6b3a841。LegalOne-1.7B 修订 5e46bfdbff46a5938d8dc871fc6b9db3f1f8008e 的卡片与说明存在 MIT 和 Apache 口径冲突，本轮不作为提取对象。旧执行端沿用原封装加载其依赖文件，经本轮传入的决策不调用其策略。

## 轨迹与工具契约缺件

- B2 现有 ivo-ai-labs/ivo-sage-training-artifacts 修订 5a49594085dcabe34a381c2964d65577063b2d68 的 run_16x8_v12 验证 step 65。清单与原始压缩包摘要见 results/b2.json，导出许可按卡片标为 Ivo MIT 与 Harvey LAB MIT，Harvey 声明由原档重建。仅限现有内部取证。基座标签 deepseek-ai/DeepSeek-V4-Flash-0731 修订 7872f01b1d1fe23eabc4c98b48bffcef5a386062、Ivo-Sage 修订 cadc1cce01470cb90e2673ba3e4962cd7f09a83d 均仅为清单关联。原档 B2/inputs.json 有局部张量取段摘要，无可确认的 step 65 逐案权重摘要。其余 step 只有统计。
- B3 的 AbeHou/harvey-clm-data 修订 eb6a3fa89d30c1a472001a3f2f5642f44b788098。源文件 conversations.jsonl.gz 为 211,868,082 B，SHA-256 为 de27f5cab80d985bb81cb4885be76eb9306b564ff0558fca3c859dcc2fbe1d78。迁移包只有脱敏索引，未确认训练与再分发许可。即使找到源文件也先核许可和内容完整性，不推测文件含有所缺状态。
- 只需先补清单驱动读取、写入后核验两类有许可的真实任务。每条应区分家族、训练或封存评测用途、授权边界和版本。包括原始任务、初始目录及文件内容摘要和可访问原件、对应宿主的原版工具定义和权限、完整消息及工具调用 ID、原始实参、完整返回与错误、后续选择、终局产物及独立验收。多路、重试、转人工、失败均留。相同任务多次运行不增样本量。上述未提供的文件名与 SHA 未知。B2 的 glob/read/write 是供体工具，绝不将其冒名为 Juscite。
- B4/logs/environment.json 锁定 Juscite 74de0678a16772075f75d92a3da901c40e8e1a1e、Juris Calculus df3fa396df9fb5acd1cb1d037fa745df496544aa、Legal Harness 98d4c4d855cfded8a22e4729a3820a537ec23e19。本次仅复用桥接子集。新运行还需部署版本的正式工具 schema、实际宿主回执和验收口径。不得预送正确工具、下一步实参或评分器。

## 就地采集入口

无需向聊天、Git 或公共服务传送权重、凭证或案卷。仅在授权本机经审核的快照目录运行。保留相同 CLI 的输入 JSONL 原文件。每行只允许 messages 和 tools，内容取自主机真实前缀，最后一条为用户或工具，工具为主机提供的 function 声明。采集器不做协议转换，不能为缺失的工具编造 schema。原环境依赖按 B4/logs/environment.json 与 B4/vision-requirements.txt，Python 3.12、torch 2.8.0 CPU、torchvision 0.23.0、transformers 5.7.0、tokenizers 0.22.2。此入口是纯文本新条件采集，不重演历史菜单。已测试缺件拒绝和输入限制；尚无实重加载、生成或宿主联调结果。

~~~sh
python3 -B transfer/capture.py "$QWEN_SNAPSHOT"
python3 -B transfer/capture.py "$QWEN_SNAPSHOT" --input "$PRIVATE_PREFIXES" --out "$NEW_PRIVATE_OUTPUT"
~~~

首命令核 9 件，缺失、大小或哈希异常返回 2。后者在本地只使用校验过的文件链接、禁用网络模型加载，贪心原样生成。记录输入摘要、词元、每步原始 top 8、实际词元的 logit、全词表 logsumexp 和原样输出。真实条件概率由 exp(logit − logsumexp) 复算。只读观察，不调度命令。输出私有且含可逆文本，标记达到生成上限的片段。没有 complete.json 的运行视为未完成。独立宿主执行与回执、自由生成动作的解析和同初态分支对拍仍未通过。

云端配置草案保存了依赖、开工检查、受限域名 huggingface.co 与 cas-bridge.xethub.hf.co。草案保存不改变本机联网权限。本轮官方分词器连接返回 403，未读取其他账户或尝试绕行。若采用云端取公开原重，需要在环境设置里审核、保存并发布环境配置。这与研究代码发布无关，研究分支始终私有。
