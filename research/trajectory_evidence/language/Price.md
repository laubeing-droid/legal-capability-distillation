# Qwen3-0.6B 单流前向计量

[price.py](price.py) 只读执行记录并做整数运算。此处没有语言模型前向实测记录，不把工具执行次数或文本字数换算成实测词元数。最后的例子仅用于检查计价。

## 版本与边界

* [Qwen/Qwen3-0.6B 的 config.json](https://huggingface.co/Qwen/Qwen3-0.6B/blob/c1899de289a04d12100db370d81485cdf75e47ca/config.json) 的 SHA256 为 `660db3b73d788119c04535e48cf9be5f55bc3100841a718637ae695b442f27dd`，写明 Transformers 4.51.0、BF16、无滑窗、无投影偏置、共享词表权重、最大位置 40,960。
* 实读的是 Transformers **5.7.0** 的 `transformers/models/qwen3/modeling_qwen3.py`，SHA256 为 `fbdcfeeb1b54135ca67ba7df924da92f4b264e1252b517eea2de989289ebaeab`。依据为 Qwen3MLP、Qwen3Attention、repeat_kv、eager_attention_forward、Qwen3DecoderLayer、Qwen3Model 和 Qwen3ForCausalLM 的定义。不同实现、后端、加载精度与实际选择的算子需要另核。
* 只对单样本、完整 28 层、无滑窗、标准因果掩码、单一顺序前缀、全词表读出、物理缩窄指定 FFN 通道的推理计形状。未覆盖分支缓存、批内拼接、张量并行、截断历史、推测解码、额外校验网络或异构层精度。未取到实际形状时不能使用以下合成行数代替。

## 公式与校验

每个长度为 k 的内积按 k 次乘加（MAC）计。设层数 L=28，隐宽 d=1,024，FFN 宽 m=3,072，查询宽 Q=16×128=2,048，键或值宽 K=8×128=1,024，词表 V=151,936。本次前向有 n 个有效新位置，已有有效前缀 p。对应实际张量行数为 N、P，含填充。o 为实际送入输出头的行数。令 rᵢ 为第 i 层物理删除的通道数。保留原形状只把激活清零时必须填零。教师和回调的 rᵢ 恒取零。

| 28 层合计项目 | MAC |
|---|---:|
| 查询、键、值、输出四投影 | N L d (2Q+2K) = 176,160,768 N |
| FFN 门、上投影、下投影 | N (264,241,152 − 3d Σrᵢ) |
| 查询点积与值混合 | 2 L Q A = 114,688 A |
| 词表线性读出 | o d V = 155,582,464 o |

GQA 共享存储键值，仍有 16 个查询头逐一做点积和值混合。只做有效因果对时 A=pn+n(n+1)/2，完整矩形先算后掩时 A=N(P+N)。`logical_mac` 取有效因果对且将表中 N 换成 n，仍按实际 o 计。在明确执行这些经典点积、不做额外代数化简的条件下，它是这部分运算的下界。`rectangular_mac` 按完整矩形计。`scheduled_mac` 用 N 和指定的调度，未知则为空。分块内核可能额外算被掩位置或带对齐开销。两种形状均不构成通用物理指令上界。默认 `logits_to_keep=0` 对应切片 `slice(0,None)`，即 **o=N**。仅返回最后一行需要核实确在投影前裁切。不得把采样一个词误计为一行读出。

另列每次前向的 RMS 归一化坐标数 N[L(2d+Q+K)+d]、两次残差加法 2LdN、RoPE 基频位置 N×64、旋转坐标 NL(Q+K)、SiLU 和门乘的位置 N(Lm−Σrᵢ)、满矩形 softmax 行数 NL×16 和分数元素数 16LA（此处 A 取完整矩形）。嵌入为查表。以上各项不等价于一次 MAC。数值转换、缩放、掩码、指数、归约、采样、词元化、拷贝、分配、设备同步与验收开销均不可按零处理。

共享词表下逻辑参数数为 440,401,920 + 155,582,464 + [28(2d+2×128)+d] = 596,049,920。缩窄时减去 3d Σrᵢ。固定版本仓库元数据列出 BF16 元素 **751,632,384**、文件 `model.safetensors` **1,503,300,328 字节**、SHA256 `f47f71177f32bcd101b7573ec9171e6a57f4f4d31148d38e382306f42996874b`。元素数差恰等于一份词表，元数据本身不能证明文件内张量对应关系、等值性或运行时共享。此处未据此宣称已核完整权重。实际文件、加载副本、打包及量化附表要另计。

每个缓存位置有 2LK=57,344 个未扩头的键值元素。若为 16 位则每位置 112 KiB，40,960 位置单份静态载荷为 4,697,620,480 字节。脚本按指定字宽对各项计算 ⌈元素数×位宽/8⌉。已有前缀、新增、留存、嵌入、输出以及逻辑权重载荷均只计数据本体。最大单份留存不涵盖同步双模型、旧新缓存同时驻留、扩头、临时缓冲与运行库，更不能代替实测峰值或带宽。40,960 仅为配置约束。

## 记录格式与判据

运行 `python3 -IB price.py < trace.json`。输入单方对象，或由 `baseline` 和 `candidate` 两个单方对象组成。也可调用 `price.quote(steps, removed, **options)` 和 `price.compare(baseline, candidate)`。

* `removed` 是 28 个 0 到 3,071 的整数。教师对照全零。可选 `weight_bits, kv_bits, activation_bits, logit_bits` 按所声明的统一格式计。可选 `attention` 为 `causal`、`dense` 或默认 `unknown`，允许逐次覆盖。仅有因果掩码不证明物理计算跳过了无效位置。
* `steps` 逐项记录 `lane, phase, prefix, rows, logits`，后三项分别是 p、n、o。可选 `padded_prefix, padded_rows` 默认等于 p、n，`cache` 默认 true，表示留存本次缓存。仅在只执行主体、完全未调用输出头时可填 `body_only=true, logits=0`。
* 教师侧只有 `teacher`，候选侧从 `candidate` 开始，调用全教师填 `callback`。首项为 `prefill` 且前缀为零，`append` 要求沿用上一项同模型留存的两种长度。切换模型必须 `rebuild`，已有前缀按零计，rows 至少覆盖上一次的全部有效位置。回到候选亦同。丢弃的候选计算、每次回调、失败重试都要逐次保留。新独立上下文另报，不能漏掉返回后的再编码。长度校验不能核准词元内容、执行次数、调用权或前缀身份，这些必须对原回执核对。
* 可选 `measurements` 中 CPU 时间分为互不重叠的 `build_cpu_ns, certificate_cpu_ns, execution_cpu_ns, callbacks_cpu_ns, tools_cpu_ns, verification_cpu_ns`，含构建、发证、主体执行、回调、真实工具及复核。总体另列 `wall_ns, peak_bytes, asset_bytes, io_read_bytes, io_write_bytes, memory_traffic_bytes, human_ns`。未测填 null 或省略。只有确认未发生才能填零。两侧均齐全才给实测差额。峰值须直接测整体，同一任务量只计一次实际构建和发证，不可反复摊薄或只给候选免计。
* 差额统一为教师减候选。`same_shape_ffn_delta` 只比较候选相同前向下局部 FFN 缩窄，完整形状差额用 `scheduled_mac_delta`。脚本没有授权、法律真值、同案覆盖、实测真实性和失败处置的独立凭据，故 `total_reduction_established` 恒为 false。对照仍需核同一业务目标、输入、工具环境、回执、证据、终态和同机计量。独立完成与依赖回调分别报告。

## 可重放的合成反例

运行 `python3 -IB price.py --example`。固定无填充的 128 行预填，理想因果计算，只投影最后一行，候选每层物理少一个 FFN 通道。教师为 57,473,892,352 MAC，候选为 57,462,882,304 MAC，局部少 11,010,048。若同一候选随后一次全前缀回调，合计变成 114,936,774,656 MAC。单独改为候选全行读出，差额变为 −19,747,962,880。单独改为候选完整矩形注意力，差额变为 −921,174,016。这三种反转仅检验账式，均无真实业务结果或速度含义。
