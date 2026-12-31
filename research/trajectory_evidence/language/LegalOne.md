# 中文法律教师选型补记 · LegalOne-1.7B

**本次仍优先 [Qwen3-0.6B 固定版](https://huggingface.co/Qwen/Qwen3-0.6B/blob/c1899de289a04d12100db370d81485cdf75e47ca/README.md#agentic-use)。** 它有厂商工具调用说明，发布许可一致，适合先检验真实工具回执下的同案计算节省。LegalOne 可保留作法律领域对照。它有原生工具模板，权重能否自主选工具、传参和根据失败回执改正仍无实测，权重许可也有歧义。两者均未运行。

## 固定原件与许可

[官方固定清单](https://huggingface.co/api/models/CSHaitao/LegalOne-1.7B/revision/5e46bfdbff46a5938d8dc871fc6b9db3f1f8008e?blobs=true)公开、无门槛。revision 为 `5e46bfdbff46a5938d8dc871fc6b9db3f1f8008e`，该版全部文件逻辑大小 4,086,790,546 字节。以下三件均未取回，摘要为发布方 LFS 记录。

|文件|字节|SHA256|
|---|---:|---|
|model.safetensors|4,063,515,640|6332dda459122a33ea6d3d575cb52184aa6487eb85c4700665840c6da8f3693f|
|tokenizer.json|11,422,654|aeb13307a71acd8fe81861d94ad54ab689df773318809eed3cbe794b4492dae4|
|tokenizer_config.json|5,404|443bfa629eb16387a12edbf92a76f6a6f10b2af3b53d87ba1550adfcf45f7fa0|

已核小配置与独立模板留存时，三件共 4,074,943,698 字节。分词器主体与[两版 Qwen3](models.json)的发布摘要相同，专属配置仍须单核。配置请求跳转到官方 CDN，未跟随取件。未读权重或分词器主体。

[模型卡](https://huggingface.co/CSHaitao/LegalOne-1.7B/blob/5e46bfdbff46a5938d8dc871fc6b9db3f1f8008e/README.md)第 2 行及 API 标 MIT，第 171 行却将项目指向 Apache-2.0。[项目说明](https://github.com/CSHaitao/LegalOne/blob/5b1b11de6b9104627f78fa6e9a6fad2ea54c68a6/README.md#L434)和[许可正文](https://github.com/CSHaitao/LegalOne/blob/5b1b11de6b9104627f78fa6e9a6fad2ea54c68a6/LICENSE)为 Apache-2.0。[基座 Qwen3-1.7B-Base](https://huggingface.co/Qwen/Qwen3-1.7B-Base/blob/ea980cb0a6c2ae4b936e82123acc929f1cec04c1/LICENSE)也是 Apache-2.0。该权重仓没有独立 LICENSE，未见双许可或权重优先条款。仅凭项目或基座许可无法唯一判定衍生权重条款，纳入正式实验前应取得发布方对本 revision 的明确说明。

## 模板实核与 CPU 边界

[独立模板](https://huggingface.co/CSHaitao/LegalOne-1.7B/blob/5e46bfdbff46a5938d8dc871fc6b9db3f1f8008e/chat_template.jinja) 4,168 字节，SHA256 为 `a55ee1b1660128b7098723e0abcd92caa0788061051c62d51cbe87d9cf1974d8`，与两版 Qwen3 指令模型的模板逐字节相同。用现有 Transformers 5.7.0 的 render_jinja_template 离线渲染，未分词、未请求模型或真实工具。

- 传入 tools 后出现工具声明，撤去后消失。传入助手历史调用 `probe_doc({"ref":17})` 与字符串回执 `R_OK_17`，能从助手段解析出原参数，返回段有 `<tool_response>` 并继续生成助手提示。名称和数值由检查者提供，只检验序列化。
- 只改变回执关联 ID，渲染结果不变。把字符串返回换成对象，响应正文为空。宿主须独立核对调用身份，将结构化结果序列化成字符串再送入模板。
- 模型卡第 69–107 行的示例实际加载 **8B**，展示用户提问和思考后回答。LEAD 属于训练数据构造，未给出 1.7B 实际工具闭环证据。

[配置](https://huggingface.co/CSHaitao/LegalOne-1.7B/blob/5e46bfdbff46a5938d8dc871fc6b9db3f1f8008e/config.json)在现有 PyTorch 2.8.0+cpu 环境离线读为 Qwen3Config，映射到已安装 Qwen3ForCausalLM，无需远程代码。28 层全注意力，宽 2,048，16 个查询头、8 个键值头，头宽 128。32 GiB 主机具备短上下文 CPU 试载条件，未验实际加载、分词或速度。BF16 文件约 3.78 GiB，4,096 位置的紧凑 BF16 KV 另需 448 MiB，不能据文件大小保证 4 GB 显存全驻留。按[原计量](Price.md)的稠密形状，仅 Q/K/V/O 与门控前馈每输入行约 14.09 亿乘加，是 0.6B 的 3.2 倍。这个比例不代表实际总耗时。

**待审批仍只建议一项**　Qwen/Qwen3-0.6B，`c1899de289a04d12100db370d81485cdf75e47ca` 的 model.safetensors 和 tokenizer.json，合计 1,514,722,982 字节。限定核查了 HF 中文 law / legal 目录各前 25 条并抽核两款，未发现同时具备明确许可、小型中国法生成能力及工具调用证据的更优替代者。未下载模型、安装依赖、运行 CI 或读取案件材料。
