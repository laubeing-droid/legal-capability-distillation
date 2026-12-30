# 共享、复算与外部回执的证据边界

2026-12-30 UTC 核阅。下列 GitHub 链接均固定到作者或维护方公开仓的提交，行号按文件原文。外证仅表明公开材料中有该设计或实现。未取得这些型号的训练轨迹、检查点、运行配置或实测激活，未调用模型、安装依赖或运行外部评测。文中推论只约束本研究的数学接口。引用公开资料的许可与使用模型、分发权重或训练数据的授权分别核算。

## 1. 共享计算时必须保存什么

**DeepSeek-V4.1-Flash。** [DeepInfer 支持对象](https://github.com/deepseek-ai/DeepInfer/blob/cdd32f0ce5827ccdb817745d961d27c5353ec61e/README.md#L3-L7)及[缺省模型标识](https://github.com/deepseek-ai/DeepInfer/blob/cdd32f0ce5827ccdb817745d961d27c5353ec61e/README.md#L75-L79)明确指向 `DeepSeek-V4.1-Flash-1017`。两个层次须区分。

- 输入端在[厂商示例](https://github.com/deepseek-ai/deepseek-recipe/blob/935817c66f5d6e64838f419692545f06787e485f/README.md#L80-L91)把结构化请求转换成会话，再由 `DeepseekV41Encoding` 渲染。该接口能核对输入表示，不能证明隐藏层保真。
- 内部在[共享拓扑](https://github.com/deepseek-ai/DeepInfer/blob/cdd32f0ce5827ccdb817745d961d27c5353ec61e/deepinfer/model_executor/models/v4_modules/cross_layer.py#L12-L32)将静态映射与每次前向运行的状态分开，[配置校验](https://github.com/deepseek-ai/DeepInfer/blob/cdd32f0ce5827ccdb817745d961d27c5353ec61e/deepinfer/model_executor/models/v4_modules/cross_layer.py#L73-L93)分别约束 KV、索引键、候选和共享区间。[解码层](https://github.com/deepseek-ai/DeepInfer/blob/cdd32f0ce5827ccdb817745d961d27c5353ec61e/deepinfer/model_executor/models/decoder_layer.py#L134-L160)在条件满足时保留供后续消费者使用的隐藏表示，还区分紧凑版和完整版本。由此可核框架支持此路径。具体检查点启用了哪些层、对哪些样本生效仍缺配置与运行证据。

**本研究取舍。** 一份共享量需绑定来源、值的适用范围、版本和消费者集合。证据变更后，所有读过过期值的分支都进入失效判断，包括曾利用该值排除候选的选择器。只按上次选中分支的边传播可能漏掉新分支。核对[推理框架 Apache-2.0](https://github.com/deepseek-ai/DeepInfer/blob/cdd32f0ce5827ccdb817745d961d27c5353ec61e/README.md#L100-L102)及[编码项目代码和公开文档 MIT](https://github.com/deepseek-ai/deepseek-recipe/blob/935817c66f5d6e64838f419692545f06787e485f/README.md#L158-L162)，后者另列分词器声明。

## 2. 同权重两次计算并不自动收敛

**GLM-5.4。** [官方中文说明](https://github.com/zai-org/GLM-5/blob/a53c22b66ea6eec7d76c8039b2db7c49236821ed/README_zh.md#L18-L26)所嵌的[5.4 原图](https://github.com/zai-org/GLM-5/blob/a53c22b66ea6eec7d76c8039b2db7c49236821ed/resources/model_54.png)明确标出两次运行共享 L27–54 权重。第二轮省去索引器，使用首轮的 KV 潜表示和 top-k 索引，另有第二轮的局部窗口。图中两道门的更新均写成

$$
x_j=x_{j-1}+\beta_j(h_j-x_{j-1}),\quad j=1,2 .
$$

**本研究推论。** 共享参数允许两轮有不同的旁路与读集。令 $h=H_\theta(x,c)$，$c$ 含首轮缓存。若同一分支上 $0\le b,b'\le 1$ 为标量门，在共同范数下 $\|h-h'\|\le L_x\|x-x'\|+L_c\|c-c'\|$，$\|h'-x'\|\le R$，则对更新 $F=x+b(h-x)$，直接加减 $x'+b(h'-x')$ 给出

$$
\|F-F'\|\le (1-b+bL_x)\|x-x'\|+bL_c\|c-c'\|+R|b-b'|.
$$

仅控制主干斜率会漏掉缓存误差和门漂移。离散索引切换须另证候选分差或枚举分支。即使无缓存、常数门 $b=1/2$，取 $h=3x$ 也会得到 $F=2x$。图示不能推出按需复算一定有益、可跳过任意层、迭代收敛或小网应取相同深度。[仓根许可证为 Apache-2.0](https://github.com/zai-org/GLM-5/blob/a53c22b66ea6eec7d76c8039b2db7c49236821ed/LICENSE#L1-L5)，未从此推定 5.4 权重许可。

**Ouro。** [Scaling Latent Reasoning via Looped Language Models，arXiv:2510.25741](https://arxiv.org/abs/2510.25741) 为待核文献定位。当前网络对 arXiv、Hugging Face 和智谱博客的直接文档访问返回 CONNECT 403。未核得 Ouro 作者原文或确认的作者代码，未将第三方复现作为原始证据。循环次数、退出分布、损失和许可均不据此赋值。上面的两轮依据来自已读的智谱原图。

## 3. 时序状态与并行分支的不同责任

**Qwen3.5。** [Transformers 文档所指的稠密变体](https://github.com/huggingface/transformers/blob/312d00aad03056da5ae56c1302b5db594b92e711/docs/source/en/model_doc/qwen3_5.md#L27-L29)混用线性注意力与全注意力。[Qwen 与 Hugging Face 团队实现](https://github.com/huggingface/transformers/blob/312d00aad03056da5ae56c1302b5db594b92e711/src/transformers/models/qwen3_5/modeling_qwen3_5.py#L521-L536)的逐词元参考路径，按单头列向量记号，用进入循环后的键、查询和值，先衰减 $A=d_t S_{t-1}$，再算 $S_t=A+k_t[\beta_t(v_t-A^\top k_t)]^\top$，用 $S_t^\top q_t$ 读出。[缓存写回](https://github.com/huggingface/transformers/blob/312d00aad03056da5ae56c1302b5db594b92e711/src/transformers/models/qwen3_5/modeling_qwen3_5.py#L724-L726)带层号。[代码头部注明 Apache-2.0](https://github.com/huggingface/transformers/blob/312d00aad03056da5ae56c1302b5db594b92e711/src/transformers/models/qwen3_5/modeling_qwen3_5.py#L7-L19)。

**本研究取舍。** 消费新输入的时序更新与固定输入上的内部复算要分账。若某状态已并入回执，重读同一回执时不得再执行一次非幂等写入。保留来源与重建所需前缀，才能在更正早期状态后判断哪些后继仍有效。该实现没有证明任意压缩状态都能恢复证据。

**Kimi K2.5。** [原厂参数表](https://github.com/MoonshotAI/Kimi-K2.5/blob/e09fa8bb2e0ec8e806202897a4789c823387cfe5/README.md#L41-L54)列出 384 个专家、每个词元选择 8 个、共享专家 1 个。[多步调用说明](https://github.com/MoonshotAI/Kimi-K2.5/blob/e09fa8bb2e0ec8e806202897a4789c823387cfe5/README.md#L685)单列交错推理与工具调用。专家分工和工具回执属于不同机制。对本研究，常驻支路、按需支路及两者汇合均须计入成本和干扰检验。多步能力不能仅由专家数量推断。小网加支路需要独立收益证据。[仓和权重声明](https://github.com/MoonshotAI/Kimi-K2.5/blob/e09fa8bb2e0ec8e806202897a4789c823387cfe5/README.md#L695-L697)采用 Modified MIT，[第 23–27 行](https://github.com/MoonshotAI/Kimi-K2.5/blob/e09fa8bb2e0ec8e806202897a4789c823387cfe5/LICENSE#L23-L27)对超过指定月活或收入门槛的商业产品另有展示条件。

## 4. 工具调用的终态与过程分开验收

**Sierra τ-bench 2.0，2026-12-18 提交。** [作者仓版本说明](https://github.com/sierra-research/tau2-bench/blob/9daa383b5fe51615248e320759c86a9e100ba5fa/README.md#L15-L27)涵盖多语言模拟客服，其中包括中文。[同仓比较说明](https://github.com/sierra-research/tau2-bench/blob/9daa383b5fe51615248e320759c86a9e100ba5fa/README.md#L89-L104)明确任务、提示、模拟用户、裁判和规范化规则变化会破坏跨版本可比性。[环境评测源文件](https://github.com/sierra-research/tau2-bench/blob/9daa383b5fe51615248e320759c86a9e100ba5fa/src/tau2/evaluator/evaluator_env.py#L85-L131)分别重放预测轨迹和参考动作，比较两侧数据库状态哈希。[后续代码](https://github.com/sierra-research/tau2-bench/blob/9daa383b5fe51615248e320759c86a9e100ba5fa/src/tau2/evaluator/evaluator_env.py#L133-L165)仅按任务选取的评价项合并数据库检查和环境断言。[仓根许可 MIT](https://github.com/sierra-research/tau2-bench/blob/9daa383b5fe51615248e320759c86a9e100ba5fa/LICENSE#L1-L9)。这里核对的是 2026 版评测代码，未把模拟客服视为真实法律业务。

**本研究取舍。** 同一合法终态允许多条可验路径。按契约冻结初态、工具版本、权限、实际回执与终态判定，逐步审计不可逆副作用。终态相同仍可能经过一次未授权外发，单靠数据库相等无法排除。反过来，合法路径也可能只因无关时间戳不同而得到不同哈希。应事前定义可忽略字段与受保护的历史事件，独立记录教师一致性、任务验收和每条路径成本。参考动作及终态判据仅留在验收端。
