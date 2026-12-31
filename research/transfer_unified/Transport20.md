# `Transport20`：绑定具体操作与参数摘要的回执传输协议、规范守卫学生超越有瑕疵教师定理与信息守恒任务商空间下界

- **模块文件**：`research/transfer_unified/Transport20.lean`（共 `1,603` 行，`14` 条公开顶层 `theorem` 声明）
- **前置导入**：仅 `import Closure19`（严格遵循第二波增量扩展架构，对既有 `Spine19`、`GroupA19`..`GroupF19`、`Closure19` 保持零字节冻结兼容）
- **下游消费模块**：`Closure20`
- **候选源码与验证状态口径**：纯 Lean `4.30.0` `Init` 核心库候选形式化源码；单一顶层 `namespace Transport20 .. end Transport20`；零外部数学库依赖、零占位前提、零合成实证冒充（所有数学见证显式标注 `Closure19.WitnessEpistemicKind19.syntheticModelWitness`，实证传输审计载体保持纯 `: Prop` 外部前提而不作人工数值构造）；本地 15 门静态预检零错误零告警，**远端 `lean-4.30.0-linux` CI 状态：`CI_NOT_RUN`（候选源码，待远端编译核验）**。

---

## 一、模块目标与增量闭合的三项核心理论缺口

在 `Closure19` 已锁定的统一形式化基线上，`Transport20.lean` 在不修改任何既有第一波声明的前提下，闭合以下三项深层数学与协议边界缺口：

1. **同游标跨操作回执碰撞缺口（闭合于 §1，`L10`–`L929`）**：
   在 `GroupF19.IncomingReceipt19`、`GroupF19.receiptBindingValid19` 与 `Closure19.ExternalReceiptTransportObligations19` 中，在线回执信封仅绑定案件信封元信息 `(matterId, matterVersion, runId, stamp, authActive, obsTime)` 与步进游标序号 `curT < receiptsConsumed`，**并未绑定该步实际派发的操作代码 `actionCode`、操作参数摘要 `paramDigest` 与单调唯一派发标识 `dispatchUid`**。`Transport20` 首先在具体定金执行系统 `Closure19.concreteDepositSystem19` 上构造同游标碰撞系统 `collidingDepositSystem20`，证明在完全相同的 `(matterId = 160, matterVersion = 1, runId = 1, stamp, curT = 0)` 下，两套系统分别执行不同操作 `[0]` 与 `[1]`，但 `Closure19.ExternalReceiptTransportObligations19` 对任意传输审计记录 `trAudit` 完全等价（`↔`），且旧版 `GroupF19.processIncomingReceipt19` 会将操作 `1`（参数 `[160, 1]`）的回执在操作 `0`（参数 `[57200, 1400]`）待决期间误判放行并推进状态（`sameCursorCrossOperationCollisionCounterexample20`）。进而定义绑定 `(dispatchUid, actionCode, paramDigest)` 的 `DispatchRecord20`、`WireBoundReceipt20`、在线校验器 `verifyOperationBoundReceipt20`、失败封闭单步执行器 `applyOperationBoundReceiptStep20` 与升级版 `: Prop` 外部传输义务 `StrictOperationBoundTransport20`，证明校验接受充要条件、失配必拦截挂起定理、向下兼容 `Closure19.ExternalReceiptTransportObligations19` 定理及跨步重放必拒定理（`strictTransportImpliesClosure19Transport20`）。
2. **仅能反驳零模仿误差而未正面定量刻画受控学生严格超越有瑕疵教师缺口（闭合于 §2，`L931`–`L1162`）**：
   `GroupA19.teacher_match_fails_true_task` 在单样本上证明了克隆有瑕疵教师会违反独立规范任务规约 `TrueTaskSpec19`，但尚未在批量任务与同批资源摊销层面给出“由 `GroupA19.determine19` 规范认定守卫的受控学生策略严格超越有瑕疵教师”的普遍定理。`Transport20` 定义批量真实规范达标计数 `trueSuccessCount20` 与 `determine19` 驱动的双路受控学生策略 `determine19GuardedStudentPolicy20`，证明：只要受控学生在合规主路径上保持教师已达标样本不退化，且在至少一例规范瑕疵样本 `xErr`（如上游授权撤销导致 `detOf xErr ≠ .determined`）上路由至规范恢复动作达标而教师盲目直发失败，则受控学生在**真实法律任务达标数上严格大于教师（`<`）**、在瑕疵样本上必然违背教师输出，同时在同批总模型步数（含离线编译开销 `offlineBuildTicks`）上**严格低于原生教师总开销**（`studentExceedsImperfectTeacherOnTrueTask20`），并给出 `16` 案溯源撤销批次的具体数值见证（达标数 `16 > 12`，总开销 `2536 < 8192`，显式标注 `.syntheticModelWitness`）。
3. **有限码本容量对任务商空间的鸽笼下界与信息守恒分离缺口（闭合于 §3，`L1164`–`L1603`）**：
   当受控表征或切口状态仅有 $K$ 个可区分编码而有界法律任务存在 $M > K$ 个两两可行动作不相交（或分属不同 `GroupA19.TaskEquiv19` 等价类）的案件代表元时，`Transport20` 由有限鸽笼原理严格证明任何编码—解码对必然在至少一类合法案件上发生任务失败（`pigeonholeInsufficientCodesFailsLegalTask20`）或正缩放资费族最坏超额损失非零（`pigeonholeInsufficientCodesFailsTaskEquivFamily20`）。反之，当 $r < N$ 且 $0 < M \le 2^r$ 时，在规模为 $2^N$ 的原始开放文本空间 $\mathrm{Fin}(2^N)$ 上同时证明**信息守恒不可逆下界**与**有界法律任务零超额损失可达性**的精确分离（`informationConservationTaskQuotientSeparation20`）：任何 $r$ 比特受控编码至多还原 $2^r$ 份原始文本、至少 $2^N - 2^r > 0$ 份原始文本严格不可恢复（不记忆、不还原开放原始语料），但显式可计算商编码 `(encodeLegalTaskQuotient20, decodeLegalTaskAction20)` 在全部 $2^N$ 份文档上实现严格为 $0$ 的法律任务超额决策损失（含 $N = 1024, r = 4, M = 12$ 的具体分离见证 `concreteCorpusVsLegalQuotientWitness20`）。

---

## 二、核心数学定义、定理推导与反例构造

### 2.1 操作与参数绑定的在线回执协议及同游标碰撞反例（§1）

#### 2.1.1 派发记录、线上传输回执与在线校验充要条件
定义外发派发记录 $d \in \mathrm{DispatchRecord20}$（`L10`）与线上传输回执 $r \in \mathrm{WireBoundReceipt20}$（`L22`）：
$$d = (\mathrm{uid}, a, \pi, m, v, \rho, t_{\mathrm{cur}}), \qquad r = (\mathrm{uid}', a', \pi', m', v', \rho', \sigma_{\mathrm{st}}, \alpha_{\mathrm{act}}, \tau_{\mathrm{obs}}, y, \mathrm{sigValid}),$$
其中遗忘投影 $r.\mathrm{toIncoming19} := (m', v', \rho', \sigma_{\mathrm{st}}, \alpha_{\mathrm{act}}, \tau_{\mathrm{obs}}, y) \in \mathrm{GroupF19.IncomingReceipt19}$（`L38`）。

在线校验器 $\operatorname{verifyOperationBoundReceipt20}(d, s, T_{\exp}, r)$（`L65`）依次核验通道签名有效性、基础案件信封与新鲜度 `GroupF19.receiptBindingValid19`、派发记录与当前运行态 $(s.2.\mathrm{matterId}, s.2.\mathrm{matterVersion}, s.2.\mathrm{runId})$ 的一致性，以及 $(\mathrm{uid}', a', \pi') = (\mathrm{uid}, a, \pi)$ 的逐项严格相等。
- **充要定理 `verifyOperationBoundReceipt20_accepted_iff`（`L127`）**：
  $$\operatorname{verifyOperationBoundReceipt20}(d, s, T_{\exp}, r) = \mathrm{accepted}(y_0) \iff \begin{cases} y_0 = r.\mathrm{payload} \land r.\mathrm{sigValid} = \mathrm{true}, \\ \operatorname{receiptBindingValid19}(s, T_{\exp}, r.\mathrm{toIncoming19}) = \mathrm{true}, \\ (d.\mathrm{matterId}, d.\mathrm{matterVersion}, d.\mathrm{runId}) = (s.2.\mathrm{matterId}, s.2.\mathrm{matterVersion}, s.2.\mathrm{runId}), \\ (r.\mathrm{replyDispatchUid}, r.\mathrm{confirmedActionCode}, r.\mathrm{confirmedParamDigest}) = (d.\mathrm{dispatchUid}, d.\mathrm{actionCode}, d.\mathrm{paramDigest}). \end{cases}$$
- **失配失败封闭拦截定理 `mismatchedOperationOrParamReceiptRejected20`（`L205`）**：
  只要发生 $r.\mathrm{sigValid} = \mathrm{false}$、$r.\mathrm{replyDispatchUid} \neq d.\mathrm{dispatchUid}$、$r.\mathrm{confirmedActionCode} \neq d.\mathrm{actionCode}$ 或 $r.\mathrm{confirmedParamDigest} \neq d.\mathrm{paramDigest}$ 四类异常之一，单步执行器 $\mathrm{out} = \operatorname{applyOperationBoundReceiptStep20}(\dots)$（`L100`）必然满足：
  $$\mathrm{out}.\mathrm{accepted} = \mathrm{false} \land \mathrm{out}.\mathrm{nextState} = s \land \mathrm{out}.\mathrm{nextTaskState} = \mathrm{ts} \land \mathrm{out}.\mathrm{releasedArtifact} = \mathrm{none} \land d \in \mathrm{out}.\mathrm{unverifiedDispatches} \land \mathrm{out}.\mathrm{workChecklist} \neq [].$$

#### 2.1.2 游标级传输义务的操作盲区与同游标碰撞反例
- **结构性盲区定理 `externalReceiptTransport19_blind_to_operation20`（`L258`）**：
  对任意两套绑定系统 $\mathrm{sys}_A, \mathrm{sys}_B$，只要二者在批次 $\mathrm{batch}$ 上具有相同的 `matterIdOf`、`matterVersionOf`、`receiptMetaOf`、初始 `runId` 以及相同的回执消费游标数 $\mathrm{receiptsConsumed}$，则无论两套系统在同一步派发的操作码与业务参数如何迥异，对任意传输审计记录 $\mathrm{trAudit}$ 恒有：
  $$\operatorname{ExternalReceiptTransportObligations19}(\mathrm{sys}_A, \mathrm{batch}, \mathrm{trAudit}) \iff \operatorname{ExternalReceiptTransportObligations19}(\mathrm{sys}_B, \mathrm{batch}, \mathrm{trAudit}).$$
- **具体同游标跨操作碰撞反例 `sameCursorCrossOperationCollisionCounterexample20`（`L606`）**：
  在 `Closure19.solvableDepositWorld19`（`matterId = 160, matterVersion = 1, runId = 1, curT = 0`）上构造输出头对调的合法绑定系统 `collidingDepositSystem20`（`L319`），以及同信封异操作的派发对 `sampleDispatchActA20`（操作 `0`，参数 `[57200, 1400]`）与 `sampleDispatchActB20`（操作 `1`，参数 `[160, 1]`）：
  1. `concreteDepositSystem19` 执行动作序列 `[0]`，`collidingDepositSystem20` 执行动作序列 `[1]`，但二者在 `ExternalReceiptTransportObligations19` 下完全不可区分；
  2. 在操作 `0` 待决状态下注入操作 `1` 的合法签名回执 `sampleWireReceiptActB20`，旧版 `GroupF19.processIncomingReceipt19` 返回 `(true, onValidState collisionInitState20 0)` 错误推进状态；
  3. 新版 `verifyOperationBoundReceipt20` 精确返回 `.rejectedOperationMismatch 0 1`，且 `applyOperationBoundReceiptStep20` 冻结状态、撤回正式工件放行并生成非空人工复核清单。

#### 2.1.3 升级版操作绑定传输义务、向下兼容性与防跨步重放
定义升级版外部传输义务 `StrictOperationBoundTransport20 sys paramDigestOf batch tr : Prop`（`L717`），在 `OperationTransportAudit20`（`L695`）上额外要求：单世界内 `dispatchUid` 跨步严格单射、外发 `DispatchRecord20` 与运行日志 `executedLog[curT]?` 的实际执行动作及 `paramDigestOf` 严格一致、线上传输回执对 `(dispatchUid, actionCode, paramDigest)` 完成有效签名确认。
- **向下兼容与防重放定理 `strictTransportImpliesClosure19Transport20`（`L770`）**：
  $$\operatorname{StrictOperationBoundTransport20}(\mathrm{sys}, \mathrm{paramDigestOf}, \mathrm{batch}, \mathrm{tr}) \implies \operatorname{ExternalReceiptTransportObligations19}(\mathrm{sys}, \mathrm{batch}, \mathrm{tr}.\mathrm{toAudit19}),$$
  同时保证每一步已消费回执的操作码与实际执行日志严格吻合，且对任意不同步序号 $t_1 \neq t_2$（$t_1, t_2 < \mathrm{receiptsConsumed}$），将第 $t_2$ 步回执重放至第 $t_1$ 步派发记录必被 `verifyOperationBoundReceipt20` 确定性拒绝（由 `dispatchUid` 单射性导出矛盾）。
- **合成模型模式一致性定理 `syntheticTransportSchemaConsistent20`（`L865`）**：
  在显式标注 `witnessKind = .syntheticModelWitness` 的双步合成序列上，同时证明参数一致序列可满足 `SyntheticTransportSchemaConsistent20` 且篡改参数摘要序列（`[99999, 1] ≠ [160, 1]`）必被证伪。

---

### 2.2 规范守卫受控学生严格超越有瑕疵教师与同批摊销收益（§2）

对任意批次 $B = [x_1, \dots, x_n]$、独立于教师的真实规范任务规约 $\mathrm{specOf}(x)$ 与初始任务态 $\mathrm{initOf}(x)$，定义真实任务达标计数（`L934`）：
$$\operatorname{trueSuccessCount20}(\mathrm{specOf}, \mathrm{initOf}, \pi, B) := \sum_{x \in B} \mathbb{I}\bigl[\operatorname{SatisfiesTrueTask19}(\mathrm{specOf}(x), \mathrm{initOf}(x), \pi(x)) = \mathrm{true}\bigr].$$
定义由 `GroupA19.determine19` 认定结果 $\mathrm{detOf} : X \to \mathrm{DetStatus19}$ 驱动的规范守卫学生策略（`L1002`）：
$$\pi_{\mathrm{stu}}(x) = \operatorname{determine19GuardedStudentPolicy20}(\mathrm{detOf}, \pi_{\mathrm{fast}}, \pi_{\mathrm{rec}}, x) := \begin{cases} \pi_{\mathrm{fast}}(x), & \mathrm{detOf}(x) = \mathrm{determined}(\dots), \\ \pi_{\mathrm{rec}}(x), & \text{其他情形（缺失必填依据、冲突未决、超期或未知扩展挂起）}. \end{cases}$$

- **保底不退化定理 `studentAtLeastTeacherTrueSuccess20`（`L947`）**：若对 $\forall x \in B$，教师达标均蕴含学生达标，则 $\operatorname{trueSuccessCount20}(\pi_{\mathrm{tea}}, B) \le \operatorname{trueSuccessCount20}(\pi_{\mathrm{stu}}, B)$。
- **严格超越有瑕疵教师主定理 `studentExceedsImperfectTeacherOnTrueTask20`（`L1018`）**：
  若批次 $B$ 中存在规范瑕疵案件 $x_{\mathrm{err}} \in B$ 使得：
  1. $\mathrm{detOf}(x_{\mathrm{err}})$ 非 `.determined`（规范认定阻断直发）；
  2. 教师在 $x_{\mathrm{err}}$ 上违反真实任务规约（$\operatorname{SatisfiesTrueTask19}(\dots, \pi_{\mathrm{tea}}(x_{\mathrm{err}})) = \mathrm{false}$），而规范恢复分支达标（$\operatorname{SatisfiesTrueTask19}(\dots, \pi_{\mathrm{rec}}(x_{\mathrm{err}})) = \mathrm{true}$）；
  3. 对其余教师已达标样本，$\pi_{\mathrm{stu}}$ 保持达标不退化；
  4. 单案模型开销满足 $c_{\mathrm{cand}}(x) + \Delta \le c_{\mathrm{nat}}(x)$（$\forall x \in B$）且离线构建开销 $C_{\mathrm{off}} < |B| \cdot \Delta$；
  则受控学生同时满足：
  $$\begin{aligned}
  &\pi_{\mathrm{stu}}(x_{\mathrm{err}}) = \pi_{\mathrm{rec}}(x_{\mathrm{err}}) \neq \pi_{\mathrm{tea}}(x_{\mathrm{err}}), \\
  &\operatorname{trueSuccessCount20}(\mathrm{specOf}, \mathrm{initOf}, \pi_{\mathrm{tea}}, B) < \operatorname{trueSuccessCount20}(\mathrm{specOf}, \mathrm{initOf}, \pi_{\mathrm{stu}}, B), \\
  &C_{\mathrm{off}} + \sum_{x \in B} c_{\mathrm{cand}}(x) < \sum_{x \in B} c_{\mathrm{nat}}(x).
  \end{aligned}$$
- **16 案法定溯源批次具体见证 `concreteStudentExceedsTeacherBatchWitness20`（`L1134`）**：
  在显式标注 `.syntheticModelWitness` 的 $16$ 案批次（$12$ 案祖先印章有效、`determine19` 返回 `.determined [(1, 57200)] []`；$4$ 案上游父证据印章失效级联排除、`determine19` 返回 `.missingRequired [1]`）上：有瑕疵教师盲目输出 `.fastIssueOnRevoked` 仅达标 $12/16$ 案（全量词表开销 $16 \times 512 = 8192$ 步）；规范守卫学生在 $12$ 案上走快速分支（$64$ 步/案）、在 $4$ 案撤销样本上切换 `.recheckAndRebind`（$192$ 步/案），加上离线构建 $1000$ 步，同时达成**真实任务达标数 $16 > 12$** 与**总模型开销 $2536 < 8192$**。

---

### 2.3 任务商空间鸽笼容量下界与信息守恒分离定理（§3）

#### 2.3.1 码本不足导致法律任务必败的鸽笼下界
- **定理 `pigeonholeInsufficientCodesFailsLegalTask20`（`L1170`）**：
  设法律任务存在 $M$ 个代表案件 $\mathrm{rep} : \mathrm{Fin}(M) \to X$，其可行动作集两两不相交：$\forall i \neq j,\ \mathrm{viable}(\mathrm{rep}(i)) \cap \mathrm{viable}(\mathrm{rep}(j)) = \varnothing$。则对任意满足 $K < M$ 的 $K$-码编码器 $\mathrm{enc} : X \to \mathrm{Fin}(K)$ 与任意解码器 $\mathrm{dec} : \mathrm{Fin}(K) \to \mathrm{Action}$，必存在 $i \neq j$ 使得 $\mathrm{enc}(\mathrm{rep}(i)) = \mathrm{enc}(\mathrm{rep}(j))$ 且：
  $$\mathrm{dec}(\mathrm{enc}(\mathrm{rep}(i))) \notin \mathrm{viable}(\mathrm{rep}(i)) \;\lor\; \mathrm{dec}(\mathrm{enc}(\mathrm{rep}(j))) \notin \mathrm{viable}(\mathrm{rep}(j)).$$
- **定理 `pigeonholeInsufficientCodesFailsTaskEquivFamily20`（`L1209`）**：
  若 $M$ 个代表案件两两不满足 `GroupA19.TaskEquiv19` 等价（$\forall i \neq j,\ \neg \operatorname{TaskEquiv19}(\mathrm{legal}, \mathrm{wcLoss}, \mathrm{rep}(i), \mathrm{rep}(j))$），则当 $K < M$ 时，结合 `GroupA19.worstCase_family_zeroExcess_iff_taskEquiv` 的必要性方向与 `GroupB19.finitePigeonholeCollision19`，任何 $K$-码编码器均不可能在正缩放动作资费族 `AchievesTariffFamilyZeroExcess20`（`L1196`）上实现零超额最坏决策损失。

#### 2.3.2 信息守恒不可逆下界与有界法律任务商充分性的严格分离
在 $N$ 比特原始文本空间 $\mathrm{Fin}(2^N)$ 上，利用无重复全枚举 `enumFin20`（`L1252`）定义任意 $r$ 比特编码—重构对 $(\mathrm{enc}, \mathrm{recon})$ 的可恢复原始文本数 $\operatorname{countRecoveredRawDocs20}(\mathrm{enc}, \mathrm{recon})$（`L1382`）与不可恢复原始文本数 $\operatorname{countUnrecoverableRawDocs20}(\mathrm{enc}, \mathrm{recon})$（`L1388`）。

- **主分离定理 `informationConservationTaskQuotientSeparation20`（`L1424`）**：
  当 $r < N$ 且有界法律任务的等价类商映射 $\mathrm{classOf} : \mathrm{Fin}(2^N) \to \mathrm{Fin}(M)$ 满足 $0 < M \le 2^r$ 时：
  1. **信息守恒与原始语料不可逆性**：$2^r < 2^N$（`pow2_strict_mono20`，`L1238`）；对任意 $r$ 比特编码器 $\mathrm{enc}$ 与任意重构器 $\mathrm{recon}$：
     $$\begin{aligned}
     &\operatorname{countRecoveredRawDocs20}(\mathrm{enc}, \mathrm{recon}) + \operatorname{countUnrecoverableRawDocs20}(\mathrm{enc}, \mathrm{recon}) = 2^N, \\
     &\operatorname{countRecoveredRawDocs20}(\mathrm{enc}, \mathrm{recon}) \le 2^r, \\
     &\operatorname{countUnrecoverableRawDocs20}(\mathrm{enc}, \mathrm{recon}) \ge 2^N - 2^r > 0,
     \end{aligned}$$
     且必存在不可恢复原始文档 $x \in \mathrm{Fin}(2^N)$ 使得 $\mathrm{recon}(\mathrm{enc}(x)) \neq x$，其在原始文本恒等还原损失 $\mathrm{rawLoss}(a, x) = \mathbb{I}[a \neq x]$ 下承受至少为 $1$ 的严格正损失；
  2. **有界法律任务商空间的零超额损失充分性**：显式可计算的 $r$ 比特任务商编码 `encodeLegalTaskQuotient20`（`L1394`）与解码器 `decodeLegalTaskAction20`（`L1400`）将同码样本严格限制在同一 `TaskEquiv19` 等价类内，并在**全部 $2^N$ 份原始文档上实现合法动作准入与零超额最坏法律任务损失**：
     $$\forall x \in \mathrm{Fin}(2^N),\ \mathrm{decTask}(\mathrm{encTask}(x)) \in \mathrm{legal}(x) \;\land\; \forall b \in \mathrm{legal}(x),\ \mathrm{wcLoss}(x, \mathrm{decTask}(\mathrm{encTask}(x))) \le \mathrm{wcLoss}(x, b).$$
- **$1024$ 比特开放文档与 $4$ 比特受控切口具体分离见证 `concreteCorpusVsLegalQuotientWitness20`（`L1528`）**：
  取 $N = 1024$（$2^{1024}$ 份开放原始文本）、$r = 4$（$16$ 个受控切口编码）、$M = 12$（$12$ 类法定定金任务等价类）：任何 $4$ 比特编码器至多恢复 $16$ 份原始文档、至少遗留 $2^{1024} - 16$ 份原始文档不可恢复，同时 `(encTask, decTask)` 在全部 $2^{1024}$ 份文档上实现最优零损失 $\mathrm{wcLoss}(x, \mathrm{decTask}(\mathrm{encTask}(x))) = 0$。

---

## 三、`Transport20.lean` 公开载体与定理精确行号索引（共 `14` 条公开 `theorem`）

| 序号 | 章节 | Lean 声明名称 | 声明种类 | 精确行号 | 核心形式化内容摘要 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| — | §1 | `DispatchRecord20` / `WireBoundReceipt20` / `WireBoundReceipt20.toIncoming19` | `structure` / `def` | `L10`, `L22`, `L38` | 绑定 `dispatchUid`、`actionCode`、`paramDigest` 的派发记录、线上传输回执与向 `IncomingReceipt19` 的遗忘投影 |
| — | §1 | `ReceiptCheckVerdict20` / `verifyOperationBoundReceipt20` / `applyOperationBoundReceiptStep20` | `inductive` / `def` | `L48`, `L65`, `L100` | 六分支细粒度回执核验判决、在线操作参数绑定校验器与失败封闭挂起单步执行器 |
| 1 | §1 | `verifyOperationBoundReceipt20_accepted_iff` | `theorem` | `L127` | 操作与参数绑定回执校验器返回 `.accepted payload` 的九条件充要刻画（`↔`） |
| 2 | §1 | `mismatchedOperationOrParamReceiptRejected20` | `theorem` | `L205` | 签名无效或 `dispatchUid` / `actionCode` / `paramDigest` 任一失配必拦截、冻结双态、撤回工件并生成非空复核清单 |
| 3 | §1 | `externalReceiptTransport19_blind_to_operation20` | `theorem` | `L258` | 同案件信封与同游标消费数下，`Closure19.ExternalReceiptTransportObligations19` 对不同派发操作与参数完全不可区分（`↔`） |
| — | §1 | `collidingDepositTaskSpec20` / `collidingDepositSystem20` / `sampleDispatchActA20`..`sampleWireReceiptActB20` | `def` | `L309`, `L319`, `L349`–`L367` | 与 `Closure19.concreteDepositSystem19` 同信封同游标但派发不同操作的具体碰撞系统与报文实例 |
| 4 | §1 | `sameCursorCrossOperationCollisionCounterexample20` | `theorem` | `L606` | 具体同游标跨操作碰撞反例：`Closure19` 传输义务等价且 `processIncomingReceipt19` 误放行，而 `verifyOperationBoundReceipt20` 精确拦截为 `.rejectedOperationMismatch 0 1` |
| — | §1 | `OperationTransportAudit20` / `OperationTransportAudit20.toAudit19` / `StrictOperationBoundTransport20` | `structure` / `def` | `L695`, `L705`, `L717` | 记录逐步派发与线上传输回执的审计载体及绑定单射 `dispatchUid`、实际执行动作与参数摘要的升级版 `: Prop` 外部传输义务 |
| 5 | §1 | `strictTransportImpliesClosure19Transport20` | `theorem` | `L770` | `StrictOperationBoundTransport20` 向下蕴含 `Closure19.ExternalReceiptTransportObligations19`，并保证执行日志动作吻合与跨步重放（`t1 ≠ t2`）必拒 |
| 6 | §1 | `syntheticTransportSchemaConsistent20` | `theorem` | `L865` | 显式标注 `.syntheticModelWitness` 的双步操作绑定传输模式可满足性与参数篡改可证伪性 |
| — | §2 | `trueSuccessCount20` / `determine19GuardedStudentPolicy20` | `def` | `L934`, `L1002` | 独立 `TrueTaskSpec19` 批量达标计数与由 `GroupA19.determine19` 驱动的规范守卫受控学生策略 |
| 7 | §2 | `studentAtLeastTeacherTrueSuccess20` | `theorem` | `L947` | 受控学生在教师达标子集上保底时的批量真实规范任务不退化不等式（`≤`） |
| 8 | §2 | `studentExceedsImperfectTeacherOnTrueTask20` | `theorem` | `L1018` | 规范守卫受控学生在瑕疵样本上违背教师输出、批量真实任务达标数严格大于教师（`<`）且同批总摊销模型开销严格更低（`<`） |
| 9 | §2 | `concreteStudentExceedsTeacherBatchWitness20` | `theorem` | `L1134` | 显式标注 `.syntheticModelWitness` 的 `16` 案祖先印章撤销批次见证：学生达标 `16 > 12` 且含离线编译总步数 `2536 < 8192` |
| 10 | §3 | `pigeonholeInsufficientCodesFailsLegalTask20` | `theorem` | `L1170` | $K < M$ 时任意 $K$-码表征与解码器在两两可行集不相交的 $M$ 类案件上必然碰撞并在至少一类上任务失败 |
| — | §3 | `AchievesTariffFamilyZeroExcess20` | `def` | `L1196` | 正缩放动作资费族（`0 < scale` 与任意 `tariff`）最坏零超额决策损失谓词 |
| 11 | §3 | `pigeonholeInsufficientCodesFailsTaskEquivFamily20` | `theorem` | `L1209` | $K < M$ 时任意 $K$-码表征无法在含 $M$ 个不同 `TaskEquiv19` 等价类的正缩放资费任务族上实现零超额最坏损失 |
| 12 | §3 | `pow2_strict_mono20` | `theorem` | `L1238` | 幂基 $2^r < 2^N$（$r < N$）严格单调引理 |
| — | §3 | `enumFin20` / `countRecoveredRawDocs20` / `countUnrecoverableRawDocs20` / `encodeLegalTaskQuotient20` / `decodeLegalTaskAction20` | `def` | `L1252`, `L1382`–`L1400` | `Fin n` 无重复枚举、原始文档可恢复/不可恢复精确计数与显式可计算 $r$ 比特法律任务商编码/解码器 |
| 13 | §3 | `informationConservationTaskQuotientSeparation20` | `theorem` | `L1424` | 信息守恒不可逆下界（至多恢复 $2^r$ 份、至少 $2^N - 2^r > 0$ 份原始文本不可恢复）与有界法律任务商空间（$M \le 2^r$）零超额损失充分性的严格分离定理 |
| 14 | §3 | `concreteCorpusVsLegalQuotientWitness20` | `theorem` | `L1528` | $N = 1024$ 比特开放语料与 $r = 4$ 比特受控切口（$M = 12$ 类定金等价类）的具体分离见证：$\ge 2^{1024} - 16$ 份原始文本不可恢复且全空间法律任务零损失 |
