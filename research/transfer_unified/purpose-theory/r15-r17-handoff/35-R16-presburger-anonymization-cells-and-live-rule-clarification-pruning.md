# 候选数学原件 R16（公开脱敏版）：固定规则包下的 Presburger 决策等价胞腔 $k$-匿名合成孪生定理、R15 相关性边界加固与 `ApplicationV4` 活性规则前沿补证剪枝定理

> **状态与公开合规声明**：**【公开脱敏候选数学原件｜G 线单人推导，全合成数值（零私有案号/例数、零本地路径、零账号状态），未编写 `.lean`、未运行 CI、未做实机硬件测速（`CI_NOT_RUN` / `NOT_FORMALIZED_IN_LEAN` / `MEASUREMENT_NOT_RUN`），可直接放入公开候选仓供 A 线独立审计与机证】**
> - **固定基线核对锚点**：
>   1. `laubeing-droid/juris-calculus` @ `df3fa396df9fb5acd1cb1d037fa745df496544aa`：`compiler_core/application.py`（`FactAttestationV4` `USER_ASSUMED` 触发 `HYPOTHETICAL_RESULT` 第 `873–877` 与 `3147–3179` 行、`missing_facts` 扁平并集构造第 `3185–3205` 行）。
>   2. `laubeing-droid/legal-math-theory-foundations` @ `13122648796be3bdfd8a61f1c8dc534f5538aa2a`：`error-maps/cn/{01_覆盖账.md,03_工程控制表.md}`（`R-008` 缺项/冲突补证、`C-B2-四态` 当事人无证口头陈述不得直升查明事实、`A-伦理 / ARCH-013` 案件发表与评测构造防准标识符重识别保密义务）。
> - **唯一目的与去重声明**：在 `34-R15` 证明“面向**全体未知规则包** $\forall \mathcal{P}$ 时日期与金额具有绝对恒等刚性”的基础上，进一步攻克 **(1) 给定当前已锁定的单一签名规则包 $\mathcal{P}_d$ 时，如何在完全抹除奇零分金额与精确日期指纹（准标识符重识别风险）的同时，在 Presburger 算术等价胞腔内构造与原案共享 100% 相同规则分支、守恒方程与日历顺延奇偶性的合成孪生案卷（并给出边界钉死不可微扰的精确充要阻碍）**、**(2) 补齐 `R15-2` 前置门相关性近似界与非金钱效用溢出前提**，以及 **(3) 修复 `ApplicationV4` 第 `3185` 行扁平倾倒全部候选规则缺件导致的无效死分支追问，证明活性规则前沿剪枝与无锚点口头补证禁升格不变量**。

---

## 1. 缺口 GAP-R16.1：固定签名规则包下的 Presburger 决策等价胞腔、准标识符 $k$-不可区分合成孪生与边界钉死阻碍定理

### 1.1 现有证据与“隐私防重识别 vs 精确法律计算”核心张力

1. **既有张力**：
   - `R15-1(1)` 证明：若要求脱敏卷宗在**任意未知阈值**的规则包下均保持布尔裁决不变，则日期与金额必须逐位恒等（$\phi_{\mathrm{date}}=\mathrm{id}, \phi_{\mathrm{amt}}=\mathrm{id}$）。
   - 然而在**构造可公开共享的评测基准案卷、外部审计夹具或跨团队回归测试**时，即便用双射替换了全部姓名与证件号，若保留真实案件中独特的**精确奇零分金额组合**（如 `(81,210,023 分, 56,218,943 分, 合计 137,428,966 分)`）与**精确日期对**，攻击者仅需在公开裁判文书库中做准标识符连接查询（Quasi-Identifier Linkage），即可在 $k=1$ 唯一命中下反推出真实当事人身份（违反保密控制 `ARCH-013`）！
   - 关键突破口在于：在会话规则包 `VerifiedRulePackV4` **已经固定为已知 $\mathcal{P}_d$** 时，规则包内出现的常数金额阈值集合 $\mathcal{T}_{\mathrm{amt}}(\mathcal{P}_d) = \{\tau_1 < \dots < \tau_K\}$、线性比例系数集合（如 $20\%$ 定金比、$4\times\mathrm{LPR}$）与时间切点集合 $\mathcal{T}_{\mathrm{date}}(\mathcal{P}_d) = \{t^\star_1 < \dots < t^\star_J\}$ 均是**显式有限已知集合**！

### 1.2 候选数学：Presburger 决策同构胞腔 $\mathsf{Cell}_{\mathcal{P}_d}$ 与 $k$-匿名合成孪生存在性充要定理

#### 形式化定义：固定规则包诱导的 Presburger 决策等价胞腔
设已知签名规则包 $\mathcal{P}_d$ 与官方日历快照 $\omega_{\mathrm{work}}$ 在案件金额向量 $v \in \mathbb{Z}_{\ge 0}^q$ 与日期向量 $t \in \mathbb{Z}_{\mathrm{date}}^p$ 上读取的所有原子算术/日历谓词与线性守恒约束为：
1. **金额齐次/非齐次线性守恒方程组**：$A_{\mathrm{eq}}\, v = 0$（如分项求和 $v_1 + v_2 - v_{\mathrm{tot}} = 0$、本金冲抵守恒等，$A_{\mathrm{eq}} \in \mathbb{Z}^{m_1 \times q}$）；
2. **金额分支不等式符号向量**：$\sigma_{\mathrm{amt}}(v) := \bigl(\operatorname{sgn}(c_r^\top v - \tau_r)\bigr)_{r=1}^{R_{\mathrm{amt}}} \in \{-1, 0, +1\}^{R_{\mathrm{amt}}}$（覆盖一切法定阶梯累进端点、管辖门槛、$20\%$ 定金线 $5 D - M \le 0$、社平三倍线等）；
3. **日期区间、法定期间差与工作日顺延同态向量**：
   $$\sigma_{\mathrm{date}}(t) := \Bigl(\bigl(\operatorname{sgn}(t_i - t^\star_j)\bigr)_{i,j},\ \bigl(\operatorname{sgn}((t_a - t_b) - L_{ab})\bigr)_{(a,b) \in \mathcal{E}_{\mathrm{dur}}},\ \bigl(\omega_{\mathrm{work}}(t_i),\ \Delta_{\mathrm{roll}}(t_i + L_i)\bigr)_{i}\Bigr),$$
   其中 $\Delta_{\mathrm{roll}}(u) := \min\{s \ge u : \omega_{\mathrm{work}}(s)=1\} - u$ 为末日节假日顺延偏移量，且对一切计息区间 $(a, b) \in \mathcal{E}_{\mathrm{int}}$ 若需保持精确计息天数比例关系，可将 $t_b - t_a$ 或其所在分支符号纳入约束。

定义状态 $(t, v)$ 关于固定规则包 $\mathcal{P}_d$ 的 **Presburger 决策同构胞腔**：
$$\mathsf{Cell}_{\mathcal{P}_d}(t, v) := \Bigl\{(\tilde{t}, \tilde{v}) \in \mathbb{Z}_{\mathrm{date}}^p \times \mathbb{Z}_{\ge 0}^q \;\Big|\; A_{\mathrm{eq}}\tilde{v} = 0 \;\land\; \sigma_{\mathrm{amt}}(\tilde{v}) = \sigma_{\mathrm{amt}}(v) \;\land\; \sigma_{\mathrm{date}}(\tilde{t}) = \sigma_{\mathrm{date}}(t)\Bigr\}.$$

---

#### 定理 R16-1（Presburger 胞腔内路径—代数完全同构定理与边界钉死零自由度充要判据）

**定理陈述**：
1. **（胞腔内任意格点保持 `ApplicationV4` 全部分支路径、六轴终态与分段仿射公式结构 100% 同构）**  
   对任意 $(\tilde{t}, \tilde{v}) \in \mathsf{Cell}_{\mathcal{P}_d}(t, v)$：
   - `ApplicationV4` 在 $(\tilde{t}, \tilde{v})$ 上选中的生效规则集 `_select_rules`、激发的 Horn 闭包布尔原子集、论辩图攻击边与 `IN/OUT/UNDEC` 标签、六轴终态 $\sigma_{\mathrm{JC}}$ 以及所有守恒等式校验（`ConservNetFlow`、`TruncateAndRetype` 分支方向、分项合计校验）与原状态 $(t, v)$ **逐位恒等**；
   - 若规则包在当前固定分支 $\beta = (\sigma_{\mathrm{amt}}(v), \sigma_{\mathrm{date}}(t))$ 上的数值输出是关于 $(v, \Delta t)$ 的已知分段有理线性形式 $Y_\beta(v, \Delta t) = \alpha_\beta^\top v + \gamma_\beta$（如阶梯诉讼费、超限截断返还额、固定天数单利），则合成孪生案 $(\tilde{t}, \tilde{v})$ 具备由同一闭式算子唯一决定的精确独立真值 $Y^\star(\tilde{t}, \tilde{v}) = Y_\beta(\tilde{v}, \Delta\tilde{t})$！
2. **（准标识符 $k$-不可区分合成脱敏的可解性充要条件与边界钉死阻碍）**  
   给定最小匿名基数要求 $k_{\min} \ge 2$（要求在胞腔内存在至少 $k_{\min}$ 个互异格点以打碎唯一奇零分/日期指纹）：
   - **可微扰充要条件**：存在抹除原精确数值指纹的同构合成孪生案 $(\tilde{t}, \tilde{v}) \ne (t, v)$ **当且仅当** $|\mathsf{Cell}_{\mathcal{P}_d}(t, v)| \ge 2$（对有界评测域要求 $|\mathsf{Cell}_{\mathcal{P}_d}(t, v) \cap \mathcal{B}_{\mathrm{box}}| \ge k_{\min}$，其可由整数线性规划 / Presburger 格点计数在编译期精确判定，并优先选取整百/整千规范格点彻底消除奇零分熵！）；
   - **边界钉死刚性阻碍（Boundary-Pinning Obstruction）**：若原案件在等式子空间 $\ker(A_{\mathrm{eq}})$ 上同时有 $\mathrm{rank}$-满秩个分支不等式取到**严格等号** $\operatorname{sgn}(c_r^\top v - \tau_r) = 0$（例如金额恰好卡在法定门槛单点 $v_1 = \tau_1,\ v_2 = \tau_2$），或两个日期以固定差 $t_2 - t_1 = 1$ 紧跨施行切点 $t_1 = t^\star - 1,\ t_2 = t^\star$，则该分量投影胞腔退化为单点集 $|\Pi(\mathsf{Cell}_{\mathcal{P}_d})| = 1$——此时若既要隐藏该单点边界日期/金额又要对原案本身做精确求值，**不存在任何明文扰动方案**，必须退回 `R15-1(3)` 的本地句柄分裂协议 `SplitHandleExtract`！

**证明**：  
(1) `ApplicationV4` 的规则筛选、前提匹配、论辩击败与分支跳转谓词完全由 $\sigma_{\mathrm{amt}}$、$\sigma_{\mathrm{date}}$ 及标称双射图决定；$(\tilde{t}, \tilde{v}) \in \mathsf{Cell}_{\mathcal{P}_d}(t, v)$ 保证了每一条原子比较谓词的真值不变且 $A_{\mathrm{eq}}\tilde{v} = 0$ 保持全部守恒等式成立，对语法树归纳即证控制流路径与六轴终态完全恒等。  
(2) 存在异于 $(t, v)$ 的同构合成孪生等价于集合 $\mathsf{Cell}_{\mathcal{P}_d}(t, v) \setminus \{(t, v)\} \ne \varnothing \iff |\mathsf{Cell}_{\mathcal{P}_d}(t, v)| \ge 2$。当满秩独立线性约束组 $C_{\mathrm{eq}} v = \tau_{\mathrm{eq}}$（由 $A_{\mathrm{eq}}v = 0$ 与取 $0$ 符号的活跃边界 $c_r^\top v = \tau_r$ 拼成，秩 $= q$）唯一确定解 $v = C_{\mathrm{eq}}^{-1}\tau_{\mathrm{eq}}$（同理 $t_1 = t^\star - 1, t_2 = t^\star$ 唯一锁死 $t$）时，可行格点集基数为 $1$，任何偏离必改变至少一个 $\operatorname{sgn}$ 分量从而改变至少一条规则分支或破坏守恒律。 $\blacksquare$

### 1.3 最小独立反例（R16-C1：奇零分指纹暴露原案 vs 胞腔内整千格点 100% 保真脱敏；以及切点前夜钉死不可微扰）

- **合成实例 A（抹除奇零分指纹且 100% 保守恒与全分支）**：原案主合同额 $M = 137,428,966$ 分（奇零分唯一指纹），已付定金 $D = 31,105,799$ 分（满足 $D > 0.20 M = 27,485,793.2$ 分，处于“超 $20\%$ 截断—重定性”分支 `R12-1`，且处于 `[100万, 200万]` 诉讼费档）。在 $\mathsf{Cell}_{\mathcal{P}_d}$ 内取整万规范格点 $\tilde{M} = 150,000,000$ 分（$150$ 万元）、$\tilde{D} = 35,000,000$ 分（$35$ 万元 $> 0.20\tilde{M} = 30$ 万元）：奇零分重识别信息量降为 $0$，而全部触发规则、超限分裂逻辑与诉讼费档位分支 $100\%$ 恒等！
- **合成反例 B（切点钉死 $|\mathsf{Cell}|=1$）**：合同签于新法施行前一日 $t_1 = t^\star - 1$，次日 $t_2 = t^\star$ 发生违约且诉争“签约与违约仅隔 1 天跨新旧法”。在保持 $t_1 < t^\star \le t_2$ 且 $t_2 - t_1 = 1$ 的约束下，唯一整数解就是 $(t^\star - 1, t^\star)$，严格印证第 2 款边界钉死阻碍。

---

## 2. 对 `34-R15` 定理 `R15-2` 的两项前置自我反审加固（显式相关性与非金钱溢出边界）

为防止将 `R15-2` 的独立门排序与金钱区间停时无条件外推至不满足前提的场景，补入两项精确数学边界：

1. **（前置否决门相关时的 NP-难阻碍与自适应条件比率贪心 $4$-近似界）**：  
   `R15-2(1)` 的静态比率序 $\frac{q_1}{c_1} \ge \dots \ge \frac{q_g}{c_g}$ 取得全局最优严格以**各前置门 $\{G_i\}_{i=1}^g$ 相互统计独立**为前提！  
   - **相关门反例 R16-C2**：设两扇高耗门 $G_1, G_2$（$c_1 = c_2 = 10$，各自边际拦截率 $q_1 = q_2 = 0.5$）与一扇略低比值但**同时预测两者**的便宜指示门 $G_3$（$c_3 = 3, q_3 = 0.12$，看似 $q_3/c_3 = 0.04 < 0.05 = q_1/c_1$；但在 $G_3 = 1$ 后能完全揭晓 $G_1, G_2$ 哪一个必为 $0$）。在一般相关分布下，最优与门短路检测序包含流水线集合覆盖（Pipelined Set Cover，NP-hard）；此时应改用**自适应后验条件拦截率贪心策略** $i_t^\star \in \arg\max_{i \notin S_{t-1}} \frac{\Pr[G_i = 0 \mid \mathcal{I}_{t-1}]}{c_i}$（在小门数 $g \le 12$ 的真实法律前置门上可直接用 $O(g 2^g)$ 精确状态压缩 DP 求解！）。
2. **（`EVOI <= L_U \Delta V_t` 停时定理的纯金钱效用作用域门禁）**：  
   `R15-2(2)` 停时准则**仅在**未决证据不影响非金钱强制救济（如人身自由/刑事定罪、停止侵权禁令、商誉消除影响、资质吊销或法定强制合规审查）时适用；凡结论含非金钱救济槽位 $\mathcal{Y}_{\mathrm{non\_mon}} \ne \varnothing$，必须将该证据划入不可按金钱差额截断的必查集 $\mathcal{Q}_{\mathrm{mand}}$。

---

## 3. 缺口 GAP-R16.2：`ApplicationV4` 活性规则前沿补证剪枝与无证据锚点口头回答禁升格定理

### 3.1 现有证据（既有内核代码行号与多轮交互补证断点）

1. **既有内核代码定位**：
   - 在 `juris-calculus@df3fa396` `compiler_core/application.py` 第 `3185–3205` 行：
     ```python
     missing = tuple(
         MissingFactRequirementV4(fact_key, (reference,), (rule.conclusion_ref,), ...)
         for reference, rule, requirements in selected
         for fact_key in requirements
         if fact_key not in admitted_keys
     )
     ```
     同时在第 `982–988` 行，只要规则的 `requirements` 与已观测键 `observed_keys` 有**任意一个键相交**（`set(requirements) & observed_keys`），该规则就被选入 `selected`！
2. **精确断点**：
   - **断点 A（已证伪死规则的缺件连坐倾倒）**：设规则包内有 $M = 6$ 条共享公共基础键 `contract_exists = True` 的不同救济/抗辩规则 $r_1,\dots,r_6$（各自还需 $4$ 个专属前提键）。由于 `contract_exists` 已被准入，`_select_rules` 会将 $r_1,\dots,r_6$ **全部选入 `selected`**！哪怕其中 $r_2,\dots,r_6$ 各自已有一个专属前提被正式证伪（例如已准入 `is_labor_dispute = False` 彻底排除了劳动规则 $r_2$，或两个互斥分支键中一侧已为真），第 `3185` 行仅检查布尔正键集 `admitted_keys` 缺席，仍会把已死规则 $r_2,\dots,r_6$ 剩余的 $20$ 个无关缺件一并塞进 `missing_facts` 追问用户！
   - **断点 B（当事人无证据锚点的口头追答污染正式证书）**：在多轮对话补证中，小模型向用户发问后，用户直接打字回复“对方确实口头同意了延期”，但**未上传任何经核实的 `SourceSnapshot` / `EvidenceManifestV4` 凭证**。若前端将用户纯口头文本直接包装成正式无争议 `FactAttestationV4` 送入内核，就会非法绕过 `C-B2-四态`（把单方主张伪造成查明事实）拿走 `FORMAL_VERIFIED` 证书！

### 3.2 候选数学：活性规则前沿最小击中集追问算子与双轨假设/正式准入隔离定理

#### 形式化定义：在当前五值知识态 $\mathcal{I}_t$ 下的活性规则前沿 $\mathcal{R}_{\mathrm{live}}(\mathcal{I}_t)$
设 `selected` 规则集为 $\mathcal{R}_{\mathrm{sel}}$，每条规则 $r \in \mathcal{R}_{\mathrm{sel}}$ 的必需正前提集为 $P^+(r)$，互斥/否定排他约束集为 $\mathrm{Mutex}$：若 $k' \in \mathrm{AdmittedTrue}(\mathcal{I}_t)$ 且 $(k', k) \in \mathrm{Mutex}$（或 $k \in \mathrm{AdmittedExplicitNeg}(\mathcal{I}_t)$），则命题 $k$ 在 $\mathcal{I}_t$ 下**确定性不可满足**（记为 $k \in \mathrm{Refuted}(\mathcal{I}_t)$）。
定义规则 $r$ 在 $\mathcal{I}_t$ 下的**活性谓词**与**有效待补前沿**：
$$\mathrm{Live}(r \mid \mathcal{I}_t) := \mathbf{1}\bigl[P^+(r) \cap \mathrm{Refuted}(\mathcal{I}_t) = \varnothing\bigr], \qquad \mathcal{K}_{\mathrm{frontier}}(\mathcal{I}_t) := \bigcup_{r \in \mathcal{R}_{\mathrm{sel}} : \mathrm{Live}(r \mid \mathcal{I}_t) = 1} \bigl(P^+(r) \setminus \mathrm{AdmittedTrue}(\mathcal{I}_t)\bigr).$$

---

#### 定理 R16-2（活性前沿剪枝语义等价定理、二分判别键轮数压缩与无锚点回答 `HYPOTHETICAL` 隔离不变量）

**定理陈述**：
1. **（死规则缺件零追问与最终正式结果严格等价）**  
   对任意真实案卷完备赋值 $z^\star$（与当前已核实事实 $\mathcal{I}_t$ 相容，即 $\mathrm{AdmittedTrue}(\mathcal{I}_t) \subseteq \{k : z^\star_k = \mathsf{True}\}$ 且 $\mathrm{Refuted}(\mathcal{I}_t) \subseteq \{k : z^\star_k = \mathsf{False}\}$）：
   - 任何满足 $\mathrm{Live}(r \mid \mathcal{I}_t) = 0$ 的规则 $r$ 在最终完备状态 $z^\star$ 下**绝对不可能**在 Horn 闭包或论辩图中被激发（$P^+(r) \not\subseteq \{k : z^\star_k = \mathsf{True}\}$）；
   - 仅在活性前沿 $\mathcal{K}_{\mathrm{frontier}}(\mathcal{I}_t)$ 内迭代询问（当 $\mathcal{K}_{\mathrm{frontier}}(\mathcal{I}_t) = \varnothing$ 时立即终止：若有满足 $P^+(r) \subseteq \mathrm{AdmittedTrue}(\mathcal{I}_t)$ 的活性规则 $r^\star$，以 `proposal_refs = {r^\star : P^+(r^\star) \subseteq \mathrm{AdmittedTrue}}` 提交 `ApplicationV4` 直接获得与查全所有死规则缺件完全相同的 `ACCEPTED_FORMAL_RESULT`；若无此类规则则确定性判定本包无适用成立规则 `UNKNOWN / REJECTED`）——**省去 $100\%$ 死分支缺件追问且零语义损失**！
   - 进一步，当 $M$ 条互斥候选规则共享基础触发键但由一个 $M$-值分类槽（或 $\lceil \log_2 M \rceil$ 个二分判别槽，如纠纷性质/合同类别/违约方角色）区分时，优先询问最大分裂判别键 $k^\star \in \arg\min_{k \in \mathcal{K}_{\mathrm{frontier}}} \max_{v} \sum_{r} \mathrm{Live}(r \mid \mathcal{I}_t \cup \{k=v\})$，可将总追问槽位数从扁平并集规模 $\sum_{m=1}^M s_m = M \bar{s}$ 严格压缩至**单分支规模 $\lceil \log_2 M \rceil + s_{m^\star}$**！
2. **（无证据锚点用户口头补证的 `HYPOTHETICAL` 硬隔离不变量）**  
   在多轮补证交互中，对用户针对缺件 $k \in \mathcal{K}_{\mathrm{frontier}}$ 给出的任何自然语言答复 $u_k$：
   - 若 $u_k$ **未附带**经 `SourceServiceV4.admit_snapshot` 与 `EvidenceManifestV4` 哈希绑定的客观证据锚点，准入封装器必须强制置 `FactAttestationV4.assumption_state = "CALLER_ASSUMED"`、`dispute_state = "USER_ASSUMED"`；此时由 `ApplicationV4`（第 `873–877, 3147–3179` 行）唯一导向 `DecisionStatusV4.HYPOTHETICAL_RESULT` + `CertificateKindV4.NONE`（仅向用户展示“**假设您后续能提供该事实证据，推演分支结论为……；需补交……原件方可转为正式核验结论**”）；
   - 系统输出升格为 `ACCEPTED_FORMAL_RESULT` + `FORMAL_VERIFIED` 的**充分必要条件**是：存在至少一个在最终论辩图中标签为 `IN`（且无未解冲突）的活性规则集合 $\mathcal{R}_{\mathrm{win}} \ne \varnothing$，其前提闭包中的每一项事实均持有 `FACT_NOT_FORMAL` 计数为 $0$ 的正式证据准入收据！

**证明**：  
(1) 若 $\mathrm{Live}(r \mid \mathcal{I}_t) = 0$，则 $\exists k_0 \in P^+(r) \cap \mathrm{Refuted}(\mathcal{I}_t)$。由相容性知 $z^\star_{k_0} = \mathsf{False}$，故在任何后续补证扩展 $\mathcal{I}_{t'} \supseteq \mathcal{I}_t$ 下均有 $k_0 \notin \mathrm{AdmittedTrue}(\mathcal{I}_{t'})$，规则 $r$ 永远不满足激发条件 `all(k in admitted_keys for k in P^+(r))`。剔除不激发的死规则后，存活且前提全齐的规则集 $\mathcal{R}_{\mathrm{ready}} = \{r \in \mathcal{R}_{\mathrm{sel}} : P^+(r) \subseteq \mathrm{AdmittedTrue}\}$ 与全查所有键后的激发规则集完全一致；通过 `request.proposal_refs = \mathcal{R}_{\mathrm{ready}}` 传入 `ApplicationV4._select_rules`（第 `977–988` 行），既满足签名域配置包含校验 `requested <= set(by_ref)`，又令第 `3185` 行 `missing == ()` 精确放行进入正式求值！二分判别键每步将 $M$ 条互斥规则对半淘汰，$\lceil \log_2 M \rceil$ 步后仅剩唯一存活规则 $r_{m^\star}$，再追问其剩余 $s_{m^\star}$ 个专属前提即毕。  
(2) 直接由 `ApplicationV4._facts`（第 `869–877` 行：`dispute_state == "USER_ASSUMED"` 抛出 `FACT_NOT_FORMAL` 并令 `facts.hypothetical = True`）与 `_evaluate`（第 `3147–3179` 行：`if facts.hypothetical: decision = HYPOTHETICAL_RESULT; certificate = NONE`）的确定性代码不变式保证。 $\blacksquare$

### 3.3 最小独立反例（R16-C3：扁平 `missing_facts` 一次性追问 18 个死分支问题 vs 活性前沿剪枝 4 问结案）

- **合成反例设置**：某解除合同请求触发同一规则包内 $M = 4$ 条共享“存在买卖合同”的解除权规则（不可抗力解除、预期违约解除、迟延履行经催告后合理期限仍未履行解除、分期付款未付达五分之一解除，每条另含 $4$ 个专属事实槽，扁平缺件并集共 $1 + 4 \times 4 = \mathbf{17}$ 个槽位）。
  - **直接暴露扁平 `missing_facts`**：小模型一股脑向当事人追问“是否发生地震洪水？是否分五期付款？是否发过催告函且满合理期？对方是否明示拒不交货？”共 $17$ 个问题，用户体验崩溃且极易诱发胡乱作答；
  - **定理 `R16-2` 活性前沿 + 判别槽优先**：第 1 问先核分流槽“解除事由类别”（淘汰 3 条互斥死规则），随后仅核该存活分支的 $3\sim 4$ 个专属证据槽（共 **$4\sim 5$ 问**，减少 $> 70\%$ 交互轮次与小模型对话上下文开销），对用户暂缺催告回执的口头回答严格输出 `HYPOTHETICAL_RESULT` 并列出补证清单，绝不伪造正式完备证书！

### 3.4 验证验收与 A 线接口
- **可否证验收指标（FAC-R16.1~2）**：
  1. Presburger 合成孪生：在非边界钉死的合成测试集上，生成整百/整千规范孪生案后奇零分原值重现率 $= 0\%$，而 `ApplicationV4` 选中规则集与六轴终态一致率 $= 100\%$；对边界钉死案检出 `|\mathsf{Cell}| = 1` 准确率 $= 100\%$；
  2. 活性前沿补证剪枝：在多分支合同/劳动/侵权规则包上，相对全并集追问平均减少问答轮数 $> 50\%$，结案裁决等价率 $= 100\%$，无证据锚点口头回答误获 `FORMAL_VERIFIED` 发生率 $= 0\%$。
- **对接 JC 与 A 线接口**：无需修改 `ApplicationV4` 核心验证器，作为外层对话编排器对 `SemanticResultV4.missing_facts` 的活性过滤与 `proposal_refs` 精化器；A 线可在 `PresburgerCellAndClarification21.lean` 中机证定理 `R16-1`（胞腔路径不变性）与 `R16-2`（死规则淘汰语义等价定理）。
