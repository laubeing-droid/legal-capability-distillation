# 候选数学原件 R17（公开脱敏严密闭环版）：R9–R16 反审与自审五项核心反例闭环——超付净头寸恒等式、合取盲区与保守决定集、顺延同日折叠条件、受限并行 Graham 界及抗辩活性前沿不变量

> **状态与公开合规声明**：**【公开脱敏候选数学原件｜G 线单人推导，全合成数值（零私有案号/例数、零本地路径、零账号状态），未编写 `.lean`、未运行 CI、未做实机硬件测速（`CI_NOT_RUN` / `NOT_FORMALIZED_IN_LEAN` / `MEASUREMENT_NOT_RUN`），可直接放入公开候选仓供 A 线独立审计与机证】**
> - **前置冻结与反审对齐锚点**：
>   1. 已交 `27-R9..32-R14` 及 `33-G`（公开接力提交 `0e3b77a71fd46d0345c6e7f8ac37b58f439b7c8e`）与新落盘 `34-R15`（`1197220e...`）、`35-R16`（`56b997fc...`）原文件字节全部冻结不改写。
>   2. 逐项闭合公开审查 `r9-r14-handoff/COORDINATION_REVIEW.md`（SHA-256 `14af78c4...` / 评论 `#8247541487`）指出的 **4 个实质数学反例**，并同时闭合作者本人对刚写完的 `35-R16` 开展前置红队自审抓获的 **1 个非单调抗辩漏问反例（死规则可删但未证伪抗辩不可因正面规则齐备而提前截断）**，使 `R9–R17` 全部定理前提达到可直接转译 Lean 4.30.0 无歧义类型签名的严密度。

---

## 1. 修复 `R12-2 / 33-G` 的超付截断账目失配反例：有符号净头寸精确恒等式 vs 非负债务双侧截断差

### 1.1 反例复现（`COORDINATION_REVIEW` 对 `R12-2` 补注的精确反例 R17-C1）
设初始本金 $P_0 = 100$，第一段已生利息 $I_1 = \lambda \Delta t_1 P_0 = 10$，第二段利率因子 $\lambda \Delta t_2 = 0.1$，中途还款 $a_1 = 200$（当场超付 $90$）。
- 若朴素账本允许负余额：$D_{\mathrm{naive}}^{\mathrm{signed}} = 100 + 10 + 100 \times 0.1 - 200 = \mathbf{-80}$；
- 而精确债务分量被非负截断为 $D_{\mathrm{exact}} = \mathbf{0}$（另将 $+90$ 记入超付返还槽 $U_{\mathrm{over}} = 90$）；
- 此时直接将**未截断有符号量**与**已截断非负量**相减得 $D_{\mathrm{naive}}^{\mathrm{signed}} - D_{\mathrm{exact}} = -80 - 0 = -80 \ne +10 = \lambda \Delta t_2 \min(100, \max(0, 200 - 10))$！原因在于两端输出口径不一致（一端含负超付，另一端把超付拆到了 $U_{\mathrm{over}}$）。

### 1.2 候选数学：全射域口径统一的净头寸恒等定理

**定理 R17-1（任意给付额 $a_1 \in [0, \infty)$ 下的有符号净头寸精确差值恒等式与非负债务截断不等式）**  
对任意 $P_0 \ge 0,\ I_1 := \lambda \Delta t_1 P_0 \ge 0,\ \gamma_2 := \lambda \Delta t_2 \ge 0$ 及**任意非负中途给付** $a_1 \ge 0$（涵盖未冲完利息、部分冲本、恰好清零、大额超付全部四种区间）：
1. **（有符号净债权头寸 $\mathrm{Net} := \text{未清本息} - \text{超付应退残差}$ 的全域精确恒等式）**  
   定义法定逐笔先息后本冲抵后的期末净债权头寸 $\mathrm{Net}_{\mathrm{exact}}(a_1) := (P_1 + I_{\mathrm{rem},1} + \gamma_2 P_1) - U_{\mathrm{over},1} \in \mathbb{Q}$，以及期末一次性总算总减的净债权头寸 $\mathrm{Net}_{\mathrm{naive}}(a_1) := P_0 + I_1 + \gamma_2 P_0 - a_1 \in \mathbb{Q}$。则对**一切** $a_1 \in \mathbb{Q}_{\ge 0}$，恒有**无任何分段例外**的精确代数恒等式：
   $$\mathrm{Net}_{\mathrm{naive}}(a_1) - \mathrm{Net}_{\mathrm{exact}}(a_1) \;\equiv\; \gamma_2 \cdot \min\Bigl(P_0,\ \max\bigl(0,\ a_1 - I_1\bigr)\Bigr) \ge 0!$$
   （代入反例 `R17-C1`：$\mathrm{Net}_{\mathrm{exact}} = 0 - 90 = -90$，$\mathrm{Net}_{\mathrm{naive}} = -80$，$(-80) - (-90) = +10 \equiv 0.1 \times \min(100, 190)$，分毫不差！）
2. **（纯非负剩余欠款口径 $D^+ := \max(0, \mathrm{Net})$ 的同口径非负支配不等式）**  
   若两端统一只比较非负应追索欠款余额 $D^+_{\mathrm{naive}}(a_1) := \max(0, \mathrm{Net}_{\mathrm{naive}}(a_1))$ 与 $D_{\mathrm{exact}}(a_1) = \max(0, \mathrm{Net}_{\mathrm{exact}}(a_1))$，则由 $x \mapsto \max(0, x)$ 的单调性与 $1$-利普希茨性，对一切 $a_1 \ge 0$ 恒有：
   $$0 \;\le\; D^+_{\mathrm{naive}}(a_1) - D_{\mathrm{exact}}(a_1) \;\le\; \gamma_2 \cdot \min\Bigl(P_0,\ \max\bigl(0,\ a_1 - I_1\bigr)\Bigr),$$
   且当且仅当 $I_1 < a_1 < P_0 + I_1 + \gamma_2 P_0$（其中在 $a_1 \le P_0 + I_1$ 段取满右端等号）时产生严格正虚增欠款 $D^+_{\mathrm{naive}}(a_1) > D_{\mathrm{exact}}(a_1)$！

**证明**：  
(1) 由单步会计守恒（`R12-2(1)`），在 $t_1$ 冲抵后恒有 $(P_1 + I_{\mathrm{rem},1}) - U_{\mathrm{over},1} = P_0 + I_1 - a_1$（有符号余额线性守恒！），其中冲减本金额精确为 $\Delta P = P_0 - P_1 = \min(P_0, \max(0, a_1 - I_1))$。经过第二段计提 $\gamma_2 P_1$（超付残差 $U_{\mathrm{over},1}$ 在无另行计息规则下保持不变），期末精确净头寸为
$$\mathrm{Net}_{\mathrm{exact}}(a_1) = (P_1 + I_{\mathrm{rem},1} - U_{\mathrm{over},1}) + \gamma_2 P_1 = (P_0 + I_1 - a_1) + \gamma_2 (P_0 - \Delta P) = \mathrm{Net}_{\mathrm{naive}}(a_1) - \gamma_2 \Delta P.$$
移项即得全域恒等式。 (2) 由 $\mathrm{Net}_{\mathrm{naive}} \ge \mathrm{Net}_{\mathrm{exact}}$ 及 $0 \le \max(0, u) - \max(0, v) \le u - v\ (\forall u \ge v)$ 立得。 $\blacksquare$

---

## 2. 修复 `R13-2` 的合取盲区与静态过近似混淆：保守决定超集（Determination Set）充要定理与 $r$-阶覆盖探针界

### 2.1 反例复现（`COORDINATION_REVIEW` 对 `R13-2` 的两处精确反例 R17-C2a/b）
1. **反例 R17-C2a（单坐标翻转在合取门 $(0,0)$ 或析取门 $(1,1)$ 处完全失明）**：  
   设真函数含二元合取例外 $f(z_a, e_1, e_2) = \mathbf{1}[z_a = 1 \land \neg(e_1 = 1 \land e_2 = 1)]$。从常规正例基准态 $w^{(0)} = (z_a=1, e_1=0, e_2=0)$（输出 $1$）出发做**单坐标翻转**：单翻 $e_1 \mapsto 1$ 得 $f(1, 1, 0) = 1$（未变！）；单翻 $e_2 \mapsto 1$ 得 $f(1, 0, 1) = 1$（亦未变！）。仅靠单基准点上的单坐标边际翻转会**同时漏掉真实语义依赖 $e_1$ 与 $e_2$**！同理，在受耦合约束域 $\mathcal{W}_{\mathrm{adm}} = \{(u_1, u_2) : u_1 = u_2\}$ 上根本不存在保持另一坐标不变的合法单坐标翻转对！
2. **反例 R17-C2b（静态引用集过近似真语义依赖：精确相等并非正确差量重算的必要条件）**：  
   设算子读取坐标 $x$ 但计算恒等零表达式 $\mathcal{F}(x, y) = (x - x) + y = y$。此时静态读取闭包 $\mathrm{Refs}(\mathcal{F}) = \{x, y\} \supsetneq \{y\} = \mathsf{Dep}^\star(\mathcal{F})$。静态闭包只能证明**保守上界** $\mathsf{Dep}^\star \subseteq \mathrm{Refs}$，不能反推 $\mathrm{Refs} \subseteq \mathsf{Dep}^\star$；而差量重算器只要监控任意满足 $\mathsf{Dep}^\star \subseteq S$ 的保守超集 $S$，就能保证**零漏算**（至多在 $x$ 变化时多做一次无害中性重算 `neutral`）！

### 2.2 候选数学：受限域函数决定集（Functional Determination Set）与阶数受限依赖辨识定理

**定理 R17-2（任意受限域上零漏算差量重算的充要决定性判据与 $r$-阶合取潜伏门的探针复杂度下界）**  
设受限合法状态域为任意非空集合 $\mathcal{W}_{\mathrm{adm}}$（无需是笛卡尔积！），目标值—依据映射为 $\mathcal{F} : \mathcal{W}_{\mathrm{adm}} \to \mathcal{Y} \times \mathcal{G}_{\mathrm{cite}}$。对任意候选监控坐标子集 $S \subseteq \mathcal{U}$：
1. **（零漏算差量重算的精确充要条件——条件决定性而非最小语义依赖相等）**  
   当环境或案卷从任意 $w \in \mathcal{W}_{\mathrm{adm}}$ 变迁至任意 $w' \in \mathcal{W}_{\mathrm{adm}}$ 时，“仅在被监控投影改变（$w|_S \ne w'|_S$）时触发重算，否则直接复用旧结果 $\mathcal{F}(w)$”的差量策略在 $\mathcal{W}_{\mathrm{adm}} \times \mathcal{W}_{\mathrm{adm}}$ 全域实现**零漏算（Zero Miss）**，**当且仅当** $S$ 是 $\mathcal{F}$ 在 $\mathcal{W}_{\mathrm{adm}}$ 上的**函数决定集（Functional Determination Set）**：
   $$\mathsf{Det}_{\mathcal{W}_{\mathrm{adm}}}(\mathcal{F}, S) \quad :\Longleftrightarrow\quad \forall w, w' \in \mathcal{W}_{\mathrm{adm}},\quad \bigl(w|_S = w'|_S \implies \mathcal{F}(w) = \mathcal{F}(w')\bigr).$$
   - 任何闭合纯函数实现的静态可抵输入引用集 $S_{\mathrm{static}} = \mathrm{Refs}(\mathcal{F})$ 天然满足 $\mathsf{Det}_{\mathcal{W}_{\mathrm{adm}}}(\mathcal{F}, S_{\mathrm{static}})$（**充分保守安全集**，即使包含 $x - x$ 类代数相消冗余读，亦仅增加中性重算率，绝不产生漏算！）；
   - 当新法规修订引入此前状态空间未定义的新规则函数 $\mathcal{F}_{\mathrm{new}} \ne \mathcal{F}_{\mathrm{old}}$ 或新输入键集 $\mathcal{U}_{\mathrm{new}} \supsetneq \mathcal{U}_{\mathrm{old}}$ 时，凡 $\mathcal{F}$ 本身的算子代码摘要 `rule_ast_digest` 属于 $S$，则代码摘要变更自动使 $w|_S \ne w'|_S$ 触发目标范围重核。
2. **（黑盒轨迹上辨识潜伏 $r$-元合取排他门的信息论探针下界）**  
   若目标未知黑盒属于“在已满足正前提下，至多含一个宽度为 $r$（$1 \le r \le M$）的潜伏单调合取排他但书 $\neg(e_{i_1} \land \dots \land e_{i_r})$”的假设类 $\mathcal{H}_{\mathrm{conj}, r}(M)$（候选布尔排他键共 $M$ 个）：
   - 任何仅激活 $\le r - 1$ 个候选排他键为 `True` 的探针集，对一切大小 $= r$ 的合取门输出恒等于无但书基准值，**检出率为 $0$**（严格解释 `R17-C2a` 在 $r=2$ 时单翻转的失明）；
   - 要完备检出并定位真合取排他子集 $E^\star$（$|E^\star| \le r$），自适应群试/覆盖阵列（Covering Array $CA(N; r, M, 2)$ + 二分剥离）是健全且必要的：反向全置 `1` 探针 $e = (1,\dots,1)$（若域内合法）在 **$1$ 步**内即可判定是否存在非空潜伏单调排他门，随后通过至多 $r \lceil \log_2 M \rceil$ 次单调剥离探针精确找出极小冲突核 $E^\star$！（若全置 `1` 违反互斥域约束 $\chi_{\mathrm{dom}}$，则必须在 $\mathcal{W}_{\mathrm{adm}}$ 的极大合法团上逐团做二分剥离；凡未覆盖极大团全集者，证书必须诚实标为 `BOUNDED_ORDER_EMPIRICAL_ONLY`）。

**证明**：  
(1) 差量策略发生漏算 $\iff \exists w, w' \in \mathcal{W}_{\mathrm{adm}}$ 使 $w|_S = w'|_S$（未触发重算，沿用 $\mathcal{F}(w)$）但 $\mathcal{F}(w) \ne \mathcal{F}(w')$，其逻辑否定恰为 $\mathsf{Det}_{\mathcal{W}_{\mathrm{adm}}}(\mathcal{F}, S)$。对确定性无隐式全局状态的纯函数实现，$w|_{\mathrm{Refs}(\mathcal{F})} = w'|_{\mathrm{Refs}(\mathcal{F})}$ 意味着所有被读取的输入字节完全一致，执行轨迹同构故输出相同。  
(2) 若探针中置 `1` 的排他键个数 $< r$，对任意 $|E^\star| = r$ 均有 $\exists u \in E^\star, w_u = 0 \implies \bigwedge_{u \in E^\star} w_u = 0$，与空但书恒等。当 $e = \mathbf{1}_M \in \mathcal{W}_{\mathrm{adm}}$ 时，$\bigwedge_{u \in E^\star} 1 = 1$ 必然触发阻断；对线性序前缀 $P_k = \{1,\dots,k\}$，若存在极小阻断子集 $E^\star \subseteq \{1,\dots,M\}$，令 $k_1 = \min\{k : P_k \text{ 触发阻断}\}$（二分查找 $\lceil \log_2 M \rceil$ 步），则 $k_1$ 必属于某个极小阻断核 $E^\star$！将 $k_1$ 固定保留为 `1`，在剩余集合中递归寻找下一个临界元，至多 $r$ 轮即得完整极小核 $E^\star$。 $\blacksquare$

---

## 3. 修复 `R14-2` 的顺延同日折叠漏洞、`R13-1` 的有限资源争用界与 `R9-1` 双端点时际条件

### 3.1 定理 R17-3（原始届满日与节假日顺延后届满日的严格分离及保严格不等式充要间隙条件）

- **反例 R17-C3（长假区间将两个严格不等的原始届满日折叠到同一顺延工作日）**：  
  设某连续法定长假为第 $100$ 日至第 $106$ 日（共 $7$ 天 $\omega_{\mathrm{work}}(t) = 0$），第 $107$ 日为首个工作日（$\omega_{\mathrm{work}}(107) = 1$）。若算子 A 的原始届满日为 $t_{\mathrm{raw},A} = 101$，算子 B 的原始届满日为 $t_{\mathrm{raw},B} = 105 > 101$，虽有 $t_{\mathrm{raw},B} - t_{\mathrm{raw},A} = 4 > 0$，但经顺延算子 $\mathsf{RollWork}(u) := \min\{s \ge u : \omega_{\mathrm{work}}(s)=1\}$ 作用后：
  $$\mathsf{RollWork}(101) = 107 = \mathsf{RollWork}(105)!$$
  严格不等式 `<` 被顺延折叠成了等号 `=`！

**定理 R17-3（顺延保序性与严格分离充要条件）**  
设日历快照 `cal_ref` 在有界区间 $[t_{\min}, t_{\max}]$ 内已官方公布且末尾含至少一个工作日，记最长连续非工作日天数为 $H_{\max} := \max\{b - a + 1 : \forall s \in [a,b],\ \omega_{\mathrm{work}}(s)=0\}$（中国现行年度节假日下通常 $H_{\max} \le 9$）。对任意两个原始届满日 $u < v$：
1. **（无条件弱保序）** $\mathsf{RollWork}(u) \le \mathsf{RollWork}(v)$ 恒成立；
2. **（顺延后仍严格分离的充要条件）**  
   $$\mathsf{RollWork}(u) < \mathsf{RollWork}(v) \quad\Longleftrightarrow\quad \exists s \in [u,\ v - 1] \cap \mathbb{Z},\ \omega_{\mathrm{work}}(s) = 1.$$
   特别地，**只要原始日差满足 $v - u \ge H_{\max} + 1$**，区间 $[u, v-1]$ 长度 $\ge H_{\max} + 1$ 必至少包含一个工作日，从而顺延后严格不等式 $\mathsf{RollWork}(u) < \mathsf{RollWork}(v)$ **$100\%$ 无条件成立**！应用到 `R14-2` 中国法时效中止 vs 停表累加比较（参数化停表对照算子，不代表美国全州一般法）：因 6 个公历月天数 $\ge 181$，只要障碍起点 $a > T_0 - (181 - H_{\max})$（如届满前 $170$ 天内发生），原始差值 $\ge 181 - (T_0 - a) \ge H_{\max} + 1$，即使计入任意法定长假顺延，中国法届满日仍**严格晚于**停表累加届满日！

**证明**：  
(1) $\{s \ge v : \omega_{\mathrm{work}}(s)=1\} \subseteq \{s \ge u : \omega_{\mathrm{work}}(s)=1\} \implies \min$ 左小右大。  
(2) 若 $\exists s \in [u, v-1]$ 使 $\omega_{\mathrm{work}}(s)=1$，则 $\mathsf{RollWork}(u) \le s \le v - 1 < v \le \mathsf{RollWork}(v)$；反之若 $\forall s \in [u, v-1], \omega_{\mathrm{work}}(s)=0$，则 $\{s \ge u : \omega_{\mathrm{work}}(s)=1\} = \{s \ge v : \omega_{\mathrm{work}}(s)=1\}$，两边取 $\min$ 必相等。当 $(v - 1) - u + 1 = v - u \ge H_{\max} + 1$ 时，由 $H_{\max}$ 极大性知 $[u, v-1]$ 不可能全为非工作日。 $\blacksquare$

### 3.2 补严 `R13-1(2)` 有限并行资源争用延迟界与 `R9-1` 双端点切分条件
- **受限并行下的 Graham–Brent 双侧挂钟延迟界（补严 `R13-1(2)`）**：关键路径 $T_\infty(x) = \max_\pi \sum_{u \in \pi}\tau_u(x)$ 仅在**无限非争用计算单元且零同步开销**下等于实际延迟；在有限 $P_{\mathrm{proc}}$ 个工作单元、总串行工作量 $T_1(x) = \sum_{u \in V_{\mathrm{op}}}\tau_u(x)$、HBM 带宽上限 $B_{\mathrm{HBM}}$ 与调度/内存分配同步开销 $\tau_{\mathrm{sync}}(x)$ 下，任意工作保持（Work-Conserving）调度的真实主路径挂钟时延满足：
  $$\max\left(T_\infty(x),\ \frac{T_1(x)}{P_{\mathrm{proc}}},\ \frac{\mathrm{Bytes}_{\mathrm{HBM}}(x)}{B_{\mathrm{HBM}}}\right) \;\le\; \mathrm{Lat}_{\mathrm{main}}(x) \;\le\; T_\infty(x) + \frac{T_1(x) - T_\infty(x)}{P_{\mathrm{proc}}} + \tau_{\mathrm{sync}}(x).$$
- **`R9-1` 时际切分与授权准据法边界补严**：分段族 $\alpha(f) = (c, \mathsf{segmented})$ 的区间切点集必须同时并入每条规则的**生效起点与失效终点** $\{t_{\mathrm{eff}}^-(r), t_{\mathrm{eff}}^+(r)\} \cap (t_{\mathrm{seg},0}, t_{\mathrm{seg},1})$；“法律适用锚点时钟 $\tau_c(x)$”必须与“系统证据截断认知时钟 `request.decision_time`（决定哪些来源快照在裁判时已发布可见）”显式分离；且跨子请求存在共享封顶/抵扣依赖时，不得独立拆为无通信子请求，必须在同一顶层组合器中联立求值。

---

## 4. 闭合 `35-R16` 前置红队自审反例：存在未决抗辩规则时严禁仅凭正面规则齐备提前截断补证（`DefeatSafeFrontier`）

### 4.1 作者自抓反例（R17-C4：正面构成规则已齐备但对手抗辩前提未查清时的早停误判！）
在刚落盘的 `35-R16` 第 `3.2` 节中，若规则包同时含正面请求权规则 $r_1 : \{k_1\} \Rightarrow C$ 与法定免责/抗辩规则 $r_2 : \{k_1, k_{\mathrm{exc}}\} \Rightarrow \neg C$（其中 $r_2 \succ r_1$，例如不可抗力免责或诉讼时效届满抗辩）。设初始状态仅准入 $k_1 = \mathsf{True}$，而抗辩键 $k_{\mathrm{exc}}$ 尚未询问（既不在 `AdmittedTrue` 也不在 `Refuted`，故 $\mathrm{Live}(r_2 \mid \mathcal{I}_0) = 1$！）。  
- 注意此时 $P^+(r_1) = \{k_1\} \subseteq \mathrm{AdmittedTrue}(\mathcal{I}_0)$ **已经全部满足**，但 $\mathcal{K}_{\mathrm{frontier}}(\mathcal{I}_0) = \{k_{\mathrm{exc}}\} \ne \varnothing$！
- **致命警告**：若任何编排器误以为“只要找到一条 $P^+(r^\star) \subseteq \mathrm{AdmittedTrue}$ 的正面规则就可以跳过剩余 $\mathcal{K}_{\mathrm{frontier}}$、直接把 `proposal_refs = {r_1}` 送进 `ApplicationV4`”，就会漏查真实存在但未询问的抗辩 $r_2$，在 $z^\star_{k_{\mathrm{exc}}} = \mathsf{True}$ 的案件上做出 **100% 颠倒黑白的错误正式认证**！

### 4.2 候选数学：抗辩祖先锥完备封闭下的安全早停充要定理

**定理 R17-4（含非单调攻击与优先级的活性前沿安全早停充要条件，严密加固 `R16-2`）**  
设签名域配置下与案件相关的候选规则集为 $\mathcal{R}_{\mathrm{dom}}$，其潜在论辩攻击与优先级关系构成的静态潜在击败有向图为 $\mathcal{G}_{\mathrm{pot}} = (\mathcal{R}_{\mathrm{dom}}, \mathcal{E}_{\mathrm{pot}})$（凡 $r' \in \mathcal{R}_{\mathrm{dom}}$ 可能对 $r$ 生成 `undercut` 或未被严格逆优位压制的 `rebut`，即连有向边 $r' \to r$）。在当前已核实五值知识态 $\mathcal{I}_t$ 下：
1. **（死规则删除的绝对安全性）** 凡满足 $P^+(r) \cap \mathrm{Refuted}(\mathcal{I}_t) \ne \varnothing$（即 $\mathrm{Live}(r \mid \mathcal{I}_t) = 0$）的规则 $r$ 及其专属缺件，从查询队列与 `proposal_refs` 中永久剔除**在任何非单调论辩语义下均 $100\%$ 等价无损**（因为死规则在真状态 $z^\star$ 下根本不能构造出有效论据节点 `ArgumentV4`！）。
2. **（非空活性前沿下的安全早停充要条件）** 当仍有未决前沿键 $\mathcal{K}_{\mathrm{frontier}}(\mathcal{I}_t) \ne \varnothing$ 时，系统可合法停止继续询问并输出关于目标主张 $C$ 的确定性正式肯定结论，**当且仅当**存在已完全就绪的支撑规则子集 $\mathcal{R}_{\mathrm{ready}}(C) \subseteq \{r : \mathrm{Head}(r)=C \land P^+(r) \subseteq \mathrm{AdmittedTrue}(\mathcal{I}_t)\}$，使得在其**潜在攻击上游祖先锥** $\mathrm{Anc}_{\mathcal{G}_{\mathrm{pot}}}(\mathcal{R}_{\mathrm{ready}}(C))$ 中，**每一条直接攻击 $\mathcal{R}_{\mathrm{ready}}(C)$ 的潜在击败者 $r_{\mathrm{atk}}$ 要么已被证伪（$\mathrm{Live}(r_{\mathrm{atk}} \mid \mathcal{I}_t) = 0$），要么已被另一条前提全部就绪且自身上游无未决攻击者的反制防卫规则 $r_{\mathrm{def}}$ 确定性击败**！  
   只要存在哪怕一条满足 $\mathrm{Live}(r_{\mathrm{atk}} \mid \mathcal{I}_t) = 1$ 且未被已就绪防卫者锁死的潜在击败规则 $r_{\mathrm{atk}} \to \mathcal{R}_{\mathrm{ready}}(C)$，其未决前提 $P^+(r_{\mathrm{atk}}) \setminus \mathrm{AdmittedTrue}(\mathcal{I}_t) \subseteq \mathcal{K}_{\mathrm{frontier}}(\mathcal{I}_t)$ **绝不可被剪枝跳过**，提交 `ApplicationV4` 时亦严禁将未证伪的 $r_{\mathrm{atk}}$ 从 `proposal_refs` 中人为剥离！

**证明**：  
(1) 在 `ApplicationV4` 中，规则 $r$ 生成论据节点 `ArgumentV4` 的充要条件是 $P^+(r) \subseteq \mathrm{AdmittedTrue}(z^\star)$。若 $\mathrm{Live}(r \mid \mathcal{I}_t) = 0$，因 $\mathrm{Refuted}(\mathcal{I}_t) \subseteq \{k : z^\star_k = \mathsf{False}\}$，$r$ 在 $z^\star$ 的真实论据图 $\mathcal{G}(z^\star)$ 中不存在，故删去 $r$ 不改变 $\mathcal{G}(z^\star)$ 的任何顶点与边。  
(2) 充分性：若 $\mathcal{R}_{\mathrm{ready}}(C)$ 的所有潜在直接攻击者要么已死（不在 $\mathcal{G}(z^\star)$ 中），要么被上游完全就绪且无未决威胁的 `IN` 防卫者必然置为 `OUT`，则在一切与 $\mathcal{I}_t$ 相容的完备扩张 $z^\star$ 中，该攻击者均不可能为 `IN` 或 `UNDEC`，故 $\mathcal{R}_{\mathrm{ready}}(C)$ 恒标 `IN`。必要性：若存在某存活且未被已就绪防卫锁死的直接击败者 $r_{\mathrm{atk}}$，构造将 $P^+(r_{\mathrm{atk}}) \setminus \mathrm{AdmittedTrue}(\mathcal{I}_t)$ 全置为 `True`、其余未决防卫键置为 `False` 的相容完备世界 $z^\star$，在该世界中 $r_{\mathrm{atk}}$ 激活并将 $r \in \mathcal{R}_{\mathrm{ready}}(C)$ 击败为 `OUT`（或 `UNDEC`），故提前输出正式肯定结论必在该相容世界上产生实质错判。 $\blacksquare$
