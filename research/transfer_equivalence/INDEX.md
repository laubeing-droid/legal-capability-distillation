# 按编译器原序核对公开声明

[联合命题](Closure18.lean) · [公理原文](ci-axioms.txt) · [校验命令](CI.md)

序号 1 至 570 延续基线。序号 571 至 637 为本轮增量。名称链接指向源码，行号链接指向编译器输出。

## 原始与既有证明


### LegalAnonymizer.Spec.DistillationBound

|序号|声明|编译器行|
|---|---|---|
|1|[`LegalAnonymizer.Spec.DistillationBound.brier_excess_identity_scaled`](https://github.com/laubeing-droid/legal-cn-anonymizer/blob/d00f7a3f72add414946a770724993a7ca4ad2f58/research/math-verify/lean/AnonMathVerify/DistillationBound.lean)|[1](ci-axioms.txt#L1)|
|2|[`LegalAnonymizer.Spec.DistillationBound.distillation_pointwise_triangle`](https://github.com/laubeing-droid/legal-cn-anonymizer/blob/d00f7a3f72add414946a770724993a7ca4ad2f58/research/math-verify/lean/AnonMathVerify/DistillationBound.lean)|[2](ci-axioms.txt#L2)|
|3|[`LegalAnonymizer.Spec.DistillationBound.listL1_triangle`](https://github.com/laubeing-droid/legal-cn-anonymizer/blob/d00f7a3f72add414946a770724993a7ca4ad2f58/research/math-verify/lean/AnonMathVerify/DistillationBound.lean)|[3](ci-axioms.txt#L3)|
|4|[`LegalAnonymizer.Spec.DistillationBound.distillation_payoff_error`](https://github.com/laubeing-droid/legal-cn-anonymizer/blob/d00f7a3f72add414946a770724993a7ca4ad2f58/research/math-verify/lean/AnonMathVerify/DistillationBound.lean)|[4](ci-axioms.txt#L4)|
|5|[`LegalAnonymizer.Spec.DistillationBound.distillation_decision_regret`](https://github.com/laubeing-droid/legal-cn-anonymizer/blob/d00f7a3f72add414946a770724993a7ca4ad2f58/research/math-verify/lean/AnonMathVerify/DistillationBound.lean)|[5](ci-axioms.txt#L5)|
|6|[`LegalAnonymizer.Spec.DistillationBound.pure_silver_blindspot_floor`](https://github.com/laubeing-droid/legal-cn-anonymizer/blob/d00f7a3f72add414946a770724993a7ca4ad2f58/research/math-verify/lean/AnonMathVerify/DistillationBound.lean)|[8](ci-axioms.txt#L8)|
|7|[`LegalAnonymizer.Spec.DistillationBound.gold_mixture_shrinks_blindspot_bias`](https://github.com/laubeing-droid/legal-cn-anonymizer/blob/d00f7a3f72add414946a770724993a7ca4ad2f58/research/math-verify/lean/AnonMathVerify/DistillationBound.lean)|[9](ci-axioms.txt#L9)|
|8|[`LegalAnonymizer.Spec.DistillationBound.finite_class_erm_soft_oracle`](https://github.com/laubeing-droid/legal-cn-anonymizer/blob/d00f7a3f72add414946a770724993a7ca4ad2f58/research/math-verify/lean/AnonMathVerify/DistillationBound.lean)|[10](ci-axioms.txt#L10)|

### Capacity

|序号|声明|编译器行|
|---|---|---|
|9|[`Capacity.separates`](../capacity/Capacity.lean#L25)|[13](ci-axioms.txt#L13)|
|10|[`Capacity.packing`](../capacity/Capacity.lean#L78)|[14](ci-axioms.txt#L14)|
|11|[`Capacity.bitFloor`](../capacity/Capacity.lean#L94)|[15](ci-axioms.txt#L15)|
|12|[`Capacity.stableWinner`](../capacity/Capacity.lean#L103)|[16](ci-axioms.txt#L16)|
|13|[`Capacity.chain`](../capacity/Capacity.lean#L120)|[17](ci-axioms.txt#L17)|
|14|[`Capacity.pairedRegret`](../capacity/Capacity.lean#L136)|[18](ci-axioms.txt#L18)|
|15|[`Capacity.imperfectMix`](../capacity/Capacity.lean#L161)|[19](ci-axioms.txt#L19)|

### Controlled

|序号|声明|编译器行|
|---|---|---|
|16|[`Controlled.necessary`](../controlled/Controlled.lean#L13)|[20](ci-axioms.txt#L20)|
|17|[`Controlled.descends`](../controlled/Controlled.lean#L33)|[21](ci-axioms.txt#L21)|
|18|[`Controlled.commonResponse`](../controlled/Controlled.lean#L53)|[22](ci-axioms.txt#L22)|
|19|[`Controlled.frame`](../controlled/Controlled.lean#L70)|[23](ci-axioms.txt#L23)|
|20|[`Controlled.twoPass`](../controlled/Controlled.lean#L85)|[24](ci-axioms.txt#L24)|
|21|[`Controlled.positiveGain`](../controlled/Controlled.lean#L95)|[25](ci-axioms.txt#L25)|
|22|[`Controlled.signedPass`](../controlled/Controlled.lean#L102)|[26](ci-axioms.txt#L26)|
|23|[`Controlled.hinge`](../controlled/Controlled.lean#L109)|[27](ci-axioms.txt#L27)|
|24|[`Controlled.recoverHeads`](../controlled/Controlled.lean#L132)|[28](ci-axioms.txt#L28)|
|25|[`Controlled.delayed`](../controlled/Controlled.lean#L150)|[29](ci-axioms.txt#L29)|

### Contracts

|序号|声明|编译器行|
|---|---|---|
|26|[`Contracts.logDiameter`](../controlled/Contracts.lean#L10)|[30](ci-axioms.txt#L30)|
|27|[`Contracts.localEqualsFull`](../controlled/Contracts.lean#L23)|[31](ci-axioms.txt#L31)|
|28|[`Contracts.certifiedChoice`](../controlled/Contracts.lean#L39)|[32](ci-axioms.txt#L32)|
|29|[`Contracts.retryStable`](../controlled/Contracts.lean#L54)|[33](ci-axioms.txt#L33)|
|30|[`Contracts.compatibleCuts`](../controlled/Contracts.lean#L68)|[34](ci-axioms.txt#L34)|
|31|[`Contracts.replacePair`](../controlled/Contracts.lean#L109)|[35](ci-axioms.txt#L35)|
|32|[`Contracts.protectedRead`](../controlled/Contracts.lean#L123)|[36](ci-axioms.txt#L36)|
|33|[`Contracts.fundedRetry`](../controlled/Contracts.lean#L151)|[37](ci-axioms.txt#L37)|

### Reach

|序号|声明|编译器行|
|---|---|---|
|34|[`Reach.count`](../controlled/Reach.lean#L9)|[38](ci-axioms.txt#L38)|
|35|[`Reach.futureBits`](../controlled/Reach.lean#L38)|[39](ci-axioms.txt#L39)|

### Trajectory

|序号|声明|编译器行|
|---|---|---|
|36|[`Trajectory.samePrefix`](../controlled/Trajectory.lean#L29)|[40](ci-axioms.txt#L40)|
|37|[`Trajectory.commonPlan`](../controlled/Trajectory.lean#L48)|[41](ci-axioms.txt#L41)|
|38|[`Trajectory.unseenBit`](../controlled/Trajectory.lean#L67)|[42](ci-axioms.txt#L42)|
|39|[`Trajectory.alternateRoutes`](../controlled/Trajectory.lean#L77)|[43](ci-axioms.txt#L43)|
|40|[`Trajectory.viableNecessary`](../controlled/Trajectory.lean#L111)|[44](ci-axioms.txt#L44)|
|41|[`Trajectory.onlineRoutes`](../controlled/Trajectory.lean#L122)|[45](ci-axioms.txt#L45)|
|42|[`Trajectory.splitMass`](../controlled/Trajectory.lean#L164)|[46](ci-axioms.txt#L46)|
|43|[`Trajectory.survival`](../controlled/Trajectory.lean#L181)|[47](ci-axioms.txt#L47)|
|44|[`Trajectory.terminal`](../controlled/Trajectory.lean#L218)|[48](ci-axioms.txt#L48)|
|45|[`Trajectory.coupledRisk`](../controlled/Trajectory.lean#L253)|[49](ci-axioms.txt#L49)|

### Hinges

|序号|声明|编译器行|
|---|---|---|
|46|[`Hinges.recoverPieces`](../controlled/Hinges.lean#L51)|[50](ci-axioms.txt#L50)|
|47|[`Hinges.forcedMass`](../controlled/Hinges.lean#L102)|[51](ci-axioms.txt#L51)|
|48|[`Hinges.noisyMass`](../controlled/Hinges.lean#L112)|[52](ci-axioms.txt#L52)|
|49|[`Hinges.glueCells`](../controlled/Hinges.lean#L200)|[53](ci-axioms.txt#L53)|

### Joint

|序号|声明|编译器行|
|---|---|---|
|50|[`Joint.interfaceFacts`](../controlled/Joint.lean#L47)|[54](ci-axioms.txt#L54)|
|51|[`Joint.updateExact`](../controlled/Joint.lean#L62)|[55](ci-axioms.txt#L55)|
|52|[`Joint.account`](../controlled/Joint.lean#L77)|[56](ci-axioms.txt#L56)|
|53|[`Joint.invariant`](../controlled/Joint.lean#L82)|[57](ci-axioms.txt#L57)|
|54|[`Joint.readBoth`](../controlled/Joint.lean#L90)|[58](ci-axioms.txt#L58)|
|55|[`Joint.allQueries`](../controlled/Joint.lean#L100)|[59](ci-axioms.txt#L59)|
|56|[`Joint.bitRequirement`](../controlled/Joint.lean#L115)|[60](ci-axioms.txt#L60)|
|57|[`Joint.commonBudget`](../controlled/Joint.lean#L146)|[61](ci-axioms.txt#L61)|
|58|[`Joint.stable`](../controlled/Joint.lean#L168)|[62](ci-axioms.txt#L62)|
|59|[`Joint.sharedWinner`](../controlled/Joint.lean#L188)|[63](ci-axioms.txt#L63)|

### Closure

|序号|声明|编译器行|
|---|---|---|
|60|[`Closure.roundtrip`](../controlled/Closure.lean#L14)|[64](ci-axioms.txt#L64)|
|61|[`Closure.bothReads`](../controlled/Closure.lean#L25)|[65](ci-axioms.txt#L65)|
|62|[`Closure.gainBound`](../controlled/Closure.lean#L33)|[66](ci-axioms.txt#L66)|
|63|[`Closure.bill`](../controlled/Closure.lean#L90)|[67](ci-axioms.txt#L67)|
|64|[`Closure.linked`](../controlled/Closure.lean#L106)|[68](ci-axioms.txt#L68)|
|65|[`Closure.readLog`](../controlled/Closure.lean#L110)|[69](ci-axioms.txt#L69)|
|66|[`Closure.charge`](../controlled/Closure.lean#L128)|[70](ci-axioms.txt#L70)|
|67|[`Closure.compose`](../controlled/Closure.lean#L152)|[71](ci-axioms.txt#L71)|
|68|[`Closure.joint`](../controlled/Closure.lean#L184)|[72](ci-axioms.txt#L72)|
|69|[`Closure.witnesses`](../controlled/Closure.lean#L204)|[73](ci-axioms.txt#L73)|

### Inverse

|序号|声明|编译器行|
|---|---|---|
|70|[`Inverse.extremal`](../transfer_math/Inverse.lean#L93)|[74](ci-axioms.txt#L74)|
|71|[`Inverse.realizable`](../transfer_math/Inverse.lean#L127)|[75](ci-axioms.txt#L75)|
|72|[`Inverse.sandwich`](../transfer_math/Inverse.lean#L138)|[76](ci-axioms.txt#L76)|
|73|[`Inverse.sharpRadius`](../transfer_math/Inverse.lean#L160)|[77](ci-axioms.txt#L77)|
|74|[`Inverse.identifiable`](../transfer_math/Inverse.lean#L177)|[78](ci-axioms.txt#L78)|
|75|[`Inverse.rowGauge`](../transfer_math/Inverse.lean#L190)|[79](ci-axioms.txt#L79)|
|76|[`Inverse.mixedProbe`](../transfer_math/Inverse.lean#L205)|[80](ci-axioms.txt#L80)|
|77|[`Inverse.blendBound`](../transfer_math/Inverse.lean#L224)|[81](ci-axioms.txt#L81)|

### Rate

|序号|声明|编译器行|
|---|---|---|
|78|[`Rate.dualBound`](../transfer_math/Rate.lean#L89)|[82](ci-axioms.txt#L82)|
|79|[`Rate.parameterFloor`](../transfer_math/Rate.lean#L106)|[83](ci-axioms.txt#L83)|
|80|[`Rate.pickBest`](../transfer_math/Rate.lean#L132)|[84](ci-axioms.txt#L84)|
|81|[`Rate.attainable`](../transfer_math/Rate.lean#L158)|[85](ci-axioms.txt#L85)|
|82|[`Rate.singleTeacher`](../transfer_math/Rate.lean#L171)|[86](ci-axioms.txt#L86)|
|83|[`Rate.backwardBudget`](../transfer_math/Rate.lean#L201)|[87](ci-axioms.txt#L87)|
|84|[`Rate.discreteMin`](../transfer_math/Rate.lean#L211)|[88](ci-axioms.txt#L88)|
|85|[`Rate.allocationFloor`](../transfer_math/Rate.lean#L248)|[89](ci-axioms.txt#L89)|

### Dynamics

|序号|声明|编译器行|
|---|---|---|
|86|[`Dynamics.informationState`](../transfer_math/Dynamics.lean#L35)|[90](ci-axioms.txt#L90)|
|87|[`Dynamics.compose`](../transfer_math/Dynamics.lean#L76)|[91](ci-axioms.txt#L91)|
|88|[`Dynamics.transport`](../transfer_math/Dynamics.lean#L91)|[92](ci-axioms.txt#L92)|
|89|[`Dynamics.everyRoute`](../transfer_math/Dynamics.lean#L110)|[93](ci-axioms.txt#L93)|
|90|[`Dynamics.sensor`](../transfer_math/Dynamics.lean#L125)|[94](ci-axioms.txt#L94)|
|91|[`Dynamics.onlineTransfer`](../transfer_math/Dynamics.lean#L147)|[95](ci-axioms.txt#L95)|
|92|[`Dynamics.delay`](../transfer_math/Dynamics.lean#L165)|[96](ci-axioms.txt#L96)|
|93|[`Dynamics.basinFixed`](../transfer_math/Dynamics.lean#L213)|[97](ci-axioms.txt#L97)|
|94|[`Dynamics.basinLeast`](../transfer_math/Dynamics.lean#L236)|[98](ci-axioms.txt#L98)|
|95|[`Dynamics.fixedSelector`](../transfer_math/Dynamics.lean#L256)|[99](ci-axioms.txt#L99)|
|96|[`Dynamics.testComplete`](../transfer_math/Dynamics.lean#L297)|[100](ci-axioms.txt#L100)|

### Program

|序号|声明|编译器行|
|---|---|---|
|97|[`Program.compose`](../transfer_math/Program.lean#L44)|[101](ci-axioms.txt#L101)|
|98|[`Program.cleanTerms`](../transfer_math/Program.lean#L80)|[102](ci-axioms.txt#L102)|
|99|[`Program.update`](../transfer_math/Program.lean#L89)|[103](ci-axioms.txt#L103)|
|100|[`Program.restore`](../transfer_math/Program.lean#L126)|[104](ci-axioms.txt#L104)|
|101|[`Program.sumError`](../transfer_math/Program.lean#L148)|[105](ci-axioms.txt#L105)|
|102|[`Program.productError`](../transfer_math/Program.lean#L153)|[106](ci-axioms.txt#L106)|
|103|[`Program.dotError`](../transfer_math/Program.lean#L161)|[107](ci-axioms.txt#L107)|
|104|[`Program.nonexpansive`](../transfer_math/Program.lean#L171)|[108](ci-axioms.txt#L108)|
|105|[`Program.oneError`](../transfer_math/Program.lean#L180)|[109](ci-axioms.txt#L109)|
|106|[`Program.enclose`](../transfer_math/Program.lean#L188)|[110](ci-axioms.txt#L110)|

### SystemProof

|序号|声明|编译器行|
|---|---|---|
|107|[`SystemProof.initial`](../transfer_math/SystemProof.lean#L10)|[111](ci-axioms.txt#L111)|
|108|[`SystemProof.charge`](../transfer_math/SystemProof.lean#L32)|[112](ci-axioms.txt#L112)|
|109|[`SystemProof.matchesFull`](../transfer_math/SystemProof.lean#L78)|[113](ci-axioms.txt#L113)|
|110|[`SystemProof.bound`](../transfer_math/SystemProof.lean#L86)|[114](ci-axioms.txt#L114)|
|111|[`SystemProof.possible`](../transfer_math/SystemProof.lean#L111)|[115](ci-axioms.txt#L115)|
|112|[`SystemProof.margin`](../transfer_math/SystemProof.lean#L124)|[116](ci-axioms.txt#L116)|
|113|[`SystemProof.joint`](../transfer_math/SystemProof.lean#L143)|[117](ci-axioms.txt#L117)|

### Compiler

|序号|声明|编译器行|
|---|---|---|
|114|[`Compiler.worstBound`](../transfer_math/Compiler.lean#L31)|[118](ci-axioms.txt#L118)|
|115|[`Compiler.search`](../transfer_math/Compiler.lean#L62)|[119](ci-axioms.txt#L119)|
|116|[`Compiler.refinement`](../transfer_math/Compiler.lean#L75)|[120](ci-axioms.txt#L120)|
|117|[`Compiler.storage`](../transfer_math/Compiler.lean#L92)|[121](ci-axioms.txt#L121)|
|118|[`Compiler.riskBound`](../transfer_math/Compiler.lean#L97)|[122](ci-axioms.txt#L122)|
|119|[`Compiler.minimax`](../transfer_math/Compiler.lean#L124)|[123](ci-axioms.txt#L123)|
|120|[`Compiler.precision`](../transfer_math/Compiler.lean#L144)|[124](ci-axioms.txt#L124)|
|121|[`Compiler.extension`](../transfer_math/Compiler.lean#L149)|[125](ci-axioms.txt#L125)|
|122|[`Compiler.box`](../transfer_math/Compiler.lean#L169)|[126](ci-axioms.txt#L126)|

### Flow

|序号|声明|编译器行|
|---|---|---|
|123|[`Flow.inhabited`](../transfer_math/Flow.lean#L49)|[127](ci-axioms.txt#L127)|
|124|[`Flow.offered`](../transfer_math/Flow.lean#L65)|[128](ci-axioms.txt#L128)|
|125|[`Flow.selection`](../transfer_math/Flow.lean#L80)|[129](ci-axioms.txt#L129)|
|126|[`Flow.calibrated`](../transfer_math/Flow.lean#L99)|[130](ci-axioms.txt#L130)|
|127|[`Flow.decideStep`](../transfer_math/Flow.lean#L127)|[131](ci-axioms.txt#L131)|
|128|[`Flow.keep`](../transfer_math/Flow.lean#L144)|[132](ci-axioms.txt#L132)|

### Gain

|序号|声明|编译器行|
|---|---|---|
|129|[`Gain.stale`](../transfer_math/Gain.lean#L9)|[133](ci-axioms.txt#L133)|
|130|[`Gain.teacherGain`](../transfer_math/Gain.lean#L23)|[134](ci-axioms.txt#L134)|

### EndToEnd

|序号|声明|编译器行|
|---|---|---|
|131|[`EndToEnd.existsPath`](../transfer_math/EndToEnd.lean#L61)|[135](ci-axioms.txt#L135)|
|132|[`EndToEnd.inductionBound`](../transfer_math/EndToEnd.lean#L89)|[136](ci-axioms.txt#L136)|
|133|[`EndToEnd.stopped`](../transfer_math/EndToEnd.lean#L148)|[137](ci-axioms.txt#L137)|
|134|[`EndToEnd.status`](../transfer_math/EndToEnd.lean#L158)|[138](ci-axioms.txt#L138)|
|135|[`EndToEnd.pipeline`](../transfer_math/EndToEnd.lean#L178)|[139](ci-axioms.txt#L139)|

### Interfaces

|序号|声明|编译器行|
|---|---|---|
|136|[`Interfaces.inputsOf`](../transfer_math/Interfaces.lean#L21)|[140](ci-axioms.txt#L140)|
|137|[`Interfaces.verify`](../transfer_math/Interfaces.lean#L42)|[141](ci-axioms.txt#L141)|
|138|[`Interfaces.allBranches`](../transfer_math/Interfaces.lean#L53)|[142](ci-axioms.txt#L142)|
|139|[`Interfaces.interval`](../transfer_math/Interfaces.lean#L74)|[143](ci-axioms.txt#L143)|
|140|[`Interfaces.progress`](../transfer_math/Interfaces.lean#L96)|[144](ci-axioms.txt#L144)|
|141|[`Interfaces.deliver`](../transfer_math/Interfaces.lean#L113)|[145](ci-axioms.txt#L145)|

### Evolution

|序号|声明|编译器行|
|---|---|---|
|142|[`Evolution.inherited`](../transfer_math/Evolution.lean#L24)|[146](ci-axioms.txt#L146)|
|143|[`Evolution.sameDomain`](../transfer_math/Evolution.lean#L32)|[147](ci-axioms.txt#L147)|
|144|[`Evolution.keepOriginal`](../transfer_math/Evolution.lean#L61)|[148](ci-axioms.txt#L148)|
|145|[`Evolution.descent`](../transfer_math/Evolution.lean#L95)|[149](ci-axioms.txt#L149)|
|146|[`Evolution.lifecycle`](../transfer_math/Evolution.lean#L112)|[150](ci-axioms.txt#L150)|

### Interpreter

|序号|声明|编译器行|
|---|---|---|
|147|[`Interpreter.equivalent`](../transfer_math/Interpreter.lean#L63)|[151](ci-axioms.txt#L151)|
|148|[`Interpreter.forward`](../transfer_math/Interpreter.lean#L106)|[152](ci-axioms.txt#L152)|
|149|[`Interpreter.backward`](../transfer_math/Interpreter.lean#L133)|[153](ci-axioms.txt#L153)|
|150|[`Interpreter.exactPaths`](../transfer_math/Interpreter.lean#L152)|[154](ci-axioms.txt#L154)|

### Finite

|序号|声明|编译器行|
|---|---|---|
|151|[`Finite.retryOK`](../transfer_math/Finite.lean#L19)|[155](ci-axioms.txt#L155)|
|152|[`Finite.posterior`](../transfer_math/Finite.lean#L85)|[156](ci-axioms.txt#L156)|
|153|[`Finite.permission`](../transfer_math/Finite.lean#L104)|[157](ci-axioms.txt#L157)|
|154|[`Finite.verdict`](../transfer_math/Finite.lean#L127)|[158](ci-axioms.txt#L158)|
|155|[`Finite.implements`](../transfer_math/Finite.lean#L132)|[159](ci-axioms.txt#L159)|

### Teacher

|序号|声明|编译器行|
|---|---|---|
|156|[`Teacher.gateBound`](../transfer_math/Teacher.lean#L26)|[160](ci-axioms.txt#L160)|
|157|[`Teacher.sensitivity`](../transfer_math/Teacher.lean#L93)|[161](ci-axioms.txt#L161)|
|158|[`Teacher.reliable`](../transfer_math/Teacher.lean#L118)|[162](ci-axioms.txt#L162)|
|159|[`Teacher.model`](../transfer_math/Teacher.lean#L151)|[163](ci-axioms.txt#L163)|
|160|[`Teacher.transfer`](../transfer_math/Teacher.lean#L182)|[164](ci-axioms.txt#L164)|

### Assets

|序号|声明|编译器行|
|---|---|---|
|161|[`Assets.splitField`](../transfer_math/Assets.lean#L21)|[165](ci-axioms.txt#L165)|
|162|[`Assets.wireSize`](../transfer_math/Assets.lean#L46)|[166](ci-axioms.txt#L166)|
|163|[`Assets.restore`](../transfer_math/Assets.lean#L54)|[167](ci-axioms.txt#L167)|
|164|[`Assets.width`](../transfer_math/Assets.lean#L68)|[168](ci-axioms.txt#L168)|
|165|[`Assets.binary`](../transfer_math/Assets.lean#L84)|[169](ci-axioms.txt#L169)|
|166|[`Assets.count`](../transfer_math/Assets.lean#L100)|[170](ci-axioms.txt#L170)|
|167|[`Assets.listed`](../transfer_math/Assets.lean#L107)|[171](ci-axioms.txt#L171)|
|168|[`Assets.imageSize`](../transfer_math/Assets.lean#L143)|[172](ci-axioms.txt#L172)|
|169|[`Assets.fixedReader`](../transfer_math/Assets.lean#L162)|[173](ci-axioms.txt#L173)|
|170|[`Assets.delivered`](../transfer_math/Assets.lean#L169)|[174](ci-axioms.txt#L174)|
|171|[`Assets.familyFloor`](../transfer_math/Assets.lean#L195)|[175](ci-axioms.txt#L175)|
|172|[`Assets.leakage`](../transfer_math/Assets.lean#L225)|[176](ci-axioms.txt#L176)|
|173|[`Assets.separate`](../transfer_math/Assets.lean#L236)|[177](ci-axioms.txt#L177)|

### Total

|序号|声明|编译器行|
|---|---|---|
|174|[`Total.unpackImage`](../transfer_math/Total.lean#L31)|[178](ci-axioms.txt#L178)|
|175|[`Total.connect`](../transfer_math/Total.lean#L38)|[179](ci-axioms.txt#L179)|
|176|[`Total.semantics`](../transfer_math/Total.lean#L48)|[180](ci-axioms.txt#L180)|
|177|[`Total.integrated`](../transfer_math/Total.lean#L69)|[181](ci-axioms.txt#L181)|

### Meter

|序号|声明|编译器行|
|---|---|---|
|178|[`Meter.meter`](../transfer_math/Meter.lean#L18)|[182](ci-axioms.txt#L182)|
|179|[`Meter.wire`](../transfer_math/Meter.lean#L41)|[183](ci-axioms.txt#L183)|
|180|[`Meter.within`](../transfer_math/Meter.lean#L57)|[184](ci-axioms.txt#L184)|

### Release

|序号|声明|编译器行|
|---|---|---|
|181|[`Release.cap`](../transfer_math/Release.lean#L25)|[185](ci-axioms.txt#L185)|
|182|[`Release.endToEnd`](../transfer_math/Release.lean#L39)|[186](ci-axioms.txt#L186)|

### Recover

|序号|声明|编译器行|
|---|---|---|
|183|[`Recover.invoice`](../transfer_refinement/Recover.lean#L30)|[187](ci-axioms.txt#L187)|
|184|[`Recover.count`](../transfer_refinement/Recover.lean#L37)|[188](ci-axioms.txt#L188)|
|185|[`Recover.identified`](../transfer_refinement/Recover.lean#L67)|[189](ci-axioms.txt#L189)|
|186|[`Recover.pin`](../transfer_refinement/Recover.lean#L75)|[190](ci-axioms.txt#L190)|
|187|[`Recover.activePort`](../transfer_refinement/Recover.lean#L84)|[191](ci-axioms.txt#L191)|
|188|[`Recover.localBound`](../transfer_refinement/Recover.lean#L127)|[192](ci-axioms.txt#L192)|
|189|[`Recover.recovered`](../transfer_refinement/Recover.lean#L172)|[193](ci-axioms.txt#L193)|
|190|[`Recover.impulse`](../transfer_refinement/Recover.lean#L196)|[194](ci-axioms.txt#L194)|
|191|[`Recover.calibrate`](../transfer_refinement/Recover.lean#L224)|[195](ci-axioms.txt#L195)|

### Delta

|序号|声明|编译器行|
|---|---|---|
|192|[`Delta.energy`](../transfer_refinement/Delta.lean#L58)|[196](ci-axioms.txt#L196)|
|193|[`Delta.cauchy`](../transfer_refinement/Delta.lean#L93)|[197](ci-axioms.txt#L197)|
|194|[`Delta.pairing`](../transfer_refinement/Delta.lean#L106)|[198](ci-axioms.txt#L198)|
|195|[`Delta.deltaEnergy`](../transfer_refinement/Delta.lean#L156)|[199](ci-axioms.txt#L199)|
|196|[`Delta.decay`](../transfer_refinement/Delta.lean#L164)|[200](ci-axioms.txt#L200)|
|197|[`Delta.roundGap`](../transfer_refinement/Delta.lean#L180)|[201](ci-axioms.txt#L201)|
|198|[`Delta.advance`](../transfer_refinement/Delta.lean#L241)|[202](ci-axioms.txt#L202)|
|199|[`Delta.across`](../transfer_refinement/Delta.lean#L279)|[203](ci-axioms.txt#L203)|
|200|[`Delta.readout`](../transfer_refinement/Delta.lean#L301)|[204](ci-axioms.txt#L204)|
|201|[`Delta.rollout`](../transfer_refinement/Delta.lean#L332)|[205](ci-axioms.txt#L205)|

### Wiring

|序号|声明|编译器行|
|---|---|---|
|202|[`Wiring.erase`](../transfer_refinement/Wiring.lean#L33)|[206](ci-axioms.txt#L206)|
|203|[`Wiring.substitution`](../transfer_refinement/Wiring.lean#L46)|[207](ci-axioms.txt#L207)|
|204|[`Wiring.affine`](../transfer_refinement/Wiring.lean#L60)|[208](ci-axioms.txt#L208)|
|205|[`Wiring.nodeExact`](../transfer_refinement/Wiring.lean#L70)|[209](ci-axioms.txt#L209)|
|206|[`Wiring.circuit`](../transfer_refinement/Wiring.lean#L87)|[210](ci-axioms.txt#L210)|
|207|[`Wiring.alignment`](../transfer_refinement/Wiring.lean#L107)|[211](ci-axioms.txt#L211)|

### Lattice

|序号|声明|编译器行|
|---|---|---|
|208|[`Lattice.along`](../transfer_refinement/Lattice.lean#L21)|[212](ci-axioms.txt#L212)|
|209|[`Lattice.transfer`](../transfer_refinement/Lattice.lean#L34)|[213](ci-axioms.txt#L213)|
|210|[`Lattice.cast`](../transfer_refinement/Lattice.lean#L51)|[214](ci-axioms.txt#L214)|
|211|[`Lattice.sound`](../transfer_refinement/Lattice.lean#L96)|[215](ci-axioms.txt#L215)|

### Fast

|序号|声明|编译器行|
|---|---|---|
|212|[`Fast.oneFile`](../transfer_refinement/Fast.lean#L47)|[216](ci-axioms.txt#L216)|
|213|[`Fast.measuredGraph`](../transfer_refinement/Fast.lean#L68)|[217](ci-axioms.txt#L217)|
|214|[`Fast.wiringBound`](../transfer_refinement/Fast.lean#L89)|[218](ci-axioms.txt#L218)|

### Cover

|序号|声明|编译器行|
|---|---|---|
|215|[`Cover.convert`](../transfer_refinement/Cover.lean#L13)|[219](ci-axioms.txt#L219)|
|216|[`Cover.radii`](../transfer_refinement/Cover.lean#L55)|[220](ci-axioms.txt#L220)|
|217|[`Cover.admission`](../transfer_refinement/Cover.lean#L86)|[221](ci-axioms.txt#L221)|

### Mixed

|序号|声明|编译器行|
|---|---|---|
|218|[`Mixed.derive`](../transfer_refinement/Mixed.lean#L51)|[222](ci-axioms.txt#L222)|
|219|[`Mixed.transfer`](../transfer_refinement/Mixed.lean#L83)|[223](ci-axioms.txt#L223)|
|220|[`Mixed.accumulate`](../transfer_refinement/Mixed.lean#L97)|[224](ci-axioms.txt#L224)|
|221|[`Mixed.trajectory`](../transfer_refinement/Mixed.lean#L112)|[225](ci-axioms.txt#L225)|
|222|[`Mixed.point`](../transfer_refinement/Mixed.lean#L123)|[226](ci-axioms.txt#L226)|
|223|[`Mixed.strict`](../transfer_refinement/Mixed.lean#L130)|[227](ci-axioms.txt#L227)|

### Frozen

|序号|声明|编译器行|
|---|---|---|
|224|[`Frozen.lower`](../transfer_refinement/Frozen.lean#L56)|[228](ci-axioms.txt#L228)|
|225|[`Frozen.alignment`](../transfer_refinement/Frozen.lean#L106)|[229](ci-axioms.txt#L229)|

### Trials

|序号|声明|编译器行|
|---|---|---|
|226|[`Trials.encoded`](../transfer_refinement/Trials.lean#L14)|[230](ci-axioms.txt#L230)|
|227|[`Trials.payload`](../transfer_refinement/Trials.lean#L38)|[231](ci-axioms.txt#L231)|
|228|[`Trials.simplify`](../transfer_refinement/Trials.lean#L66)|[232](ci-axioms.txt#L232)|

### Kernel

|序号|声明|编译器行|
|---|---|---|
|229|[`Kernel.injection`](../transfer_refinement/Kernel.lean#L50)|[233](ci-axioms.txt#L233)|
|230|[`Kernel.noBypass`](../transfer_refinement/Kernel.lean#L56)|[234](ci-axioms.txt#L234)|
|231|[`Kernel.extensional`](../transfer_refinement/Kernel.lean#L72)|[235](ci-axioms.txt#L235)|

### Stair

|序号|声明|编译器行|
|---|---|---|
|232|[`Stair.switchAt`](../transfer_refinement/Stair.lean#L15)|[236](ci-axioms.txt#L236)|
|233|[`Stair.saturating`](../transfer_refinement/Stair.lean#L25)|[237](ci-axioms.txt#L237)|
|234|[`Stair.primitive`](../transfer_refinement/Stair.lean#L42)|[238](ci-axioms.txt#L238)|

### Heads

|序号|声明|编译器行|
|---|---|---|
|235|[`Heads.pinValue`](../transfer_refinement/Heads.lean#L22)|[239](ci-axioms.txt#L239)|
|236|[`Heads.joint`](../transfer_refinement/Heads.lean#L63)|[240](ci-axioms.txt#L240)|

### Unroll

|序号|声明|编译器行|
|---|---|---|
|237|[`Unroll.execute`](../transfer_refinement/Unroll.lean#L47)|[241](ci-axioms.txt#L241)|
|238|[`Unroll.innerValue`](../transfer_refinement/Unroll.lean#L73)|[242](ci-axioms.txt#L242)|
|239|[`Unroll.stepValue`](../transfer_refinement/Unroll.lean#L94)|[243](ci-axioms.txt#L243)|
|240|[`Unroll.history`](../transfer_refinement/Unroll.lean#L100)|[244](ci-axioms.txt#L244)|
|241|[`Unroll.exactPort`](../transfer_refinement/Unroll.lean#L113)|[245](ci-axioms.txt#L245)|

### Seal

|序号|声明|编译器行|
|---|---|---|
|242|[`Seal.symbols`](../transfer_refinement/Seal.lean#L21)|[246](ci-axioms.txt#L246)|
|243|[`Seal.compile`](../transfer_refinement/Seal.lean#L53)|[247](ci-axioms.txt#L247)|

### Bounded

|序号|声明|编译器行|
|---|---|---|
|244|[`Bounded.refinement`](../transfer_refinement/Bounded.lean#L12)|[248](ci-axioms.txt#L248)|
## 上轮共享计算与来源


### Binary

|序号|声明|编译器行|
|---|---|---|
|245|[`Binary.product_scan`](../transfer_compact/Binary.lean#L29)|[249](ci-axioms.txt#L249)|
|246|[`Binary.mul_eq`](../transfer_compact/Binary.lean#L55)|[250](ci-axioms.txt#L250)|
|247|[`Binary.division_scan`](../transfer_compact/Binary.lean#L74)|[251](ci-axioms.txt#L251)|
|248|[`Binary.recover`](../transfer_compact/Binary.lean#L91)|[252](ci-axioms.txt#L252)|
|249|[`Binary.quotient`](../transfer_compact/Binary.lean#L106)|[253](ci-axioms.txt#L253)|
|250|[`Binary.nearest_eq`](../transfer_compact/Binary.lean#L113)|[254](ci-axioms.txt#L254)|
|251|[`Binary.negative`](../transfer_compact/Binary.lean#L128)|[255](ci-axioms.txt#L255)|
|252|[`Binary.centered`](../transfer_compact/Binary.lean#L134)|[256](ci-axioms.txt#L256)|
|253|[`Binary.roundedWidth`](../transfer_compact/Binary.lean#L142)|[257](ci-axioms.txt#L257)|
|254|[`Binary.quantize_eq`](../transfer_compact/Binary.lean#L160)|[258](ci-axioms.txt#L258)|
|255|[`Binary.noWrap`](../transfer_compact/Binary.lean#L169)|[259](ci-axioms.txt#L259)|
|256|[`Binary.clip_eq`](../transfer_compact/Binary.lean#L180)|[260](ci-axioms.txt#L260)|
|257|[`Binary.charged`](../transfer_compact/Binary.lean#L187)|[261](ci-axioms.txt#L261)|
|258|[`Binary.product_space`](../transfer_compact/Binary.lean#L229)|[262](ci-axioms.txt#L262)|
|259|[`Binary.division_space`](../transfer_compact/Binary.lean#L271)|[263](ci-axioms.txt#L263)|
|260|[`Binary.peak`](../transfer_compact/Binary.lean#L291)|[264](ci-axioms.txt#L264)|
|261|[`Binary.mul_fee`](../transfer_compact/Binary.lean#L306)|[265](ci-axioms.txt#L265)|
|262|[`Binary.nearest_fee`](../transfer_compact/Binary.lean#L312)|[266](ci-axioms.txt#L266)|
|263|[`Binary.stair_eq`](../transfer_compact/Binary.lean#L321)|[267](ci-axioms.txt#L267)|
|264|[`Binary.pin_eq`](../transfer_compact/Binary.lean#L328)|[268](ci-axioms.txt#L268)|

### Gate

|序号|声明|编译器行|
|---|---|---|
|265|[`Gate.executed`](../transfer_compact/Gate.lean#L32)|[269](ci-axioms.txt#L269)|
|266|[`Gate.measured`](../transfer_compact/Gate.lean#L91)|[270](ci-axioms.txt#L270)|

### Origin

|序号|声明|编译器行|
|---|---|---|
|267|[`Origin.source`](../transfer_compact/Origin.lean#L86)|[271](ci-axioms.txt#L271)|
|268|[`Origin.sound`](../transfer_compact/Origin.lean#L130)|[272](ci-axioms.txt#L272)|
|269|[`Origin.extendsBank`](../transfer_compact/Origin.lean#L151)|[273](ci-axioms.txt#L273)|
|270|[`Origin.checked`](../transfer_compact/Origin.lean#L162)|[274](ci-axioms.txt#L274)|
|271|[`Origin.forbidden`](../transfer_compact/Origin.lean#L174)|[275](ci-axioms.txt#L275)|
|272|[`Origin.stale`](../transfer_compact/Origin.lean#L179)|[276](ci-axioms.txt#L276)|
|273|[`Origin.causal`](../transfer_compact/Origin.lean#L187)|[277](ci-axioms.txt#L277)|
|274|[`Origin.cutFrame`](../transfer_compact/Origin.lean#L202)|[278](ci-axioms.txt#L278)|

### Interval

|序号|声明|编译器行|
|---|---|---|
|275|[`Interval.enough`](../transfer_compact/Interval.lean#L11)|[279](ci-axioms.txt#L279)|
|276|[`Interval.halfUnit`](../transfer_compact/Interval.lean#L28)|[280](ci-axioms.txt#L280)|
|277|[`Interval.exactScale`](../transfer_compact/Interval.lean#L37)|[281](ci-axioms.txt#L281)|
|278|[`Interval.scaleRound`](../transfer_compact/Interval.lean#L58)|[282](ci-axioms.txt#L282)|
|279|[`Interval.ratio`](../transfer_compact/Interval.lean#L69)|[283](ci-axioms.txt#L283)|
|280|[`Interval.evenError`](../transfer_compact/Interval.lean#L94)|[284](ci-axioms.txt#L284)|
|281|[`Interval.finiteStore`](../transfer_compact/Interval.lean#L110)|[285](ci-axioms.txt#L285)|
|282|[`Interval.coarseStep`](../transfer_compact/Interval.lean#L147)|[286](ci-axioms.txt#L286)|
|283|[`Interval.coarseQuery`](../transfer_compact/Interval.lean#L164)|[287](ci-axioms.txt#L287)|
|284|[`Interval.cachePath`](../transfer_compact/Interval.lean#L194)|[288](ci-axioms.txt#L288)|
|285|[`Interval.cacheBound`](../transfer_compact/Interval.lean#L231)|[289](ci-axioms.txt#L289)|
|286|[`Interval.liftedProduct`](../transfer_compact/Interval.lean#L271)|[290](ci-axioms.txt#L290)|
|287|[`Interval.project`](../transfer_compact/Interval.lean#L322)|[291](ci-axioms.txt#L291)|
|288|[`Interval.accumulate`](../transfer_compact/Interval.lean#L341)|[292](ci-axioms.txt#L292)|
|289|[`Interval.propagate`](../transfer_compact/Interval.lean#L367)|[293](ci-axioms.txt#L293)|
|290|[`Interval.strict`](../transfer_compact/Interval.lean#L371)|[294](ci-axioms.txt#L294)|
|291|[`Interval.written`](../transfer_compact/Interval.lean#L441)|[295](ci-axioms.txt#L295)|
|292|[`Interval.carry`](../transfer_compact/Interval.lean#L458)|[296](ci-axioms.txt#L296)|
|293|[`Interval.storedPath`](../transfer_compact/Interval.lean#L504)|[297](ci-axioms.txt#L297)|
|294|[`Interval.writeBound`](../transfer_compact/Interval.lean#L535)|[298](ci-axioms.txt#L298)|
|295|[`Interval.floatInside`](../transfer_compact/Interval.lean#L572)|[299](ci-axioms.txt#L299)|
|296|[`Interval.floatBound`](../transfer_compact/Interval.lean#L620)|[300](ci-axioms.txt#L300)|
|297|[`Interval.supported`](../transfer_compact/Interval.lean#L649)|[301](ci-axioms.txt#L301)|
|298|[`Interval.softComponent`](../transfer_compact/Interval.lean#L664)|[302](ci-axioms.txt#L302)|
|299|[`Interval.denominator`](../transfer_compact/Interval.lean#L677)|[303](ci-axioms.txt#L303)|
|300|[`Interval.rootChange`](../transfer_compact/Interval.lean#L692)|[304](ci-axioms.txt#L304)|

### Surface

|序号|声明|编译器行|
|---|---|---|
|301|[`Surface.binarySearch`](../transfer_compact/Surface.lean#L17)|[305](ci-axioms.txt#L305)|
|302|[`Surface.searchCost`](../transfer_compact/Surface.lean#L42)|[306](ci-axioms.txt#L306)|
|303|[`Surface.traceBound`](../transfer_compact/Surface.lean#L102)|[307](ci-axioms.txt#L307)|
|304|[`Surface.cutFound`](../transfer_compact/Surface.lean#L157)|[308](ci-axioms.txt#L308)|
|305|[`Surface.knots`](../transfer_compact/Surface.lean#L173)|[309](ci-axioms.txt#L309)|
|306|[`Surface.interpolate`](../transfer_compact/Surface.lean#L264)|[310](ci-axioms.txt#L310)|
|307|[`Surface.accuracy`](../transfer_compact/Surface.lean#L341)|[311](ci-axioms.txt#L311)|
|308|[`Surface.published`](../transfer_compact/Surface.lean#L349)|[312](ci-axioms.txt#L312)|
|309|[`Surface.equivalent`](../transfer_compact/Surface.lean#L353)|[313](ci-axioms.txt#L313)|
|310|[`Surface.metered`](../transfer_compact/Surface.lean#L373)|[314](ci-axioms.txt#L314)|
|311|[`Surface.replay`](../transfer_compact/Surface.lean#L429)|[315](ci-axioms.txt#L315)|
|312|[`Surface.identified`](../transfer_compact/Surface.lean#L446)|[316](ci-axioms.txt#L316)|

### Batch

|序号|声明|编译器行|
|---|---|---|
|313|[`Batch.index`](../transfer_compact/Batch.lean#L16)|[317](ci-axioms.txt#L317)|
|314|[`Batch.parallel`](../transfer_compact/Batch.lean#L36)|[318](ci-axioms.txt#L318)|
|315|[`Batch.bound`](../transfer_compact/Batch.lean#L64)|[319](ci-axioms.txt#L319)|
|316|[`Batch.retained`](../transfer_compact/Batch.lean#L79)|[320](ci-axioms.txt#L320)|

### Shared

|序号|声明|编译器行|
|---|---|---|
|317|[`Shared.port`](../transfer_compact/Shared.lean#L13)|[321](ci-axioms.txt#L321)|
|318|[`Shared.innerEq`](../transfer_compact/Shared.lean#L24)|[322](ci-axioms.txt#L322)|
|319|[`Shared.innerSize`](../transfer_compact/Shared.lean#L31)|[323](ci-axioms.txt#L323)|
|320|[`Shared.rowSize`](../transfer_compact/Shared.lean#L51)|[324](ci-axioms.txt#L324)|
|321|[`Shared.rowEq`](../transfer_compact/Shared.lean#L58)|[325](ci-axioms.txt#L325)|
|322|[`Shared.tickEq`](../transfer_compact/Shared.lean#L74)|[326](ci-axioms.txt#L326)|
|323|[`Shared.across`](../transfer_compact/Shared.lean#L104)|[327](ci-axioms.txt#L327)|
|324|[`Shared.same`](../transfer_compact/Shared.lean#L144)|[328](ci-axioms.txt#L328)|

### Engine

|序号|声明|编译器行|
|---|---|---|
|325|[`Engine.start`](../transfer_compact/Engine.lean#L9)|[329](ci-axioms.txt#L329)|
|326|[`Engine.combine`](../transfer_compact/Engine.lean#L20)|[330](ci-axioms.txt#L330)|
|327|[`Engine.mapped`](../transfer_compact/Engine.lean#L57)|[331](ci-axioms.txt#L331)|
|328|[`Engine.simulate`](../transfer_compact/Engine.lean#L119)|[332](ci-axioms.txt#L332)|

### Clocked

|序号|声明|编译器行|
|---|---|---|
|329|[`Clocked.prefixRead`](../transfer_compact/Clocked.lean#L10)|[333](ci-axioms.txt#L333)|
|330|[`Clocked.prefixRun`](../transfer_compact/Clocked.lean#L23)|[334](ci-axioms.txt#L334)|
|331|[`Clocked.blockFuture`](../transfer_compact/Clocked.lean#L43)|[335](ci-axioms.txt#L335)|
|332|[`Clocked.blockAnswer`](../transfer_compact/Clocked.lean#L48)|[336](ci-axioms.txt#L336)|
|333|[`Clocked.derived`](../transfer_compact/Clocked.lean#L67)|[337](ci-axioms.txt#L337)|
|334|[`Clocked.synchronized`](../transfer_compact/Clocked.lean#L92)|[338](ci-axioms.txt#L338)|
|335|[`Clocked.unique`](../transfer_compact/Clocked.lean#L110)|[339](ci-axioms.txt#L339)|

### Veto

|序号|声明|编译器行|
|---|---|---|
|336|[`Veto.splitAttack`](../transfer_compact/Veto.lean#L7)|[340](ci-axioms.txt#L340)|
|337|[`Veto.member`](../transfer_compact/Veto.lean#L16)|[341](ci-axioms.txt#L341)|
|338|[`Veto.reject`](../transfer_compact/Veto.lean#L27)|[342](ci-axioms.txt#L342)|
|339|[`Veto.determined`](../transfer_compact/Veto.lean#L41)|[343](ci-axioms.txt#L343)|

### Bind

|序号|声明|编译器行|
|---|---|---|
|340|[`Bind.numbered`](../transfer_compact/Bind.lean#L38)|[344](ci-axioms.txt#L344)|
|341|[`Bind.observed`](../transfer_compact/Bind.lean#L71)|[345](ci-axioms.txt#L345)|
|342|[`Bind.imported`](../transfer_compact/Bind.lean#L77)|[346](ci-axioms.txt#L346)|
|343|[`Bind.sensor`](../transfer_compact/Bind.lean#L80)|[347](ci-axioms.txt#L347)|
|344|[`Bind.onState`](../transfer_compact/Bind.lean#L89)|[348](ci-axioms.txt#L348)|
|345|[`Bind.stages`](../transfer_compact/Bind.lean#L103)|[349](ci-axioms.txt#L349)|

### Tariff

|序号|声明|编译器行|
|---|---|---|
|346|[`Tariff.manifest`](../transfer_compact/Tariff.lean#L41)|[350](ci-axioms.txt#L350)|
|347|[`Tariff.monotone`](../transfer_compact/Tariff.lean#L92)|[351](ci-axioms.txt#L351)|
|348|[`Tariff.bounded`](../transfer_compact/Tariff.lean#L115)|[352](ci-axioms.txt#L352)|
|349|[`Tariff.receipt`](../transfer_compact/Tariff.lean#L124)|[353](ci-axioms.txt#L353)|
|350|[`Tariff.loaded`](../transfer_compact/Tariff.lean#L136)|[354](ci-axioms.txt#L354)|
|351|[`Tariff.buffers`](../transfer_compact/Tariff.lean#L148)|[355](ci-axioms.txt#L355)|
|352|[`Tariff.sequential`](../transfer_compact/Tariff.lean#L166)|[356](ci-axioms.txt#L356)|
|353|[`Tariff.replay`](../transfer_compact/Tariff.lean#L177)|[357](ci-axioms.txt#L357)|
|354|[`Tariff.tree`](../transfer_compact/Tariff.lean#L186)|[358](ci-axioms.txt#L358)|
|355|[`Tariff.retention`](../transfer_compact/Tariff.lean#L202)|[359](ci-axioms.txt#L359)|

### Bridge

|序号|声明|编译器行|
|---|---|---|
|356|[`Bridge.certified`](../transfer_compact/Bridge.lean#L51)|[360](ci-axioms.txt#L360)|
|357|[`Bridge.queryCap`](../transfer_compact/Bridge.lean#L91)|[361](ci-axioms.txt#L361)|
|358|[`Bridge.combine`](../transfer_compact/Bridge.lean#L100)|[362](ci-axioms.txt#L362)|

### Shadow

|序号|声明|编译器行|
|---|---|---|
|359|[`Shadow.optimal`](../transfer_compact/Shadow.lean#L30)|[363](ci-axioms.txt#L363)|
|360|[`Shadow.stable`](../transfer_compact/Shadow.lean#L43)|[364](ci-axioms.txt#L364)|
|361|[`Shadow.paths`](../transfer_compact/Shadow.lean#L98)|[365](ci-axioms.txt#L365)|
|362|[`Shadow.treeRoutes`](../transfer_compact/Shadow.lean#L120)|[366](ci-axioms.txt#L366)|

### Requests

|序号|声明|编译器行|
|---|---|---|
|363|[`Requests.unambiguous`](../transfer_compact/Requests.lean#L7)|[367](ci-axioms.txt#L367)|
|364|[`Requests.range`](../transfer_compact/Requests.lean#L40)|[368](ci-axioms.txt#L368)|
|365|[`Requests.confirm`](../transfer_compact/Requests.lean#L83)|[369](ci-axioms.txt#L369)|

### Dispatch

|序号|声明|编译器行|
|---|---|---|
|366|[`Dispatch.fromReads`](../transfer_compact/Dispatch.lean#L33)|[370](ci-axioms.txt#L370)|

### Walk

|序号|声明|编译器行|
|---|---|---|
|367|[`Walk.each`](../transfer_compact/Walk.lean#L26)|[371](ci-axioms.txt#L371)|
|368|[`Walk.batch`](../transfer_compact/Walk.lean#L41)|[372](ci-axioms.txt#L372)|
|369|[`Walk.history`](../transfer_compact/Walk.lean#L61)|[373](ci-axioms.txt#L373)|

### Couple

|序号|声明|编译器行|
|---|---|---|
|370|[`Couple.records`](../transfer_compact/Couple.lean#L21)|[374](ci-axioms.txt#L374)|
|371|[`Couple.transfer`](../transfer_compact/Couple.lean#L25)|[375](ci-axioms.txt#L375)|
|372|[`Couple.life`](../transfer_compact/Couple.lean#L49)|[376](ci-axioms.txt#L376)|

### Cursor

|序号|声明|编译器行|
|---|---|---|
|373|[`Cursor.cons`](../transfer_compact/Cursor.lean#L11)|[377](ci-axioms.txt#L377)|
|374|[`Cursor.traversal`](../transfer_compact/Cursor.lean#L24)|[378](ci-axioms.txt#L378)|
|375|[`Cursor.registered`](../transfer_compact/Cursor.lean#L35)|[379](ci-axioms.txt#L379)|
|376|[`Cursor.noAlias`](../transfer_compact/Cursor.lean#L46)|[380](ci-axioms.txt#L380)|

### Closure15

|序号|声明|编译器行|
|---|---|---|
|377|[`Closure15.joint`](../transfer_compact/Closure15.lean#L15)|[381](ci-axioms.txt#L381)|

## 上轮可达域与稀疏证书

### Window

|序号|声明|编译器行|
|---|---|---|
|378|[`Window.commute`](../transfer_sparse/Window.lean#L33)|[382](ci-axioms.txt#L382)|
|379|[`Window.stable`](../transfer_sparse/Window.lean#L40)|[383](ci-axioms.txt#L383)|
|380|[`Window.preserve`](../transfer_sparse/Window.lean#L56)|[384](ci-axioms.txt#L384)|
|381|[`Window.closed`](../transfer_sparse/Window.lean#L85)|[385](ci-axioms.txt#L385)|
|382|[`Window.covers`](../transfer_sparse/Window.lean#L92)|[386](ci-axioms.txt#L386)|
|383|[`Window.transport`](../transfer_sparse/Window.lean#L115)|[387](ci-axioms.txt#L387)|
|384|[`Window.generated`](../transfer_sparse/Window.lean#L145)|[388](ci-axioms.txt#L388)|
|385|[`Window.built`](../transfer_sparse/Window.lean#L157)|[389](ci-axioms.txt#L389)|
|386|[`Window.closure`](../transfer_sparse/Window.lean#L202)|[390](ci-axioms.txt#L390)|
|387|[`Window.constructs`](../transfer_sparse/Window.lean#L239)|[391](ci-axioms.txt#L391)|

### Blind

|序号|声明|编译器行|
|---|---|---|
|388|[`Blind.replay`](../transfer_sparse/Blind.lean#L22)|[392](ci-axioms.txt#L392)|
|389|[`Blind.hidden`](../transfer_sparse/Blind.lean#L65)|[393](ci-axioms.txt#L393)|
|390|[`Blind.safetyFloor`](../transfer_sparse/Blind.lean#L90)|[394](ci-axioms.txt#L394)|
|391|[`Blind.peak`](../transfer_sparse/Blind.lean#L105)|[395](ci-axioms.txt#L395)|
|392|[`Blind.spike`](../transfer_sparse/Blind.lean#L112)|[396](ci-axioms.txt#L396)|
|393|[`Blind.pulseFloor`](../transfer_sparse/Blind.lean#L118)|[397](ci-axioms.txt#L397)|
|394|[`Blind.geometric`](../transfer_sparse/Blind.lean#L134)|[398](ci-axioms.txt#L398)|
|395|[`Blind.binaryFloor`](../transfer_sparse/Blind.lean#L145)|[399](ci-axioms.txt#L399)|
|396|[`Blind.zeroTrace`](../transfer_sparse/Blind.lean#L154)|[400](ci-axioms.txt#L400)|
|397|[`Blind.axisCharge`](../transfer_sparse/Blind.lean#L164)|[401](ci-axioms.txt#L401)|
|398|[`Blind.legacy`](../transfer_sparse/Blind.lean#L177)|[402](ci-axioms.txt#L402)|
|399|[`Blind.separation`](../transfer_sparse/Blind.lean#L197)|[403](ci-axioms.txt#L403)|
|400|[`Blind.missing`](../transfer_sparse/Blind.lean#L215)|[404](ci-axioms.txt#L404)|
|401|[`Blind.divisionFloor`](../transfer_sparse/Blind.lean#L219)|[405](ci-axioms.txt#L405)|

### Posterior

|序号|声明|编译器行|
|---|---|---|
|402|[`Posterior.perStep`](../transfer_sparse/Posterior.lean#L12)|[406](ci-axioms.txt#L406)|
|403|[`Posterior.terminal`](../transfer_sparse/Posterior.lean#L32)|[407](ci-axioms.txt#L407)|
|404|[`Posterior.doubling`](../transfer_sparse/Posterior.lean#L66)|[408](ci-axioms.txt#L408)|

### Price

|序号|声明|编译器行|
|---|---|---|
|405|[`Price.breakdown`](../transfer_sparse/Price.lean#L101)|[409](ci-axioms.txt#L409)|
|406|[`Price.held`](../transfer_sparse/Price.lean#L106)|[410](ci-axioms.txt#L410)|
|407|[`Price.frontPaid`](../transfer_sparse/Price.lean#L111)|[411](ci-axioms.txt#L411)|
|408|[`Price.permit`](../transfer_sparse/Price.lean#L116)|[412](ci-axioms.txt#L412)|
|409|[`Price.footprint`](../transfer_sparse/Price.lean#L121)|[413](ci-axioms.txt#L413)|
|410|[`Price.requests`](../transfer_sparse/Price.lean#L128)|[414](ci-axioms.txt#L414)|
|411|[`Price.counted`](../transfer_sparse/Price.lean#L141)|[415](ci-axioms.txt#L415)|
|412|[`Price.edges`](../transfer_sparse/Price.lean#L153)|[416](ci-axioms.txt#L416)|
|413|[`Price.atom`](../transfer_sparse/Price.lean#L195)|[417](ci-axioms.txt#L417)|
|414|[`Price.plus`](../transfer_sparse/Price.lean#L197)|[418](ci-axioms.txt#L418)|
|415|[`Price.times`](../transfer_sparse/Price.lean#L206)|[419](ci-axioms.txt#L419)|
|416|[`Price.polynomial`](../transfer_sparse/Price.lean#L223)|[420](ci-axioms.txt#L420)|
|417|[`Price.forest`](../transfer_sparse/Price.lean#L316)|[421](ci-axioms.txt#L421)|
|418|[`Price.attempts`](../transfer_sparse/Price.lean#L344)|[422](ci-axioms.txt#L422)|

### Validate

|序号|声明|编译器行|
|---|---|---|
|419|[`Validate.reflects`](../transfer_sparse/Validate.lean#L86)|[423](ci-axioms.txt#L423)|

### Tickets

|序号|声明|编译器行|
|---|---|---|
|420|[`Tickets.allHeads`](../transfer_sparse/Tickets.lean#L27)|[424](ci-axioms.txt#L424)|
|421|[`Tickets.used`](../transfer_sparse/Tickets.lean#L32)|[425](ci-axioms.txt#L425)|
|422|[`Tickets.audited`](../transfer_sparse/Tickets.lean#L71)|[426](ci-axioms.txt#L426)|
|423|[`Tickets.readBack`](../transfer_sparse/Tickets.lean#L100)|[427](ci-axioms.txt#L427)|
|424|[`Tickets.dispatch`](../transfer_sparse/Tickets.lean#L115)|[428](ci-axioms.txt#L428)|

### Panel

|序号|声明|编译器行|
|---|---|---|
|425|[`Panel.fresh`](../transfer_sparse/Panel.lean#L23)|[429](ci-axioms.txt#L429)|
|426|[`Panel.position`](../transfer_sparse/Panel.lean#L35)|[430](ci-axioms.txt#L430)|
|427|[`Panel.offered`](../transfer_sparse/Panel.lean#L77)|[431](ci-axioms.txt#L431)|
|428|[`Panel.cover`](../transfer_sparse/Panel.lean#L98)|[432](ci-axioms.txt#L432)|

### Prune

|序号|声明|编译器行|
|---|---|---|
|429|[`Prune.protectedRead`](../transfer_sparse/Prune.lean#L19)|[433](ci-axioms.txt#L433)|
|430|[`Prune.nested`](../transfer_sparse/Prune.lean#L61)|[434](ci-axioms.txt#L434)|
|431|[`Prune.monotone`](../transfer_sparse/Prune.lean#L74)|[435](ci-axioms.txt#L435)|
|432|[`Prune.trials`](../transfer_sparse/Prune.lean#L103)|[436](ci-axioms.txt#L436)|
|433|[`Prune.charge`](../transfer_sparse/Prune.lean#L108)|[437](ci-axioms.txt#L437)|
|434|[`Prune.decreases`](../transfer_sparse/Prune.lean#L119)|[438](ci-axioms.txt#L438)|
|435|[`Prune.retained`](../transfer_sparse/Prune.lean#L137)|[439](ci-axioms.txt#L439)|
|436|[`Prune.minimal`](../transfer_sparse/Prune.lean#L172)|[440](ci-axioms.txt#L440)|
|437|[`Prune.trap`](../transfer_sparse/Prune.lean#L185)|[441](ci-axioms.txt#L441)|
|438|[`Prune.wrongProduct`](../transfer_sparse/Prune.lean#L192)|[442](ci-axioms.txt#L442)|
|439|[`Prune.editFloor`](../transfer_sparse/Prune.lean#L254)|[443](ci-axioms.txt#L443)|

### Capacity16

|序号|声明|编译器行|
|---|---|---|
|440|[`Capacity16.cells`](../transfer_sparse/Capacity16.lean#L47)|[444](ci-axioms.txt#L444)|
|441|[`Capacity16.capacity`](../transfer_sparse/Capacity16.lean#L55)|[445](ci-axioms.txt#L445)|
|442|[`Capacity16.matchAt`](../transfer_sparse/Capacity16.lean#L132)|[446](ci-axioms.txt#L446)|
|443|[`Capacity16.exactCurve`](../transfer_sparse/Capacity16.lean#L149)|[447](ci-axioms.txt#L447)|
|444|[`Capacity16.sameError`](../transfer_sparse/Capacity16.lean#L154)|[448](ci-axioms.txt#L448)|
|445|[`Capacity16.approximation`](../transfer_sparse/Capacity16.lean#L213)|[449](ci-axioms.txt#L449)|
|446|[`Capacity16.representable`](../transfer_sparse/Capacity16.lean#L236)|[450](ci-axioms.txt#L450)|
|447|[`Capacity16.fields`](../transfer_sparse/Capacity16.lean#L254)|[451](ci-axioms.txt#L451)|
|448|[`Capacity16.forced`](../transfer_sparse/Capacity16.lean#L269)|[452](ci-axioms.txt#L452)|

### Pairwise

|序号|声明|编译器行|
|---|---|---|
|449|[`Pairwise.bilinear`](../transfer_sparse/Pairwise.lean#L71)|[453](ci-axioms.txt#L453)|
|450|[`Pairwise.gate`](../transfer_sparse/Pairwise.lean#L100)|[454](ci-axioms.txt#L454)|
|451|[`Pairwise.propagate`](../transfer_sparse/Pairwise.lean#L130)|[455](ci-axioms.txt#L455)|
|452|[`Pairwise.improve`](../transfer_sparse/Pairwise.lean#L176)|[456](ci-axioms.txt#L456)|
|453|[`Pairwise.bounded`](../transfer_sparse/Pairwise.lean#L181)|[457](ci-axioms.txt#L457)|
|454|[`Pairwise.signedOutput`](../transfer_sparse/Pairwise.lean#L199)|[458](ci-axioms.txt#L458)|
|455|[`Pairwise.winner`](../transfer_sparse/Pairwise.lean#L208)|[459](ci-axioms.txt#L459)|
|456|[`Pairwise.every`](../transfer_sparse/Pairwise.lean#L223)|[460](ci-axioms.txt#L460)|
|457|[`Pairwise.cancellation`](../transfer_sparse/Pairwise.lean#L232)|[461](ci-axioms.txt#L461)|

### Align

|序号|声明|编译器行|
|---|---|---|
|458|[`Align.liftBound`](../transfer_sparse/Align.lean#L20)|[462](ci-axioms.txt#L462)|
|459|[`Align.separate`](../transfer_sparse/Align.lean#L42)|[463](ci-axioms.txt#L463)|
|460|[`Align.close`](../transfer_sparse/Align.lean#L63)|[464](ci-axioms.txt#L464)|

### Cut

|序号|声明|编译器行|
|---|---|---|
|461|[`Cut.realized`](../transfer_sparse/Cut.lean#L39)|[465](ci-axioms.txt#L465)|
|462|[`Cut.transfer`](../transfer_sparse/Cut.lean#L46)|[466](ci-axioms.txt#L466)|

### Scope

|序号|声明|编译器行|
|---|---|---|
|463|[`Scope.bound`](../transfer_sparse/Scope.lean#L21)|[467](ci-axioms.txt#L467)|
|464|[`Scope.samples`](../transfer_sparse/Scope.lean#L30)|[468](ci-axioms.txt#L468)|

### Invoice

|序号|声明|编译器行|
|---|---|---|
|465|[`Invoice.within`](../transfer_sparse/Invoice.lean#L37)|[469](ci-axioms.txt#L469)|
|466|[`Invoice.counted`](../transfer_sparse/Invoice.lean#L45)|[470](ci-axioms.txt#L470)|
|467|[`Invoice.regret`](../transfer_sparse/Invoice.lean#L59)|[471](ci-axioms.txt#L471)|

### Attach

|序号|声明|编译器行|
|---|---|---|
|468|[`Attach.rejected`](../transfer_sparse/Attach.lean#L27)|[472](ci-axioms.txt#L472)|
|469|[`Attach.choice`](../transfer_sparse/Attach.lean#L39)|[473](ci-axioms.txt#L473)|

### Replay

|序号|声明|编译器行|
|---|---|---|
|470|[`Replay.noDefault`](../transfer_sparse/Replay.lean#L26)|[474](ci-axioms.txt#L474)|
|471|[`Replay.compare`](../transfer_sparse/Replay.lean#L39)|[475](ci-axioms.txt#L475)|

### Saving

|序号|声明|编译器行|
|---|---|---|
|472|[`Saving.strict`](../transfer_sparse/Saving.lean#L11)|[476](ci-axioms.txt#L476)|
|473|[`Saving.repetitions`](../transfer_sparse/Saving.lean#L25)|[477](ci-axioms.txt#L477)|
|474|[`Saving.envelope`](../transfer_sparse/Saving.lean#L34)|[478](ci-axioms.txt#L478)|

### Balance

|序号|声明|编译器行|
|---|---|---|
|475|[`Balance.total`](../transfer_sparse/Balance.lean#L40)|[479](ci-axioms.txt#L479)|
|476|[`Balance.strict`](../transfer_sparse/Balance.lean#L95)|[480](ci-axioms.txt#L480)|

### Closure16

|序号|声明|编译器行|
|---|---|---|
|477|[`Closure16.joint`](../transfer_sparse/Closure16.lean#L15)|[481](ci-axioms.txt#L481)|

## 上轮法律路径与修订

### Fitting

|序号|声明|编译器行|
|---|---|---|
|478|[`Fitting.identity`](../transfer_contract/Fitting.lean#L93)|[482](ci-axioms.txt#L482)|
|479|[`Fitting.gap`](../transfer_contract/Fitting.lean#L121)|[483](ci-axioms.txt#L483)|
|480|[`Fitting.optimal`](../transfer_contract/Fitting.lean#L142)|[484](ci-axioms.txt#L484)|
|481|[`Fitting.upper`](../transfer_contract/Fitting.lean#L151)|[485](ci-axioms.txt#L485)|
|482|[`Fitting.required`](../transfer_contract/Fitting.lean#L172)|[486](ci-axioms.txt#L486)|
|483|[`Fitting.certify`](../transfer_contract/Fitting.lean#L195)|[487](ci-axioms.txt#L487)|
|484|[`Fitting.observed`](../transfer_contract/Fitting.lean#L201)|[488](ci-axioms.txt#L488)|
|485|[`Fitting.patterns`](../transfer_contract/Fitting.lean#L222)|[489](ci-axioms.txt#L489)|
|486|[`Fitting.column`](../transfer_contract/Fitting.lean#L254)|[490](ci-axioms.txt#L490)|
|487|[`Fitting.six`](../transfer_contract/Fitting.lean#L273)|[491](ci-axioms.txt#L491)|
|488|[`Fitting.maskGap`](../transfer_contract/Fitting.lean#L309)|[492](ci-axioms.txt#L492)|
|489|[`Fitting.target`](../transfer_contract/Fitting.lean#L320)|[493](ci-axioms.txt#L493)|

### Journeys

|序号|声明|编译器行|
|---|---|---|
|490|[`Journeys.offered`](../transfer_contract/Journeys.lean#L24)|[494](ci-axioms.txt#L494)|
|491|[`Journeys.sound`](../transfer_contract/Journeys.lean#L34)|[495](ci-axioms.txt#L495)|
|492|[`Journeys.complete`](../transfer_contract/Journeys.lean#L63)|[496](ci-axioms.txt#L496)|
|493|[`Journeys.terminal`](../transfer_contract/Journeys.lean#L82)|[497](ci-axioms.txt#L497)|
|494|[`Journeys.includes`](../transfer_contract/Journeys.lean#L96)|[498](ci-axioms.txt#L498)|
|495|[`Journeys.count`](../transfer_contract/Journeys.lean#L115)|[499](ci-axioms.txt#L499)|

### Kernel17

|序号|声明|编译器行|
|---|---|---|
|496|[`Kernel17.streamed`](../transfer_contract/Kernel17.lean#L77)|[500](ci-axioms.txt#L500)|
|497|[`Kernel17.issued`](../transfer_contract/Kernel17.lean#L147)|[501](ci-axioms.txt#L501)|
|498|[`Kernel17.masked`](../transfer_contract/Kernel17.lean#L155)|[502](ci-axioms.txt#L502)|
|499|[`Kernel17.invalid`](../transfer_contract/Kernel17.lean#L165)|[503](ci-axioms.txt#L503)|
|500|[`Kernel17.numerator`](../transfer_contract/Kernel17.lean#L191)|[504](ci-axioms.txt#L504)|
|501|[`Kernel17.distortion`](../transfer_contract/Kernel17.lean#L218)|[505](ci-axioms.txt#L505)|
|502|[`Kernel17.independent`](../transfer_contract/Kernel17.lean#L232)|[506](ci-axioms.txt#L506)|
|503|[`Kernel17.verify`](../transfer_contract/Kernel17.lean#L284)|[507](ci-axioms.txt#L507)|
|504|[`Kernel17.point`](../transfer_contract/Kernel17.lean#L308)|[508](ci-axioms.txt#L508)|
|505|[`Kernel17.scaledDot`](../transfer_contract/Kernel17.lean#L318)|[509](ci-axioms.txt#L509)|
|506|[`Kernel17.reuse`](../transfer_contract/Kernel17.lean#L349)|[510](ci-axioms.txt#L510)|
|507|[`Kernel17.issuedTraffic`](../transfer_contract/Kernel17.lean#L355)|[511](ci-axioms.txt#L511)|

### Meaning

|序号|声明|编译器行|
|---|---|---|
|508|[`Meaning.injectiveOn`](../transfer_contract/Meaning.lean#L14)|[512](ci-axioms.txt#L512)|
|509|[`Meaning.visible`](../transfer_contract/Meaning.lean#L47)|[513](ci-axioms.txt#L513)|
|510|[`Meaning.origin`](../transfer_contract/Meaning.lean#L61)|[514](ci-axioms.txt#L514)|
|511|[`Meaning.cover`](../transfer_contract/Meaning.lean#L73)|[515](ci-axioms.txt#L515)|
|512|[`Meaning.once`](../transfer_contract/Meaning.lean#L88)|[516](ci-axioms.txt#L516)|
|513|[`Meaning.transfer`](../transfer_contract/Meaning.lean#L139)|[517](ci-axioms.txt#L517)|
|514|[`Meaning.center`](../transfer_contract/Meaning.lean#L197)|[518](ci-axioms.txt#L518)|
|515|[`Meaning.coarsening`](../transfer_contract/Meaning.lean#L210)|[519](ci-axioms.txt#L519)|
|516|[`Meaning.missing`](../transfer_contract/Meaning.lean#L234)|[520](ci-axioms.txt#L520)|
|517|[`Meaning.projectionGap`](../transfer_contract/Meaning.lean#L252)|[521](ci-axioms.txt#L521)|
|518|[`Meaning.restored`](../transfer_contract/Meaning.lean#L282)|[522](ci-axioms.txt#L522)|
|519|[`Meaning.sufficient`](../transfer_contract/Meaning.lean#L290)|[523](ci-axioms.txt#L523)|

### Repair

|序号|声明|编译器行|
|---|---|---|
|520|[`Repair.frame`](../transfer_contract/Repair.lean#L36)|[524](ci-axioms.txt#L524)|
|521|[`Repair.localOnly`](../transfer_contract/Repair.lean#L48)|[525](ci-axioms.txt#L525)|
|522|[`Repair.baseline`](../transfer_contract/Repair.lean#L68)|[526](ci-axioms.txt#L526)|
|523|[`Repair.rollback`](../transfer_contract/Repair.lean#L85)|[527](ci-axioms.txt#L527)|
|524|[`Repair.veto`](../transfer_contract/Repair.lean#L88)|[528](ci-axioms.txt#L528)|
|525|[`Repair.feasible`](../transfer_contract/Repair.lean#L91)|[529](ci-axioms.txt#L529)|

### Bandwidth

|序号|声明|编译器行|
|---|---|---|
|526|[`Bandwidth.bound`](../transfer_contract/Bandwidth.lean#L20)|[530](ci-axioms.txt#L530)|
|527|[`Bandwidth.lower`](../transfer_contract/Bandwidth.lean#L38)|[531](ci-axioms.txt#L531)|
|528|[`Bandwidth.floorFromRows`](../transfer_contract/Bandwidth.lean#L71)|[532](ci-axioms.txt#L532)|

### Regression

|序号|声明|编译器行|
|---|---|---|
|529|[`Regression.audit`](../transfer_contract/Regression.lean#L24)|[533](ci-axioms.txt#L533)|
|530|[`Regression.bill`](../transfer_contract/Regression.lean#L40)|[534](ci-axioms.txt#L534)|
|531|[`Regression.preserve`](../transfer_contract/Regression.lean#L73)|[535](ci-axioms.txt#L535)|

### Guard17

|序号|声明|编译器行|
|---|---|---|
|532|[`Guard17.denied`](../transfer_contract/Guard17.lean#L47)|[536](ci-axioms.txt#L536)|
|533|[`Guard17.accepted`](../transfer_contract/Guard17.lean#L50)|[537](ci-axioms.txt#L537)|
|534|[`Guard17.changedOnHoldout`](../transfer_contract/Guard17.lean#L69)|[538](ci-axioms.txt#L538)|

### Schema17

|序号|声明|编译器行|
|---|---|---|
|535|[`Schema17.present`](../transfer_contract/Schema17.lean#L25)|[539](ci-axioms.txt#L539)|
|536|[`Schema17.liftRows`](../transfer_contract/Schema17.lean#L69)|[540](ci-axioms.txt#L540)|

### Agreement

|序号|声明|编译器行|
|---|---|---|
|537|[`Agreement.joined`](../transfer_contract/Agreement.lean#L24)|[541](ci-axioms.txt#L541)|
|538|[`Agreement.along`](../transfer_contract/Agreement.lean#L50)|[542](ci-axioms.txt#L542)|

### Costs17

|序号|声明|编译器行|
|---|---|---|
|539|[`Costs17.scan`](../transfer_contract/Costs17.lean#L38)|[543](ci-axioms.txt#L543)|
|540|[`Costs17.nodes`](../transfer_contract/Costs17.lean#L63)|[544](ci-axioms.txt#L544)|
|541|[`Costs17.bound`](../transfer_contract/Costs17.lean#L70)|[545](ci-axioms.txt#L545)|
|542|[`Costs17.charge`](../transfer_contract/Costs17.lean#L114)|[546](ci-axioms.txt#L546)|
|543|[`Costs17.padded`](../transfer_contract/Costs17.lean#L152)|[547](ci-axioms.txt#L547)|
|544|[`Costs17.fund`](../transfer_contract/Costs17.lean#L176)|[548](ci-axioms.txt#L548)|
|545|[`Costs17.archiveStep`](../transfer_contract/Costs17.lean#L185)|[549](ci-axioms.txt#L549)|

### Swap17

|序号|声明|编译器行|
|---|---|---|
|546|[`Swap17.absent`](../transfer_contract/Swap17.lean#L12)|[550](ci-axioms.txt#L550)|
|547|[`Swap17.fixed`](../transfer_contract/Swap17.lean#L30)|[551](ci-axioms.txt#L551)|
|548|[`Swap17.order`](../transfer_contract/Swap17.lean#L40)|[552](ci-axioms.txt#L552)|
|549|[`Swap17.same`](../transfer_contract/Swap17.lean#L91)|[553](ci-axioms.txt#L553)|

### Issue17

|序号|声明|编译器行|
|---|---|---|
|550|[`Issue17.triangular`](../transfer_contract/Issue17.lean#L12)|[554](ci-axioms.txt#L554)|
|551|[`Issue17.dotBill`](../transfer_contract/Issue17.lean#L27)|[555](ci-axioms.txt#L555)|
|552|[`Issue17.scan`](../transfer_contract/Issue17.lean#L43)|[556](ci-axioms.txt#L556)|
|553|[`Issue17.prefixBill`](../transfer_contract/Issue17.lean#L80)|[557](ci-axioms.txt#L557)|
|554|[`Issue17.scans`](../transfer_contract/Issue17.lean#L102)|[558](ci-axioms.txt#L558)|
|555|[`Issue17.laneBound`](../transfer_contract/Issue17.lean#L118)|[559](ci-axioms.txt#L559)|
|556|[`Issue17.readiness`](../transfer_contract/Issue17.lean#L134)|[560](ci-axioms.txt#L560)|
|557|[`Issue17.metered`](../transfer_contract/Issue17.lean#L147)|[561](ci-axioms.txt#L561)|
|558|[`Issue17.built`](../transfer_contract/Issue17.lean#L184)|[562](ci-axioms.txt#L562)|
|559|[`Issue17.tableWork`](../transfer_contract/Issue17.lean#L203)|[563](ci-axioms.txt#L563)|
|560|[`Issue17.buildBound`](../transfer_contract/Issue17.lean#L215)|[564](ci-axioms.txt#L564)|
|561|[`Issue17.reversal`](../transfer_contract/Issue17.lean#L230)|[565](ci-axioms.txt#L565)|
|562|[`Issue17.bothOrders`](../transfer_contract/Issue17.lean#L245)|[566](ci-axioms.txt#L566)|
|563|[`Issue17.wideValidator`](../transfer_contract/Issue17.lean#L255)|[567](ci-axioms.txt#L567)|
|564|[`Issue17.certificate`](../transfer_contract/Issue17.lean#L274)|[568](ci-axioms.txt#L568)|

### Signed

|序号|声明|编译器行|
|---|---|---|
|565|[`Signed.certify`](../transfer_contract/Signed.lean#L29)|[569](ci-axioms.txt#L569)|

### Charge17

|序号|声明|编译器行|
|---|---|---|
|566|[`Charge17.calibrate`](../transfer_contract/Charge17.lean#L38)|[570](ci-axioms.txt#L570)|
|567|[`Charge17.pay`](../transfer_contract/Charge17.lean#L70)|[571](ci-axioms.txt#L571)|

### Recheck17

|序号|声明|编译器行|
|---|---|---|
|568|[`Recheck17.reversal`](../transfer_contract/Recheck17.lean#L7)|[572](ci-axioms.txt#L572)|
|569|[`Recheck17.revalidate`](../transfer_contract/Recheck17.lean#L59)|[573](ci-axioms.txt#L573)|

### Closure17

|序号|声明|编译器行|
|---|---|---|
|570|[`Closure17.joint`](../transfer_contract/Closure17.lean#L9)|[574](ci-axioms.txt#L574)|

## 本轮增量

### Compare18

|序号|声明|编译器行|
|---|---|---|
|571|[`Compare18.lifecycle`](Compare18.lean#L92)|[575](ci-axioms.txt#L575)|
|572|[`Compare18.scaled`](Compare18.lean#L106)|[576](ci-axioms.txt#L576)|
|573|[`Compare18.allowed`](Compare18.lean#L121)|[577](ci-axioms.txt#L577)|
|574|[`Compare18.corners`](Compare18.lean#L167)|[578](ci-axioms.txt#L578)|
|575|[`Compare18.bracket`](Compare18.lean#L209)|[579](ci-axioms.txt#L579)|
|576|[`Compare18.threshold`](Compare18.lean#L236)|[580](ci-axioms.txt#L580)|
|577|[`Compare18.inspected`](Compare18.lean#L250)|[581](ci-axioms.txt#L581)|
|578|[`Compare18.breakeven`](Compare18.lean#L260)|[582](ci-axioms.txt#L582)|
|579|[`Compare18.notTwoCeilings`](Compare18.lean#L265)|[583](ci-axioms.txt#L583)|

### Cell18

|序号|声明|编译器行|
|---|---|---|
|580|[`Cell18.hinge`](Cell18.lean#L17)|[584](ci-axioms.txt#L584)|
|581|[`Cell18.changeBound`](Cell18.lean#L55)|[585](ci-axioms.txt#L585)|
|582|[`Cell18.magnitude`](Cell18.lean#L92)|[586](ci-axioms.txt#L586)|
|583|[`Cell18.inside`](Cell18.lean#L104)|[587](ci-axioms.txt#L587)|
|584|[`Cell18.propagateOne`](Cell18.lean#L140)|[588](ci-axioms.txt#L588)|

### Graph18

|序号|声明|编译器行|
|---|---|---|
|585|[`Graph18.extend`](Graph18.lean#L46)|[589](ci-axioms.txt#L589)|
|586|[`Graph18.refineGraph`](Graph18.lean#L58)|[590](ci-axioms.txt#L590)|

### Cover18

|序号|声明|编译器行|
|---|---|---|
|587|[`Cover18.tileBound`](Cover18.lean#L38)|[591](ci-axioms.txt#L591)|
|588|[`Cover18.derive`](Cover18.lean#L69)|[592](ci-axioms.txt#L592)|

### Heads18

|序号|声明|编译器行|
|---|---|---|
|589|[`Heads18.allHeads`](Heads18.lean#L41)|[593](ci-axioms.txt#L593)|
|590|[`Heads18.transfer`](Heads18.lean#L83)|[594](ci-axioms.txt#L594)|

### Choice18

|序号|声明|编译器行|
|---|---|---|
|591|[`Choice18.agrees`](Choice18.lean#L33)|[595](ci-axioms.txt#L595)|
|592|[`Choice18.pair`](Choice18.lean#L66)|[596](ci-axioms.txt#L596)|

### Meter18

|序号|声明|编译器行|
|---|---|---|
|593|[`Meter18.terms`](Meter18.lean#L29)|[597](ci-axioms.txt#L597)|
|594|[`Meter18.visits`](Meter18.lean#L111)|[598](ci-axioms.txt#L598)|
|595|[`Meter18.recorded`](Meter18.lean#L157)|[599](ci-axioms.txt#L599)|
|596|[`Meter18.paired`](Meter18.lean#L176)|[600](ci-axioms.txt#L600)|

### Synth18

|序号|声明|编译器行|
|---|---|---|
|597|[`Synth18.count`](Synth18.lean#L25)|[601](ci-axioms.txt#L601)|
|598|[`Synth18.budget`](Synth18.lean#L31)|[602](ci-axioms.txt#L602)|
|599|[`Synth18.grid`](Synth18.lean#L108)|[603](ci-axioms.txt#L603)|
|600|[`Synth18.segment`](Synth18.lean#L115)|[604](ci-axioms.txt#L604)|
|601|[`Synth18.synthesis`](Synth18.lean#L134)|[605](ci-axioms.txt#L605)|

### Slice18

|序号|声明|编译器行|
|---|---|---|
|602|[`Slice18.olderMem`](Slice18.lean#L13)|[606](ci-axioms.txt#L606)|
|603|[`Slice18.kept`](Slice18.lean#L68)|[607](ci-axioms.txt#L607)|
|604|[`Slice18.omitted`](Slice18.lean#L77)|[608](ci-axioms.txt#L608)|
|605|[`Slice18.relocate`](Slice18.lean#L86)|[609](ci-axioms.txt#L609)|
|606|[`Slice18.sliceCorrect`](Slice18.lean#L125)|[610](ci-axioms.txt#L610)|
|607|[`Slice18.ledger`](Slice18.lean#L141)|[611](ci-axioms.txt#L611)|
|608|[`Slice18.slots`](Slice18.lean#L154)|[612](ci-axioms.txt#L612)|
|609|[`Slice18.strictSaving`](Slice18.lean#L164)|[613](ci-axioms.txt#L613)|

### Extract18

|序号|声明|编译器行|
|---|---|---|
|610|[`Extract18.projection`](Extract18.lean#L49)|[614](ci-axioms.txt#L614)|
|611|[`Extract18.synthesis`](Extract18.lean#L58)|[615](ci-axioms.txt#L615)|
|612|[`Extract18.capacity`](Extract18.lean#L73)|[616](ci-axioms.txt#L616)|

### Routes18

|序号|声明|编译器行|
|---|---|---|
|613|[`Routes18.locked`](Routes18.lean#L29)|[617](ci-axioms.txt#L617)|
|614|[`Routes18.replay`](Routes18.lean#L64)|[618](ci-axioms.txt#L618)|

### Rescue18

|序号|声明|编译器行|
|---|---|---|
|615|[`Rescue18.checked`](Rescue18.lean#L31)|[619](ci-axioms.txt#L619)|
|616|[`Rescue18.terminalGoal`](Rescue18.lean#L37)|[620](ci-axioms.txt#L620)|
|617|[`Rescue18.authority`](Rescue18.lean#L66)|[621](ci-axioms.txt#L621)|
|618|[`Rescue18.premature`](Rescue18.lean#L91)|[622](ci-axioms.txt#L622)|

### Zero18

|序号|声明|编译器行|
|---|---|---|
|619|[`Zero18.advance`](Zero18.lean#L33)|[623](ci-axioms.txt#L623)|
|620|[`Zero18.zeroProduct`](Zero18.lean#L43)|[624](ci-axioms.txt#L624)|
|621|[`Zero18.foldStep`](Zero18.lean#L51)|[625](ci-axioms.txt#L625)|
|622|[`Zero18.forward`](Zero18.lean#L69)|[626](ci-axioms.txt#L626)|
|623|[`Zero18.preserve`](Zero18.lean#L87)|[627](ci-axioms.txt#L627)|
|624|[`Zero18.size`](Zero18.lean#L91)|[628](ci-axioms.txt#L628)|

### Pack18

|序号|声明|编译器行|
|---|---|---|
|625|[`Pack18.lengthBound`](Pack18.lean#L32)|[629](ci-axioms.txt#L629)|
|626|[`Pack18.preserve`](Pack18.lean#L44)|[630](ci-axioms.txt#L630)|
|627|[`Pack18.accept`](Pack18.lean#L78)|[631](ci-axioms.txt#L631)|

### Prune18

|序号|声明|编译器行|
|---|---|---|
|628|[`Prune18.erase`](Prune18.lean#L17)|[632](ci-axioms.txt#L632)|
|629|[`Prune18.pay`](Prune18.lean#L22)|[633](ci-axioms.txt#L633)|
|630|[`Prune18.valid`](Prune18.lean#L38)|[634](ci-axioms.txt#L634)|
|631|[`Prune18.same`](Prune18.lean#L44)|[635](ci-axioms.txt#L635)|

### Protected18

|序号|声明|编译器行|
|---|---|---|
|632|[`Protected18.snapshot`](Protected18.lean#L19)|[636](ci-axioms.txt#L636)|

### Delivery18

|序号|声明|编译器行|
|---|---|---|
|633|[`Delivery18.alternative`](Delivery18.lean#L50)|[637](ci-axioms.txt#L637)|
|634|[`Delivery18.carry`](Delivery18.lean#L80)|[638](ci-axioms.txt#L638)|

### Closure18

|序号|声明|编译器行|
|---|---|---|
|635|[`Closure18.framed`](Closure18.lean#L11)|[639](ci-axioms.txt#L639)|
|636|[`Closure18.whole`](Closure18.lean#L24)|[640](ci-axioms.txt#L640)|
|637|[`Closure18.joint`](Closure18.lean#L29)|[641](ci-axioms.txt#L641)|
