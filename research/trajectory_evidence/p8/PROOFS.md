# 新增声明定位

顺序取自各批实际累计输出。每行链接对应源码声明。依赖见 [核心](ci/p8core.txt)、[状态](ci/p8state.txt)、[业务](ci/p8rules.txt) 三份增量。

## Mat8Calc

|序号|命题|
|---:|---|
|2435|[Mat8Calc.absPlus](../../trajectory_verification/p8core/Mat8Calc.lean#L26)|
|2436|[Mat8Calc.absTimes](../../trajectory_verification/p8core/Mat8Calc.lean#L30)|
|2437|[Mat8Calc.product](../../trajectory_verification/p8core/Mat8Calc.lean#L75)|
|2438|[Mat8Calc.move](../../trajectory_verification/p8core/Mat8Calc.lean#L90)|
|2439|[Mat8Calc.perturb](../../trajectory_verification/p8core/Mat8Calc.lean#L95)|
|2440|[Mat8Calc.action](../../trajectory_verification/p8core/Mat8Calc.lean#L111)|
|2441|[Mat8Calc.splitDefect](../../trajectory_verification/p8core/Mat8Calc.lean#L117)|

## Mat8Chain

|序号|命题|
|---:|---|
|2442|[Mat8Chain.one](../../trajectory_verification/p8core/Mat8Chain.lean#L49)|
|2443|[Mat8Chain.propagate](../../trajectory_verification/p8core/Mat8Chain.lean#L98)|
|2444|[Mat8Chain.stable](../../trajectory_verification/p8core/Mat8Chain.lean#L111)|
|2445|[Mat8Chain.residualNeeded](../../trajectory_verification/p8core/Mat8Chain.lean#L134)|
|2446|[Mat8Chain.boundary](../../trajectory_verification/p8core/Mat8Chain.lean#L143)|

## Mat8Gauge

|序号|命题|
|---:|---|
|2447|[Mat8Gauge.counted](../../trajectory_verification/p8core/Mat8Gauge.lean#L24)|
|2448|[Mat8Gauge.sparse](../../trajectory_verification/p8core/Mat8Gauge.lean#L72)|
|2449|[Mat8Gauge.inverse](../../trajectory_verification/p8core/Mat8Gauge.lean#L104)|
|2450|[Mat8Gauge.invariant](../../trajectory_verification/p8core/Mat8Gauge.lean#L128)|
|2451|[Mat8Gauge.transported](../../trajectory_verification/p8core/Mat8Gauge.lean#L140)|
|2452|[Mat8Gauge.composed](../../trajectory_verification/p8core/Mat8Gauge.lean#L146)|
|2453|[Mat8Gauge.support](../../trajectory_verification/p8core/Mat8Gauge.lean#L155)|
|2454|[Mat8Gauge.dynamic](../../trajectory_verification/p8core/Mat8Gauge.lean#L169)|
|2455|[Mat8Gauge.localMap](../../trajectory_verification/p8core/Mat8Gauge.lean#L182)|
|2456|[Mat8Gauge.rotation](../../trajectory_verification/p8core/Mat8Gauge.lean#L206)|
|2457|[Mat8Gauge.imbalance](../../trajectory_verification/p8core/Mat8Gauge.lean#L217)|

## Mat8Patch

|序号|命题|
|---:|---|
|2458|[Mat8Patch.displacement](../../trajectory_verification/p8core/Mat8Patch.lean#L15)|
|2459|[Mat8Patch.physical](../../trajectory_verification/p8core/Mat8Patch.lean#L31)|
|2460|[Mat8Patch.sameChart](../../trajectory_verification/p8core/Mat8Patch.lean#L48)|
|2461|[Mat8Patch.rigidity](../../trajectory_verification/p8core/Mat8Patch.lean#L65)|
|2462|[Mat8Patch.anchored](../../trajectory_verification/p8core/Mat8Patch.lean#L80)|
|2463|[Mat8Patch.disconnected](../../trajectory_verification/p8core/Mat8Patch.lean#L97)|
|2464|[Mat8Patch.missingAnchor](../../trajectory_verification/p8core/Mat8Patch.lean#L121)|

## Sub8

|序号|命题|
|---:|---|
|2465|[Sub8.zeroRead](../../trajectory_verification/p8core/Sub8.lean#L28)|
|2466|[Sub8.compose](../../trajectory_verification/p8core/Sub8.lean#L58)|
|2467|[Sub8.axes](../../trajectory_verification/p8core/Sub8.lean#L72)|
|2468|[Sub8.cancellation](../../trajectory_verification/p8core/Sub8.lean#L79)|
|2469|[Sub8.gray](../../trajectory_verification/p8core/Sub8.lean#L97)|

## Fold8

|序号|命题|
|---:|---|
|2470|[Fold8.hinge](../../trajectory_verification/p8core/Fold8.lean#L11)|
|2471|[Fold8.pieces](../../trajectory_verification/p8core/Fold8.lean#L24)|
|2472|[Fold8.lookup](../../trajectory_verification/p8core/Fold8.lean#L60)|
|2473|[Fold8.bend](../../trajectory_verification/p8core/Fold8.lean#L78)|

## Deposit8

|序号|命题|
|---:|---|
|2474|[Deposit8.compress](../../trajectory_verification/p8core/Deposit8.lean#L22)|
|2475|[Deposit8.readout](../../trajectory_verification/p8core/Deposit8.lean#L37)|
|2476|[Deposit8.business](../../trajectory_verification/p8core/Deposit8.lean#L47)|
|2477|[Deposit8.wrongPort](../../trajectory_verification/p8core/Deposit8.lean#L65)|
|2478|[Deposit8.priced](../../trajectory_verification/p8core/Deposit8.lean#L72)|

## Budget8

|序号|命题|
|---:|---|
|2479|[Budget8.sequential](../../trajectory_verification/p8core/Budget8.lean#L23)|
|2480|[Budget8.conditional](../../trajectory_verification/p8core/Budget8.lean#L31)|
|2481|[Budget8.residual](../../trajectory_verification/p8core/Budget8.lean#L42)|
|2482|[Budget8.extraTerms](../../trajectory_verification/p8core/Budget8.lean#L46)|
|2483|[Budget8.cutoff](../../trajectory_verification/p8core/Budget8.lean#L55)|
|2484|[Budget8.cap](../../trajectory_verification/p8core/Budget8.lean#L60)|
|2485|[Budget8.sufficient](../../trajectory_verification/p8core/Budget8.lean#L66)|
|2486|[Budget8.exampleSlack](../../trajectory_verification/p8core/Budget8.lean#L84)|
|2487|[Budget8.overlap](../../trajectory_verification/p8core/Budget8.lean#L90)|

## P8Messages

|序号|命题|
|---:|---|
|2488|[P8Messages.transport](../../trajectory_verification/p8state/P8Messages.lean#L43)|
|2489|[P8Messages.synchronous](../../trajectory_verification/p8state/P8Messages.lean#L110)|
|2490|[P8Messages.bellman](../../trajectory_verification/p8state/P8Messages.lean#L188)|
|2491|[P8Messages.unbounded](../../trajectory_verification/p8state/P8Messages.lean#L198)|
|2492|[P8Messages.separate](../../trajectory_verification/p8state/P8Messages.lean#L228)|
|2493|[P8Messages.protectedGate](../../trajectory_verification/p8state/P8Messages.lean#L242)|
|2494|[P8Messages.horizon](../../trajectory_verification/p8state/P8Messages.lean#L251)|
|2495|[P8Messages.allBlockers](../../trajectory_verification/p8state/P8Messages.lean#L282)|
|2496|[P8Messages.releaseIff](../../trajectory_verification/p8state/P8Messages.lean#L298)|
|2497|[P8Messages.expensiveAttack](../../trajectory_verification/p8state/P8Messages.lean#L306)|
|2498|[P8Messages.neurons](../../trajectory_verification/p8state/P8Messages.lean#L336)|
|2499|[P8Messages.network](../../trajectory_verification/p8state/P8Messages.lean#L349)|

## P8Machine

|序号|命题|
|---:|---|
|2500|[P8Machine.right](../../trajectory_verification/p8state/P8Machine.lean#L19)|
|2501|[P8Machine.trace](../../trajectory_verification/p8state/P8Machine.lean#L41)|
|2502|[P8Machine.quotient](../../trajectory_verification/p8state/P8Machine.lean#L52)|
|2503|[P8Machine.checked](../../trajectory_verification/p8state/P8Machine.lean#L75)|
|2504|[P8Machine.memory](../../trajectory_verification/p8state/P8Machine.lean#L89)|
|2505|[P8Machine.timer](../../trajectory_verification/p8state/P8Machine.lean#L129)|
|2506|[P8Machine.canonical](../../trajectory_verification/p8state/P8Machine.lean#L159)|
|2507|[P8Machine.exhaustive](../../trajectory_verification/p8state/P8Machine.lean#L196)|
|2508|[P8Machine.lateSignal](../../trajectory_verification/p8state/P8Machine.lean#L224)|
|2509|[P8Machine.table](../../trajectory_verification/p8state/P8Machine.lean#L255)|
|2510|[P8Machine.independent](../../trajectory_verification/p8state/P8Machine.lean#L268)|
|2511|[P8Machine.hiddenBit](../../trajectory_verification/p8state/P8Machine.lean#L283)|

## P8Timing

|序号|命题|
|---:|---|
|2512|[P8Timing.critical](../../trajectory_verification/p8state/P8Timing.lean#L52)|
|2513|[P8Timing.ceiling](../../trajectory_verification/p8state/P8Timing.lean#L87)|
|2514|[P8Timing.uniform](../../trajectory_verification/p8state/P8Timing.lean#L98)|
|2515|[P8Timing.branches](../../trajectory_verification/p8state/P8Timing.lean#L123)|
|2516|[P8Timing.reorder](../../trajectory_verification/p8state/P8Timing.lean#L170)|
|2517|[P8Timing.linked](../../trajectory_verification/p8state/P8Timing.lean#L197)|
|2518|[P8Timing.exceptionNow](../../trajectory_verification/p8state/P8Timing.lean#L218)|
|2519|[P8Timing.staleKey](../../trajectory_verification/p8state/P8Timing.lean#L230)|

## ChainPages

|序号|命题|
|---:|---|
|2520|[ChainPages.exactScan](../../trajectory_verification/p8rules/ChainPages.lean#L39)|
|2521|[ChainPages.negative](../../trajectory_verification/p8rules/ChainPages.lean#L72)|
|2522|[ChainPages.size](../../trajectory_verification/p8rules/ChainPages.lean#L94)|
|2523|[ChainPages.noTruncation](../../trajectory_verification/p8rules/ChainPages.lean#L100)|
|2524|[ChainPages.tailChecks](../../trajectory_verification/p8rules/ChainPages.lean#L111)|

## BranchRules

|序号|命题|
|---:|---|
|2525|[BranchRules.backward](../../trajectory_verification/p8rules/BranchRules.lean#L52)|
|2526|[BranchRules.conjunction](../../trajectory_verification/p8rules/BranchRules.lean#L85)|
|2527|[BranchRules.forward](../../trajectory_verification/p8rules/BranchRules.lean#L116)|
|2528|[BranchRules.inclusion](../../trajectory_verification/p8rules/BranchRules.lean#L136)|
|2529|[BranchRules.exactCheck](../../trajectory_verification/p8rules/BranchRules.lean#L149)|
|2530|[BranchRules.allBranches](../../trajectory_verification/p8rules/BranchRules.lean#L160)|
|2531|[BranchRules.verified](../../trajectory_verification/p8rules/BranchRules.lean#L175)|
|2532|[BranchRules.omitted](../../trajectory_verification/p8rules/BranchRules.lean#L198)|
|2533|[BranchRules.redundant](../../trajectory_verification/p8rules/BranchRules.lean#L207)|
|2534|[BranchRules.bothRequired](../../trajectory_verification/p8rules/BranchRules.lean#L220)|
|2535|[BranchRules.inputRatio](../../trajectory_verification/p8rules/BranchRules.lean#L231)|

## DecisionImage

|序号|命题|
|---:|---|
|2536|[DecisionImage.image](../../trajectory_verification/p8rules/DecisionImage.lean#L12)|
|2537|[DecisionImage.complete](../../trajectory_verification/p8rules/DecisionImage.lean#L21)|
|2538|[DecisionImage.singleton](../../trajectory_verification/p8rules/DecisionImage.lean#L29)|
|2539|[DecisionImage.safe](../../trajectory_verification/p8rules/DecisionImage.lean#L40)|
|2540|[DecisionImage.sharp](../../trajectory_verification/p8rules/DecisionImage.lean#L56)|
|2541|[DecisionImage.disagree](../../trajectory_verification/p8rules/DecisionImage.lean#L70)|
|2542|[DecisionImage.funnel](../../trajectory_verification/p8rules/DecisionImage.lean#L89)|
|2543|[DecisionImage.anchors](../../trajectory_verification/p8rules/DecisionImage.lean#L110)|

## ToolChoice

|序号|命题|
|---:|---|
|2544|[ToolChoice.threshold](../../trajectory_verification/p8rules/ToolChoice.lean#L18)|
|2545|[ToolChoice.badDenominator](../../trajectory_verification/p8rules/ToolChoice.lean#L30)|
|2546|[ToolChoice.enabled](../../trajectory_verification/p8rules/ToolChoice.lean#L110)|
|2547|[ToolChoice.selected](../../trajectory_verification/p8rules/ToolChoice.lean#L117)|
|2548|[ToolChoice.forbidden](../../trajectory_verification/p8rules/ToolChoice.lean#L145)|
|2549|[ToolChoice.goal](../../trajectory_verification/p8rules/ToolChoice.lean#L173)|
|2550|[ToolChoice.badPointer](../../trajectory_verification/p8rules/ToolChoice.lean#L194)|
|2551|[ToolChoice.progress](../../trajectory_verification/p8rules/ToolChoice.lean#L203)|
