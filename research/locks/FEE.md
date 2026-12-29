# M 金额参数与试算回归

仅对 R 已见 146 篇归档原文做 146 个条件试算，不计作新案。题名检索后，按业务缺口找裁判结果，从完整栏目提取人民币金额。唯一正金额可以重复。拒绝多金额、外币、范围及不明确表达。承认词法识别不完备，不认定执行标的。仅在假设该数是唯一标的时用 Juscite 的 calculatePure('court_fee.execution', {amount_yuan}) 计算，输出原文、条件、标的及费用的未签发核对单。人工规定金额域、工具签名、字段绑定、参数安全检查及复核。B4 函数 amounts 做词法识别，权重负责选择动作与栏目。判定与实际费用计算隔离。分段等价式仅在独立审查端用于逐分核算。未解决真实交费适用性。

沿用 18 步预算，compiled、input、stationary、chars、order、shift 及断开计算器全部保留。原始运行目录 /workspace/b5-lab/post/M。每份首次停止、错稿与通过分别记录，不按提取成功的子集重设分母。执行 bash run_group.sh M /workspace/b5-lab/post。

回归第二轮在 /workspace/b5-lab/repairs 执行。复用冻结的全部 146 份与独立验收。fee_fix 允许仅在数字与元或万元之间去空白后原位回查，并限制范围判据的上下文。join_only 和 local_only 各保留一种修复。分行金额必须保留原始字串。
