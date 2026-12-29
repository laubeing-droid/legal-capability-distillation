# I 组冻结条件与日期回归整改

取数前锁定 periods.py、period.sha256 与本提交的程序。仅在已固定的第三方镜像中按题名主题、2021 至 2026 年的文件日期选择，14 个标签各一件，题名已见，全部 14 个 blob 在 GIT_NO_LAZY_FETCH=1 下均未缓存。来源和许可沿用 SOURCE.md，仅私有研究，不把 14 个标签视作互不相干的办案家族。除本页变更外，沿用 PROTOCOL.md 的隔离、成本、停止、18 步和独立复验标准。全文取回后全部计入，无补选。首轮分母 14，不能通过排除漏项提高。

任务是按给定题名检索材料，在唯一 INFO END 之前核对分行的公布与施行日期原文，用实际回执计算自然日差、公布满一周年的公历日期，制作并回读未签发 DOCX。无确认的日期、多版本、角色有歧义、施行早于公布一律不签发。独立验收重取来源、重算日期并核对原件、两项计算、文书及回执。日期取自正文头部，文件路径、文件名中的日期均不能充当参数。无适用、诉讼期间或时效认定。

人工定义题名命中条件、表头取值、角色和类型、排除失败的检索方法、任务组合、周年单位与一年的偏移。评分选择检索方式、失败后候选、计算器和起止参数指派。主条件 compiled 经 daysBetween 计算，alternative 经 calculatePure 的 date.difference，后者是预先指定的独立路线。两者均用 Juris Calculus calendar_shift。保留 input、stationary、chars、order、shift 与不尝试换检索方式的 fixed。未解决开放目标分解。先执行 python3 -B periods.py /workspace/b5-sources 冻结元数据，再加 --read 拉取内容。运行 bash run_group.sh I /workspace/b5-lab/post。

R 已揭盲，当轮回归单列。保留第一轮日期错误与停机记录，使用相同验收器，不改业务分母。revised 在可完整定位的分隔日期内部去空白并重读，编号空缺才启用 B4 已有的可逆括号回读。without_date_fix 和 without_number_fix 分别移除一项。全部是人工机制。
