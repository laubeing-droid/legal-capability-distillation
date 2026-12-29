# T 组为 R 引条的事后诊断

原 146 份引条输入及全部验收条件保持，仅做已揭盲的干预。原 compiled 16 份、input 2 份、字符 0 份。取真实 not_found 后只剩 verify 和 hold 的菜单，「引用未找到」对应重试和人工的跨层分数为 126816 和 103850，输入层为 6286 和 32130。提出可证伪预测，仅交换这两个值所在的两格，两组的通过数随之互换。swap_to_input 在 compiled 上换成 input 的两格。swap_to_cross 反向。不得改验收或引用投影逻辑。

无权重 chars_progress 仅在最高分相同时，把暂交人工放在同分可读操作之后。chars_tiebreak 只用跨层分数打破字符的并列。对这两组，单射仍用字符，干预只影响逐步 select。legal 和 base 使用原包法律版和底座的末层分数。运行 bash run_group.sh T /workspace/b5-lab/post。运行期新增两组末层矩阵，旧四组逐格不变。T 不用于选择新材料或宣称新案通用性。
