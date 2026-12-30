# 法律能力提取 · B5

内部研究分支。首阶段仍在实验。先看 [交付和对照结果](research/B5.md)、[持续总账](research/LEDGER.md) 与 [来源和许可](SOURCE.md)。运行依赖业主的 B1–B4 私有迁移包。没有将私有模块、第三方原文、权重或原始业务回执提交 Git。

**研究资料 · 2026-12-30**　[YOLOS-tiny 单页视觉对照](research/transfer_equivalence/vision-instance-20261230/README.md) · [已核报告公开节本](research/transfer_equivalence/vision-instance-20261230/REPORT.md) · [原验收数据](research/transfer_equivalence/vision-instance-20261230/check/result.json) · [资源回执](research/transfer_equivalence/vision-instance-20261230/execution.jsonl)。该页定位通过，减耗失败。

## 在已经准备好的本机运行

从仓库根目录执行。用未占用的仓外路径，单件输入按冻结目录的主题或题名填写。必须用 Python 普通模式，不加 -O。只读本地材料，无需在线模型、API 密钥或运行 GPU。每次生成全新执行副本和独立核验目录。

```sh
umask 077
python3 -B review.py P /workspace/b5-case-01 --title 执行异议之诉
```

有通过结果时，打开 /workspace/b5-case-01/review/joint-0.docx。其他文件夹包含过程产物，可能有未通过的稿件。单件未通过退出码为 3，review 目录必须为空。批处理允许部分未通过，必须查看独立验收 JSON。命令行只支持本次目录和下列业务。执行端入口为 b5/field.py 的 work。自定义根目录可传 --archive 和 --inputs。

|组|题名参数|复验主条件|
|---|---|---|
|P|取「最高人民法院关于审理」与「案件」之间的简称|compiled，日期和引条同时通过|
|G、H、I|转录目录全题名|compiled，引条、案例摘录或日期|
|M|归档案例全题名|fee_fix，单金额假设试算|
|R|归档案例全题名，另加 --kind date 或 --kind cite|revised，日期或引条|

## 新环境恢复

Linux x86-64，Python 3.12.14，Node 24.22.3，Git 2.56.1。运行库中使用 PyMuPDF 1.26.6、python-docx 1.2.0、lxml 6.1.1、PyYAML 6.0.3。只复核仓内摘要和测试接收器不需取数。原件支持直接 ZIP，或用 join_b4.py 仅拼接业主提供的两份分包。输入、解包、研究输出全部存放到仓外私有目录。以下假设以 /workspace 为基础，项目位于 /workspace/legal-capability-distillation。已存在合并包则跳过 join_b4.py。已通过本次归档核验的目录可复用，无需重做历史试验。

```sh
set -eu
umask 077
python3 -B -m unittest discover -s tests -v
python3 -B join_b4.py /workspace/in/B4-part-1.zip /workspace/in/B4-part-2.zip /workspace/in/original.zip
python3 -B intake.py /workspace/in/original.zip /workspace/b4-original
(
  cd /workspace/b4-original
  sha256sum --quiet -c SHA256SUMS
  python3 -B verify.py
  python3 -B handoff/fork_b4.py ../b4-work
  cat handoff/NEXT.md
)
```

仅第一次获取补充研究材料需要访问 SOURCE.md 所列镜像。使用已授权的私有缓存可全程离线，M 与 R 无需镜像。目录元数据与正文文件固定到 Git 对象，取数脚本不执行上游代码。无需重下 B1–B4 的实验。

```sh
src=/workspace/b5-sources
python3 -B obtain.py "$src" --work /workspace/b4-work
python3 -B periods.py "$src"
python3 -B combined.py "$src"
sha256sum --quiet -c research/locks/catalog.sha256
sha256sum --quiet -c research/locks/period.sha256
sha256sum --quiet -c research/locks/joined.sha256
python3 -B obtain.py "$src" --read G
python3 -B obtain.py "$src" --read H
python3 -B periods.py "$src" --read
python3 -B combined.py "$src" --read
```

下面六组为最终复验。bundle.py 将每个目标、结论、产物和 DOCX 摘要与仓内留档逐项比较，检测不一致就终止。执行时长和路径会改变整条轨迹及压缩包摘要。核对不同机器上的结果请比较单份产物和裁决。解压后打开 index.html，SHA256SUMS 供逐文件核对。

```sh
set -eu
umask 077
base=/workspace/my-b5
for group in P H G I M R
do
  python3 -B review.py "$group" "$base/recheck/$group" --all
done
python3 -B bundle.py "$base/recheck" "$base/private"
```

## 复算消融和反例

各组承诺快照和摘要位置如下。须恢复原有目录树，命令均在相应提交的仓库根目录执行。先在仓外创建空的 frozen、post、repairs 目录，命令只创建其下尚不存在的组目录。只对比文章、产品和裁决，不把时间及路径不同当作算法变化。

|冻结提交|执行命令，BASE 为 /workspace/b5-lab|对应目录|
|---|---|---|
|fccee41|分别对 G、H、R 运行 bash run_group.sh 组名 BASE/frozen|receipts/04|
|b331c08|bash run_group.sh I BASE/post 与 bash experiment.sh R BASE/post revised without_date_fix without_number_fix|receipts/05|
|6bbb5a7|bash run_group.sh M BASE/post|receipts/06/M|
|b3e6230|bash experiment.sh M BASE/repairs fee_fix join_only local_only|receipts/06/repaired|
|2c0c219|bash run_group.sh P BASE/post|receipts/06/P|
|092bda5|bash run_group.sh T BASE/post|receipts/07/T|
|844feed|用 review.py 和 bundle.py 复验，另在新生成的 G/work 目录执行仓库根的 probes.py 和 ranges.py|receipts/07、08|

初版范围干预使用 4d33162 的 ranges.py 和 frozen/G/work。研究端摘要以 python3 -B report.py 组路径 新输出路径 导出，较大 JSONL 使用 gzip -n -9。受控重验只验证依赖失效，未正常完结的稿件不释放。evidence.py 仅适用于与仓内封存摘要一致的原始轨迹，不用于新跑数据。原始包、摘录、决策记录和用户私有交付压缩包均不得外发、公开或自行转为训练集。
