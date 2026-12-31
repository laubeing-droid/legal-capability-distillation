# A 线冻结证明的第一轮远端重建

[运行原页](https://github.com/laubeing-droid/legal-capability-distillation/actions/runs/52913064877/job/163814911040) · [原始编译输出段](lean.log) · [作业字段](job.json) · [输入与核验入口](../../trajectory_verification/frozen-a.sh) · [审查边界](../../trajectory_controlled/rectified/REVIEW.md)

运行提交为 1ee846f555f64d5abde2a41d7376f2b7922041e0。十个输入目录与 98dc8b1bcb7a0a931f2d1ae8391f93e3d4a064f5 的树对象一致。A 候选分支独立工作流只读，六步成功，失败零步。Lean 4.30.0 重建基础 1064 项、A 第一批新增 56 项、A 整改新增 91 项。两次独立空环境重放分别以 WitnessA 和 ClosureA 为根。全部声明逐名审计与两个根的传递依赖范围不同。没有将注解复印的声明重复计数。本次没有包含 G 新稿。

从 GitHub 作业日志端点读取 231005 字节，SHA256 为 661fe52b5bf0ffc4e00abff337df03adfa6bf59ae7e0f284185a396521000ffd。保留原始行 215–2535 及 2540 的字节和时间戳，省略检出凭据处理、运行器环境、临时目录和清理记录。job.json 只摘录作业和步骤的验收字段。按下列方式可使用完整日志复核公开节选。

~~~bash
gh api repos/laubeing-droid/legal-capability-distillation/actions/jobs/163814911040/logs > original.log
sha256sum original.log
sed -n '215,2535p;2540p' original.log | cmp - lean.log
sha256sum -c SHA256SUMS
~~~

三个输出摘要以及标准公理依赖已从原始日志和冻结输出逐段比对。完整的 1211 项清单位于 [local-axioms.txt](../../trajectory_controlled/rectified/local-axioms.txt)。原计算与合成反例的范围见[同版说明](../../trajectory_controlled/rectified/README.md)。此项验收没有测试任何真实案件、服务或机器节省。
