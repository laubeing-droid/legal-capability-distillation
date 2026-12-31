# 本地核验记录

本地编译使用研究仓既有验证流程固定的官方 Lean 4.30.0，提交 d024af099ca4bf2c86f649261ebf59565dc8c622。编译器发布包 SHA256 为 `4dad74141c2c119ca1aa626656be83b8e14238afba97271fd7bf1eb3f081b319`。使用校验后临时解包的独立编译器，未安装新工具链。原八条证明取自已在场的 [DistillationBound.lean](https://github.com/laubeing-droid/legal-cn-anonymizer/blob/d00f7a3f72add414946a770724993a7ca4ad2f58/research/math-verify/lean/AnonMathVerify/DistillationBound.lean)，SHA256 为 `8f07121a7e27a7dc7c9bae610859750225aa374c578fc7e076b5a2deb81f88a1`。

| 核验对象 | 读回 |
|---|---|
| A 线源码提交 | `1328ea80855be22b8e269b78083d88ba8866fba6` |
| d356bbe 的本地输出 | 1064 项，SHA256 `42368ffce991e841387fe938ee9bac0fd804379f0c40bae93f8a6c9480ad3305` |
| [本地全量声明输出](local-axioms.txt) | 1120 项，SHA256 `6d5fdd2299bc20c2b615e61edb16843e751e1ad9c741ee083bafcd85b35368e3`，以旧输出原文开头 |
| [本地增量检查输出](local-check.log) | 五个模块无警告，新增 7 + 17 + 12 + 10 + 10 项。依赖集合限 propext、Quot.sound、Classical.choice |
| 远端验证 | 仅共享基线有既有运行记录。本线等待总协调审核，未发起远端 CI。 |

## 复核方式

保持 `LEAN_BIN` 指向同版本独立编译器，`LCA` 指向上述已有源码根目录。从仓库根执行以下只读源码验证。编译产物保留在新建的临时构建目录。

```bash
bash research/trajectory_controlled/check.sh
(cd research/trajectory_controlled && sha256sum -c SHA256SUMS)
```

本轮分两步运行。先跑原 transfer_unified/check.sh，再在该构建的干净基线输出上跑 check-added.sh。第一次合并审计只导入 WitnessA，未进入其依赖链的旧声明无法解析，例如 Reach.count。已改为保留旧 Audit 的全部 import 和旧清单，再导入 WitnessA、追加五个模块的公开定理；校验原输出前缀、唯一名称、顺序及逐条依赖。首轮静态过滤还拦下了一处英文注释中的禁用词，已改写注释，过滤条件未放宽。局部排错时用过冻结原文片段，最终验证只认全量基线产物。

`leanchecker --fresh -v WitnessA` 已在空环境重放该模块及其传递依赖，退出码 0。它与显式全量声明审计范围各异，也不是独立第三方证明器。声明数仅用于核对漏项。
