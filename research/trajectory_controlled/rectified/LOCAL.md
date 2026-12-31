# 验证记录与候选 CI 入口

[第一批证据](../LOCAL.md) · [本轮逐项输出](local-axioms.txt) · [本轮原始增量日志](local-check.log) · [文件摘要](SHA256SUMS)

## 本地核验范围

* 固定上游 `6b65b246f66e02f036231c45619f72ea50b37b11`。原 13 件保留。新增源文件对应提交 `5f1b6f6` 和 `422fa9df23e097a0bf8c40d47d1517a670ecb139`。
* 同一官方 Lean 4.30.0 二进制，在第一批已编译核验的依赖上运行 [check-delta.sh](check-delta.sh)。只复制基线编译产物、旧清单和旧审计输入，增量模块全部从本轮源码新编译。另逐文件对比编译输入与提交原件。没有将本地编译称为远端 CI。
* 第一批 1120 项输出 SHA256 为 `6d5fdd2299bc20c2b615e61edb16843e751e1ad9c741ee083bafcd85b35368e3`。新输出逐字节保留此前缀。全 1211 项输出 SHA256 为 `55f7fc8fe4fc31ff79ed9638060fae5922fba5f66c1f93fec843c6b6a11850c1`。
* 新增项数按编译顺序为 FailureA 17、InduceA 21、DynamicA 15、LearnedA 8、ResourceA 21、ClosureA 9。公开名称唯一，逐名与源码顺序相符。依赖仅限 propext、Quot.sound、Classical.choice。声明数用于核对遗漏。
* 额外的 `leanchecker --fresh -v ClosureA` 已从空内核环境重放联合模块和传递依赖，退出码为 0。公开声明清单还显式导入旧审计中的其他模块。两种检查范围不同。重放不验证法律规范、硬件成本或证据来源。

## 从冻结源码复跑

从仓库根运行下列命令。使用上游已经约定的 LEAN_BIN、LCA 和可写临时构建目录。编译器和原八条 Lean 源码固定哈希见第一批记录。

```bash
(cd research/trajectory_controlled && sha256sum -c SHA256SUMS)
(cd research/trajectory_controlled/rectified && sha256sum -c SHA256SUMS)
bash research/trajectory_controlled/rectified/check.sh
```

完整入口先调用旧验证器，检查旧清单和重放成功标记，解析构建目录，再调用增量脚本。若单独用增量入口，必须给定已通过旧检查且没有新增模块编译产物的干净目录。脚本拒绝重复使用已有的增量编译结果。

## 已报备、未启动的 CI 方案

[协调板提案](https://github.com/laubeing-droid/legal-capability-distillation/issues/1#issuecomment-8245601368) 已说明现有触发器不包含 A 线。仅重跑旧 unified 验证不会处理本目录。候选入口为上述 check.sh。协调方可在隔离核验环境检出固定提交执行。若批准专用远端工作流，应限 A 候选分支、只读仓库权限、固定 checkout 与上游同版本校验过的依赖，并保留整份输出。当前未修改任何工作流。
