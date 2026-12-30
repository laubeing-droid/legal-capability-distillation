# 容量下限研究与复验

**[阅读研究稿](REPORT.md)**　[原件索引](sources.json)　[数学验算回执](verification.txt)　[Lean 源码](Capacity.lean)　[内核检查状态](lean_status.txt)

限定 09:49 业主裁决。输入为 2f75acb 冻结的旧材料，LCA 和数学仓只读。保留原八条、旧失败和待签标注。不运行或替换模型。研究稿的数值分别约束逐词表示、无旁路的共享仿射头、路径稳定性，不能据此确定生产权重大小。

## 离线复算

在私仓根目录运行。Python 3.12 标准库，不需模型权重、推理库或联网。每次只读原归档。旧教师和学生开发信号分别取 direct 单段帧。大小与 Brier 只读原 manifest 和摘要，没有重评盲验。

```sh
sha256sum --quiet -c research/capacity/SHA256SUMS
python3 -B research/capacity/verify.py
```

若两处授权原件均已在本机，再运行下列命令。第二个路径可为普通检出或裸库，必须预先具有索引中指定的提交和文件对象。回执采用这一模式。脚本不执行上游代码。

```sh
set -eo pipefail
python3 -B research/capacity/verify.py /workspace/ner-lab/lca /workspace/capacity-notes/reference.git |
  cmp - research/capacity/verification.txt
```

- [cut_check.py](cut_check.py) 对封存的 FP32 数值做精确有理计算，给出分离集和分组、七点超平面证书以及规模残差。几何结果用整数或分数字符串存储，另报显示小数。选择贪心见证只决定证书强弱，不假设贪心最优。
- [independent.py](independent.py) 从原始位模式独立解码。逐对检查分离关系，用盒子中点验证每个分组，按 Leibniz 行列式、余子式和 64 个对偶符号复核超平面结论。见 [independent.json](independent.json)。
- [path_check.py](path_check.py) 两个算法验最优与次优，再按差异位置数求鲁棒半径，复核原赢家、同分边界、原单实词反例。见 [path_result.json](path_result.json)。
- [verify.py](verify.py) 对比三组输出字节，核源文件、单次平均失真位数与 Fano 数值。对数和旧 Brier 为近似显示，几何及路径界以有理数为准。该脚本不证明一般定理。

## 形式化范围

[Capacity.lean](Capacity.lean) 只导入 LCA 原 DistillationBound。旧文件路径、SHA、工具链及构建日志指纹在 sources.json。数学仓用 4.36，仅作原命题对照。LCA 用 4.30。当前云机无 Lean 编译器。静态审阅对照了 T4 函数签名和整数标度，收紧 Fin.val 推断及绝对值展开，不能替代编译。

若本机**已具备**原版 Lean 4.30.0，可用下列命令核验。以独立临时目录生成中间文件，不调用 Lake、工具链下载器或安装命令。找不到本地编译器返回 2。

```sh
export LCA=/workspace/ner-lab/lca
# LEAN_BIN 可指向已有的实际 lean 二进制，不能指向管理器。
bash research/capacity/check_lean.sh
```

| 声明 | 证明目标 | 未覆盖部分 |
|---|---|---|
| Cut、separates | 同一可见旁路、不同允许半径的分离 | 具体任务的目标与度量是否足够 |
| finiteCount、packing、bitFloor | 有限注入计数，给定二次幂夹逼推出位下界 | 不从位数推模型大小 |
| stableWinner | 已给竞争路径漂移预算时的充分界 | 预算的可达性与必要性见研究稿和算术核验 |
| chain | 任意层数的整数误差递推 | 各层真实放大系数和跨架构对应 |
| pairedRegret | 二元动作共同变化抵消后的上界 | 实际收益取值和多类动作的适用性 |
| imperfectMix | 第二来源有误差、混合后有残差时的加权界 | 旧样本不满足同点混合的证据缺口 |

本地正式内核检查与独立数值复核是两种不同证据。研究稿的其余命题以纸面推导及给出的有限见证为限。
