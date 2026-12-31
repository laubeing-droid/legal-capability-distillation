# 交叉反审　身份、可观察见证与候选适用

实读本轮 `Identity18`、`Witness18`、`Admission18` 的源代码，对照旧 `Privacy16`、`Frontier17`、`Route9` 的引用范围。下列四个合成检验通过本地 Lean 4.30 标准输入复核，未另计入公开声明。短摘要依次为 `9669feb7763d`、`6b142ceabd49`、`490a922aea42`。均为既有声明之外的适用风险，没有推翻其限定条件下的推论。

## Identity18

`count` 的输入必须已经是规范化实体标识。若原本同一实体被拆成 1、2、3 三个别名，则四行 [1,2,3,1] 且观察恒定时计数为 3。先按正确实体归一后只有 1。用已知的记录编号代替尚未知的实体关系，会绕开未解析行应暂停的要求。相反，编号跨来源碰撞也可能把两人错并成一人。`unique` 按末次出现保留，追加重复记录可使支撑从 [1,2] 变成 [2,1]，长度不变。不能依赖列表首项身份稳定，也不能由支撑计数推出对输出次序或实体编号本身的保密性。

## Witness18

1. `lawful` 检查请求键范围和端口返回成功。端口仍接收整个世界。只准询问键 0，两个世界在 0 完全相同，在 1 取值相反，规则恰好要区分 1。忠实读取键 0 时 `admits` 拒绝，暗中返回键 1 时却可通过。这表明实际取值点的合法性及回答语义须独立核实。仅检查调用参数无法证明受保护输入没有被读取。对“直读键”的简单契约，至少要另验每个成功回应与授权键真值相符，并确保失败、时序等旁路也遵守授权。
2. `replayable` 证明存在逐世界的可核验向量。例中支撑 0 只适用于第一个世界，支撑 1 适用于两者。无探针时 `choose` 统一选 1，旧 `evidence` 则按每一世界的首个可行项返回 [0,1]。两个向量都符合业务支撑要求，只有 [1,1] 能在这份空观察上按该策略取得。实际回放若要求对应同一条执行证据，需保留原始观察及各次选择，不能将离线枚举向量当作控制器实际发出的编号。

## Admission18

`screen` 按版本等级选出候选之后才查事实。两条均为 [2,7) 生效、第 6 日发布、截止日 6 可见、第 3 日核对适用。低位事实已满足，高位事实不满足，结果暂停。即使低位独立可通过，也不会自动回落。若原始清单恰好漏收高位，低位反而会放行，所以签入名单、版本完备性与事实适用须另验。第 7 日低位也失效。若法律要求先按事实分族、再取最高位，不能直接沿用这个先选后验的算子。提议状态的隔离只约束指定事件接口，不涵盖另一渠道直接替换正式快照。

## 复核输入

在已有三个本轮模块及依赖的构建路径上执行 `lean -j2 --stdin`。

```lean
import Identity18
import Witness18
import Admission18

open Identity18 in
example :
    let v := fun _ : Nat => true
    count [some 1,some 2,some 3,some 1] v 1 = some 3 ∧
    count [some 1,some 1,some 1,some 1] v 1 = some 1 ∧
    support [1,2,1] v 1 = [2,1] ∧ support [1,2] v 1 = [1,2] := by
  decide +kernel

open Witness18 in
example :
    let t : Task := ⟨fun _ => [],fun i => [(1,i == 1)],1,[0,1],
      [fun _ => false,fun k => k == 1]⟩
    let clean : Probe := ⟨[0],[0],fun w k => some (w k)⟩
    let leak : Probe := ⟨[0],[0],fun w _ => some (w 1)⟩
    admits t clean = false ∧ admits t leak = true ∧
    observe leak (fun k => k == 1) = some [true] := by
  decide +kernel

open Witness18 Frontier17 in
example :
    let t : Task := ⟨fun _ => [],fun i => if i = 0 then [(1,false)] else [],1,[0,1],
      [fun _ => false,fun k => k == 1]⟩
    admits t silent = true ∧ choose t silent [] = some 1 ∧
    evidence t.g t.p t.depth t.ids t.worlds = some [0,1] ∧
    verify t.g t.p t.depth t.ids t.worlds [1,1] = true := by
  decide +kernel

open Admission18 Route9 in
example :
    let low : Clause := ⟨⟨1,1,1,1,6,2,7,1⟩,[1],[]⟩
    let high : Clause := ⟨⟨2,1,1,1,6,2,7,2⟩,[2],[]⟩
    let s : Snapshot := ⟨⟨1,1,6,[(1,1),(1,2)],[low.version,high.version]⟩,
      3,[low,high],fun k => some (k == 1)⟩
    screen s = some high.version ∧ gate s low = true ∧ advance s = none ∧
    advance {s with clauses := [low]} = some low ∧
    advance {s with day := 7,clauses := [low]} = none := by
  decide +kernel
```
