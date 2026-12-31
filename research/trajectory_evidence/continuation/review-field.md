# 独立反审　字段许可的实际边界

核读 `FieldGate` 与 `PolicyDiary`。在同一冻结目录、同一许可和给定初态下，`decode` 逐帧检查整份事实写入与变更类型。`certified` 给出按标签回读且每帧推进，`completeLog` 构造 `Bound`，`applied` 得到最终事实等式，`sealedRun` 将其接入入选路径。`everyPrefix` 对任意前缀保留许可集外的事实，时钟拒绝的帧也保持该性质。

用六组匿名检验分别攻击接口。全部为合成输入和形式定义内计算。

1. 把旧反例的键 25 也列入可写集。正常编码得到 `[informed]`，提交帧追加 `(25,88)` 或夹带外部修订单均得到空集。额外字段受整帧形状检查，不能靠扩大可写集蒙混。
2. 目的键 9 一旦进入观察授权集，即使该键当前离线，回答和提交都被拒。仅列为可写、缺少在线条件、非二值、删除、未知动作、撤销目的键写权也分别被拒。真实类型到自然数键的无冲突编码仍须在入口保证。
3. 下界 7、上界 8 时，按 7、8 提交通过。早一拍、晚一拍或同拍均拒。时间 6 的单帧解码可以成功，运行时下界由日记推进检查，单独调用解码器不够。
4. 两份目录同步改变命令和路径。动作编号、观察及完整帧相同，两份目录分别放行，恢复的标签不同。提交单元只存编号，目录版本与来源须一同冻结。跨目录重释超出同一读者下的无碰撞命题。
5. 目的键不在观察授权中，仍可被另外的监视规则读取。同一真路径在时间 8 或 10 提交都可放行，规则值由 0 变 69。截止 9 在前者仍待办、后者已触发。若需隔离命令与其他规则，须另核键空间和依赖。仅凭事实写集保护无法推出相同告警或判定，时戳也须独立可信。
6. 单独构造 `Bound` 可以配上错误命令内容，过早的帧也能满足其上界。对任意前缀，未授权字段保持不变。但实际目的键未写，按标签直接应用却会写入。故不能把 `Bound` 当成完整回读的逆命题，也不能略去 `applied` 的全帧推进前提。

覆盖范围止于给定世界表、源码定义的单元写入和数学状态。实际权限来源、业务正确性、外部工具效果、真实计时及完整成本仍须另外核验。

## 复验

已编译模块的搜索路径下，提取唯一代码块正文，保留末行换行。Lean 4.30.0，`lean -j2 --stdin` 退出码 0，无诊断。

- `FieldGate.lean` SHA-256　`f7cd46c2077d7b23bae57ac2f1826a06d865d5a7c241529be06158614156ef10`
- `PolicyDiary.lean` SHA-256　`091fb9a42f7a66027347d148743c10a20239aad6647ef1ced0fcd4d52fac9584`
- 匿名代码块 SHA-256　`92b52e7fa2cd293fa9ea0ab1a9812f04ce04f6a8d946e556e908f8ce373ec450`

```lean
import FieldGate
open Watch19 SeriesWatch PolicyDiary ObserveValue FieldGate

example :
    let d : Domain := ⟨[0],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => some ⟨8,42,.test 0 (some 1)
      (.leaf ⟨1,[]⟩) (.leaf ⟨0,[]⟩)⟩,fun _ => none,7⟩
    let a : Permit := ⟨9,[0,9,25],8⟩
    let e : Encoder := ⟨fun b => ⟨7,[(0,some (if b.2 then 1 else 0))],by simp,.stay⟩,
      fun i _ => ⟨8,[(9,some i)],by simp,.stay⟩⟩
    let extra : Encoder := {e with submit := fun i _ =>
      ⟨8,[(9,some i),(25,some 88)],by simp,.stay⟩}
    let changed : Encoder := {e with submit := fun i cmd =>
      {e.submit i cmd with change := .externalSheet 17}}
    let test := fun g => release d s exampleCase g (decode exampleCase a) 1
    test e = [informed] ∧ test extra = [] ∧ test changed = [] ∧
    decode exampleCase a (extra.submit 1 (exampleCase.command 1)) = none := by
  decide +kernel

example :
    let a : Permit := ⟨9,[0,9,25],8⟩
    let f := fun k v => (⟨8,[(k,v)],by simp,.stay⟩ : Input)
    let c := exampleCase
    let alias := {c with terms := {c.terms with grant := [0,9]}}
    let down := {c with terms := {c.terms with up := []}}
    decode c a (f 0 (some 1)) = some (.answer (0,true)) ∧
    decode c a (f 9 (some 1)) = some (.request 1 (c.command 1)) ∧
    decode alias a (f 9 (some 1)) = none ∧ decode alias a (f 0 (some 1)) = none ∧
    decode down a (f 0 (some 1)) = none ∧ decode c a (f 25 (some 1)) = none ∧
    decode c a (f 0 (some 2)) = none ∧ decode c a (f 0 none) = none ∧
    decode c a (f 9 (some 3)) = none ∧
    decode c {a with writable := [0]} (f 9 (some 1)) = none := by
  decide +kernel

example :
    let d : Domain := ⟨[0],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => none,fun _ => none,7⟩
    let a : Permit := ⟨9,[0,9],8⟩
    let e := fun t u => (⟨fun b => ⟨t,[(0,some (if b.2 then 1 else 0))],by simp,.stay⟩,
      fun i _ => ⟨u,[(9,some i)],by simp,.stay⟩⟩ : Encoder)
    let dec := decode exampleCase a
    let test := fun t u => checked d s exampleCase (e t u) dec
      (LawfulTree.run (fun _ => true) informed)
    test 7 8 = true ∧ test 7 9 = false ∧ test 6 8 = false ∧ test 7 7 = false ∧
    dec ((e 6 8).response (0,true)) = some (.answer (0,true)) ∧
    dec ((e 7 9).submit 1 (exampleCase.command 1)) = none := by
  decide +kernel

example :
    let d : Domain := ⟨[0],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => none,fun _ => none,7⟩
    let a : Permit := ⟨9,[0,9],8⟩
    let e : Encoder := ⟨fun b => ⟨7,[(0,some (if b.2 then 1 else 0))],by simp,.stay⟩,
      fun i _ => ⟨8,[(9,some i)],by simp,.stay⟩⟩
    let c := exampleCase
    let alt := {c with
      command := fun i => ([i+4],[])
      route := fun i w => {c.route i w with path := [i+4]}}
    let r := LawfulTree.run (fun _ => true) informed
    release d s c e (decode c a) 1 = [informed] ∧
    release d s alt e (decode alt a) 1 = [informed] ∧
    entries c e r = entries alt e r ∧ labels c r ≠ labels alt r := by
  refine ⟨by decide +kernel,by decide +kernel,rfl,by decide +kernel⟩

example :
    let d : Domain := ⟨[0],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => some ⟨8,42,.test 9 (some 1)
      (.leaf ⟨69,[9]⟩) (.leaf ⟨0,[]⟩)⟩,fun _ => none,7⟩
    let a : Permit := ⟨9,[0,9],10⟩
    let e := fun u => (⟨fun b => ⟨7,[(0,some (if b.2 then 1 else 0))],by simp,.stay⟩,
      fun i _ => ⟨u,[(9,some i)],by simp,.stay⟩⟩ : Encoder)
    let r := LawfulTree.run (fun _ => true) informed
    let q := fun u => drive (incremental d) (openAt d s) (entries exampleCase (e u) r)
    let pass := fun u => release d s exampleCase (e u) (decode exampleCase a) 1
    pass 8 = [informed] ∧ pass 10 = [informed] ∧
    (openAt d s).values 0 = some (8,⟨0,[]⟩) ∧
    (q 8).2.values 0 = some (8,⟨69,[9]⟩) ∧
    (q 10).2.values 0 = some (8,⟨69,[]⟩) ∧
    (emitted (q 8).1).map Bell.due = [] ∧ (emitted (q 10).1).map Bell.due = [9] := by
  decide +kernel

example :
    let d : Domain := ⟨[0],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => none,fun _ => none,7⟩
    let a : Permit := ⟨9,[0,9],8⟩
    let fs : List Input := [⟨6,[(9,some 1)],by simp,.stay⟩]
    let wrong := [Label.request 1 ([77],[])]
    let t := fun n => (drive (incremental d) (openAt d s) (fs.take n)).2.base.facts
    Bound a fs wrong ∧ fs.mapM (decode exampleCase a) ≠ some wrong ∧
    t 1 9 = none ∧ applyCells a s.facts wrong 9 = some 1 ∧
    ∀ n, unchanged a s.facts (t n) := by
  intro d s a fs wrong t
  have b : Bound a fs wrong := .cons rfl rfl (by decide +kernel) (by decide +kernel) .nil
  exact ⟨b,by decide +kernel,rfl,rfl,everyPrefix d a (openAt d s) fs wrong b⟩
```
