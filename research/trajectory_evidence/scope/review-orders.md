# 目录冻结与回放的独立反审

实读 FrozenOrders.lean（SHA256 a60d7811725b77db1275fd1154bce186a0c7d3bde7f8b7bbeb5c79b281e807aa）与 FieldGate.lean（SHA256 f7cd46c2077d7b23bae57ac2f1826a06d865d5a7c241529be06158614156ef10）。以下三例只用公开数据构件。各自检验了冻结锚点、可观测等价和执行生效三种不同条件。

1. **用新目录自证旧目录。** 保持版本号，改掉编号 1 的命令，只回放没有受影响的编号 2。逐帧结果相同，固定原清单的 replay 仍拒绝，连空日志都不能绕过。若把候选自己生成的清单当作校准锚点，编号 1 即可被重解释。replayed 的 left 要求原侧确实匹配同一份清单。版本号作为标识不能证明来源，现场必须另行固定原清单及其可信来源。
2. **把解码无冲突误当成目录相同。** 排列并重复编号和可写键，按成员判断的解码器没有冲突，但清单结构比较分别拒绝两处变动。反向改变登记范围之外的命令和费率，冻结可通过，目标键上编号 99 仍遭拒。complete 的充分性依赖本版 decode 只有单项 stay 写入、二值答复、有限编号和单一上截止时刻。它比较两侧各自截止点，利用接受区间向较早时刻封闭，不能据此认证含多个时窗、撤销态、执行水位的读取者。count 只算探针数量，实际还要构造列表、查询成员与比较标签。
3. **把回放成功当成命令执行成功。** 两串都能读出相同答复和请求。答复时刻为 10，紧接着仍在 10 请求，第二帧未推进且键 9 没写入。移至 11 后才写入。两条链的业务入口 release 分别返回空和单项。FieldGate.applied 已要求每帧推进，sealedRun 另需 release 成员条件。samePath 的同一编码器、同一世界、同一安全计划也不应删去。未发现上述定理在原前提内遭击穿。

在依赖模块已编译、搜索路径就绪的环境运行下列命令，参数为本文路径。Lean 4.30.0 重放三个匿名例，退出码 0，无诊断。

    sed -n '/^```lean$/,/^```$/{/^```/d;p;}' "$1" | lean -j2 --stdin

```lean
import FrozenOrders

open FrozenOrders SeriesWatch FieldGate PolicyDiary ObserveValue

example :
    let c := exampleCase
    let v : Stamp := ⟨6,3,2,1⟩
    let a : Permit := ⟨9,[0,9],12⟩
    let m := freeze v c a
    let b := {c with command := fun i =>
      if i = 1 then ([77],[]) else c.command i}
    let f := probe 10 (9,1)
    let t := probe 11 (9,2)
    decode c a t = decode b a t ∧
    replay m v b a [t] = none ∧
    replay m v b a [] = none ∧
    replay (freeze v b a) v b a [f] = some [.request 1 ([77],[])] ∧
    replay m v c a [f] = some [.request 1 (c.command 1)] ∧
    (conflict c a b a).map Input.facts = some [(9,some 1)] := by
  decide +kernel

example :
    let c := exampleCase
    let v : Stamp := ⟨6,3,2,1⟩
    let a : Permit := ⟨9,[0,9],12⟩
    let m := freeze v c a
    let b := {c with terms := {c.terms with ids := [2,1,0,1]}}
    let g := {a with writable := [9,0,9]}
    let terms := {c.terms with fee := fun k => if k = 99 then 501 else c.terms.fee k}
    let x := {c with terms, command := fun i => if i = 99 then ([77],[]) else c.command i}
    (conflict c a b g).isSome = false ∧
    pinned m v b a = false ∧ pinned m v c g = false ∧
    pinned m v x a = true ∧
    (x.command 99).1 ≠ (c.command 99).1 ∧ x.terms.fee 99 ≠ c.terms.fee 99 ∧
    decode x a (probe 8 (9,99)) = none := by
  decide +kernel

example :
    let c := exampleCase
    let v : Stamp := ⟨6,3,2,1⟩
    let a : Permit := ⟨9,[0,9],12⟩
    let m := freeze v c a
    let d : Domain := ⟨[0],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => none,fun _ => none,0⟩
    let fs := [probe 10 (0,1),probe 10 (9,1)]
    let gs := [probe 10 (0,1),probe 11 (9,1)]
    let ls : List Label := [.answer (0,true),.request 1 (c.command 1)]
    let runLog := drive (incremental d) (openAt d s)
    let encodeAt := fun t : Nat =>
      (⟨fun z => probe 10 (z.1,if z.2 then 1 else 0),
        fun i _ => probe t (9,i)⟩ : Encoder)
    release d s c (encodeAt 10) (decode c a) 1 = [] ∧
    release d s c (encodeAt 11) (decode c a) 1 = [informed] ∧
    replay m v c a fs = some ls ∧ replay m v c a gs = some ls ∧
    (runLog fs).1.map Note.advanced = [true,false] ∧
    (runLog gs).1.map Note.advanced = [true,true] ∧
    (runLog fs).2.base.facts 9 = none ∧
    (runLog gs).2.base.facts 9 = some 1 ∧
    applyCells a s.facts ls 9 = some 1 := by
  decide +kernel
```
