# ClockCells 独立反审

核对 ClockCells.lean 的源码摘要为 595ebed7ac6df4c9cd34d91a66b6cf06e7ffefde6d62dbaa366d9c142c3baad3。对读 SeriesWatch 的 fullStep、synchronise 和 FieldGate 的 decode。下面两例使用公开构件，均为模型内的合成反例。

* 逐拍同写入、同初态、只执行 stay，判据先查两边是否同为过期或同为有效。有效时在写入后的活动分支检查期限，命中边界是左开右闭的跨越区间。partition 的逆向可由成员推出是否到期，因为 Bell 自带到期值，相同事件的所有副本一起进出。充分方向用同一过滤谓词保留重数。consume 用实际走到的叶更新残余树，未选分支不消费。sequence 递推确实更新两侧门槛。既有假设内，未发现判据与事件等价的反例。
* 第一例令同一个命令分别于时刻 4 和 49 写入，两个副本均在 4 到期，另一项在 50。报告一致，但延误 45 个单位且右侧已经越过 FieldGate 的许可终点。故 fits 不能替代逐侧授权、帧时间相等或响应时限验证。调整 49 和 50 可使间隔任意大。即使两串自然数时刻都真实，这个问题仍存在。
* 第二例让两侧都过期。若不分情况就强制检查活动期限，会错误拒绝。这里活动期限确实落在跨越区间，但两侧均未推进，过期帧不会消费到期项。
* routes 比较的前提指定了两边路径上的同一串写入，没有推出不同外界时钟一定取得相同回执或选择同一路径。真实时钟来源、统一时区与计量单位、外部拒绝及送达延迟均须另核。firstFailure 给出的失败位置相对指定右侧水位，接入实际执行需要初始水位一致。

```lean
import ClockCells
import FieldGate

open ClockCells SeriesWatch Watch19

example :
    let d : Domain := ⟨[0],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => some ⟨7,8,.leaf ⟨2,[4,4,50]⟩⟩,fun _ => none,0⟩
    let b : Beat := ⟨4,49,[(9,some 1)],by simp⟩
    let a : FieldGate.Permit := ⟨9,[9],4⟩
    let c := ObserveValue.exampleCase
    let u := (fullStep d s b.a).2
    let v := (fullStep d s b.b).2
    fits d s s.floor [b] = true ∧
    u.fired.map Bell.due = [4,4] ∧ v.fired = u.fired ∧
    u.pending.map Bell.due = [50] ∧ v.pending = u.pending ∧
    v.frame.time - u.frame.time = 45 ∧
    FieldGate.decode c a b.a = some (.request 1 (c.command 1)) ∧
    FieldGate.decode c a b.b = none := by
  decide +kernel

example :
    let d : Domain := ⟨[0],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => some ⟨1,8,.leaf ⟨2,[3]⟩⟩,fun _ => none,8⟩
    let b : Beat := ⟨2,5,[(0,some 1)],by simp⟩
    cells b.left b.right (active d s b) = false ∧
    fits d s s.floor [b] = true ∧
    (fullStep d s b.a).2.advanced = false ∧
    (fullStep d s b.b).2.advanced = false ∧
    (fullStep d s b.a).2.pending.map Bell.due = [3] ∧
    (fullStep d s b.b).2.pending.map Bell.due = [3] := by
  decide +kernel
```

将以上单一代码块通过 Lean 4.30 的 --stdin 输入，在现有模块搜索路径下核验，两例均通过。
