# 分叉与时钟的独立反审

这三个匿名例直接调用 `SeriesWatch` 的入口。它们限定了多拍全量对照、队列守恒和时钟推进的解释范围。

1. 同槽、同版、同日的两次报警可以分别来自不同活动叶。第一拍发出原叶的日期 3，第二拍激活休眠叶后又发出日期 3。两次具有相同三元组，不能按三元组去重。两步结果仍能与整表重建对齐。第二步有事实变化，不能调用 `quietExact` 推出报警始终只出现一次。
2. 时间合格、登记表租户错误。这一拍正常推进，旧规则保留，旧闹钟仍响。若判据只看 `advanced`，就会把拒绝发布误判为发布成功。输入中另有一个域外事实写入，通用 `intake` 会接收它。欲限制写入范围须指定约束，见 [FieldGate 的独立核对](review-field.md)。
3. 恢复时已有逾期未发项。给一个早于水位的时点，规则不会补发、不会自动丢弃逾期项。只对水位以下分区会误判其已发。`quietExact` 要求初始队列没有早于水位的项。仅有索引、缓存和队列三者相符不足以导出这个要求。

```lean
import SeriesWatch

open SeriesWatch Watch19

example :
    let d : Domain := ⟨[4],by decide,1,1,.quiet,fun _ => none,fun _ => none⟩
    let t := Tree.test 5 none (.leaf ⟨0,[3]⟩) (.leaf ⟨1,[3]⟩)
    let s : Source := ⟨fun _ => some ⟨6,5,t⟩,fun _ => none,0⟩
    let a : Input := ⟨3,[],by decide,.stay⟩
    let b : Input := ⟨4,[(5,some 2)],by decide,.stay⟩
    let x := drive (incremental d) (openAt d s) [a,b]
    let y := drive (fullStep d) s [a,b]
    (emitted x.1).map (fun e => (e.slot,e.due)) = [(4,3),(4,3)] ∧
      emitted x.1 = emitted y.1 ∧ x.2.queue = [] := by
  decide +kernel

example :
    let r : Rule := ⟨1,9,.leaf ⟨3,[7]⟩⟩
    let bad : Sheet := ⟨2,7,[⟨0,some r,none⟩]⟩
    let d : Domain := ⟨[0],by decide,1,1,.quiet,fun _ => none,fun _ => some bad⟩
    let s : Source := ⟨fun _ => some r,fun _ => none,0⟩
    let f : Input := ⟨7,[(25,some 88)],by decide,.externalSheet 6⟩
    let z := incremental d (openAt d s) f
    allowed d s 7 bad = false ∧ z.2.advanced = true ∧
      z.2.fired.map Bell.due = [7] ∧ z.1.base.facts 25 = some 88 ∧
      (z.1.base.rules 0).isSome = true := by
  decide +kernel

example :
    let d : Domain := ⟨[0],by decide,1,1,.quiet,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => some ⟨7,6,.leaf ⟨1,[2]⟩⟩,fun _ => none,8⟩
    let f : Input := ⟨6,[],by decide,.stay⟩
    let x := drive (incremental d) (openAt d s) [f]
    (emitted x.1).isEmpty ∧ x.2.base.floor = 8 ∧ x.2.queue.map Bell.due = [2] := by
  decide +kernel
```
