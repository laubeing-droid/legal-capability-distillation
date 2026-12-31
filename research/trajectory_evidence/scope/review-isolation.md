# 独立反审　命令写入与监视读集

核读 `CellIsolation`、原 `FieldGate` 与 `SeriesWatch` 的边界。动态检查要放在这一拍实际生效的写入之后、消费到期事项之前。若写入被时钟拒绝，就检查不变的旧源。`dependency` 固定时钟和域内规则，在所有仅改变一个目标键的环境上比较完整读取证据。`residue` 保持消费后的规则与证据，`continueFrom` 才能逐拍接续。`allBranches` 量化显式计划中每条有完整选择串的路径，未给出更换计划、注册域或外部反馈时的保证。

五个交叉算例均用原数学定义，未接外部服务。

1. **同刻顺序。** 两槽的到期时刻都是 8。族号 9 进入静态索引，两条规则均不读取 9。写入与同刻空写均推进至水位 9，快照一致。增量路径重排了同刻告警，槽号顺序分别为 `[1,0]` 和 `[0,1]`。这与 `View` 的带重数排列一致。下游若按先后次序决策，须另证顺序或次序无关性。算例用已排序列表的归并排序恒等式进行内核化简。
2. **两次各自放行之后。** 第一次按假应答在 7、8 两拍执行。第二次从上次真实残态按真应答在 9、10 两拍执行。两次都在合成 `exampleCase` 的 `release` 中入选，代表同一目录下两次不同观察，未声称同一静态世界会自行翻转。第一次提交 0 到键 9，当时该键仍休眠，两侧都触发了 8。下一次首帧改键 0，重新读出前次目的键。原路触发 9，去写对照没有触发。第一次末态的 `clear` 仍真，后缀和整段 `safe` 均为假。故不得把一次检查证据延用到未经检查的续办。
3. **过早输入。** 水位 7，若盲目摄入时间 6 的载荷就会打开休眠分支。实际旧帧不推进，`stay` 检查原态通过。同一载荷时间改为 7 则推进并触发拒绝隔离。即使同样过早，带外部修订单的帧也不在允许范围。这里拒绝的是隔离判据，业务时钟仍按自己的规则推进。
4. **必要性的量词。** 规则读取 9，本次仅将 1 重写为 1。保留与擦去该写入的具体结果、待发项和证据均相同，但 `safe` 为假。针对所有替换值的必要性不能反推一对具体运行有差异。
5. **域外注册。** 只注册槽 0 时检查通过，增加会读取 9 的槽 1 后拒绝。将旧残态交给扩大后的监视域，新槽分别读出 2 和 3。已注册范围不可省略。

## 内核复核

初审模块 `CellIsolation.lean` SHA-256 为 `909961985a0df172ad111f282f211b2bb3ea62d31ffd91ba629730977f293bad`。公开版本只去除了末尾的一个空行，SHA-256 为 `49bf43f0c28399046721f9ded481ca0325b42967ab20497de23bb245e4262cb3`。在已编译模块的搜索路径下抽取以下唯一代码块正文，含末行换行。正文 SHA-256 为 `25f7a26a84c456dd89589a2a9680029d8bdcd13f0b5570f70d73a9abf761f8c4`。Lean 4.30.0，`lean -j2 --stdin` 退出码 0，无诊断。

```lean
import CellIsolation
open Watch19 SeriesWatch PolicyDiary ObserveValue FieldGate CellIsolation

example :
    let d : Domain := ⟨[0,1],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun i => some ⟨1,if i = 0 then 9 else 8,.leaf ⟨0,[8]⟩⟩,
      fun _ => none,7⟩
    let f : Input := ⟨8,[(9,some 1)],by simp,.stay⟩
    let step := fun t => incremental d (openAt d s) t
    let a := step f
    let b := step (erase 9 f)
    9 ∈ inputs (s.rules 0) ∧ clear d 9 s = true ∧ safe d 9 s [f] = true ∧
    (erase 9 f).facts = [] ∧ a.1.base.floor = 9 ∧ b.1.base.floor = 9 ∧
    a.2.snapshot = b.2.snapshot ∧
    a.2.fired.map Bell.slot = [1,0] ∧ b.2.fired.map Bell.slot = [0,1] := by
  refine ⟨by decide +kernel, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · change (drain 8 ([⟨1,1,8⟩,⟨0,1,8⟩].mergeSort before)).fired.map Bell.slot = _
    rw [List.mergeSort_of_pairwise (by decide +kernel)]
    rfl
  · change (drain 8 ([⟨0,1,8⟩,⟨1,1,8⟩].mergeSort before)).fired.map Bell.slot = _
    rw [List.mergeSort_of_pairwise (by decide +kernel)]
    rfl

example :
    let d : Domain := ⟨[0],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => some ⟨8,42,.test 0 (some 1)
      (.test 9 (some 0) (.leaf ⟨37,[9]⟩) (.leaf ⟨38,[14]⟩))
      (.leaf ⟨0,[8]⟩)⟩,fun _ => none,7⟩
    let e := fun t => (⟨fun b => ⟨t,[(0,some (if b.2 then 1 else 0))],by simp,.stay⟩,
      fun i _ => ⟨t+1,[(9,some i)],by simp,.stay⟩⟩ : Encoder)
    let dec := decode exampleCase ⟨9,[0,9],10⟩
    let rows := fun t bit =>
      entries exampleCase (e t) (LawfulTree.run (fun _ => bit) informed)
    let first := rows 7 false
    let next := rows 9 true
    let x := drive (incremental d) (openAt d s) first
    let y := drive (incremental d) (openAt d s) (first.map (erase 9))
    let u := drive (incremental d) x.2 next
    let v := drive (incremental d) y.2 (next.map (erase 9))
    release d s exampleCase (e 7) dec 1 = [informed] ∧
    release d x.2.base exampleCase (e 9) dec 1 = [informed] ∧
    safe d 9 s first = true ∧ clear d 9 x.2.base = true ∧
    x.2.base.facts 9 = some 0 ∧ y.2.base.facts 9 = none ∧
    safe d 9 x.2.base next = false ∧ safe d 9 s (first ++ next) = false ∧
    (emitted x.1).map Bell.due = [8] ∧ (emitted y.1).map Bell.due = [8] ∧
    (emitted u.1).map Bell.due = [9] ∧ (emitted v.1).map Bell.due = [] := by
  decide +kernel

example :
    let d : Domain := ⟨[0],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => some ⟨8,42,.test 0 (some 1)
      (.test 9 none (.leaf ⟨1,[8]⟩) (.leaf ⟨2,[9]⟩)) (.leaf ⟨0,[7]⟩)⟩,
      fun _ => none,7⟩
    let old : Input := ⟨6,[(0,some 1)],by simp,.stay⟩
    let live := {old with time := 7}
    let other := {old with change := .externalSheet 1}
    clear d 9 (intake d s old) = false ∧
    safe d 9 s [old] = true ∧ safe d 9 s [live] = false ∧ safe d 9 s [other] = false ∧
    (fullStep d s old).2.advanced = false ∧ (fullStep d s other).2.advanced = false ∧
    (fullStep d s live).2.advanced = true ∧ (fullStep d s live).1.floor = 8 := by
  decide +kernel

example :
    let d : Domain := ⟨[0],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => some ⟨8,42,.test 9 (some 1)
      (.leaf ⟨1,[9]⟩) (.leaf ⟨2,[]⟩)⟩,fun _ => some 1,7⟩
    let f : Input := ⟨7,[(9,some 1)],by simp,.stay⟩
    let a := fullStep d s f
    let b := fullStep d s (erase 9 f)
    safe d 9 s [f] = false ∧
    a.1.facts 9 = b.1.facts 9 ∧ a.1.rules 0 = b.1.rules 0 ∧
    a.2.snapshot = b.2.snapshot ∧ a.2.pending = b.2.pending ∧
    ReadSupport.compute a.1.facts (a.1.rules 0) =
      ReadSupport.compute b.1.facts (b.1.rules 0) := by
  decide +kernel

example :
    let d : Domain := ⟨[0],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let wider : Domain := ⟨[0,1],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun i => if i = 0 then some ⟨3,4,.leaf ⟨1,[]⟩⟩ else
      some ⟨3,7,.test 9 (some 1) (.leaf ⟨2,[]⟩) (.leaf ⟨3,[]⟩)⟩,fun _ => none,0⟩
    let f : Input := ⟨8,[(9,some 1)],by simp,.stay⟩
    let x := (fullStep d s f).1
    let y := (fullStep d s (erase 9 f)).1
    safe d 9 s [f] = true ∧ safe wider 9 s [f] = false ∧
    (openAt wider x).values 1 = some (3,⟨2,[]⟩) ∧
    (openAt wider y).values 1 = some (3,⟨3,[]⟩) := by
  decide +kernel
```
