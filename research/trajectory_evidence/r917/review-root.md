# 独立反审　路由、闭包、轨迹、尾部成本与抗辩

逐项读过下列五个源文件及 Bill78 的费用定义。另用 Lean 4.30 从标准输入导入五个编译模块，核了下方独立构造，退出码 0。没有发现能推翻这些条件命题的反例。以下是可使外推失效的具体入口。短哈希为审查时源文件 SHA256 的前十二位。

* `Route9`（25936a282afa）同一已准版本在输入中重复两次，单件会选中，重复件返回空。唯一极大按列表计数。发布日期受会话知识截止日限制，允许事后核对早于发布的适用时点。区间恒定依赖会话固定。来源标识须另与真实内容绑定。三种机制在细观测下第一次已分开，无法由此推出两次必要。
* `Horn9`（186469083e72）核到新旧边并集、变化头和受影响区清空重推。两个空规则包、空底事实，外送旧缓存却把 3 标真，就会保留假真值。`cached` 要求输入恰为旧闭包，且只对正 Horn 布尔结果成立。同值失效证据、非单调攻击和缓存计算耗时另验。
* `Trace13`（1f2e71e4e128）同键后追加冲突值，首个值仍遮蔽后件。若完整两行的独立输出不同，`infer` 会拒绝。空表则可给空键集。`safe` 限已列行，需锁定唯一键规范与覆盖范围。`traceReuse` 限同一个纯程序的成功路径，凭据编号还须对应现行有效来源。
* `Tail13`（91880a39fa4b）保持两案实际账 6、直接账 20 不变，只把未回调案的潜在增量从 2 改为 100，`slack` 即由 56 变 −140。协方差充分界需未回调分支的反事实成本，缺项时宜核实际分账恒等式。`brent` 的短槽条件也允许用量 3、容量 2、下降 1，必须另验可行性和真实剩余链长。峰值账依赖每槽逐个实际分配去重。
* `Frontier17`（9190680fc05d）未知键同时要求正反两值仍标活，但任何补全都不激活。保守性成立，逆推失败。如果默认缺失编号给空前提、空入边，任意 37 号也能成为见证。因此须封闭编号域、同结论支持、攻击优先级及相容世界全集。`complete` 仅在给定非空列表、固定轮次返回每世界的首个见证，未枚举所有成功路径，未证明任意轮数已到不动点。新增 `replay` 同时给出非空与逐项重放。单独调用 `verify` 时两个空列表返回真，必须另守非空与全集覆盖。

<details><summary>独立反例复核输入，使用同一编译路径传入 Lean 标准输入</summary>

```lean
import Frontier17
import Horn9
import Trace13
import Route9
import Tail13

open Frontier17 in
example :
    verify (fun _ => []) (fun _ => []) 1 [37] [] [] = true ∧
    evidence (fun _ => []) (fun _ => []) 1 [37] [fun _ => false] = some [37] ∧
    live (fun _ => [(0,true),(0,false)]) (fun _ => none) 1 = true ∧
    (∀ w, active (fun _ => [(0,true),(0,false)]) w 1 = false) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro w
  cases e : w 0 <;> simp [active,e]

open Horn9 in
example :
    let s : State := fun _ => false
    let stale : State := fun i => i == 3
    withCache [] [] s s stale 3 = true ∧ full [] s 3 = false := by
  exact ⟨rfl,rfl⟩

open Trace13 in
example :
    let k := Key.fact 1
    let a := [(k,1)]
    let b := [(k,1),(k,2)]
    agrees [k] a b = true ∧ a ≠ b ∧
    infer [k] [(a,(1,[])),(b,(2,[]))] = none ∧
    infer [k] [] = some [] := by decide +kernel

open Route9 in
example :
    let v : Version := ⟨1,1,1,1,6,2,7,1⟩
    let s : Session := ⟨1,1,6,[(1,1)],[v]⟩
    route s [v] 2 = some v ∧ route s [v,v] 2 = none := by decide +kernel

open Tail13 Bill78 in
example :
    let xs := fun u => [Case.mk 1 false (fun _ => 10) (fun _ => 2) (fun _ => u),
      Case.mk 1 true (fun _ => 10) (fun _ => 2) (fun _ => 2)]
    run (xs 2) .ops = run (xs 100) .ops ∧ run (xs 2) .ops = 6 ∧
    refBill (xs 2) .ops = refBill (xs 100) .ops ∧ refBill (xs 2) .ops = 20 ∧
    slack (xs 2) .ops = 56 ∧ slack (xs 100) .ops = -140 ∧
    dot (centeredExtra (xs 2) .ops) (centeredExtra (xs 2) .ops) (xs 2) = 0 ∧
    ¬ feasible 2 1 ⟨3,1,1⟩ := by
  unfold feasible
  decide +kernel
```

</details>
