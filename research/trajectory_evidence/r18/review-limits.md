# 追加独立验收　受控端口、实际见证、结算与派发

本次审查 `Port18`（SHA256 `6d2143340a05667f79a03f7cad5c1d2ba4dc540cef60afe0e6af69cee1ea1e7f`）和 `Settlement18`（`cd9a3a7a2e21c523debbaf328778209ec6ca93d560813a6b25bc2ce7fbb2f55f`），并对照 Witness18、Frontier17、Shared18 和 Pragmatic18 的被调定义。限定结论成立。以下四项为追加合成复核，未纳入公开命名声明数。没有使用模型、私人资料或实物资源结果。

## 端口与见证

* `direct` 对每个获准且可用的请求键只取得 w(k)，`observations` 保留原请求顺序及重复次数。`hidden` 在固定授权清单、可用清单和请求列表下证明观察不随未授权键改变。前次反例的暗读端口没有这种结构限制，`portAttack` 已明确重现区别。该约束须在取值点真正落实，不能凭接口的键名或授权标记推定。也未推导运行时、故障码或其他旁路保密。
* **可用性也会成为信号。** 两个世界在键 0 都是假，在键 1 不同。授权和请求都固定为 [0]。若上游按未授权键 1 决定键 0 是否可用，观察分别为缺失与成功返回假。反例改变了 `Access.up`，不满足 `hidden` 中两次使用同一配置的要求。对真实来源还须核实配置生成过程和数据读取语义。
* `actual` 由 `admits` 推出同一政策 `choose` 在清单里逐个世界的观察、选择及其独立验证，修正了上轮把任意离线见证当作原政策执行记录的风险。该定理允许一般端口 q。若还要求端口不读越权键，须同时满足 `direct` 或等效约束。记录仍是数学模型内按序重放的成功记录，未包含取证签名和失败事件的完整实物日志。
* **策略不能脱离已核世界域。** 仅一条支撑，要求键 1 为假，只观察键 0。在清单仅含全假世界时检查通过。加入键 1 为真而其余不变的世界后检查失败。沿用旧单世界政策在新清单上仍能产出两次相同记录，但逐世界核验失败。完整补全范围、图与优先级、支撑资格、观察权限以及原政策绑定的版本必须独立冻结。

## 结算与派发

* `audit` 在已给定的核准回执、范围相等、尝试簇序列与预期相等、尝试号和工作票号各无重复时返回 `delta`。已核覆盖才进入抵扣，所有尝试及附加费入账。`strict` 为同一可加轴的严格算术判据。候选簇、真实尝试和可节省工作仍须一一核实，不能把一次局部成功当成该簇所有工作的全面完成。
* **同票号并不绑定工作内容。** 在同一份回执中，簇 1 的已核尝试花费 6。票号 9、可覆盖簇 [1] 固定，基线价值 10 与 3 分别得到 4 与 −3，两次审查均返回数值。基线内容须由外部绑定到同一范围并经独立核准，尤其要核工作分解、价值、覆盖语义与额外费用。预测账虽未作为输入，仍须证明传入的回执和基线不是预测值。
* **失败单调性限于附加费不变。** 首次结果额外费设为 8，净额 −4。同簇追加一次未覆盖、费用为 1 的新尝试，额外费仍为 8 时净额 −5，符合 `failed`。若同时改报额外费 0，净额变成 3，差为 +7，符合 `marginal`。只有另验实际费用变化的依据，才能解释这项变化。两个恒等式本身不检查两份输入是否为连续且完整的实物账。
* `future` 在其余输入固定时排除时间严格晚于当前时刻的追加对话。`dispatchGuard` 约束产生状态变化时的能力凭证、实例与有效区间。第 2、4 拍提议和同意，第 5 拍检查时第 6 拍撤回不生效，同拍撤回则阻断。第 6 拍检查时若漏传该拍撤回，仍可发出。这里的时间必须是权威的可见时刻，还须保证相关记录齐全、同拍顺序规则、权限与执行状态已核。源码按时间过滤所给列表，不自动补漏，也不能由发出推定受理或结算。消息前缀、业务回执、基线任务和费用行之间的实物对应仍需另证。

## 复核输入

在已有模块路径上以 Lean 4.30 的 `lean -j2 --stdin` 复核通过。

```lean
import Port18
import Settlement18

open Frontier17 Witness18 Port18 in
example :
    let x : World := fun _ => false
    let y : World := fun i => i == 1
    let c : Access := ⟨[0],[0],[0]⟩
    let vary := fun w : World => if w 1 then c else {c with up := []}
    x 0 = y 0 ∧ observe (direct c) x = observe (direct c) y ∧
    observe (direct (vary x)) x = none ∧
    observe (direct (vary y)) y = some [false] := by
  decide +kernel

open Frontier17 Witness18 Port18 in
example :
    let x : World := fun _ => false
    let y : World := fun i => i == 1
    let q := direct ⟨[0],[0],[0]⟩
    let t : Task := ⟨fun _ => [],fun _ => [(1,false)],1,[0],[x]⟩
    admits t q = true ∧
    admits {t with worlds := [x,y]} q = false ∧
    trace q (choose t q) [x,y] = some [([false],0),([false],0)] ∧
    verify t.g t.p t.depth t.ids [x,y] [0,0] = false := by
  decide +kernel

open Shared18 Settlement18 in
example :
    let s : Scope := ⟨1,2,3,4,5,6⟩
    let a : Attempt := ⟨7,1,6,true⟩
    let b : Attempt := ⟨8,1,1,false⟩
    let r : Receipt := ⟨s,[a],0,true⟩
    let rows : List UnitWork := [⟨9,[1],10⟩]
    audit s rows [1] (some r) = some 4 ∧
    audit s [⟨9,[1],3⟩] [1] (some r) = some (-3) ∧
    audit s rows [1] (some {r with extra := 8}) = some (-4) ∧
    audit s rows [1,1] (some {r with tries := [a,b], extra := 8}) = some (-5) ∧
    audit s rows [1,1] (some {r with tries := [a,b]}) = some 3 := by
  decide +kernel

open Pragmatic18 Settlement18 in
example :
    let b : Binding := ⟨1,2,3,⟨4,5,6,7,8⟩,9⟩
    let a : Capability := ⟨b,1,10,none,true⟩
    let w : Window := ⟨b,1,10⟩
    let c : Check := ⟨b,5,true,⟨b.key,9,true⟩⟩
    let seen : List Turn := [⟨b,2,true,true,.proposal⟩, ⟨b,4,true,true,.assent⟩]
    let stop := fun t => Turn.mk b t true false .withdraw
    (dispatch a w (seen ++ [stop 6]) c .atomic {}).q = .sent ∧
    (dispatch a w (seen ++ [stop 5]) c .atomic {}).q = .draft ∧
    (dispatch a w (seen ++ [stop 6]) {c with now := 6} .atomic {}).q = .draft ∧
    (dispatch a w seen {c with now := 6} .atomic {}).q = .sent := by
  decide +kernel
```
