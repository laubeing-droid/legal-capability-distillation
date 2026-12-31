# 独立反审　授权提问、命令范围、逐次支付和风险分母

实读 `LawfulTree`（SHA256 `bf312141dc09e55a8e6cd5665a19633bd562a7d6a0e9a16302e98b9e11cd2412`）、`RiskValue` 修订版（`0690cd6bf790c07736df83c9a62ca94e3a0a01ccd941c0a8351fdc2469d3b859`）和 `ObserveValue`（`dd006f4fd257f8ec97db546c352459364799c16c545aa22ebd7fb6e67949daf8`），回查其调用的 `Choice20.within`、`Repair78.calls/budget/total` 和 `Port18.direct`。以下五组匿名例用合成数据在 Lean 4.30.0 以 `lean -j2 --stdin` 复核，不计新增公开声明数。

## 哪些结论成立

1. 在固定授权和可用表下，每次真正走到的提问都计费、计等待、计暴露。第一组连续两次问同一键，日志仍有两项，费用 2，净值 2，平均风险 2。费用、时限和暴露上限中任一项减至 1 均失败。这里只核给定表中的价格及暴露，未证明表内价格等于实收。
2. 单世界 `execute` 只经过一条路。`screen` 只在给定世界上测其行为和风险。第二组的未访问分支读无授权键 9，唯一给定世界会绕过它，因此二者均可成功。`plans` 对两臂都作结构限制，`pool` 会排除此树。在未覆盖世界上会访问键 9 时，直接执行拒绝。不得以少量分支通过替代完整结构检查。深度上限、授权键及可用性必须预先冻结。给定世界在一次执行中对相同键的返回值固定，不能据此推出外部答复恒定、请求均会成功或没有运行时旁路。
3. 每组的风险分母是该组的行数。同一行重复会加权。第三组中两行损失为 1、7，平均为 4。重复低风险行后变成 3，刚好通过阈值 3。把高风险行另设一组又会拒绝。空表直接计算风险所得的 0 不可使用，组的非空条件单独拦截。该约束是逐组均值界，不能推成任一行损失上限。风险和扣费净值也不是同一指标。组划分、世界覆盖、重复频率与损害尺度仍须独立核准。
4. 在每组可行且给定目标、深度及费用口径下，`offer` 保留最坏组平均净值最高的全部并列项。深度增加允许原方案继续参选。若原无可行停机，则不能推算从零起的增益。`costly` 的锚点要能覆盖所有固定动作，并且取在共同停机的最差组。仅是可行停机中的最优项不够。生成目录按输入清单重数递推，后继目录需组合两臂，没有高效搜索或实机节省结论。

## 扁平命令漏洞与修订结果

本次初稿 `RiskValue` 的摘要为 `51d8c6911e71a97174bf03d48a97cc3599dac3fb793f5785dc93e17031e4e6f1`。初审保留的测试片段摘要为 `9d66f16cf378bfe12e52e77a5c799d7678196afc32c5dd224f41f5a8c1749d3c`。初稿仅比较路径和展平的 (工具，范围) 序列。两个世界分别用槽 1 和槽 9，许可相同，首次和重试都失败，重试一次而上限为零。初稿在总额 24 下仍可选中。第四组中的 `old` 是该空提问、动作 2、时限 1、预算 24 情形的旧条件，便于在修订版重新核对。

* 修订后按每一段的槽位、次数上限、首次工具、重试列表及可选回退工具分别绑定。即使都能通过新预算条件，把同一第二次调用从重试改成回退，或把槽 1 改成槽 9，旧序列相同而新订单不同。第四、五组分别核到订单和最终选择。
* `checked` 单独核每段终点及预算。失败后确实成功的重试或回退通过。超过次数上限、低于单次实付的费用上限、最后一步还失败、前面已成功却又继续执行均被拒绝。仍须由外部确认每段都应当出现、各调用的原始参数与权限确实绑定，不能由空工作列表推断业务成功。固定订单约束也可能排除某些应随前序真实回执改变重试结构的方案。
* 第五组的两条合规路线有同一命令，诊断 2、搜索 3、首次 5、重试 7、审计 1、重建分别为 2 或 6，总额分别为 20 和 24。预算 23 时拒绝，24 时唯一可行项仍会入选。毛收益仅 4，平均净值为 −18。可行集合内的最优不保证有正收益。费用波动和实际状态并未被命令相等性消除，仍须核实价目、支付回执、范围和真实终态。若业务容许不做，须另列合法的不行动对照。

## 独立复核输入

```lean
import ObserveValue
open Frontier17 LawfulTree RiskValue ObserveValue

example :
    let p := Plan.ask 0 (.finish 2) (.finish 2)
    let q := Plan.ask 0 p p
    let c := {exampleCase with budget := 2, time := 2, exposure := fun _ => 1, limit := 2}
    let w : World := fun _ => true
    execute c.terms w q = some (2,[(0,true),(0,true)]) ∧
    bill c.terms.fee (run w q).2 = 2 ∧
    score c q c.first = 2 ∧ risk c q c.first = 2 ∧ screen c q = true ∧
    screen {c with budget := 1} q = false ∧ screen {c with time := 1} q = false ∧
    screen {c with limit := 1} q = false := by
  decide +kernel

example :
    let w : World := fun _ => false
    let z := Plan.finish 2
    let p := Plan.ask 0 (.ask 9 z z) z
    let c := {exampleCase with terms := {exampleCase.terms with ids := [2]}, first := [w]}
    execute c.terms w p = some (2,[(0,false)]) ∧
    screen c p = true ∧ p ∉ pool c 2 ∧ execute c.terms (fun _ => true) p = none := by
  decide +kernel

example :
    let w : World := fun _ => false
    let v : World := fun _ => true
    let c := {exampleCase with damage := fun i _ => if i = 1 then 6 else 0, exposure := fun _ => 1, limit := 3}
    let b := {c with first := [w,w,v]}
    risk c informed [w,v] = 4 ∧ risk c informed [w,w,v] = 3 ∧
    risk c informed [v] = 7 ∧ risk c informed [] = 0 ∧
    screen c informed = false ∧ screen b informed = true ∧
    screen {b with others := [[v]]} informed = false ∧
    screen {b with others := [[]]} informed = false := by
  decide +kernel

example :
    let a : Repair78.Entry := ⟨4,[7],true,.failed,5⟩
    let b : Repair78.Entry := ⟨4,[7],true,.failed,7⟩
    let e : Repair78.Episode := ⟨1,a,0,[b],none,1,2⟩
    let alt := {e with slot := 9, rebuild := 6}
    let mk := fun row => Choice20.Route.mk [2] true 4 4 0 2 3 [row] []
    let flat := fun r : Choice20.Route => (r.path,(r.work.flatMap Repair78.calls).map key)
    let c := {exampleCase with retryMax := 7, backMax := 7}
    let old := fun r : Choice20.Route => fun w : World =>
      decide (flat r = ([2],[(4,[7]),(4,[7])]) ∧ r.gaps = []) &&
      decide (r.delay ≤ 1 ∧ Choice20.charge r ≤ 24) &&
      Choice20.within 1 24 r && truth c.edges c.facts w c.stage 2
    let good := {e with cap := 1, retries := [{b with status := .ok}]}
    let moved := {good with slot := 9}
    let back := {good with retries := [], back := some {b with status := .ok}}
    old (mk e) (fun _ => false) = true ∧ old (mk alt) (fun _ => true) = true ∧
    flat (mk e) = flat (mk alt) ∧ (order (mk e) == order (mk alt)) = false ∧
    Choice20.within 1 24 (mk e) = true ∧ Choice20.within 1 24 (mk alt) = true ∧
    checked c e = false ∧ checked c {e with cap := 1} = false ∧
    checked c {good with cap := 0} = false ∧
    checked c good = true ∧ checked c back = true ∧
    checked c {good with first := {a with status := .ok}} = false ∧
    checked c {good with back := some {b with status := .ok}} = false ∧
    checked {c with retryMax := 6} good = false ∧
    checked {c with backMax := 6} back = false ∧
    flat (mk good) = flat (mk moved) ∧ (order (mk good) == order (mk moved)) = false ∧
    flat (mk good) = flat (mk back) ∧ (order (mk good) == order (mk back)) = false := by
  decide +kernel

example :
    let w : World := fun _ => false
    let v : World := fun _ => true
    let a : Repair78.Entry := ⟨4,[7],true,.failed,5⟩
    let b : Repair78.Entry := ⟨4,[7],true,.ok,7⟩
    let e : Repair78.Episode := ⟨1,a,1,[b],none,1,2⟩
    let x : Choice20.Route := ⟨[2],true,4,4,0,2,3,[e],[]⟩
    let y := {x with work := [{e with rebuild := 6}]}
    let c := {exampleCase with
      terms := {exampleCase.terms with ids := [2]}
      command := fun _ => ([2],[(1,1,(4,[7]),[(4,[7])],none)])
      route := fun _ t => if t 0 then y else x
      budget := 24
      retryMax := 7}
    (order x == order y) = true ∧ Choice20.charge x = 20 ∧ Choice20.charge y = 24 ∧
    gate c (.finish 2) w = true ∧ gate c (.finish 2) v = true ∧
    offer c 0 = [.finish 2] ∧ worst c (.finish 2) = -18 ∧
    offer {c with budget := 23} 0 = [] ∧
    offer {c with command := fun _ => ([2],[(9,1,(4,[7]),[(4,[7])],none)])} 0 = [] ∧
    offer {c with command := fun _ => ([2],[(1,1,(4,[7]),[],some (4,[7]))])} 0 = [] := by
  decide +kernel
```
