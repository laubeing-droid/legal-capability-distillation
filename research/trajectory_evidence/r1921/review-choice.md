# 交叉反审　支撑权限、替代方案、共享损失与组合宽度

独立核对 R21-1 与 R21-2 的候选主张、R17 的攻击图、R18 的缺件列表与三角形编码、R12 的扣减流水。以下反例均为合成值。审阅后的四个源码摘要如下。

| 模块 | SHA256 |
|---|---|
| Guard21 | 9e0c58d62bd0f08d11691cf844e3c6a1e5c624e74055ac22a230b5171421b496 |
| Permit21 | 363567809be1b5ee45945b9afa354df6150f7e87272dbcef422c5d30092d0ccb |
| Portfolio21 | 1ef86b8c6cf40f0d625148338d40223703bf3966d4dde4fe1018110e477dd322 |
| Factor21 | 7cbaa25cf57cf3121ac536482ae62fefc67f70201fbc5057d5f0555c735c8826 |

## 补证与权限

1. **旧入口只查直接支撑。** 在 0 受 1 攻击、1 受 2 攻击、依此至 5 的链上，所有前提为空，权限仅有 1、3。`Guard21.blocked` 为真。其内部使用的 `secure` 没有对 5 查权。`counter` 的等价式按所写范围成立，不能证明整条防卫链均获许可。
2. **加强入口查每层正向支撑。** `Permit21.authorized` 将实际递归与树形支撑逐层对照，`guarded` 把补齐缺件接入同一检查。上述权限缺 5 时拒绝，补入 5 时允许。给 1 另添未被反制的攻击者 6，尽管 6 没有支撑许可，仍阻断通过。按权限把攻击图整张删点会误放行。`robust` 在相容世界中给出同一轮数的充分性。图完整性、每个编号背后的权限与事实来源、共享资源可联合使用和法律上的说服力均另验。
3. **撤回后须重建缺件。** 旧快照的键 7 为真，新快照为假，旧缺件为空。直接用 `stop g p s t` 仍返回真，违反了 `Adds s t` 的调用条件。逐快照独立重算才能看见从通过变为失败。`changed` 只收新增可反制的目标，调换参数可查丧失的目标。`newProof` 对指定编号比较授权推导的新增。签入版本、攻击边或权限同时改变时，须冻结编号含义并单独做归因。
4. **进展与成功要分开。** 两个未知正前提补齐一个，未证数从 2 降至 1，仍没有新增可反制目标。只看正前提反过来也会漏掉否定守卫的变化。候选暴露、事实缺口、实际可防卫和已履行是不同事件。
5. `minimal` 只按键集真包含去掉大行，等集不同证据编号保留。`thin` 依赖通过性对删减向下封闭，只保留“存在通过行”的真假。若要求恰好两项或指定证人，先删大行会失效。对已知新快照须先核真实的防卫资格，再按带符号缺件筛选。不能据此删除原路径记录或断言全局最省成本。

## 联合净收益

* 直接 `recommend` 以空计划为基准，比较全部顺序子列，平局保留最先遇到的优胜者。只有 1、2 同时具备才获得 9，动作费 1 和 3。若 1 已固定实施而只把 2 送入旧入口，会返回空。扣去固定动作后，新增 2 的净额是 6。`extra/relative` 明确扣去相同基底的工作量，`winners/ties` 在这个新基准上恢复正确选择。增选列表又含 1 时，多付一次费用，边际降至 5。
* 两个净额相同的单项互换输入顺序，`recommend` 的结果会改变。`winners` 同时保留两项，也会保留零收益的并列项。若目录有重复编号，等值记录可能重复输出。需求行 [2,2] 会被 [2] 覆盖。这是集合条件，不能表达两次用量。一次购置的口径要求基底与可选目录各无重且互斥，费用和收益按同一可加轴，另核实际重试和附加费用。
* 票号唯一仍不能证明工作独立。把价值 5 的同一工作拆成两张各报 5 的票，成本 7 时账面从 −2 变为 +3。合法性审查、收益来源、基线及票号与实际工作的对应关系必须外部核准。`gate` 对强制事项只豁免正净额，不能从调用端自设的布尔值证明权威批准。
* 对 k 个可选条目实际形成 2ᵏ 个子列。`best` 反复计算当前方案与候选的净额，`winners` 还要再次遍历过滤。逐项净额涉及基底、手续费和工作表。每张票的 `minimal` 可对全部需求行两两检查集合包含，不可把一次评分或枚举算成常数。本轮没有由一般替代覆盖推出多项式时间最小割。

## 组合表示和损失池

* `small/represents` 在独立三角形情形给出 n 层、3n 个颜色槽的表示，完整展开仍另计。任意链上的 `language` 只等价于成员关系。重复颜色会重复生成同一词。加入两层颜色必须相同的条件后，原链仍会接受异色词，故须保留跨分量约束。
* 读完第一半再读第二半并检验相等时，`cutWidth` 要求显式列全的确定性切口状态表至少有 3ⁿ 项。不能将可区分状态数换成 3ⁿ 位内存下界。可按字保存前半段，亦可改变输入次序逐对比较。`paired` 证明比较正确，未计入两输入重排、取数和栈开销。这里未证明一般 ZDD 的线性规模、任意次序宽度或任意权重下前 M 项最优生成时间。
* `singlePool` 要求每行只扣一个真实池，总流动性足以覆盖全部申报额。总量固定时，个人所得仍可能随清偿顺位而变。上限 10、请求 8 与 6，交换次序后流水从 [8,2] 变成 [6,4]。另一个多池例中，一笔 10 同时占用两个池各 10，池占用合计为 20，实际只付出 10。多池例超出该定理的单池前提，直接用原 `Balance12` 验算。损失归一、共同约束、顺位合法性与实际兑付仍靠独立证据。

## 重放

下列片段在四个模块编译后独立重放，不计入新增公开声明数。

```lean
import Guard21
import Permit21
import Portfolio21
import Factor21

open Frontier17 Guard21 in
example :
    let g : Graph := fun i => if i < 5 then [i+1] else []
    let p : Premises := fun _ => []
    let t : Info := fun _ => none
    let v : View := ⟨g,p,t,[1,3]⟩
    let u := {v with allowed := [1,3,5]}
    let w := {u with g := fun i => if i = 1 then [2,6] else g i}
    blocked v 2 0 = true ∧ Permit21.check t v 2 0 = false ∧
    Permit21.check t u 2 0 = true ∧ Permit21.check t w 2 0 = false := by
  decide +kernel

open Frontier17 Guard21 in
example :
    let g : Graph := fun i => if i = 0 then [1] else []
    let p : Premises := fun _ => [(7,true)]
    let s : Info := fun _ => some true
    let t : Info := fun _ => some false
    let old : View := ⟨g,p,s,[1]⟩
    let now : View := ⟨g,p,t,[1]⟩
    stop g p s t 0 0 [1] = true ∧ blocked old 0 0 = true ∧
    blocked now 0 0 = false ∧ changed old now 0 [0] = [] ∧
    changed now old 0 [0] = [0] := by decide +kernel

open Frontier17 Guard21 Increment18 in
example :
    let g : Graph := fun i => if i = 0 then [1] else []
    let p : Premises := fun _ => [(7,true),(9,true)]
    let s : Info := fun _ => none
    let t : Info := fun i => if i = 7 then some true else none
    let a : View := ⟨g,p,s,[1]⟩
    let b : View := ⟨g,p,t,[1]⟩
    (scan s (p 1)).gaps.length = 2 ∧ (scan t (p 1)).gaps.length = 1 ∧
    changed a b 0 [0] = [] := by decide +kernel

open Guard21 in
example :
    let rs : List (Row Nat) := [(1,[4]),(2,[4,8])]
    rs.any (fun a => a.2.length == 2) = true ∧
    (minimal rs).any (fun a => a.2.length == 2) = false := by decide +kernel

open Portfolio21 in
example :
    let d : Ledger := ⟨[⟨5,[(1,[1,2])],9⟩],by decide,fun i => if i = 1 then 1 else 3⟩
    let r : Ledger := ⟨[⟨5,[(1,[2])],9⟩],by decide,d.fee⟩
    recommend d [2] = [] ∧ net d [1,2] - net d [1] = 6 ∧
      recommend r [2] = [2] ∧ net r [2] = 6 ∧
      winners d [1] [2] = [[2]] ∧ extra d [1] [1,2] = 5 := by decide +kernel

open Portfolio21 in
example :
    let d : Ledger := ⟨[⟨5,[(1,[1]),(2,[2])],9⟩],by decide,fun _ => 3⟩
    covers [2] ⟨5,[(3,[2,2])],9⟩ = true ∧
    recommend d [1,2] = [2] ∧ recommend d [2,1] = [1] ∧
    net d [1] = net d [2] ∧ winners d [] [1,2] = [[2],[1]] ∧
    winners d [] [2,2] = [[2],[2]] := by decide +kernel

open Portfolio21 in
example :
    let d : Ledger := ⟨[⟨1,[(1,[4])],5⟩,⟨2,[(1,[4])],5⟩],by decide,fun _ => 7⟩
    let u : Ledger := ⟨[⟨1,[(1,[4])],5⟩],by decide,d.fee⟩
    winners d [] [4] = [[4]] ∧ extra d [] [4] = 3 ∧
    winners u [] [4] = [[]] ∧ extra u [] [4] = -2 := by decide +kernel

open Factor21 Triangle18 in
example :
    let d : Chain := [[.red,.red],[.green]]
    accept d [.red,.green] = true ∧
    product d = [[.red,.green],[.red,.green]] ∧
    accept (graph 2) [.red,.green] = true ∧
    adjacent [.red] [.green] = false := by decide +kernel

open Factor21 Balance12 in
example :
    let a : Demand := ⟨4,8⟩
    let b : Demand := ⟨7,6⟩
    let pool : Budget := ⟨14,fun _ => 10⟩
    let x := reserve (fun _ => 0) a
    let y := reserve (fun _ => 0) b
    let z : Slice := ⟨10,10,[1,2]⟩
    let t := settle pool [z]
    (settle pool [x,y]).allocated.map Prod.snd = [8,2] ∧
    (settle pool [y,x]).allocated.map Prod.snd = [6,4] ∧
    collected pool [z] = 10 ∧ used 1 t.allocated + used 2 t.allocated = 20 := by
  decide +kernel
```
