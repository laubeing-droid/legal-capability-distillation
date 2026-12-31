# 语用控制的独立反审

实读 Pragmatic18.lean（SHA256 为 `3a8a4b11cae918d61f6fcc50d68e7f52dedc8879a72ff3aaea60a5bd502ef674`）与 Protocol11 的授权、派发和到达定义。以下例子揭示接入时必须核实的条件。没有发现这些例子会推翻源码中关于给定输入的单向不变量。

* **身份与授权作用域。** 单个错配轮次、主体或操作会阻断。若整个申请连同窗口、签名布尔位和核验结果一起换成另一主体与实例，却沿用相同键和轮次，源码中的同一个 `Grant` 仍可使两边分别进入发送态。原因是 `Grant` 没有主体、说话人或对话号字段。`current` 必须由独立方同时核对完整绑定、权能范围和截至派发时的有效快照，键也必须无碰撞地限定真实操作。任何布尔输入自报无效。单一绑定语义还假定提议和同意都属于同一说话人，不涵盖异方对话。
* **时间与完整性。** 合成记录在第 2、4 拍给出提议和同意，第 5 拍本可派发。若把第 7 拍的撤回提前传入，第 5 拍的结果变为草稿。程序按传入的整表求值，名称中的当前时点不足以强制非预知。须事先取已见且完整的合法前缀，漏掉已知撤回同样会出错。相同时刻的两条记录因严格顺序约束会被保守拒绝。实际同刻事件需另定可核的次序规则。
* **重放与撤回。** 第 5 拍派发后，沿用在途状态重送仍只在途一份。但若用旧草稿重放同一有效前缀，能再次构造在途请求。不能据此认定两个客户端已合并为一次副作用。第 6 拍撤回阻断后续发送，并未抹除第 5 拍已发出的消息。到达仍会落一笔写。回滚或撤销上一笔需要另行核验的操作与回执。
* **状态来源。** 最后一项故意传入“草稿已有一次写”的不可达状态。静默模式再派发和到达后可得到两次写。逐键单写保证依赖 Protocol11 从合法初态按同一履历运行、同一派发者及服务契约。独立调用 `send` 的任意输入没有自动取得这些条件。
* **实务的保留判断。** 终端暂停会保留第一个阻断状态。后来的撤回或澄清仍须在原记录另存。九个控制标签的有界性不计原始会话、签名、证据和历史存储。引语与表示真实同意的同一显示字串无法由确定性文本函数同时正确分类，不能从控制流验收推出开放语言识别准确率。

## 可重放的合成反例

下面输入对照同一编译目录，用 Lean 4.30 的标准输入核过，退出码为 0。它们是复核夹具，未计入公开命名声明数。

```lean
import Pragmatic18
open Pragmatic18

def firstBinding : Binding := ⟨1,2,3,⟨4,5,6,7,8⟩,9⟩
def otherBinding : Binding := {firstBinding with principal := 12, dialogue := 11}
def ticket : Protocol11.Grant := ⟨firstBinding.key,9,true⟩
def turns (b : Binding) : List Turn :=
  [⟨b,2,true,true,.proposal⟩, ⟨b,4,true,true,.assent⟩]
def sendAt (b : Binding) (atTime : Nat) (trail : List Turn) (x : Protocol11.State) :=
  send ⟨b,1,10⟩ (turns b ++ trail) ⟨b,atTime,true,ticket⟩ .quiet x

example :
    firstBinding.principal ≠ otherBinding.principal ∧
    (sendAt firstBinding 5 [] {}).q = .sent ∧
    (sendAt otherBinding 5 [] {}).q = .sent ∧
    (sendAt firstBinding 5 [⟨firstBinding,7,true,false,.withdraw⟩] {}).q = .draft := by
  decide +kernel

example :
    let x := sendAt firstBinding 5 [] {}
    let y := sendAt firstBinding 6 [⟨firstBinding,6,true,false,.withdraw⟩] x
    x.pending = 1 ∧ (sendAt firstBinding 6 [] x).pending = 1 ∧
    (sendAt firstBinding 6 [] {}).pending = 1 ∧
    y.pending = 1 ∧ (Protocol11.store .quiet y).writes = 1 ∧
    (Protocol11.store .quiet (sendAt firstBinding 6 [] {writes := 1})).writes = 2 := by
  decide +kernel
```
