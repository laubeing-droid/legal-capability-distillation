# 强化入口再审　快照一致、结算依据与跨事实约束

复核了 `Register19`、`Seal19` 和 `Review20` 的定义及调用方向。以下合成反例都没有违反已陈述的定理。它们区分了入口返回值能支持的结论和需要额外核验的业务条件。例子以 Lean 4.30 独立重放，未计入新增命名项。

## 生效后仍可能无法安装

`Seal19.bound` 从实际改变某一位置反推同租户、对应动作、槽位、旧正文、递增版本和同键生效记录，并限制其他槽位不变。这比只拿到可用回执更严格。登记表按完整协议键查找，登记来源和快照同步仍须由外部保证。

第一例固定同一登记项及生效回执。旧规则版本 8 有两个待发日期 3 和 7，在原快照安装成功。第 4 拍结转消费日期 3 后，原位置仍为版本 8，但待发列表只剩 7，旧正文不再匹配。此时再次用原登记项，安装返回未变的账本。这是在阻止陈旧覆盖。若调用方把生效等同于安装完成，可能错过更新。应当独立核对安装后状态，遇到不一致时需对账，不能删除旧正文检查来追求通过。

## 同一结算状态可能来自不同历史

`Register19.guard` 对电子记录的角色、代理、修订、时间和凭证逐项检查。`Seal19.paid` 比较完整交易实例、初始本金、接受时的寄存器和结算条件。第二例中同样的提案和同意之间多了一次有效的沉默标签。沉默更新最早下一时点，但随后同意会覆盖该时点，所以两次抵达相同寄存器，均可用同一付款记录重演出余额 50。该结论不能用来判定两条原始对话相同，也没有证明付款已唯一记账。

再加入另一实例的一条当前可见且未分类的记录。本例登记簿只含原实例，因此整簿的 `book` 因未知实例键拒绝。局部 `settleAt` 先按所指交易筛选，结果仍是 50。全局准入与局部结算是两个接口。若业务要求整个批次都先获准，必须同时满足整簿核验、未知项处置和目标实例对应条件。未解析的记录能否安全排除在本交易外，要靠真实的实例归属核实。

## 同号极性一致仍可能违反其他约束

`Review20.exhausted` 对同一端口和确定性读取器证明了完整授权扫描下不再有额外的地址发现得分。`joint` 固定整份目录、逐诉请检查分组覆盖，再核各组所引证据中同一事实编号的极性。`agreement` 通过同一盲读结果和每项必需事实的目录见证，把极性一致传回共同生效的要求。

第三例只用一条诉请和一个分组，两个证据锚点都在冻结目录内，引用也准确。独立定义一个不允许事实 21 和 22 同时出现的约束。两个事实都是肯定陈述，单独出现均可，合在一起触发互斥，但 `validate` 和 `coherent` 仍通过。该互斥关系并非输入政策的一部分。若案件另有跨编号排斥、复合条件或共享限额，须先独立验证目标和相应约束，不能由同号检查直接推导它们成立。

## 可复核输入

```lean
import Seal19
import Review20

open Watch19 Protocol11 Seal19 in
example :
    let k : Key := ⟨1,2,3,4,5⟩
    let log : List Msg := [⟨k,true,.dispatch 0⟩,⟨k,true,.arrive⟩,
      ⟨k,true,.notice .accepted⟩,⟨k,true,.notice .effective⟩]
    let old : Rule := ⟨8,9,.leaf ⟨0,[3,7]⟩⟩
    let new : Rule := ⟨9,9,.leaf ⟨0,[15,22]⟩⟩
    let reg : Registry := fun j => if j = k then some ⟨1,3,old,new⟩ else none
    let initial : Book := fun i => if i = 3 then some old else none
    let cut := rollover 4 initial (fun _ => none)
    let apply := installAt reg 1 2 .atomic k log
    (run .atomic k log).q = .effective ∧ apply initial 3 = some new ∧
    cut 3 = some ⟨8,9,.leaf ⟨0,[7]⟩⟩ ∧
    apply cut 3 = cut 3 ∧ apply cut 3 ≠ apply initial 3 := by
  decide +kernel

open Register19 Seal19 in
example :
    let d := sample 0
    let a := specimen d 1 0 80 true 14
    let b := specimen d 4 1 80 false 20
    let s := specimen d 2 1 0 false 24
    let u := specimen (sample 9) 3 0 0 true 0
    let v : Payment := ⟨d,localRun d [a,b],100,⟨d.id,1,28,50,.effective,true⟩⟩
    ([a,b].map Packet.code ≠ [a,s,b].map Packet.code) ∧
    localRun d [a,b] = localRun d [a,s,b] ∧
    settleAt d [a,b] 100 30 v = some ⟨50,0,0,0,0⟩ ∧
    settleAt d [a,s,b] 100 30 v = some ⟨50,0,0,0,0⟩ ∧
    (book 1 30 [d] [a,s,u,b]).isNone = true ∧
    settleAt d [a,s,u,b] 100 30 v = some ⟨50,0,0,0,0⟩ := by
  decide +kernel

open Read20 Review20 in
example :
    let p : Dock20.Port := ⟨1,2,(3,4),(5,6),.principal,.cny,7⟩
    let c : Claim := ⟨1,p,80,0,9⟩
    let a : Anchor := ⟨10,21,true⟩
    let b : Anchor := ⟨11,22,true⟩
    let r : Reason := ⟨1,[],[(0,a),(1,b)],3⟩
    let t : Target := ⟨[c],fun _ => [(21,true),(22,true)],fun _ => [a,b],
      fun _ => [3],fun _ => []⟩
    let body := [(c,r)]
    let d : Draft := ⟨printLines body,[a,b]⟩
    let facts := (links body [1]).map Anchor.fact
    let excluded := fun xs : List Nat => decide (21 ∈ xs ∧ 22 ∈ xs)
    validate ⟨t,[a,b],[[1]]⟩ d = true ∧
    coherent (links body [1]) = true ∧ excluded facts = true ∧
    excluded [21] = false ∧ excluded [22] = false := by
  decide +kernel
```
