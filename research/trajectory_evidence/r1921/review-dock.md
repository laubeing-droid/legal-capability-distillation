# 反审　固定读取端口、基线扣除与逆读的能力边界

本次反审直接针对 `Dock20.bindValue/credit` 和 `Read20.audit` 两个基础入口。独立对照使用合成且无身份含义的编号。下文列出的旧入口反例不得直接移用于增加了前置约束的另一入口。

## 读取和桥接

1. `address` 将读取成功拆解为实际存储和资格条件。`unambiguous` 排除了同一授权清单、同一端口的合格数值冲突。它没有断言同值时来源或票据唯一。下面的 0 和 1 号地址分别来自 3 和 4 号来源，同值时二者都可以返回 9。地址 1 变为 10 后，两个地址都被拒。把地址 1 移出授权范围，或把该证据移出已准入来源，冲突又不可见了。即使输入的数字相同，仍需逐份保留权限、来源、版本和取得经过。尤其不能把核验者自行裁剪的可见清单当成完整授权域。
2. `derived` 的乘法只处理给定单位下正整数倍的精确折算。正式汇率来源、货币精度、舍入政策、业务角色和锚定时点由外部决定。收件日地址通过仅说明槽符合要求，未证明实际送达、起算规则或日历正确。`separate` 的独立性限于固定账本和目标端口下改变两个接线编号。
3. 初始 `credit` 对空基线也可加 1。固定账本、目标端口和存储不变时，成功提案必使用获准地址，因此完整授权扫描不会漏掉这种成功。例中把可见的另一条正确地址计入基线，即从 1 降为 0。以不完整清单得分不能证明新能力。即便扫描昂贵，能否用更少成本找到同一地址也须另证。每个 `bindValue` 都可能重读授权清单中的全部地址，且每次读取还查授权表、来源表等，不能以提案个数计全部操作。

## 文书逆读

1. `faithful` 证明在已给定带类型记号的文法里，打印和逆读双向成立。它不保证自然语言变成这些记号的过程正确。`support` 对每条诉请核验其理由、所引证据的目录地址和已准入范围，并为每项所需事实找见证。这里的讨论清单是允许范围，缺少某条可选讨论引文不会单独被拒。
2. 下例两条诉请各有一项被独立列为可用的证据，针对同一事实编号，极性相反。在两条主张同域、同一时点且相互累加的解释下，联合主张矛盾。基础入口仍通过。在目录末尾追加一项未被任何理由引用的无关来源时也通过，但篡改已引用项就会被拒。因而逐条验过不能直接推出全篇联合一致，也不能保证未被引用的附件合规。另一方面，若两条主张本来是合法的备选或时点不同，不能一概以同号反极性否决，须在独立目标中先定义同时生效的分组及事实身份。
3. `first` 的终止保证限于给定的有限候选序列。重复盲修可能一直产生不可用草稿。没有由文法定理推出自由文本单段修改必然收敛、反向解析器绝无共错或真实文书符合执业要求。

## 可复算反例

下列代码块以 Lean 4.30 本地单独核验，未计入命名声明。

```lean
import Dock20
import Read20

open Dock20 in
example :
    let p : Port := ⟨1,2,(3,4),(5,6),.principal,.cny,7⟩
    let x : Datum := ⟨p,9,1,6,3,2,true⟩
    let y := {x with source := 4}
    let b : Book := ⟨fun i => [x,y][i]?,[0,1],[3,4],3,1⟩
    let c := {b with store := fun i => [x,{y with value := 10}][i]?}
    bindValue b p 0 = some 9 ∧ bindValue b p 1 = some 9 ∧
    credit 9 [] (bindValue b p 1) = 1 ∧ credit 9 [bindValue b p 0] (bindValue b p 1) = 0 ∧
    bindValue c p 0 = none ∧ bindValue c p 1 = none ∧
    bindValue {c with authorized := [0]} p 0 = some 9 ∧
    bindValue {c with proven := [3]} p 0 = some 9 := by
  decide +kernel

open Read20 in
example :
    let x : Anchor := ⟨10,7,true⟩
    let y : Anchor := ⟨11,7,false⟩
    let z : Anchor := ⟨12,99,false⟩
    let a : Claim := ⟨1,⟨1,2,(3,4),(5,6),.principal,.cny,7⟩,90,0,8⟩
    let b := {a with key := 2, amount := 10}
    let r : Reason := ⟨1,[],[(0,x)],4⟩
    let s : Reason := ⟨2,[],[(1,y)],4⟩
    let t : Target := ⟨[a,b],fun i => [(7,i == 1)],
      fun i => if i = 1 then [x] else [y],fun _ => [4],fun _ => [5]⟩
    let body := printLines [(a,r),(b,s)]
    audit t ⟨body,[x,y]⟩ = true ∧ audit t ⟨body,[x,y,z]⟩ = true ∧
    audit t ⟨body,[x,z,y]⟩ = false := by
  decide +kernel
```
