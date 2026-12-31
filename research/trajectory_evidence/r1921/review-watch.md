# 独立反审　唤醒账、时钟身份与冲突核的来源边界

核对 `Watch19`（SHA256 `074ea794fd0e21ea2a79f92bf67b4507dd716ad2b336d2d0788ac66a5f882082`）和 `Core20`（`2bbe7cf269ebab362a7611e3520401215edc1dec5858c58d2aed8a5ad97ce859`）。以下四个例子均以合成输入独立复核，未计入 CI 的新增命名项。

## 在途程序

1. `migrate` 对固定完整槽位域，要求旧索引正确、旧缓存与旧全算一致。变更行覆盖新旧规则结构、版本及有无变化，`Covers` 同时检查两端所有依赖的变值。非命中行由结构相等和投影决定，命中行逐行安装。若删掉注册表中实际存在的槽位，定理对漏列者没有结论。使用 `edits`、`detect` 可以从头建立变化集，但须收费。新结构未改变的判定也必须覆盖依赖语义和外部命名空间的变化。
2. `renew` 通过 `Scope17` 检查协议键、当前效力、写计数及历史投影，未检查哪个槽位和哪项替换内容由该键指明。第一例将同一生效记录用于两种不同规则，母法族编号从 3 改至 99 且清空期限也能返回。生产使用前需独立绑定槽位、旧新规则、版本、母法族、授权和对应指令载荷。这个反例只涉及数学接口。
3. `joint` 先重建队列再派发，`carry` 只消费当前选中叶的到期记录，两者均保留多重性。第二例的两个不同叶各有同一期限。第 4 拍消费一条，切换后第 5 拍还能见到相同的 (槽位 0，版本 7，截止 4)。若事件确属不同义务，应另设义务身份，若只是同一义务的两个证据路径，则不能按这两条派发分别确认业务成功。按当前队列三元组做全局去重也可能丢掉第二个真实义务。
4. `Indexed` 是成员双向判据。第三例将正确倒排桶重复三倍，两次同键查询只命中一个槽位，双侧名册访问单元为 12。按重数计的 `traffic` 仍然正确。若要改写成按不同槽位数计费，必须限制每个桶的重数、键的重数并付去重费用。`seek` 把一次索引访问记作一个探测，执行 `bucket` 本身仍会扫清单。排序后的 `drain` 前缀计数不覆盖过滤、重建和排序。

## 多源冲突

`peel` 的每次去键试算保留不可行性，保留下来的键在被测试时去掉它就有解；剩余约束只会变少，由可行性向下封闭得到任意真子集有解。`allRanks` 的不可行表可精确达到初检加 m 次试算的 m³ 个布尔格，空间峰值及每格代价须另计。第四例固定三条判据，删掉唯一合格行 4 后，余下表上的完整三元冲突核心仍可以成立。反过来，同一行 4 重复两次，仍然相容却不通过单行判定。`check` 的重复项拒绝针对约束键，并不自动去重背景行。`unionBound` 对背景行另有无重复和竞争者覆盖前提。相容域须由独立数据来源闭合，才能把冲突或唯一性解释到业务上。

## 可复核的独立输入

```lean
import Watch19
import Core20

open Watch19 Protocol11 in
example :
    let k : Key := ⟨1,2,3,4,5⟩
    let xs : List Msg := [⟨k,true,.dispatch 0⟩,⟨k,true,.arrive⟩,
      ⟨k,true,.notice .issued⟩,⟨k,true,.notice .accepted⟩,⟨k,true,.notice .effective⟩]
    let a : Rule := ⟨1,3,.leaf ⟨0,[5]⟩⟩
    let b : Rule := ⟨2,3,.leaf ⟨0,[8]⟩⟩
    let z : Rule := ⟨7,99,.leaf ⟨0,[]⟩⟩
    renew .atomic k xs a b = b ∧ renew .atomic k xs a z = z ∧
    renew .atomic k xs b z = z ∧ b.family ≠ z.family := by
  decide +kernel

open Watch19 in
example :
    let p := Tree.test 6 (some 1) (.leaf ⟨1,[4]⟩) (.leaf ⟨2,[4]⟩)
    let book1 : Book := fun _ => some ⟨7,2,p⟩
    let a : Env := fun _ => none
    let b : Env := fun _ => some 1
    let book2 := rollover 4 book1 a
    let first := alarms (full book1 a) [0]
    let next := alarms (full book2 b) [0]
    read a p ≠ read b p ∧
    alarms (full book2 a) [0] = [] ∧ first = [⟨0,7,4⟩] ∧
    (drain 4 first).fired = (drain 5 next).fired ∧
    (drain 5 next).fired = first := by
  decide +kernel

open Watch19 in
example :
    let row : Rule := ⟨2,4,.test 7 (some 1) (.leaf ⟨1,[9]⟩) (.leaf ⟨0,[]⟩)⟩
    let b : Book := fun _ => some row
    let x := bucket [6] b
    let v : Index := fun k => x k ++ x k ++ x k
    Indexed [6] b v ∧
    wake v v [] [7,7] = [6] ∧ (seek v v [7,7]).visited = 12 := by
  dsimp only
  refine ⟨?_,by decide +kernel⟩
  intro k i
  simp [bucket]

open Core20 in
example :
    let ids := [1,2,3]
    let a := diagonal ids
    let b : Table := ⟨4::a.rows,a.fits⟩
    let c : Table := ⟨4::b.rows,b.fits⟩
    (peel (sat a) ids ids).kept = ids ∧
    sat a ids = false ∧ sat b ids = true ∧ answers b ids = [4] ∧
    sat c ids = true ∧ answers c ids = [4,4] ∧ right ids 4 c = false := by
  decide +kernel
```
