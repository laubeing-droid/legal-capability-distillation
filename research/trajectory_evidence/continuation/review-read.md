# 独立反审　实际读取日志、结果决定集与订阅更新

实读 `ReadSupport`，SHA256 为 `9a727d3d1fbfb82f4bb62e67ebd39432189a781785964fc0cd15b64f1f623fe7`。对照 `Watch19` 的规则树、完整计算、结构编辑与静态依赖，复核 `Identity18.unique` 的成员去重。以下结论限于纯函数快照、完整规则、固定登记范围和该二叉相等测试语言。

## 三种保真要求

* `fidelity/checked` 证明给定树、快照和结果时，逐条校验等价于完整重算该树的真实数学访问记录。每次访问都核键、测试字面量与读到的值。重复访问需逐次保留。这里的缺值 `none` 是可观察结果。联机查询不可用、未经授权或来源不明时，不能自设为缺值。
* `route/refreshed` 处理同一棵树的分支。每次相等判断结果都保持时可以续用输出，仍须把已变的观察值写回。`exactLog/forced` 则要求日志也完全相同。若对每个键都允许单独改变，旧路径上实际读取的每个不同键都必须受保护。这并不要求重复读同一键时维护多个索引键。
* `quotient/separation/member/least/verdict` 处理所有输入下的结果，结果包含裁决和期限列表。每个测试只比较某个键与固定字面量。将其他值合并为一个新值，不改变这些比较。依次改动有限个被引用的键，可将单键关键性的判别提升到全局决定集。若有跨键比较、数值区间、外部副作用或只能联合改变的事实，需要重查。两个快照恰巧输出相同，不足以说明可复用路径或原始访问凭据。

## 更新前提与资源

`rebuild` 的关键是旧缓存按槽与原规则和旧快照完整吻合，旧订阅覆盖该缓存，各结构变化均在编辑清单内，未编辑槽的旧订阅键发生变化时有完整通告。未命中的槽可复用全部旧记录。命中槽须更新日志，并用新访问重建订阅，即便结果相同。`selected` 与 `rebuild` 保留登记范围、去重写入、正确投影和新订阅。它们没有把错误的旧缓存认作有效，也没有证明源站时序、事务提交、传输和权限完整性。`check` 单独检查路径，不能替代对持久条目及规则正文的绑定。

`trialCount` 中有 L 个测试字面量出现、u 个互异静态键时，每个 `trials` 清单含 (L+1)^(u+1) 项。重复字面量也计入。`minimal` 分别对 u 个键取见证，`challenge` 可能再查一次。即使查找提前命中，不能据此假定已经避免构造清单。生成环境、函数式覆盖查找、两边树求值和结果比较均另计。增量更新侧的编辑核实、通告、索引查询、列表去重、日志刷新与转向订阅也各有成本。没有实测证明复杂度降低。

## 五个反例

1. 限定只有两个合法环境，键 4 与 5 同时为空或同时为 1。只测试 4 的树在该域上由 {4} 或 {5} 各自决定，却不由空集决定。全乘积域的最小集合为 {4}。对 {5} 返回的单键反例不能直接作为受限域内的合法干预。
2. 两棵树在当前路径及结果上逐项相同，休眠分支却不同。旧日志能通过另一树的路径检查，但两棵树的全局决定集不同。树只比较数值 0 时，缺值与未出现的数值 1 可以给出同一结果和不同读取记录。
3. 同一快照里重复读键 5，伪造第一次为 0、第二次为 1 的路径不能通过。实际结果恒定，访问日志仍可能从两项变成一项。忽略 `aligned` 直接改写旧读数会留下不该存在的第二项。
4. 缓存中的日志与结果恰好正确，版本和家族却分别是 7、41，实际应为 8、42。把这个槽强行列入重算清单，若新旧规则相同且路径一致，更新仍沿用错误元数据。此例违反 `valid`，明确了其必要性。不能从单树日志通过推导整个缓存可信。
5. 两个键都比较缺值时，字母表按出现次数含三个元素，实际只有两个不同值。生成的 27 项试验里，两个键和替换值均为空的投影出现 8 次。试验项数不能当作独立样本数。

## 本地重放

以下为合成匿名例。导入已编译模块后使用 Lean 4.30.0 的 `lean -j2 --stdin`，退出码 0，诊断 0 字节。代码块正文含末尾换行的 SHA256 为 `ed3ef47eaba18833455b1a68035231017f619ebca0d3679c7b3e3fba9c97b498`。不计入公开命名声明数量。

```lean
import ReadSupport

open Watch19 ReadSupport

example :
    let hi : Result := ⟨1,[7]⟩
    let lo : Result := ⟨2,[8]⟩
    let p := Tree.test 4 none (.leaf hi) (.leaf lo)
    let s : Env := fun _ => none
    let t := put (put s 4 (some 1)) 5 (some 1)
    let dom := [s,t]
    let sameOn := fun (ks : List Nat) => dom.all fun a => dom.all fun b =>
      decide (ks.map a = ks.map b → Watch19.read a p = Watch19.read b p)
    minimal p = [4] ∧ (challenge p [5]).isSome = true ∧
    sameOn [4] = true ∧ sameOn [5] = true ∧ sameOn [] = false ∧
    (put s 4 (some 1)) 4 ≠ (put s 4 (some 1)) 5 := by decide +kernel

example :
    let a : Result := ⟨1,[4]⟩
    let b : Result := ⟨1,[9]⟩
    let x : Tree := .test 3 (some 0) (.leaf a) (.leaf b)
    let y : Tree := .test 3 (some 0) (.leaf a) (.leaf a)
    let s : Env := fun _ => some 0
    let t : Env := fun _ => none
    x ≠ y ∧ check s a y (record s x).log = true ∧
    record s x = record s y ∧ Watch19.read t x ≠ Watch19.read t y ∧
    minimal x = [3] ∧ minimal y = [] ∧
    rep (literals x) none = some 1 ∧
    Watch19.read t x = Watch19.read (put t 3 (some 1)) x ∧
    record t x ≠ record (put t 3 (some 1)) x := by decide +kernel

example :
    let a : Result := ⟨2,[3]⟩
    let b : Result := ⟨5,[]⟩
    let p : Tree := .test 5 (some 0)
      (.test 5 (some 1) (.leaf b) (.leaf a)) (.leaf a)
    let s : Env := fun _ => some 0
    let t : Env := fun _ => some 1
    let forged : List Visit := [⟨5,some 0,some 0⟩,⟨5,some 1,some 1⟩]
    check s b p forged = false ∧ check t b p forged = false ∧
    minimal p = [] ∧ keys (record s p) = [5,5] ∧
    aligned t (record s p) = false ∧
    check t a p (renewLog t (record s p)).log = false ∧
    check t a p (record t p).log = true := by decide +kernel

example :
    let a : Result := ⟨9,[3]⟩
    let p : Tree := .test 1 none (.leaf a) (.leaf ⟨9,[8]⟩)
    let s : Env := fun _ => none
    let b : Book := fun _ => some ⟨8,42,p⟩
    let c : Memo := fun _ => some ⟨7,41,record s p⟩
    let d := commit c (writes b b s c [0])
    check s a p (record s p).log = true ∧
    aligned s (record s p) = true ∧
    project d 0 = some (7,a) ∧ full b s 0 = some (8,a) ∧
    (collect [0] d) 41 = [0] ∧ (collect [0] d) 42 = [] := by decide +kernel

example :
    let p := Tree.test 0 none (.leaf ⟨1,[]⟩)
      (.test 1 none (.leaf ⟨1,[]⟩) (.leaf ⟨0,[]⟩))
    let vs := alphabet (literals p)
    vs = [some 1,none,none] ∧ (grid vs [0,1]).length = 9 ∧
    (trials p).length = 27 ∧
    ((trials p).filter fun z => decide
      (z.1 0 = none ∧ z.1 1 = none ∧ z.2 = none)).length = 8 := by
  decide +kernel
```
