# 独立反审　路径、时点、拒绝与预留

实读 `PathCharge`、`PulseCost`、`PulseRun` 的定义及其所接的原重放器。以下算式只核 `PathCharge` 与 `PulseCost` 两个内层账簿。后续放行若另查入口限额、再预留复核或计入 `ReceiptUse`，这些费用应在放行层另列。不能将这里的数字直接替代外层结算。

## 账目核读

* `PathCharge.units` 将增量事件的六个计数加上日记材料。材料逐次计入抬头、在册行、输入事实、来源引用或回执消息、快照截止项、已发和待发铃。一个待办日期在快照与队列各存一份就各计一次。来源目录的查找、整表核验与回执内部处理没有因此得到逐步成本。拒绝拍也留下原帧和快照。
* `PulseCost.keep` 计许可和订单条目及已成票据。票据还计访问日志、结果中的期限及完整规则树。旧票据跨后续拍的验证按 `reserve` 预留，按每张票据之后的行数求和即 `laterUses`。切段时必须携带前段新增票据的数量。即使判据提前返回，这个预留也不随即归零。一次预留没有固定的访存、树遍历或字节上界。
* 外部事件拍全部计入已消耗前缀，内部命令另按取得操作机会的拍计。成功取得的问答按次数收费，未形成票据的失败读取不进问答表。未发命令的 `intake` 含既有问费、外部重放、保留与预留。发命令的 `cost` 再加内部重放和路线账。路线账含诊断、检索、主调用、重试、回退、审核、重建，依赖给定后果表。`cost` 按传入报告记账，本身不做准入或限额判断。外部与内部重放是两个账目，即使相同输入可共用也未在这里抵扣。
* `shared` 给出逐叶独立重放与共享前缀账的差额，按语法出现计重。`batch` 使用实际回答位串与所有叶地址的排列相等作充分条件。漏叶时，即使样本数等于叶数，或一次总账凑巧相等，也推不出覆盖。逐行外部收费仍需另计，这个恒等式没有承诺主机的缓存策略或物理节约。

## 六次攻击

1. 外部四拍为 1、2、3、4，第 2 拍不轮到计划行动。第 1、3 拍两次读相同键，最后提交。取得两张票据，留存 5+3+5+3 单位，预留 0+1+1+2 单位。按中间切开且将后半初值归零，只会得到 2 个预留。原账为问费 2、外部 8、留存 16、预留 4、内部 6、路线 0，合计 36。删去第 2 拍不改变问答和内部时点，但账降为 30。改变 `cap` 不会改动这条内层公式。
2. 第三拍从 4 提前到 3，与第二次答复同拍。时钟先拒，后面即使给出 4 也不再消费。已消耗三拍，最后一拍仍为两张票据留了复核名额。两问收费 2，外部 6、留存 13、预留 3，合为 24。若只有前两拍则为输入不足，花 17，补上 4 还能提交。不可把短输入和已发生拒绝混作一类。
3. 无行动机会的第 2 拍出现不存在的外部单 42。观察流程以失效结束，但外部时钟两次都推进。第一问仍收 1，外部 5、留存 8、预留 1，合为 15。拒绝来源和时钟拒绝会留下不同痕迹。
4. 同样缺键 7 的权限，一棵树立即被拦，另一棵先访问键 6 再被拦。两次读取返回的失败日志不同，报告都没有生成票据。两者同计 6。因而当前账没有逐项记录失败前走过的每个测试，也不能按此重建失败读取的物理工作量。需要独立的访问日志时，必须保留 `CurrentRead.walk` 的失败返回。
5. 两层问同一键，四条语法路径，实际只有全假和全真。四个世界重复覆盖其中两条，`covered` 拒绝。共享账 20、复制额 4、逐叶账 24。逐行收费共 8，样本总账恰为 32，数字吻合仍然缺两条叶地址。时点表缩至一项后，结构分叉仍在，共享账 4、逐叶账 8，实际交付检查失败。不能用缺少帧的便宜账代表一次完整交付。
6. 空输入实际尝试得到输入不足。若独立构造一份无行却写着已发单的报告，直算内层费可得 0，时间检查失败。该输入并未通过真实发单链，不能用 `invoice` 代替实走与 `JointScope.Audit`，也不能略去 `minimum` 中的审核前提。

## 复验

均为合成的内核归约例。使用 Lean 4.30.0 在已编译的相同导入路径下提取本页唯一代码块正文含末换行，`lean -j2 --stdin` 退出 0 且无诊断。

* `PathCharge.lean` SHA-256　`4ad282c6bad5a36e8a300db68ea79f4135487e1a76e9267bf75e02973fc93fa3`
* `PulseCost.lean` SHA-256　`e7b04bebe8e93ea68d79f917cc39b4320f90b25de3abe80cd27e08b7ba36c6c2`

```lean
import PulseCost
open SeriesWatch PulseRun PulseCost
open PathCharge (overhead)

example :
    let d : Domain := ⟨[0],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => some ⟨1,7,.leaf ⟨1,[]⟩⟩,fun _ => none,0⟩
    let di := {d with ids := [], separate := by decide}
    let c := {ObserveValue.exampleCase with time := 4, budget := 2}
    let a : FieldGate.Permit := ⟨9,[0,9],4⟩
    let v : FrozenOrders.Stamp := ⟨1,2,3,4⟩
    let j : LiveChoice.Job := ⟨c,di,s,a,FrozenOrders.freeze v c a,v⟩
    let x := fun n turn => (⟨⟨n,[],by decide,.stay⟩,⟨2,3,10,[0],[]⟩,[1],turn⟩ : Pulse)
    let job := fun xs => (⟨j,d,s,fun _ => xs,0⟩ : Task)
    let w := fun _ : Nat => true
    let p := LawfulTree.Plan.ask 0 (.ask 0 (.finish 1) (.finish 2)) (.finish 0)
    let h := job [x 1 true,x 2 false,x 3 true,x 4 true]
    let g := job [x 1 true,x 3 true,x 4 true]
    let r := attempt h w p
    let q := attempt g w p
    r.exit = .issue 1 ∧ r.log = [(0,true),(0,true)] ∧
    r.times = [1,3,4] ∧ q.times = r.times ∧ q.log = r.log ∧
    r.rows.map keep = [5,3,5,3] ∧
    reserve 0 r.rows = 4 ∧ reserve 0 q.rows = 3 ∧
    reserve 0 (r.rows.take 2) + reserve 0 (r.rows.drop 2) = 2 ∧
    reserve 0 (r.rows.take 2) + reserve 1 (r.rows.drop 2) = 4 ∧
    overhead (outside h r) = 8 ∧ overhead (inside h r 1) = 6 ∧
    PulseCost.intake h r = 30 ∧ cost h w r = 36 ∧ cost g w q = 30 ∧
    h.cap = 0 ∧ cost {h with cap := 50} w r = cost h w r := by
  decide +kernel

example :
    let d : Domain := ⟨[0],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => some ⟨1,7,.leaf ⟨1,[]⟩⟩,fun _ => none,0⟩
    let di := {d with ids := [], separate := by decide}
    let c := {ObserveValue.exampleCase with time := 4, budget := 2}
    let a : FieldGate.Permit := ⟨9,[0,9],4⟩
    let v : FrozenOrders.Stamp := ⟨1,2,3,4⟩
    let j : LiveChoice.Job := ⟨c,di,s,a,FrozenOrders.freeze v c a,v⟩
    let x := fun n turn => (⟨⟨n,[],by decide,.stay⟩,⟨2,3,10,[0],[]⟩,[1],turn⟩ : Pulse)
    let job := fun xs => (⟨j,d,s,fun _ => xs,0⟩ : Task)
    let w := fun _ : Nat => true
    let p := LawfulTree.Plan.ask 0 (.ask 0 (.finish 1) (.finish 2)) (.finish 0)
    let h := job [x 1 true,x 3 true,x 3 true,x 4 true]
    let g := job [x 1 true,x 3 true]
    let r := attempt h w p
    let q := attempt g w p
    r.exit = .stale ∧ q.exit = .short ∧ q.log = r.log ∧
    r.events.length = 3 ∧ (outside h r).map Note.advanced = [true,true,false] ∧
    reserve 0 r.rows = 3 ∧ reserve 0 q.rows = 1 ∧
    r.rows.map keep = [5,5,3] ∧ overhead (outside h r) = 6 ∧
    cost h w r = 24 ∧ cost g w q = 17 ∧
    (attempt (job [x 1 true,x 3 true,x 4 true]) w p).exit = .issue 1 := by
  decide +kernel

example :
    let d : Domain := ⟨[0],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => some ⟨1,7,.leaf ⟨1,[]⟩⟩,fun _ => none,0⟩
    let di := {d with ids := [], separate := by decide}
    let c := {ObserveValue.exampleCase with time := 4, budget := 2}
    let a : FieldGate.Permit := ⟨9,[0,9],4⟩
    let v : FrozenOrders.Stamp := ⟨1,2,3,4⟩
    let j : LiveChoice.Job := ⟨c,di,s,a,FrozenOrders.freeze v c a,v⟩
    let x := fun n turn => (⟨⟨n,[],by decide,.stay⟩,⟨2,3,10,[0],[]⟩,[1],turn⟩ : Pulse)
    let job := fun xs => (⟨j,d,s,fun _ => xs,0⟩ : Task)
    let w := fun _ : Nat => true
    let p := LawfulTree.Plan.ask 0 (.ask 0 (.finish 1) (.finish 2)) (.finish 0)
    let bad := {x 2 false with event := ⟨2,[],by decide,.externalSheet 42⟩}
    let h := job [x 1 true,bad,x 3 true,x 4 true]
    let r := attempt h w p
    r.exit = .stale ∧ r.times = [1] ∧ r.events.length = 2 ∧
    (outside h r).map Note.advanced = [true,true] ∧
    reserve 0 r.rows = 1 ∧ overhead (outside h r) = 5 ∧ cost h w r = 15 ∧
    (attempt (job [x 1 true,x 3 true,x 4 true]) w p).exit = .issue 1 := by
  decide +kernel

example :
    let d : Domain := ⟨[0],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => some ⟨1,7,.leaf ⟨1,[]⟩⟩,fun _ => none,0⟩
    let di := {d with ids := [], separate := by decide}
    let c := {ObserveValue.exampleCase with time := 4, budget := 2}
    let a : FieldGate.Permit := ⟨9,[0,9],4⟩
    let v : FrozenOrders.Stamp := ⟨1,2,3,4⟩
    let j : LiveChoice.Job := ⟨c,di,s,a,FrozenOrders.freeze v c a,v⟩
    let x := fun n turn => (⟨⟨n,[],by decide,.stay⟩,⟨2,3,10,[0],[]⟩,[1],turn⟩ : Pulse)
    let job := fun xs => (⟨j,d,s,fun _ => xs,0⟩ : Task)
    let w := fun _ : Nat => true
    let p := LawfulTree.Plan.ask 0 (.ask 0 (.finish 1) (.finish 2)) (.finish 0)
    let a0 := x 1 true
    let b0 := {a0 with permit := {a0.permit with facts := [6]}}
    let h := job [b0]
    let l : Watch19.Tree := .leaf ⟨1,[]⟩
    let y := Watch19.Tree.test 7 none l l
    let z := Watch19.Tree.test 6 none y l
    let put := fun tree => {h with start := {s with rules := fun _ => some ⟨1,7,tree⟩}}
    let b := put y
    let m := put z
    let r := attempt b w p
    let q := attempt m w p
    CurrentRead.walk [6] s.facts y = .stop [] 7 ∧
    CurrentRead.walk [6] s.facts z = .stop [⟨6,none,none⟩] 7 ∧
    r.exit = .blocked ∧ q.exit = .blocked ∧ r.log = [] ∧ q.log = [] ∧
    r.rows.map keep = [4] ∧ q.rows.map keep = [4] ∧
    cost b w r = 6 ∧ cost m w q = 6 := by
  decide +kernel

example :
    let d : Domain := ⟨[],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => none,fun _ => none,0⟩
    let c := {ObserveValue.exampleCase with time := 4, budget := 2}
    let a : FieldGate.Permit := ⟨9,[0,9],4⟩
    let v : FrozenOrders.Stamp := ⟨1,2,3,4⟩
    let j : LiveChoice.Job := ⟨c,d,s,a,FrozenOrders.freeze v c a,v⟩
    let twice := LawfulTree.Plan.ask 0 (.finish 2) (.finish 2)
    let p := LawfulTree.Plan.ask 0 twice twice
    let ts := [1,3,4]
    let x := PathCharge.allNotes j ts p
    let ws := [fun _ : Nat => false, fun _ => true, fun _ => true, fun _ => false]
    let y := PathCharge.allNotes j [1] p
    LiveChoice.ready j ts p = true ∧ LiveChoice.ready j [1] p = false ∧
    PathCharge.leaves x = 4 ∧ ws.map (PathCharge.bits p) =
      [[false,false],[true,true],[true,true],[false,false]] ∧
    PathCharge.covered j ts p ws = false ∧
    total PathCharge.units x = 20 ∧ PathCharge.copies x = 4 ∧
    PathCharge.independent x = 24 ∧
    Repair78.sumOf (PathCharge.realized j ts p) ws = 32 ∧
    Repair78.sumOf (PathCharge.outside c p) ws = 8 ∧
    total PathCharge.units y = 4 ∧ PathCharge.independent y = 8 := by
  decide +kernel

example :
    let d : Domain := ⟨[0],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => some ⟨1,7,.leaf ⟨1,[]⟩⟩,fun _ => none,0⟩
    let di := {d with ids := [], separate := by decide}
    let c := {ObserveValue.exampleCase with time := 4, budget := 2}
    let a : FieldGate.Permit := ⟨9,[0,9],4⟩
    let v : FrozenOrders.Stamp := ⟨1,2,3,4⟩
    let j : LiveChoice.Job := ⟨c,di,s,a,FrozenOrders.freeze v c a,v⟩
    let job := fun xs => (⟨j,d,s,fun _ => xs,0⟩ : Task)
    let w := fun _ : Nat => true
    let p := LawfulTree.Plan.ask 0 (.ask 0 (.finish 1) (.finish 2)) (.finish 0)
    let h := job []
    let forged : Report := ⟨.issue 1,[]⟩
    (attempt h w p).exit = .short ∧
    forged.exit = .issue 1 ∧ cost h w forged = 0 ∧
    TimedLog.test di s c a [] w (1,[]) = false ∧
    PathCharge.overhead (inside h forged 1) = 0 := by
  decide +kernel
```
