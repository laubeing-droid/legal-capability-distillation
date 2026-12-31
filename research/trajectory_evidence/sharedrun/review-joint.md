# 登记世界、迟到证据与核验费用的独立反审

| 核对源码 | SHA256 |
|---|---|
| TaskBridge.lean | af88038f05d0efd9e9c5da4951054e170c0591ac37d83364951ab65c4989d7ab |
| RawReply.lean | 801f6ef15f7864994244e4fbb8c582a8dc1622709917ec3c80a79f295bcd80cd |
| Finality.lean | 3deb802b3d2a90b0eede78c28b9a775b0b56f6297078abf41508ff55624b3c91 |
| CheckCost.lean | 7ae3a897337178c6861c1184c55130abe3faca5411e9af9c5fd82c07b00d0d38 |

## 结论与反例

1. **正式入口须取登记行。** 初稿只在登记组重放，单独传入未登记世界与空历史，扫描返回 short 却仍可能因长度 0＝0 获放行。修订后 tested 加当行检查，首例中 short 明确失败。再令未登记的 twin 与登记的 on 都在位 0 返回真，在位 1 不同。两者对这棵决策树完全同观测，底层 release 对 twin 成功，不能据此认定其在册。唯一登记行的 indexed 通过，越界行失败。TaskBridge.joint 明确需要组与行的成员证明，registered 从索引取得该证明。查表不能鉴定现场世界身份。
2. **序号、业务时间与可见性分开。** 读票在业务时刻 1 产生，截止 3。原指令在 3 提议，最后一拍与执行授权截止 6。发送序号 4 在业务时刻 3，确认序号 5 已到时刻 12。发送恰在读票截止获准，事后核确认仍通过。把发送时刻改成 4，即使当前许可续至 7，旧读票也失效。当前命令为空或钟版本改变同样失败。若序号 2 短暂撤权，序号 4 单查已恢复，chain 仍拒绝。through 要求每个出账发送点及之前的每一序号均有效，不能声称覆盖未记录的瞬时变化，也可能保守拒绝后来才具备发送条件的行。
3. **补录不能越过水位。** 原时刻 2 的无提问撤权帧在水位 7 才可见，序号 4 和封账水位 6 都通过，至 7 重放为 stale。若该帧在 6 已可见，则 4 仍通过而封账失败。TaskBridge.checkpoint 不含对封账以后未知事实的承诺。后来的补录需要按新水位重验，不能撤销已发生的外部动作。
4. **回执顺序与费用临界点。** 首发明确清除，再发确认。迟于确认序号的到达标记、错代、只有受理没有生效都失败。初稿协议允许对空队列 arrive 作无变化处理，清除后再拼此消息也会过关。修订后 RawReply.physical 与 orderedRaw 逐前缀检查，末例确实拒绝。Finality.noLoss 在已关闭且回执校验通过的包上定位每个发送后首个实际结算及其证据，effective 另核生效。原消息仅携带逻辑键，代次、调用号、收到序号和清除真实性还依赖外部可信封装。相同消息换上另一套相互一致的伪封装不在这些证明的鉴真范围。
5. **严格节省取决于核验顺序。** 末例四条顺序记录，再复制最后一条。共同底账为收件 5、外部核验 9、两次报价 13、事件开销 14，合计 41。两种证明顺序在归并表上 visit 都为 10。但清除证明先列时，重复的确认行需探两封再验四条，省 6。确认证明先列时只需一封和四条，省 5。共享附加费固定 5，两次共享账都是 56，分开账分别 57 与 56。CheckCost.comparison 在同一证明顺序及同一关闭包内比较，换序后须重算。错误行同样要计探测，匹配封装预留整段消息条数。此口径不逐指令测量 CPU、内存或延迟。

TaskBridge.cost 另加一次原任务的 filing。候选筛选、排序、库存反查、时钟和来源取证、对每个发送遍历前缀并反复重放等共同工作须在外部核验费中独立报足。若实际执行不共享前缀，则仅 chain 检查就为每条发送 l 展开 l.serial＋1 个位置。账面等式不会自动验证报价、总预算输入和现实成本相符。所有算例均为公开定义的数学夹具，无外部业务执行。

## 复验

以下三组匿名命题用 Lean 4.30.0 标准输入核验。模块路径就绪后，第一参数为本文路径。

    sed -n '/^```lean$/,/^```$/{/^```/d;p;}' "$1" | lean -j2 --stdin

```lean
import TaskBridge

open TaskBridge SeriesWatch PulseRun ActionBank ObserveValue

example :
    let on : Frontier17.World := fun _ => true
    let off : Frontier17.World := fun _ => false
    let twin : Frontier17.World := fun n => n == 0
    let c := {exampleCase with time := 6, limit := 2, first := [on]}
    let d : Domain := ⟨[0],by decide,5,3,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => some ⟨1,8,.leaf ⟨1,[]⟩⟩,fun _ => none,0⟩
    let permit : CurrentRead.Permit := ⟨7,1,2,[0],[]⟩
    let x : Pulse := ⟨⟨1,[],by simp,.stay⟩,permit,[],true⟩
    let z : Pulse := ⟨⟨2,[],by simp,.stay⟩,permit,[1],true⟩
    let gate : FieldGate.Permit := ⟨9,[0,9],2⟩
    let v : FrozenOrders.Stamp := ⟨7,2,1,1⟩
    let j : LiveChoice.Job := ⟨c,d,s,gate,FrozenOrders.freeze v c gate,v⟩
    let t : SeriesChoice.Trial := ⟨⟨j,d,s,fun _ => [x,z],10000⟩,[]⟩
    let g : Scope := ⟨5,8,2,fun _ => 17⟩
    let h : Task := ⟨t,1,informed,g,fun w => if w 0 then [(0,x),(0,z)] else [],20000,
      fun _ => 2,fun _ => permit,fun _ => [0,1]⟩
    let k := target h twin
    let a : Event := ⟨0,7,k,0,.offer k 0 6,true,2⟩
    let b : Event := ⟨1,8,k,0,.confirm 0,true,5⟩
    let packet : BookClosure.Packet := ⟨2,[a,b],[b],[DispatchBook.line a],1⟩
    let msg := fun v => Protocol11.Msg.mk k true v
    let proof : RawReply.Proof := ⟨0,k,0,1,[msg (.dispatch 0),msg .arrive,
      msg (.notice .accepted),msg (.notice .effective)]⟩
    let fee : CheckCost.Tariff := ⟨0,0⟩
    (PulseCost.attempt (atCut h 2).task off informed).exit = .short ∧
    tested h off 2 = false ∧
    release h off packet [proof] fee = none ∧
    twin 1 ≠ on 1 ∧ release h twin packet [proof] fee = some [a,b] ∧
    indexed h 0 0 packet [proof] fee = some [a,b] ∧ indexed h 0 1 packet [proof] fee = none := by
  intro on off twin c d s permit x z gate v j t g h k a b packet msg proof fee
  have m : WorkUnion.merge Event.serial [a,b] [b] = some [a,b] := by decide +kernel
  have q : BookClosure.closed packet = some [a,b] := by
    simp [BookClosure.closed,packet,EventOrder.close,m,a,b,List.mergeSort,
      List.MergeSort.Internal.splitInTwo,List.splitAt_eq,EventOrder.le]
    decide +kernel
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · simp only [release,q,bind,Option.bind]
    decide +kernel
  · decide +kernel
  · simp only [release,q,bind,Option.bind]
    decide +kernel
  · change release h on packet [proof] fee = some [a,b]
    simp only [release,q,bind,Option.bind]
    decide +kernel
  · rfl

example :
    let on : Frontier17.World := fun _ => true
    let c := {exampleCase with time := 6, limit := 2, first := [on]}
    let d : Domain := ⟨[0],by decide,5,3,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => some ⟨1,8,.leaf ⟨1,[]⟩⟩,fun _ => none,0⟩
    let permit : CurrentRead.Permit := ⟨7,1,3,[0],[]⟩
    let x : Pulse := ⟨⟨1,[],by simp,.stay⟩,permit,[],true⟩
    let z : Pulse := ⟨⟨3,[],by simp,.stay⟩,{permit with last := 6},[1],true⟩
    let gate : FieldGate.Permit := ⟨9,[0,9],6⟩
    let v : FrozenOrders.Stamp := ⟨7,2,1,1⟩
    let j : LiveChoice.Job := ⟨c,d,s,gate,FrozenOrders.freeze v c gate,v⟩
    let t : SeriesChoice.Trial := ⟨⟨j,d,s,fun _ => [x,z],10000⟩,[]⟩
    let g : Scope := ⟨5,8,2,fun _ => 17⟩
    let y : Pulse := ⟨⟨2,[],by simp,.stay⟩,{permit with slots := []},[],false⟩
    let atSerial := fun (n : Nat) =>
      (⟨t,1,informed,g,fun _ => [(0,x),(n,y),(0,z)],20000,
        fun n => if n ≤ 4 then 3 else 12,fun _ => permit,fun _ => [1]⟩ : Task)
    let h := atSerial 7
    let revoked := {h with currentPermit := fun i =>
      if i = 2 then {permit with slots := []} else permit}
    let expired := {h with dispatchClock := fun n => if n < 4 then 3 else 4,
                           currentPermit := fun _ => {permit with last := 7}}
    let k := target h on
    let filler := fun n => (⟨n,7,k,0,.timeout,true,1⟩ : Event)
    let a : Event := ⟨4,7,k,0,.offer k 4 6,true,2⟩
    let b : Event := ⟨5,8,k,0,.confirm 4,true,5⟩
    let xs := [filler 0,filler 1,filler 2,filler 3,a,b]
    let packet : BookClosure.Packet := ⟨6,xs,[b],[DispatchBook.line a],1⟩
    let msg := fun v => Protocol11.Msg.mk k true v
    let proof : RawReply.Proof := ⟨4,k,0,5,[msg (.dispatch 0),msg .arrive,
      msg (.notice .accepted),msg (.notice .effective)]⟩
    let fee : CheckCost.Tariff := ⟨0,0⟩
    h.dispatchClock a.serial = permit.last ∧ permit.last < h.dispatchClock proof.received ∧
    live h on 4 = true ∧ live h on 5 = false ∧
    live revoked on 4 = true ∧ chain revoked on 4 = false ∧
    live expired on 4 = false ∧
    live {h with currentOrders := fun _ => []} on 4 = false ∧
    live {h with currentPermit := fun _ => {permit with clock := 2}} on 4 = false ∧
    tested h on 4 = true ∧ tested h on 6 = true ∧ tested h on 7 = false ∧
    (PulseCost.attempt (atCut h 7).task on informed).exit = .stale ∧
    indexed h 0 0 packet [proof] fee = some xs ∧
    tested (atSerial 6) on 4 = true ∧
    indexed (atSerial 6) 0 0 packet [proof] fee = none := by
  intro on c d s permit x z gate v j t g y atSerial h revoked expired k filler a b xs packet msg proof fee
  have m : WorkUnion.merge Event.serial xs [b] = some xs := by decide +kernel
  have q : BookClosure.closed packet = some xs := by
    simp [BookClosure.closed,packet,EventOrder.close,m,xs,filler,a,b,List.mergeSort,
      List.MergeSort.Internal.splitInTwo,List.splitAt_eq,EventOrder.le]
    decide +kernel
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change release h on packet [proof] fee = some xs
    simp only [release,q,bind,Option.bind]
    decide +kernel
  · decide +kernel
  · change release (atSerial 6) on packet [proof] fee = none
    simp only [release,q,bind,Option.bind]
    decide +kernel

example :
    let k : Protocol11.Key := ⟨5,1,8,2,17⟩
    let a : Event := ⟨0,3,k,0,.offer k 0 6,true,2⟩
    let b : Event := ⟨1,3,k,0,.clear 0,true,5⟩
    let c : Event := ⟨2,8,k,1,.offer k 2 7,true,3⟩
    let d : Event := ⟨3,8,k,1,.confirm 2,true,4⟩
    let xs := [a,b,c,d]
    let packet : BookClosure.Packet :=
      ⟨4,xs,[d],[DispatchBook.line a,DispatchBook.line c],9⟩
    let msg := fun v => Protocol11.Msg.mk k true v
    let x : RawReply.Proof := ⟨0,k,0,1,[msg (.dispatch 0),msg .expire,msg .cleared]⟩
    let y : RawReply.Proof := ⟨2,k,1,3,[msg (.dispatch 0),msg .arrive,
      msg (.notice .accepted),msg (.notice .effective)]⟩
    let f := fun ps => CheckCost.shared ps packet xs ⟨5,0⟩
    let g := fun ps => CheckCost.separate ps packet xs
    CheckCost.verify [k] packet xs [x,y] true = true ∧
    CheckCost.verify [k] packet xs [y,x] false = true ∧
    CheckCost.visit [x,y] xs = (true,10) ∧ CheckCost.visit [y,x] xs = (true,10) ∧
    CheckCost.saved [x,y] packet = 6 ∧ CheckCost.saved [y,x] packet = 5 ∧
    f [x,y] = 56 ∧ g [x,y] = 57 ∧ f [y,x] = 56 ∧ g [y,x] = 56 ∧
    RawReply.attest xs [x,{y with received := 4}] = false ∧
    RawReply.attest xs [x,{y with gen := 0}] = false ∧
    RawReply.attest xs [x,{y with msgs := y.msgs.dropLast}] = false ∧
    RawReply.attest xs [{x with msgs := x.msgs ++ [msg .arrive]},y] = false := by
  decide +kernel
```
