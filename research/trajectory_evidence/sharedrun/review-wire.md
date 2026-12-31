# 独立反审　串行槽位与回执投影的边界

实读改名为 `decideStep` 后的 `ActionBank`、`SlotProtocol`，并以 `ReceiptGate`、`RecoveryView`、`EventOrder` 核查跨层条件。以下为五组匿名构造。判定针对形式化事件表，未向任何外部系统发单。

1. **授权到期与迟到确认。** 发送序号等于截止值时放行，晚一位、许可无效、授权键只差载荷、事件键错或代数错均不发送。超时和重启后，另一工作者仍不能重发。但由第三个工作者提交、晚于原发送截止的有效确认能结束原等待。发送截止不充当确认截止。许可究竟赋予谁、撤销何时可见、序号与法定时钟的对应都须从外部查明。`sealed` 存的是确认事件序号，追到原发送号需要保留日志。
2. **有效标志与原始证据。** 一份具体的原消息列只到受理，写入数为 1，生效审核不通过。改为提交键号匹配且有效位为真的确认事件，事件检查和构造出的生效投影均通过。这个确认并没有由原消息列自动推出。`wire` 把成功标签展开为到达、接受、生效三条消息。若宿主把受理错译为生效，内层一致性无法发现。显式无效标志会被拒。伪造一个等待中的初态还能让孤立确认直接封存；从空槽及可信前缀运行则不行。
3. **清空后出现旧成功。** 旧代的清空允许下一代发送。此后收到相反的旧成功，单看 `wire` 会忽略它并保留新成功，投影仍可通过。完整 `inspect` 拒绝该冲突，重复同一清空则可作为回声。只有前段时并不能预知冲突；放行下一代前，必须已有足以证明旧尝试无效果且再无在途副本的依据。迟到以后再检测不能撤销已发生的副作用。
4. **崩溃前已发送而持久记录缺失。** 将两个工作者各自从空槽开始，分别能发单并接受自己的确认。若第二个工作者读到了第一笔发送的等待态，就不会再派。完整串行重放只会发一次，能识别第二份确认冲突。若两进程各自已经做了实际写入，在外部不做跨工作者去重的模型中，独立投影的写入合计是 2。可信排他水位为 2 时，只看到序号 1 会报缺口；若错误地把水位也丢成 0，则空表可过。逻辑重放无法凭空补出完全未留痕的实际调用。应另核外部排他写、发送前持久登记、跨进程原子去重与未决出口的协调。
5. **列表先后与权威序号。** 先列序号 1 的发送、后列序号 0 的确认，未排序时原槽位和回执函数都可接受。还原到序号顺序则拒绝无父确认。这个反例直接针对裸接口，不能越过外层定序。`beforeReceipt` 用列表前缀定位父发送；要进一步得到真实时间上的先后，必须核全序、缺口、重复身份以及该序号来源。

`balance` 在一条连续槽位上核对发送、已清空、已确认及仍等待的项。`correspondence` 对同一串行输入导出原协议投影。两者的前提不包含真实原子存储、物理消息验签或独立履约查询。另须保留被跳过原行；投影本身不能重建原表。

## 重放依据

* `ActionBank.lean` SHA-256　`78a28a7be0247f2b3c6f2410801c2cf982d3e0aade692e7e8639a2a857b6f9ed`
* `SlotProtocol.lean` SHA-256　`d473f391c96fc4f41913a21a389a6efaa7532c3579e21daab09e531d89cd47c2`
* `ReceiptGate.lean` SHA-256　`bb1862ff9b8e6cf14f2fddfd2ca63590ea342e9ab41d0d8f8f8cd054a56e8046`
* `EventOrder.lean` SHA-256　`0d47dbbc991a47ef5edc871c68790f05a7af19ecce69271ed63bc10adb2e8d23`
* `RecoveryView.lean` SHA-256　`d0f1f71b1e3b65b94c1fa3f43b548db61252c88795cc1b16b684bef72f151ea8`

在同一导入路径下，提取唯一代码块正文含末换行，用 Lean 4.30.0 `lean -j2 --stdin` 重放。初稿以两项列表直接归约排序时内核未展开，改用单项缺口检查和两种显式排列分别核验。终稿退出码 0，无诊断。

```lean
import ReceiptGate
import RecoveryView
import EventOrder
open ActionBank SlotProtocol

example :
    let k : Protocol11.Key := ⟨1,2,3,4,5⟩
    let other := {k with payload := 6}
    let send : Event := ⟨0,1,k,0,.offer k 0 23,true,2⟩
    let late := {send with serial := 1}
    let lost : Event := ⟨1,1,k,0,.timeout,true,1⟩
    let reboot : Event := ⟨2,2,k,0,.restart,true,1⟩
    let repeatOffer : Event := ⟨3,2,k,0,.offer k 3 0,true,1⟩
    let ack : Event := ⟨4,9,k,0,.confirm 0,true,1⟩
    let xs := [send,lost,reboot,repeatOffer,ack]
    decideStep k {} send = .send ∧ next k {} send = ⟨0,.waiting 0⟩ ∧ next k {} late = {} ∧
    next k {} {send with valid := false} = {} ∧
    next k {} {send with op := .offer other 0 23} = {} ∧
    next k {} {send with key := other} = {} ∧
    next k {} {send with gen := 1} = {} ∧
    stop k {} [send,lost,reboot,repeatOffer] = ⟨0,.waiting 0⟩ ∧
    picks k .send {} xs = [send] ∧ picks k .success {} xs = [ack] ∧
    stop k {} xs = ⟨0,.sealed 4⟩ ∧ ReceiptGate.inspect [] xs = true := by
  decide +kernel

example :
    let k : Protocol11.Key := ⟨1,2,3,4,5⟩
    let send : Event := ⟨0,1,k,0,.offer k 0 8,true,1⟩
    let claimed : Event := ⟨1,2,k,0,.confirm 0,true,1⟩
    let falseFlag := {claimed with valid := false}
    let xs := [send,claimed]
    let raw : List Protocol11.Msg :=
      [⟨k,true,.dispatch 0⟩,⟨k,true,.arrive⟩,⟨k,true,.notice .accepted⟩]
    (Protocol11.run .quiet k raw).writes = 1 ∧
    Scope17.release .quiet .accept [k] raw = true ∧
    Scope17.release .quiet .effect [k] raw = false ∧
    ReceiptGate.inspect [] xs = true ∧
    Scope17.release .quiet .effect [k] (wire k {} xs) = true ∧
    ReceiptGate.inspect [] [send,falseFlag] = false ∧
    stop k {} [send,falseFlag] = ⟨0,.waiting 0⟩ ∧
    stop k ⟨0,.waiting 0⟩ [claimed] = ⟨0,.sealed 1⟩ ∧
    stop k {} [claimed] = {} ∧ ReceiptGate.inspect [] [claimed] = false := by
  decide +kernel

example :
    let k : Protocol11.Key := ⟨1,2,3,4,5⟩
    let a : Event := ⟨0,1,k,0,.offer k 1 8,true,1⟩
    let b : Event := ⟨1,2,k,0,.clear 0,true,1⟩
    let c : Event := ⟨2,2,k,1,.offer k 2 8,true,1⟩
    let old : Event := ⟨3,1,k,0,.confirm 0,true,1⟩
    let fresh : Event := ⟨4,2,k,1,.confirm 2,true,1⟩
    let echo := {b with serial := 3, worker := 9}
    let xs := [a,b,c,old,fresh]
    picks k .send {} xs = [a,c] ∧ picks k .failed {} xs = [b] ∧
    picks k .success {} xs = [fresh] ∧
    Scope17.release .quiet .effect [k] (wire k {} xs) = true ∧
    ReceiptGate.inspect [] xs = false ∧ ReceiptGate.inspect [] [a,b,c] = true ∧
    ReceiptGate.inspect [] [a,b,c,echo,fresh] = true ∧
    (Protocol11.run .quiet k (wire k {} [a,b,c,echo,fresh])).writes = 1 := by
  decide +kernel

example :
    let k : Protocol11.Key := ⟨1,2,3,4,5⟩
    let a : Event := ⟨0,1,k,0,.offer k 0 8,true,1⟩
    let b : Event := ⟨1,2,k,0,.restart,true,1⟩
    let c : Event := ⟨2,2,k,0,.offer k 2 8,true,1⟩
    let replyA : Event := ⟨3,1,k,0,.confirm 0,true,1⟩
    let replyB : Event := ⟨4,2,k,0,.confirm 2,true,1⟩
    let left := [a,replyA]
    let right := [b,c,replyB]
    let whole := [a,b,c,replyA,replyB]
    ReceiptGate.inspect [] left = true ∧ ReceiptGate.inspect [] right = true ∧
    picks k .send {} left = [a] ∧ picks k .send {} right = [c] ∧
    picks k .send (next k {} a) right = [] ∧ picks k .send {} whole = [a] ∧
    ReceiptGate.inspect [] whole = false ∧
    RecoveryView.writes k [wire k {} left,wire k {} right] = 2 ∧
    RecoveryView.writes k [wire k {} whole] = 1 ∧
    EventOrder.close 2 [] [b] = none ∧ EventOrder.close 0 [] [] = some [] := by
  decide +kernel

example :
    let k : Protocol11.Key := ⟨1,2,3,4,5⟩
    let a : Event := ⟨1,1,k,0,.offer k 1 8,true,1⟩
    let z : Event := ⟨0,2,k,0,.confirm 1,true,1⟩
    ReceiptGate.inspect [] [a,z] = true ∧
    stop k {} [a,z] = ⟨0,.sealed 0⟩ ∧
    ReceiptGate.inspect [] [z,a] = false ∧
    stop k {} [z,a] = ⟨0,.waiting 1⟩ ∧
    decideStep k (next k {} a) z = .success := by
  decide +kernel
```
