# 跨拍复审：父态恢复与已消费闹钟重现

核对 EventTrack.lean 的 SHA256 为 db2d282d1a2a7f1d9c2f4aeb2cc64542452a205cfce4cb0a72eaa691c67d2165。独立对照 Register19.guard、offer、counter 和 SeriesWatch.allowed、wrongParent。前者针对固定交易簿的父修订和角色许可，不能把它的修订递增前提移植到外部规则表。后者已能拒绝拿消费前规则冒充消费后的父态。EventTrack.aba 已有未触发期限的三拍回装。下面进一步追问，**即使每次都验了完整父态，已经消费的同一条闹钟能否再次发出？**

两个模型内对照共用槽 0、版本 1 的规则 A、版本 2 且期限为 [1] 的 B，以及 B 消费后的 C（同版、期限为空）。首拍用同一五消息序列安装 B，当场到期并留下 C。裸报生效不能代替完整序列。回滚若错误引用 B 会被挡住。

1. 外部表在时刻 2 精确引用 C 还原 A，再次使用原回执安装 B。协议单次运行的写入计数是 1，但三拍增量回放中同一 (槽 0，版 2，期限 1) 触发两次。空袋提案扫描也能到达发单。阻挡重复回执需要对跨帧键使用另设约束。
2. 更强的试验只用一次回执。时刻 2 让外部表以 C 为准确父态，在同版本重新装回 B，随后又消费成 C。与中间空拍对照，每一拍结束后的槽规则均相同。持有票据的扫描在时刻 1 读过该槽，之后仍可发单，闹钟却额外触发一次。uninterrupted 正确区分两条链，因为它检查消费前的实际安装。即使禁止重复回执键，这一例仍会通过键去重。补查 NoGap.check 后，这份已持票的提案被拒，因第二拍消费前装入 B，与票内 C 不同。没有持票时，这项检查本身不限制无关规则的重新安装。

原来的 occurrence、lineage 和 notice 只保证定位各拍安装、消费及各次协议中的生效消息。未发现其在明示前提内失效。全局只触发一次并非这三个结论，需先确定业务是否允许重新安排同一事项，若禁止则还需在所有来源统一跟踪已消费的事项身份和重新发布权限。事件源真实性、外部服务实际写入次数均没有在此获得认定。本例只核底层提案扫描和规则监视器，不能直接视为上层联合入口通过。

## 核验

在依赖编译就绪的环境运行，第一参数为本文路径。已由 Lean 4.30.0 通过标准输入复验两例，退出码 0，无诊断。

    sed -n '/^```lean$/,/^```$/{/^```/d;p;}' "$1" | lean -j2 --stdin

```lean
import PulseRun
import NoGap

open EventTrack SeriesWatch Watch19 PulseRun

example :
    let key : Protocol11.Key := ⟨5,3,0,11,17⟩
    let msg := fun v => Protocol11.Msg.mk key true v
    let proof := [msg (.dispatch 0),msg .arrive,msg (.notice .issued),
      msg (.notice .accepted),msg (.notice .effective)]
    let a : Rule := ⟨1,7,.leaf ⟨0,[]⟩⟩
    let b : Rule := ⟨2,7,.leaf ⟨1,[1]⟩⟩
    let c : Rule := ⟨2,7,.leaf ⟨1,[]⟩⟩
    let sheet := fun (p : Rule) => (⟨5,2,[⟨0,some p,some a⟩]⟩ : Sheet)
    let d : Domain := ⟨[0],by decide,5,3,.atomic,
      fun k => if k = key then some ⟨5,0,a,b⟩ else none,
      fun i => if i = 7 then some (sheet c) else if i = 8 then some (sheet b) else none⟩
    let s : Source := ⟨fun i => if i = 0 then some a else none,fun _ => none,0⟩
    let renewAt := fun (t : Nat) => (⟨t,[],by simp,.byReceipt key proof⟩ : Input)
    let x := renewAt 1
    let y : Input := ⟨2,[],by simp,.externalSheet 7⟩
    let z := renewAt 3
    let u := (fullStep d s x).1
    let v := (fullStep d u y).1
    let bad : Input := ⟨1,[],by simp,.byReceipt key [msg (.notice .effective)]⟩
    let out := TimedLog.replay d s [x,y,z]
    let pulse := fun (f : Input) (on : Bool) => (⟨f,⟨1,1,5,[],[]⟩,[1],on⟩ : Pulse)
    let r := scan d ObserveValue.exampleCase.terms s (.finish 1) []
      [pulse x false,pulse y false,pulse z true]
    EventTrack.clear d s bad = false ∧
    (Protocol11.run d.service key proof).writes = 1 ∧
    EventTrack.clear d s x = true ∧
    (intake d s x).rules 0 = some b ∧ u.rules 0 = some c ∧
    EventTrack.clear d u z = false ∧
    EventTrack.clear d u {y with change := .externalSheet 8} = false ∧
    EventTrack.clear d u y = true ∧ v.rules 0 = some a ∧
    EventTrack.clear d v z = true ∧
    uninterrupted d 0 s [x,y,z] = false ∧
    out.2.base.rules 0 = u.rules 0 ∧
    out.1.map Note.advanced = [true,true,true] ∧
    out.1.map Note.fired = [[⟨0,2,1⟩],[],[⟨0,2,1⟩]] ∧
    r.exit = .issue 1 := by
  decide +kernel

example :
    let key : Protocol11.Key := ⟨5,3,0,11,17⟩
    let msg := fun v => Protocol11.Msg.mk key true v
    let proof := [msg (.dispatch 0),msg .arrive,msg (.notice .issued),
      msg (.notice .accepted),msg (.notice .effective)]
    let a : Rule := ⟨1,7,.leaf ⟨0,[]⟩⟩
    let b : Rule := ⟨2,7,.leaf ⟨1,[1]⟩⟩
    let c : Rule := ⟨2,7,.leaf ⟨1,[]⟩⟩
    let sheet := fun (p : Rule) => (⟨5,2,[⟨0,some p,some b⟩]⟩ : Sheet)
    let d : Domain := ⟨[0],by decide,5,3,.atomic,
      fun k => if k = key then some ⟨5,0,a,b⟩ else none,
      fun i => if i = 7 then some (sheet c) else if i = 8 then some (sheet b) else none⟩
    let s : Source := ⟨fun i => if i = 0 then some a else none,fun _ => none,0⟩
    let renewAt := fun (t : Nat) => (⟨t,[],by simp,.byReceipt key proof⟩ : Input)
    let x := renewAt 1
    let y : Input := ⟨2,[],by simp,.externalSheet 7⟩
    let z : Input := ⟨3,[],by simp,.stay⟩
    let u := (fullStep d s x).1
    let v := (fullStep d u y).1
    let skip : Input := ⟨2,[],by simp,.stay⟩
    let out := TimedLog.replay d s [x,y,z]
    let pulse := fun (f : Input) (on : Bool) => (⟨f,⟨1,1,5,[0],[]⟩,[1],on⟩ : Pulse)
    let r := scan d ObserveValue.exampleCase.terms s (.ask 0 (.finish 1) (.finish 2)) []
      [pulse x true,pulse y false,pulse z true]
    (Protocol11.run d.service key proof).writes = 1 ∧
    EventTrack.clear d s x = true ∧
    (intake d s x).rules 0 = some b ∧ u.rules 0 = some c ∧
    EventTrack.clear d u {y with change := .externalSheet 8} = false ∧
    EventTrack.clear d u y = true ∧ v.rules 0 = some c ∧
    (intake d u y).rules 0 = some b ∧
    (states d s [x,y,z]).map (fun h => h.rules 0) =
      (states d s [x,skip,z]).map (fun h => h.rules 0) ∧
    (TimedLog.replay d s [x,skip,z]).1.map Note.fired = [[⟨0,2,1⟩],[],[]] ∧
    EventTrack.clear d v z = true ∧
    uninterrupted d 0 u [y,z] = false ∧ uninterrupted d 0 u [skip,z] = true ∧
    out.2.base.rules 0 = u.rules 0 ∧
    out.1.map Note.advanced = [true,true,true] ∧
    out.1.map Note.fired = [[⟨0,2,1⟩],[⟨0,2,1⟩],[]] ∧
    r.log = [(0,true)] ∧ r.exit = .issue 1 ∧ NoGap.check d s [] r.rows = false := by
  decide +kernel
```
