# 逐拍旧票复查独立反审

核对 PulseRun.lean 的 SHA256 为 2082e06569c0c2e8eb5d979720114b9dd05a22c10fd2429af8bd1606f37e6605。三个匿名例都让 scan 走真实递归分支。输入是公开定义的合成事件，没有外部回执实测。

## 攻击与结论

1. **两拍时钟变版。** 空袋开始，第 2 时刻取票，第 3 时刻拟发单。单拍只有取票，退出 short。保留版本则成功发单，只改时钟版本就 stale，先前答复和拒绝帧都留在报告中。旧票影响新拍需要先铸票再复查，两拍已是这个失效机制的最短例。直接从空袋走终点时，同一新版时钟仍能发单。删去终点时的命令授权则 blocked。版本检查绑定持有证据，未建立全局可信时钟。
2. **中间无人提问也要复查。** 时刻 1 记录事实值 1、答复为真，时刻 2 不允许提问，时刻 3 恢复原状。中间把 1 换成 2 不改变答复位，却改变观察证据。另一个对照只撤去事实读取许可。两种输入在中间拍都拒绝，即使按完整外部事件序列另算终态能恢复原票，拒绝报告也只消费两拍。revoked 路径的 times 仅为 [1]，因此审计所有拍应读取 rows，不能仅看 times。跳过中间事件或中间保持原证据都能成功，说明真实事件流的完整性须独立保证。
3. **旧截止与来源。** 旧票截止为 2。后来把当前许可延至 10，时刻 2 可用，时刻 3 拒绝。回退到原取票时刻同样拒绝，声明一个登记表里不存在的来源表也拒绝。stale 合并多类故障，需用保留的帧和父状态重验，不能从退出名反推唯一故障。
4. **直接续扫的信任边界。** 第三例还把真实一拍生成的旧票拿来续扫。保留原票在时刻 3 拒绝，只改初始袋中票的截止为 10 就可以发单。checked 对任意传入的旧票证明当拍 fresh。Mint 只约束本次扫描新出的票。外部可任意编辑初始袋时，不能据此推出历史铸发真实。正式入口应从空袋开始，或将续扫的状态和票袋绑定到已核的真实前缀。这不构成从空袋按相同输入全程重放的反例。
5. **其他范围。** EventTrack.clear 审查来源变更，stay 仍以可信事件流给出的事实为准。扫描对真实授权源是谁、是否漏拍、查表是否来自实机、真实时间流逝均无独立认证。发单结论仅限被消费的前缀。对未消费未来不作保证。对计划与世界的重放还需注意 Faithful 带有实收日志答复相符这一前件。

## 复验

在依赖已编译且模块路径就绪的目录运行下列命令，第一参数为本文路径。已用 Lean 4.30.0 经标准输入核验三个匿名例，退出码 0、无诊断。

    sed -n '/^```lean$/,/^```$/{/^```/d;p;}' "$1" | lean -j2 --stdin

```lean
import PulseRun

open PulseRun SeriesWatch CurrentRead

example :
    let d : Domain := ⟨[0],by decide,5,3,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => some ⟨1,8,.leaf ⟨1,[]⟩⟩,fun _ => none,0⟩
    let a : Permit := ⟨7,1,6,[0],[]⟩
    let pulse := fun (t : Nat) (b : Permit) => (⟨⟨t,[],by simp,.stay⟩,b,[1],true⟩ : Pulse)
    let first := pulse 2 a
    let second := pulse 3 a
    let moved := pulse 3 {a with clock := 2}
    let b := ObserveValue.exampleCase.terms
    let p : LawfulTree.Plan := .ask 0 (.finish 1) (.finish 2)
    let go := scan d b s p []
    (go [first]).exit = .short ∧
    (go [first,second]).exit = .issue 1 ∧
    (go [first,moved]).exit = .stale ∧
    (go [first,moved]).log = [(0,true)] ∧
    (go [first,moved]).times = [2,3] ∧
    (scan d b s (.finish 1) [] [moved]).exit = .issue 1 ∧
    (go [first,{second with orders := []}]).exit = .blocked := by
  decide +kernel

example :
    let d : Domain := ⟨[0],by decide,5,3,.atomic,fun _ => none,fun _ => none⟩
    let rule : Watch19.Rule :=
      ⟨1,8,.test 4 (some 8) (.leaf ⟨0,[]⟩) (.leaf ⟨1,[]⟩)⟩
    let s : Source := ⟨fun _ => some rule,fun _ => none,0⟩
    let a : Permit := ⟨7,1,6,[0],[4]⟩
    let tick := fun (t v : Nat) (on : Bool) =>
      (⟨⟨t,[(4,some v)],by simp,.stay⟩,a,[1],on⟩ : Pulse)
    let x := tick 1 1 true
    let y := tick 2 1 false
    let z := tick 3 1 true
    let changed := tick 2 2 false
    let revoked := {y with permit := {a with facts := []}}
    let next := post d s x
    let endAt := fun q => post d (post d next q) z
    let p : LawfulTree.Plan := .ask 0 (.finish 1) (.finish 2)
    let go := scan d ObserveValue.exampleCase.terms s p []
    (go [x,y,z]).exit = .issue 1 ∧
    (go [x,z]).exit = .issue 1 ∧
    (go [x,changed,z]).exit = .stale ∧
    (go [x,revoked,z]).exit = .stale ∧
    (go [x,changed,z]).rows.length = 2 ∧ (go [x,revoked,z]).times = [1] ∧
    (view d next a 1 0).map Token.bit = some true ∧
    (view d (post d next changed) a 2 0).map Token.bit = some true ∧
    view d next a 1 0 = view d (endAt changed) a 3 0 ∧
    view d next a 1 0 = view d (endAt revoked) a 3 0 := by
  decide +kernel

example :
    let d : Domain := ⟨[0],by decide,5,3,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => some ⟨1,8,.leaf ⟨1,[]⟩⟩,fun _ => none,0⟩
    let a : Permit := ⟨7,1,2,[0],[]⟩
    let x : Pulse := ⟨⟨1,[],by simp,.stay⟩,a,[1],true⟩
    let later := fun (t : Nat) =>
      (⟨⟨t,[],by simp,.stay⟩,{a with last := 10},[1],true⟩ : Pulse)
    let missing := {later 2 with event := ⟨2,[],by simp,.externalSheet 91⟩}
    let b := ObserveValue.exampleCase.terms
    let p : LawfulTree.Plan := .ask 0 (.finish 1) (.finish 2)
    let go := scan d b s p []
    let held := (go [x]).reads
    let forged := held.map fun u => {u with expiry := 10}
    (go [x,later 2]).exit = .issue 1 ∧
    (go [x,later 3]).exit = .stale ∧
    (go [x,missing]).exit = .stale ∧
    (go [x,later 1]).exit = .stale ∧
    (scan d b (post d s x) (.finish 1) held [later 3]).exit = .stale ∧
    (scan d b (post d s x) (.finish 1) forged [later 3]).exit = .issue 1 := by
  decide +kernel
```
