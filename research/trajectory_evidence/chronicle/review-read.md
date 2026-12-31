# 当前读取与旧票的独立反审

核读 `CurrentRead`、`PulseRun` 与 `EpochProof`。以下五组检验使用公开合成输入。前两组量化任意隐藏值，第四组量化任意世界补全。没有外部权限系统、真实事件流或宿主审计结果。

1. **多层拒绝传播。** 读取 4、5 后，键 9 未获准就停。任意改变 9 的值、调整无关许可、重复登记已读键，都不改变拒绝前缀。仅授权 4 和 9 时先停在 5，不能跨过中间缺权去读取 9。此处与 `access`、`sameAttempt`、`boundary` 一致。最后一个定理比较的是全知参照路径，不要求实际读取被阻断的值。
2. **隐藏值与规则内容。** 当前路径只读 10。任意改变休眠键 77 的值都不影响令牌，但令牌可投影出含 77 和测试常数 314 的整棵树。`hidden` 假定可读槽位的规则相同。若规则本身也需保密，须另核静态内容的披露权。当前证明也没有覆盖计时或物理侧信道。
3. **两个槽的权限累计。** 第一拍只授权事实 10，第二拍要读 11，末拍发单。若第二拍保有 10 但缺 11，当前提问被挡。若有 11 却缺 10，先前旧票失效。两个问题均成功后，末拍撤销任何一个事实许可都会失效。水位 5、许可截止 7 的控制组可在 5、6、7 成功。`view` 在 4 仍能给出同一令牌，`scan` 在更新前以旧水位拒绝 4。时间 8 首次提问没有可用读取，持有旧票到 8 则在复查时失效。不能用更新后水位回验本拍，否则已推进至下一时刻。
4. **任意隐藏世界。** 通过 `checked` 和 `coherent` 取得真实选路的末拍，再还原对所有隐藏补全均相同的行动 7 及两项日志。槽 4 虽获槽位许可，所需事实 12 未获准，故在数学补全中仍等于外给位。改跑另一棵询问 4 的树，结果即可随补全改变。补全不会给原扫描器增加读取权，也不保证别的计划或未知世界的业务后果。
5. **同答、同读取记录也会过期。** 时刻 6 发票，时刻 7 的静默拍保持事实与权限不变。摄入时原票仍鲜活，消费截止 7 后只剩 8，答复位和读取日志未变，完整旧票却失效。由 `broken` 验得这一前缀不可能发单，8 的后续动作未被消费。`crossing` 和 `every` 在每一拍消费后复核，不能靠终态一致替代，也不能从这两个命题单独推出同拍摄入瞬间的复核。历史凭据须有可信起点，事件到达顺序和完整性需独立取证。

## 本地内核回读

- `CurrentRead.lean` 初审 SHA-256　`0cd38e460554069a0fda517aa67732c7bfb2e6c3077b6e444b640a0b5923410a`
- `CurrentRead.lean` 终版 SHA-256　`918613dddf582822db640dcae95fc145ce1aaf66d6aa1f27727436b1bcf26425`。仅删除文件末尾的一个空行，以下代码块已在终版重放。
- `EpochProof.lean` SHA-256　`1e4ec9ed67c5c27e11f457cdd608c595b3e6519e14fe456b8514f09342d383a9`
- 代码块正文含末行换行 SHA-256　`c1273668d492b91104b19f3aa157bbdecb1dd5d3be74ff450d2258a4b84bed26`

在已编译依赖的搜索路径下，将唯一代码块正文交给 `lean -j2 --stdin`。Lean 4.30.0，退出码 0，无诊断。

```lean
import EpochProof
open Watch19 CurrentRead PulseRun EpochProof
open SeriesWatch (Source Domain)
open LawfulTree (Terms Plan)

example (secret : Option Nat) :
    let env : Env := fun k => if k = 4 then some 2 else if k = 9 then secret else none
    let yes : Tree := .leaf ⟨1,[]⟩
    let no : Tree := .leaf ⟨0,[]⟩
    let p := Tree.test 4 (some 2) (.test 5 none (.test 9 none yes no) no) no
    walk [4,5] env p = .stop [⟨4,some 2,some 2⟩,⟨5,none,none⟩] 9 ∧
    walk [5,11,4,5] env p = walk [4,5] env p ∧
    walk [4,9] env p = .stop [⟨4,some 2,some 2⟩] 5 ∧
    (walk [4,5,9] env p).denied = none := by
  intro env yes no p
  refine ⟨rfl,rfl,rfl,?_⟩
  cases secret <;> rfl

example (secret : Option Nat) :
    let d : Domain := ⟨[2],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let a : Permit := ⟨5,4,7,[2],[10]⟩
    let tree := Tree.test 10 none (.leaf ⟨1,[]⟩)
      (.test 77 (some 314) (.leaf ⟨0,[]⟩) (.leaf ⟨1,[]⟩))
    let s : Source := ⟨fun _ => some ⟨1,6,tree⟩,fun k => if k = 77 then secret else none,5⟩
    let tok := view d s a 5 2
    tok.map (fun t => t.rule.body) = some tree ∧
    tok.map (fun t => t.frame.log.map ReadSupport.Visit.key) = some [10] ∧
    tok = view d {s with facts := fun _ => none} a 5 2 ∧
    tok = view d s a 4 2 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

example :
    let d : Domain := ⟨[2,3],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let b : Terms := ⟨[7,8],[2,3],[2,3],fun _ => 0,fun _ => 0⟩
    let p : Plan := .ask 2 (.ask 3 (.finish 7) (.finish 8)) (.finish 8)
    let s : Source := ⟨fun k => some ⟨1,6,.test (k+8) none
      (.leaf ⟨1,[]⟩) (.leaf ⟨0,[]⟩)⟩,fun _ => none,5⟩
    let pulse := fun t keys => (⟨⟨t,[],by decide,.stay⟩,⟨5,4,7,[2,3],keys⟩,[7,8],true⟩ : Pulse)
    let f := pulse 5 [10]
    let g := pulse 6 [10,11]
    let h := pulse 7 [10,11]
    let run := fun xs => scan d b s p [] xs
    (run [f,g,h]).exit = .issue 7 ∧
    (run [f,pulse 6 [10],h]).exit = .blocked ∧
    (run [f,pulse 6 [11],h]).exit = .stale ∧
    (run [f,g,pulse 7 [11]]).exit = .stale ∧
    (run [f,g,pulse 7 [10]]).exit = .stale ∧
    (run [pulse 4 [10],g,h]).exit = .stale ∧
    (run [pulse 8 [10]]).exit = .blocked ∧
    (run [f,g,pulse 8 [10,11]]).exit = .stale ∧
    view d s f.permit 4 2 = view d s f.permit 5 2 ∧
    (run [f,g,h]).log = [(2,true),(3,true)] := by
  decide +kernel

example (other : Frontier17.World) :
    let d : Domain := ⟨[2,3,4],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let b : Terms := ⟨[7,8],[2,3,4],[2,3,4],fun _ => 0,fun _ => 0⟩
    let q : Plan := .ask 4 (.finish 7) (.finish 8)
    let p : Plan := .ask 2 (.ask 3 (.finish 7) q) q
    let s : Source := ⟨fun k => some ⟨1,6,.test (k+8) none
      (.leaf ⟨1,[]⟩) (.leaf ⟨0,[]⟩)⟩,fun _ => none,5⟩
    let pulse := fun t keys => (⟨⟨t,[],by decide,.stay⟩,⟨5,4,7,[2,3,4],keys⟩,[7,8],true⟩ : Pulse)
    let h := pulse 7 [10,11]
    let xs := [pulse 5 [10],pulse 6 [10,11],h]
    let r := scan d b s p [] xs
    let t := (TimedLog.replay d s r.events).2.base
    let y := complete d t h other
    r.exit = .issue 7 ∧ y 4 = other 4 ∧
    LawfulTree.run y p = (7,[(2,true),(3,true)]) ∧
    LawfulTree.run y q = (if other 4 then 7 else 8,[(4,other 4)]) := by
  intro d b q p s pulse h xs r t y
  have ok : r.exit = .issue 7 := rfl
  have endorsement := coherent d b s p r 7 (checked d b s p [] xs 7 ok)
  obtain ⟨pre,x,eq,_,all⟩ := endorsement
  have last : r.rows.getLast? = some (h,none) := rfl
  rw [eq] at last
  have same : x = h := by simpa using last
  subst x
  refine ⟨ok,rfl,all other,?_⟩
  have bit : y 4 = other 4 := rfl
  simp only [q,LawfulTree.run,bit]
  cases other 4 <;> rfl

example :
    let d : Domain := ⟨[2],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let b : Terms := ⟨[7,8],[2],[2],fun _ => 0,fun _ => 0⟩
    let p : Plan := .ask 2 (.finish 7) (.finish 8)
    let a : Permit := ⟨5,4,8,[2],[10]⟩
    let rule : Rule := ⟨1,6,.test 10 none (.leaf ⟨1,[7,8]⟩) (.leaf ⟨0,[]⟩)⟩
    let s : Source := ⟨fun _ => some rule,fun _ => none,5⟩
    let pulse := fun t turn => (⟨⟨t,[],by decide,.stay⟩,a,[7,8],turn⟩ : Pulse)
    let f := pulse 6 true
    let g := pulse 7 false
    let token : Token := ⟨5,4,2,rule,ReadSupport.record s.facts rule.body⟩
    let old : Ticket := ⟨token,6,8⟩
    let xs := [f,g,pulse 8 true]
    let r := scan d b s p [] xs
    let prev := post d s f
    let next := post d prev g
    fresh d (SeriesWatch.intake d prev g.event) g old = true ∧
    fresh d next g old = false ∧
    (view d next a 7 2).map Token.bit = some token.bit ∧
    (view d next a 7 2).map (fun t => t.frame.log) = some token.frame.log ∧
    (view d next a 7 2).map (fun t => t.frame.value.deadlines) = some [8] ∧
    r.exit = .stale ∧ r.used.length = 2 ∧ ∀ i, r.exit ≠ .issue i := by
  intro d b p a rule s pulse f g token old xs r prev next
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  exact broken d b s p xs [(f,some old)] [] g none old rfl List.mem_cons_self rfl
```
