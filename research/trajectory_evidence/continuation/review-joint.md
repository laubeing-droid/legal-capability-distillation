# 独立反审　动态读集、策略与日记

核读 `AuditTrace` 与 `PolicyDiary` 的定义、归纳和调用点。下列六组匿名检验使用公开定义及合成输入，不接真实服务。

1. **缓存导入。** `bound` 把版本、族、叶和逐条读取一起对照给定源。`accepted` 只量化 `d.ids`，由内容重建订阅。旧版本和旧族单独篡改均被拒，域外错误不影响导入。扩大域需重新核验。源身份、规则原件及其发布授权须独立固定。
2. **时钟回拨。** 同一缓存配 `floor=15` 和 `floor=0` 均通过。时间 12 的写入在前者被拒、后者被采纳。在线归纳依赖连续传递上一步残态，不能凭缓存恢复时钟。跨重启须另行保存可信下界及已消费源。
3. **静态与动态。** 修改未进入的分支引用时，静态索引写 1 行，动态命中 0 行，两方快照相等。`consumed` 连接活跃叶的时限消费与日志更新，`preserved` 依赖正确旧缓存和订阅，`chain` 用逐帧归纳对齐快照。命中数没有计入轮询、索引重建、裁剪、快照及回读成本。`joined` 的路径费与查问费也未为这些操作报价。
4. **旧入口的上限。** 在 `exampleCase`，入选策略由两个世界取得相反回执和不同命令。常值编码器却可生成完全相同的两帧。两种求值都接受时间 7、拒绝时间 6，故仍满足 `matched`，只有一项 `ticks`。该性质只核对按给定帧回放的一致性。
5. **严格入口有真实限制。** 费用与时延为零的合成例中，重复查询策略确实入选 `offer`，真分支连续产生相同键值。固定 `Encoder.response` 两次出同帧，违反 `recover` 要求的严格时间序。此路径对任意域、初态、编码器和读者均被 `checked` 拒绝。`release` 仅筛选已入选策略，未在所有可回读者中重新求最优，拒绝也不能证明业务不可达。
6. **严格入口有通过例，也有覆盖边界。** 同一固定解码器对两种世界可回读，`release` 返回单个 `informed`。分别改为错误标签、提交回拨都导致空集。再让提交帧多写键 25，读者只验首项，仍放行，最终事实多出 88。`noCollision` 对同一配置、同一读者、两条均通过且完整帧相同的路径保证日志和动作相同。`certified` 将回读和逐帧推进接到表内策略、命令及工作记录。该例的工作列表为空，未验证实际工具效果。须独立核准编码和解码约定、整个事实变更集及来源、外部回执、时钟和副作用。标签完全可回读不能授予额外写权限。

## 复跑记录

在已编译模块的搜索路径下，取下方代码块正文含末行换行，送入 `lean -j2 --stdin`。Lean 4.30.0，退出码 0，无诊断。SHA-256 如下。

- `AuditTrace.lean`　`b74c58843d037b1c67a8eeb06d343868bc01d147d01df8630a5fa983cfdbb349`
- `PolicyDiary.lean`　`091fb9a42f7a66027347d148743c10a20239aad6647ef1ced0fcd4d52fac9584`
- 匿名代码块　`f2ca0d2121e0aa2beac2932cad9bdbd23c83de73d7f6bd502741e642402385c8`

```lean
import PolicyDiary
open Watch19 ReadSupport SeriesWatch AuditTrace PolicyDiary

example :
    let d : Domain := ⟨[0],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let p : Tree := .test 1 none (.leaf ⟨9,[3]⟩) (.leaf ⟨9,[8]⟩)
    let s : Source := ⟨fun _ => some ⟨8,42,p⟩,fun _ => none,0⟩
    let m := fun v f : Nat => (fun _ => some ⟨v,f,record s.facts p⟩ : Memo)
    let off : Memo := fun i => if i = 0 then m 8 42 i else none
    (restore d s (m 7 42)).isSome = false ∧
    (restore d s (m 8 41)).isSome = false ∧
    (restore d s (m 8 42)).isSome = true ∧
    (restore d s off).isSome = true ∧ slot s 1 off = false ∧
    ((restore d s off).map fun j => (j.subs 41,j.subs 42)) = some ([],[0]) := by
  decide +kernel

example :
    let d : Domain := ⟨[0],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => some ⟨8,42,.leaf ⟨1,[]⟩⟩,fun _ => none,15⟩
    let past := {s with floor := 0}
    let m := (start d s).memo
    let f : Input := ⟨12,[(7,some 9)],by simp,.stay⟩
    (restore d s m).isSome = true ∧ (restore d past m).isSome = true ∧
    (fullStep d s f).2.advanced = false ∧ (fullStep d s f).1.facts 7 = none ∧
    (fullStep d past f).2.advanced = true ∧ (fullStep d past f).1.facts 7 = some 9 := by
  decide +kernel

example :
    let d : Domain := ⟨[0],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let p : Tree := .test 1 none (.leaf ⟨9,[]⟩)
      (.test 2 none (.leaf ⟨7,[]⟩) (.leaf ⟨6,[]⟩))
    let s : Source := ⟨fun _ => some ⟨8,42,p⟩,fun _ => none,0⟩
    let f : Input := ⟨12,[(2,some 9)],by simp,.stay⟩
    let dyn := advance d s (start d s) f
    let ref := incremental d (openAt d s) f
    dyn.2 = [] ∧ (ref.2.cost.map Count.writes) = some 1 ∧
    photo d (project dyn.1.memo) = ref.2.snapshot := by
  decide +kernel

open ObserveValue
example :
    let d : Domain := ⟨[0],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => some ⟨8,42,.test 0 (some 1)
      (.leaf ⟨1,[]⟩) (.leaf ⟨0,[]⟩)⟩,fun _ => none,0⟩
    let e : Encoder := ⟨fun _ => ⟨7,[(0,some 0)],by simp,.stay⟩,
      fun _ _ => ⟨6,[(9,some 99)],by simp,.stay⟩⟩
    let a := LawfulTree.run (fun _ => false) informed
    let b := LawfulTree.run (fun _ => true) informed
    let fs := entries exampleCase e b
    let x := drive (incremental d) (openAt d s) fs
    informed ∈ RiskValue.offer exampleCase 1 ∧
    a = (0,[(0,false)]) ∧ b = (1,[(0,true)]) ∧
    LawfulTree.execute exampleCase.terms (fun _ => false) informed = some a ∧
    LawfulTree.execute exampleCase.terms (fun _ => true) informed = some b ∧
    (exampleCase.command a.1).1 ≠ (exampleCase.command b.1).1 ∧
    entries exampleCase e a = fs ∧
    matched d s fs ∧
    x.1.map Note.advanced = [true,false] ∧ ticks x.1 = [7] ∧
    x.2.base.facts 0 = some 0 ∧ x.2.base.facts 9 = none := by
  refine ⟨by decide +kernel,rfl,rfl,rfl,rfl,by decide +kernel,rfl,?_,by decide +kernel⟩
  exact chosen _ _ _ _ _ (selects _ _ _ (fun _ => true))

example :
    let a : LawfulTree.Terms := ⟨[2],[0],[0],fun _ => 0,fun _ => 0⟩
    let c := {exampleCase with terms := a}
    let p : LawfulTree.Plan := .ask 0 (.ask 0 (.finish 2) (.finish 2)) (.finish 2)
    let r := LawfulTree.run (fun _ => true) p
    p ∈ RiskValue.offer c 2 ∧ r = (2,[(0,true),(0,true)]) ∧
    ∀ d s e dec, checked d s c e dec r = false := by
  intro a c p r
  refine ⟨by decide +kernel,rfl,?_⟩
  intro d s e dec
  apply Bool.eq_false_iff.mpr
  intro pass
  have ticks' := (recover d s c e dec r pass).2.2
  have eq : (notes d s c e r).map Note.frame = entries c e r :=
    (chosen d s _ _ _ (selects c e p (fun _ => true))).1
  have key := congrArg (List.map Input.time) eq
  simp only [List.map_map,Function.comp_def] at key
  rw [key] at ticks'
  simp [entries,r,p,LawfulTree.run] at ticks'

example :
    let d : Domain := ⟨[0],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => some ⟨8,42,.test 0 (some 1)
      (.leaf ⟨1,[]⟩) (.leaf ⟨0,[]⟩)⟩,fun _ => none,0⟩
    let e : Encoder := ⟨fun a => ⟨7,[(0,some (if a.2 then 1 else 0))],by simp,.stay⟩,
      fun i _ => ⟨8,[(9,some i)],by simp,.stay⟩⟩
    let dec : Decoder := fun f => match f.facts with
      | (0,some b)::_ => some (.answer (0,b == 1))
      | (9,some i)::_ => some (.request i ([i],[]))
      | _ => none
    let flat : Encoder := {e with response := fun _ => e.response (0,false)}
    let slow : Encoder := {e with submit := fun i cmd => {e.submit i cmd with time := 6}}
    let extra : Encoder := {e with submit := fun i _ =>
      ⟨8,[(9,some i),(25,some 88)],by simp,.stay⟩}
    let b := LawfulTree.run (fun _ => true) informed
    let result := fun g => (drive (incremental d) (openAt d s)
      (entries exampleCase g b)).2.base.facts 25
    release d s exampleCase e dec 1 = [informed] ∧
    release d s exampleCase flat dec 1 = [] ∧
    release d s exampleCase slow dec 1 = [] ∧
    release d s exampleCase extra dec 1 = [informed] ∧
    result e = none ∧ result extra = some 88 := by
  decide +kernel
```
