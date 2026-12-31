# 两种实现的数值交叉检查

先用独立的 [Python 表格](check_choice.md) 定义四行、两键和三条命令。这里将相同表格逐字段代入 Lean 已有接口。工作列表为空，表中路线收费全记入诊断项。四行按同样次序排列。编号 2 直接提交，单问树先读键 0，真时保守提交 2，假时提交 0。两问树在真臂继续读键 1，两键都真才执行 1。

零问、单问时重算整个最优集合。两问时只单独核查 Python 找到的最优树的风险、收益、四行问数、三个日程下能否交付及对照树。未在本段用 Lean 再枚举整个 864 组。另见 [ScopeCases](../../trajectory_verification/scope/ScopeCases.lean) 对另一张表中两棵不同最优树的完全证明。

费用上限 4，时间上限 6 时，完整树净分 8，风险 3/2 恰达上限。截止提前至 5 时，名义检查通过，第二问后的提交与路线尾时长不再合格。保持截止 6 而把时点改成 1、2、3，第二问在第 2 拍过早，两种改动均仍可交付单问树。

```lean
import ScopeCases
open LiveChoice LawfulTree RiskValue ObserveValue

def grid : Case :=
  {exampleCase with
    terms := ⟨[0,1,2],[0,1],[0,1],fun _ => 1,fun _ => 1⟩
    first := [fun _ => false,fun k => k == 0,fun k => k == 1,fun _ => true]
    facts := fun i => if i = 0 then [(0,false)] else if i = 1 then [(0,true),(1,true)] else []
    route := fun i _ =>
      let v := if i = 0 then 10 else if i = 1 then 18 else 5
      ⟨[i],true,v,v,1,if i = 1 then 2 else 1,0,[],[]⟩
    time := 6
    budget := 4
    damage := fun i _ => if i = 1 then 4 else 0
    exposure := fun k => if k = 1 then 1 else 0
    limit := 3/2}

def gridJob (n : Nat) : Job :=
  let d : SeriesWatch.Domain := ⟨[],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
  let s : SeriesWatch.Source := ⟨fun _ => none,fun _ => none,0⟩
  let a : FieldGate.Permit := ⟨9,[0,1,9],12⟩
  let v : FrozenOrders.Stamp := ⟨1,2,3,4⟩
  ⟨{grid with time := n},d,s,a,FrozenOrders.freeze v grid a,v⟩

def simple := Plan.ask 0 (.finish 2) (.finish 0)
def doubleAsk := Plan.ask 0 (.ask 1 (.finish 1) (.finish 2)) (.finish 0)

example :
    selectAll (gridJob 6) [1,3,5] 0 = [.finish 2] ∧
    selectAll (gridJob 6) [1,3,5] 1 = [simple] ∧
    worst grid (.finish 2) = 4 ∧ worst grid simple = 11/2 ∧
    worst grid doubleAsk = 8 ∧ risk grid doubleAsk grid.first = 3/2 ∧
    (grid.first.map fun w => (run w doubleAsk).2.length) = [1,2,1,2] := by
  decide +kernel

example :
    screen grid doubleAsk = true ∧ screen (gridJob 5).c doubleAsk = true ∧
    ready (gridJob 6) [1,3,5] doubleAsk = true ∧
    ready (gridJob 5) [1,3,5] doubleAsk = false ∧
    ready (gridJob 6) [1,2,3] doubleAsk = false ∧
    ready (gridJob 5) [1,3,5] simple = true ∧
    ready (gridJob 6) [1,2,3] simple = true := by
  decide +kernel
```
