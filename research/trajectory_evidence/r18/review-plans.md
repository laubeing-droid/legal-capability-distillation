# 交叉复核　组合输出量与补证计数

对照公开总板 8248416841，实读 `Triangle18`、`Increment18` 及对应说明。以下独立例子用相同 Lean 4.30 编译路径从标准输入核过，退出码 0。属于交叉检验输入，不计入候选分支新增声明。源文件 SHA256 分别为 `4ecdc720de62932794d1ea08c29022c344f610f8edc47a1750f756d36827bc7e` 和 `3eec5d3299359f3e26c27d31633fb6cafdb68ae5ac9701f397fbd547c2889f94`。

## 组合下界

1. 边编号是否重复是第一个核验点。原 `edge` 给每对相邻点唯一边号，`realized` 给每个边号至少一对端点。下方再查反向唯一性。同一边号至多对应一对无序端点。点和边都用组号与颜色编号确能各得 3n。
2. 极大只要求无严格独立超集，不预设基数最大。省去任一组仍可添加该组一点，同组选两个则相邻，双向推出每组选一。空图只有空集，不能以“零条顶点”推出“零条记录”。`plans` 逐层冠以互异首色，n=10 得 59,049 条。顶点展开体积 590,490 按逻辑序列计，共享后缀、差分编码、符号乘积、驻留峰值都需另算。
3. `complete` 只要求不遗漏。单组三角形的正常枚举前插入无效空行仍通过完整性检查，见下例。检查下界时允许额外记录是合理的。若以此验收交付，还得逐行检查正确性与重复。原 `tight` 另有逐行极大性，对任意外送列表则没有这一自动保证。
4. `expand` 以列表索引读取不同位置。按通常链表逐项取值，展开一条 n 点记录的取值遍历可能达到 n(n+1)/2 个位置。记录数和顶点单元数达到下界，仍不能据此断言该实现的求值时间达到同一下界。若所有槽均按一个顶点写一次计价，累计写量下界成立，但它不能单独充当总费用。
5. 共享容量二时，三个独立单位请求各两两可行，三者联合不可行。若向三组三角形附加同一容量二，原来的 27 条极大集全被筛掉，实际仍有 3×3²=27 条可行极大二元组合，先选删哪组再在余两组各选一。仅过滤旧极大集会漏全。若共享池改变，必须重核组合问题本身。

## 单规则与边际激活

1. 取第 0 号规则两次重复同一个正前提，第 1 号规则要求反值，输入编号序列 [0,0,1]。未知时共有五次前提出现，一个事实改变即可解锁两条第 0 号记录，得到 [0,0]。按每条缺件长度上限 1 删剪，两个正确候选都会丢失。故缺件出现数、可补证的不同键数、获得的不同规则数和新增案件成功数是四种不同计量。
2. 此时两个方向的缺件在并集里互相冲突。新真值能支持第 0 号，却不能同时满足整个并集，且第 1 号变死。行内合取、行间析取是给定同目标列表的条件，不能外推到必须共同满足的不同目标。
3. 第 0 号刚就绪但始终被第 1 号无条件攻击时，有限轮防卫仍不通过，见末例。与 `defenseGain` 的反方向合看，新增正面路径与新增防卫成立彼此都非充分条件。旧已知值变化或规则来源变更不在相容追加定理范围内。
4. `scanBill` 计的是出现项读取，索引生成和访问本身没有随之成为常数。若使用旧索引增量重查，还须确认倒排表覆盖全部新增和撤回所影响的规则及攻击上游。两份源码未承诺维护动态索引、识别真实材料或以线性扫描交付全部可行方案。

## 独立检查输入

```lean
import Triangle18
import Increment18

open Triangle18 in
example (e x y a b : Vertex) (u : joins e x y) (v : joins e a b) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have aux (f i j k : Colour) : i ≠ j → i ≠ f → j ≠ f → k ≠ f → k = i ∨ k = j := by
    cases f <;> cases i <;> cases j <;> cases k <;> decide
  have ha := aux _ _ _ _ u.2.2.1 u.2.2.2.1 u.2.2.2.2 v.2.2.2.1
  have hb := aux _ _ _ _ u.2.2.1 u.2.2.2.1 u.2.2.2.2 v.2.2.2.2
  unfold joins at u v
  cases x
  cases y
  cases a
  cases b
  grind

open Triangle18 in
example : complete 1 asSet ([]::enumerate 1) ∧ ¬ maximal 1 (asSet []) := by
  constructor
  · intro s h
    obtain ⟨y,m,r⟩ := (tight 1).1 _ h
    exact ⟨y,List.mem_cons_of_mem _ m,r⟩
  · intro full
    obtain ⟨c,p⟩ := ((saturation _ _).mp full).2 0 (by decide)
    exact List.not_mem_nil p

open Frontier17 Increment18 in
example :
    let s : Info := fun _ => none
    let t : Info := fun k => if k = 1 then some true else none
    let p : Premises := fun i =>
      if i = 0 then [(1,true),(1,true)] else [(1,false)]
    let ps := Increment18.alternatives p s [0,0,1]
    (scan s (p 0)).reads = 2 ∧ (scan s (p 0)).gaps.length = 2 ∧
    unlock ps t = [0,0] ∧ unlock (cap 1 ps) t = [] ∧
    covers t (ps.flatMap Prod.snd) = false ∧
    ready p t 0 = true ∧ live p t 1 = false := by
  decide +kernel

open Frontier17 Increment18 in
example :
    let s : Info := fun _ => none
    let t : Info := fun _ => some true
    let p : Premises := fun i => if i = 0 then [(1,true)] else []
    let g : Graph := fun i => if i = 0 then [1] else []
    gained p s t 0 = true ∧ secure g p t 1 0 = false := by
  exact ⟨rfl,rfl⟩
```
