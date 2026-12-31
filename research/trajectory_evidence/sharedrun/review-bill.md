# 发单与回执的独立反审

逐件读 `DispatchBook` 与 `ReceiptGate`，另对照 `ActionBank.decideStep`、`SlotProtocol.wire`、`EventOrder.close` 与 `BookClosure` 的入口。以下六例均为合成有限输入。最初直接对非空排序求判定时内核没有化简通用归并排序。第二例改用标准库的分割、归并和有序列等式，第六例用有序列等式与入口定理，其余由内核直接判定。未绕开排序。下段从源码单独提取后经 Lean 4.30.0 的 `-j2 --stdin` 核验，无诊断。

1. **金额相同仍会漏行。** 两项同价，把第一项再报一次并删去第二项，总额相同仍被 `agrees` 拒绝。保留各行只调换顺序可过，改工作者或改成一增一减均拒。该例特意使同一四字段地址出现两个载荷。局部对账区分完整键，联合名单还要求每个地址只绑定一个载荷，故整份名单不能通过。
2. **独立出账后合并无法撤销重发。** 两端本地都发出且各有匹配确认，按物理序号闭合后先发的一项占住唯一等待位，后发的一项不获准。拼接两地发单账会被拒。若只报第一项，单派发账和协议效果检验都可通过，第二项回执仍在全流内。`inspect` 拒绝这条无对应全局发送的确认，联合 `check` 一并拒绝。单用投影会静默丢掉该行。
3. **更代重试和重复回执。** 原件先确认无效应，再新发并成功。两个报价均应计。晚来的旧代同处置回声若仍有效可以保留，不增加失败次数。无效、相反处置或错误代次的回声均拒。回声可来自不同工作者，来源身份和有效位的真实性另需证据。
4. **全域漏计。** 两个不同地址都发生发单和确认，仅传第一个键，局部对账可认 6，全量应为 12。按全域检查，漏键的名单失败，补齐两键与两项对账后通过。这里直接复核了 `BookClosure.roster` 对此缺口的限制。
5. **账行不能代替完整事件。** 改过期点和证据费而保留相同发单字段，局部账行仍相等。同号原件对照会拒绝该冲突。重复传同一个登记键还会令局部账重复生成，故 `reconcile` 要求键和事件编号分别无重复。
6. **账外动作不能靠事后计算排除。** 两端各自处理都可能发出。合并后只给首项确认及首项外账，完整入口可过，账价为 14。若独立账源同时列出第二项，入口保留原包待核，已知收件和外账为 15，待核不能记为零。两种输入只改外账。若第二次实际发出却被外账和回执一同隐去，就没有足够信息发现。共有的先验原子受理、完整独立账与可靠外部凭据仍要由宿主提供。

```lean
import BookClosure

open ActionBank DispatchBook
open Protocol11 (Key)
open WorkUnion (bill)
open ReceiptGate (inspect)
open SlotProtocol (wire)

example :
    let k : Key := ⟨3,1,8,0,20⟩
    let j : Key := ⟨3,1,8,0,21⟩
    let a : Event := ⟨0,7,k,0,.offer k 9 6,true,2⟩
    let b : Event := ⟨1,8,j,0,.offer j 9 6,true,2⟩
    let wrong := [line a,line a]
    bill Line.paid wrong = bill Line.paid (invoice [k,j] [a,b]) ∧
    BookClosure.roster [k,j] [a,b] = false ∧
    agrees [k,j] [a,b] wrong = false ∧
    agrees [k,j] [a,b] [line b,line a] = true ∧
    agrees [k,j] [a,b] [line a,{line b with worker := 7}] = false ∧
    agrees [k,j] [a,b] [{line a with paid := 7},{line b with paid := 5}] = false := by
  decide +kernel

example :
    let k : Key := ⟨3,1,8,0,20⟩
    let a : Event := ⟨0,7,k,0,.offer k 9 6,true,2⟩
    let b : Event := ⟨1,8,k,0,.offer k 9 6,true,2⟩
    let x : Event := ⟨2,8,k,0,.confirm 1,true,1⟩
    let y : Event := ⟨3,7,k,0,.confirm 0,true,1⟩
    let l := [a,y]
    let r := [b,x]
    let xs := [a,b,x,y]
    EventOrder.close 4 l r = some xs ∧
    inspect [] l = true ∧ inspect [] r = true ∧
    sends [k] l = [a] ∧ sends [k] r = [b] ∧ sends [k] xs = [a] ∧
    agrees [k] xs (invoice [k] l ++ invoice [k] r) = false ∧
    agrees [k] xs [line a] = true ∧
    Scope17.release .quiet .effect [k] (wire k {} xs) = true ∧
    inspect [] xs = false ∧ BookClosure.check [k] ⟨4,l,r,[line a],0⟩ xs = false := by
  intro k a b x y l r xs
  refine ⟨?_,by decide +kernel⟩
  have m : WorkUnion.merge Event.serial [a,y] [b,x] = some [a,y,b,x] := by decide +kernel
  have h : [a,y,b,x].mergeSort EventOrder.le = [a,b,x,y] := by
    rw [List.mergeSort.eq_3,List.MergeSort.Internal.splitInTwo_fst,List.MergeSort.Internal.splitInTwo_snd]
    simp only [show ([a,y,b,x].length + 1) / 2 = 2 by decide +kernel,
      List.take_succ_cons,List.drop_succ_cons,List.take_zero,List.drop_zero]
    change ([a,y].mergeSort EventOrder.le).merge ([b,x].mergeSort EventOrder.le) EventOrder.le = _
    rw [List.mergeSort_of_pairwise (by decide +kernel),List.mergeSort_of_pairwise (by decide +kernel)]
    simp [EventOrder.le,a,b,x,y]
  change EventOrder.close 4 [a,y] [b,x] = some [a,b,x,y]
  simp [EventOrder.close,m,h,a,b,x,y]
  decide +kernel

example :
    let k : Key := ⟨3,1,8,0,20⟩
    let a : Event := ⟨0,7,k,0,.offer k 9 6,true,2⟩
    let b : Event := ⟨1,7,k,0,.clear 0,true,1⟩
    let c : Event := ⟨2,8,k,1,.offer k 9 6,true,2⟩
    let d : Event := ⟨3,8,k,1,.confirm 2,true,1⟩
    let old : Event := ⟨4,9,k,0,.clear 0,true,1⟩
    let xs := [a,b,c,d]
    inspect [] (xs ++ [old]) = true ∧
    inspect [] (xs ++ [{old with valid := false}]) = false ∧
    inspect [] (xs ++ [{old with op := .confirm 0}]) = false ∧
    inspect [] (xs ++ [{old with gen := 1}]) = false ∧
    agrees [k] xs [line a,line c] = true ∧
    agrees [k] xs [line c] = false ∧
    (picks k .failed {} (xs ++ [old])).length = 1 ∧
    (picks k .success {} (xs ++ [old])).length = 1 := by
  decide +kernel

example :
    let k : Key := ⟨3,1,8,0,20⟩
    let j : Key := ⟨3,1,9,0,21⟩
    let a : Event := ⟨0,7,k,0,.offer k 9 6,true,2⟩
    let b : Event := ⟨1,8,j,0,.offer j 9 6,true,2⟩
    let x : Event := ⟨2,8,j,0,.confirm 1,true,1⟩
    let y : Event := ⟨3,7,k,0,.confirm 0,true,1⟩
    let xs := [a,b,x,y]
    BookClosure.roster [k] xs = false ∧ BookClosure.roster [k,j] xs = true ∧
    BookClosure.check [k] ⟨4,xs,[],[line a],0⟩ xs = false ∧
    BookClosure.check [k,j] ⟨4,xs,[],[line b,line a],0⟩ xs = true ∧
    inspect [] xs = true ∧
    Scope17.release .atomic .effect [k] (wire k {} xs) = true ∧
    agrees [k] xs [line a] = true ∧ agrees [k,j] xs [line a] = false ∧
    bill Line.paid (invoice [k] xs) = 6 ∧ bill Line.paid (invoice [k,j] xs) = 12 := by
  decide +kernel

example :
    let k : Key := ⟨3,1,8,0,20⟩
    let a : Event := ⟨0,7,k,0,.offer k 9 6,true,2⟩
    let b : Event := ⟨0,7,k,0,.offer k 1 6,true,8⟩
    line a = line b ∧ agrees [k] [a] [line b] = true ∧
    EventOrder.close 1 [a] [b] = none ∧
    agrees [k,k] [a] [line a,line a] = true ∧
    agrees [k] [a] [line a,line a] = false := by
  decide +kernel

example :
    let k : Key := ⟨3,1,8,0,20⟩
    let a : Event := ⟨0,7,k,0,.offer k 9 6,true,2⟩
    let b : Event := ⟨1,8,k,0,.offer k 9 6,true,2⟩
    let c : Event := ⟨2,7,k,0,.confirm 0,true,1⟩
    let xs := [a,b,c]
    let one : BookClosure.Packet := ⟨3,[a],[b,c],[line a],0⟩
    let two : BookClosure.Packet := ⟨3,[a],[b,c],[line a,line b],0⟩
    BookClosure.clear [k] one = some xs ∧ BookClosure.decideBook [k] two = .hold two ∧
    sends [k] [a] = [a] ∧ sends [k] [b,c] = [b] ∧
    BookClosure.check [k] one xs = true ∧
    BookClosure.check [k] two xs = false ∧
    BookClosure.outstanding two = 15 ∧
    BookClosure.total one xs = 14 := by
  intro k a b c xs one two
  have closed : EventOrder.close 3 [a] [b,c] = some xs := by
    have raw : WorkUnion.merge Event.serial [a] [b,c] = some xs := by decide +kernel
    have sorted : xs.mergeSort EventOrder.le = xs :=
      List.mergeSort_of_pairwise (by decide +kernel)
    simp only [EventOrder.close,raw,bind,Option.bind,sorted]
    decide +kernel
  refine ⟨(BookClosure.gate _ _ _).mpr ⟨closed,by decide +kernel⟩,?_,by decide +kernel⟩
  apply (BookClosure.held _ _).mpr
  exact .inr ⟨xs,closed,by decide +kernel⟩
```
