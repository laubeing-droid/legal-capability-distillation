import SlotJoint

open ActionBank BatchCases BookClosure TaskBridge
open IndexedGate (Plan)
open EndWitness (tag d7 d8)
open RouteCharge (autoPlan sample)
open CallPlan (invoice auth calls resolve)
open SlotJoint (quote)

-- The independent seal stays at the original business, group, row and limit.
-- Keep the same posted prices even on refusal for a tariff sensitivity test.
private def comparePacket (name : String) (t : Task) (d : Packet) (p : Plan)
    (hold cells : Nat) (ps : List RawReply.Proof) : IO Unit := do
  let s := tag business 0 3 packet
  let x := {quote hold with merge := sample cells}
  let a := FrontGate.execute s t 0 3 d ps tariff
  let b := IndexedGate.execute p s t 0 3 d ps tariff
  if a != b then throw (IO.userError "different ordered results")
  if let some xs := b then
    if xs != events then throw (IO.userError "unexpected event sequence")
  let old := invoice x p s t 0 3 d false
  let new := invoice x p s t 0 3 d true
  let (mode, before, after, visits, l, r) :=
    match resolve s t 0 3 d with
    | none => ("unresolved",0,0,"-",0,0)
    | some w =>
      let kind := match IndexedGate.route p d with
        | .gap => "gap" | .small => "small" | .space => "space" | .indexed => "indexed"
      let js := calls t w d
      let trace := if js.isEmpty then "-" else String.intercalate "|" (js.map fun j =>
        (if j.2 then "L" else "T") ++ toString j.1)
      (kind,RouteCharge.ordinary x.merge d,RouteCharge.selected x.merge p d,trace,
        (js.map (auth x t w false)).sum,(js.map (auth x t w p.shareLive)).sum)
  if old != outstanding d + x.common + before + l ||
      new != outstanding d + x.common + hold + after + r then
    throw (IO.userError "ledger mismatch")
  IO.println (String.intercalate "," [name,toString d.last,mode,toString p.shareLive,
    toString cells,toString hold,toString a.isSome,toString b.isSome,toString before,
    toString after,visits,toString l,toString r,toString old,toString new])

#eval show IO Unit from do
  IO.println ("case,limit,route,share,slot_rate,residual,old_pass,new_pass,old_join," ++
              "new_join,cuts,old_checks,new_checks,old_quote,new_quote")
  let run := fun name plan extra rate =>
    comparePacket name business packet plan extra rate proofs
  run "complete" autoPlan 7 1
  run "merge_only" {autoPlan with shareLive := false} 7 1
  run "expensive_join" autoPlan 7 20
  run "last_saving" autoPlan 7 32
  run "above_limit" autoPlan 7 33
  run "tie" autoPlan 258 1
  run "dearer" autoPlan 259 1
  run "space" {autoPlan with maxCells := 7} 7 1
  run "small" {autoPlan with minRows := 13} 7 1
  run "space_and_no_share" {autoPlan with maxCells := 7, shareLive := false} 7 1
  let fixed := fun name t d => comparePacket name t d autoPlan 7 1 proofs
  fixed "missing_echo" business d8
  fixed "guessed_limit" business d7
  fixed "early_clash" business
    {packet with left := firstTry::{firstTry with worker := 99}::packet.left}
  fixed "bad_key" business
    {packet with statement := [{DispatchBook.line retry with key := j}]}
  fixed "insufficient_rows" business {packet with left := []}
  fixed "revoked_at_2" {business with currentPermit := fun n =>
    {(business.currentPermit n) with slots := if n = 2 then [0,2] else [0,1]}} packet
  fixed "epoch_change" {business with currentPermit := fun n =>
    {(business.currentPermit n) with epoch := 2}} packet
  fixed "wrong_version" {business with scope := {business.scope with version := 3}} packet
  fixed "tight_budget" {business with budget := 271} packet
  comparePacket "missing_proofs" business packet autoPlan 7 1 []
