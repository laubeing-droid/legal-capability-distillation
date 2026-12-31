import RelayTrial

open BatchCases TaskBridge BookClosure ActionBank
open RelayGate RelayPrice RelayJoint
open RouteCharge (autoPlan)
open RelayTrial (s)

-- Hold the independently supplied endpoint, packet identity and group
-- position fixed. The meter below is a separate audit, never the executor.
private def checkPacket (name : String) (t : Task) (d : Packet) (ps : List RawReply.Proof)
    (r : Rule) (x : Rate) : IO Unit := do
  let p := autoPlan
  let a := IndexedGate.execute p s t 0 3 d ps tariff
  let b := execute r p s t 0 3 d ps tariff
  if a != b then throw (IO.userError "different ordered events")
  if let some xs := b then
    if xs != events then throw (IO.userError "unexpected sequence")
  let z := audit x r p s t 0 3 d
  let base := CallPlan.invoice (retained x) p s t 0 3 d true
  let old := RelayPrice.total x r p s t 0 3 d false
  let new := RelayPrice.total x r p s t 0 3 d true
  if old != base + x.oldRest + z.cost false || new != base + x.newRest + z.cost true then
    throw (IO.userError "subtotals differ")
  let (visits,probe,rows,tags) :=
    match CallPlan.resolve s t 0 3 d with
    | none => ("-","-",0,0)
    | some w =>
      let js := CallPlan.calls t w d
      let trace := if js.isEmpty then "-" else String.intercalate "|" (js.map fun j =>
        (if j.2 then "L" else "T") ++ toString j.1)
      if share r p d && GroupReuse.attempted p t w d then
        let m := GroupBill.meter t d.last
        (trace,if m.1 then "hit" else "miss",m.2.1,m.2.2)
      else (trace,"-",0,0)
  let nums := [rows,tags,x.receipts.copy,x.receipts.push,base,z.oldGroup,z.newGroup,
    z.oldHistory,z.newHistory,z.route,x.oldRest,x.newRest,old,new]
  IO.println (String.intercalate "," ([name,toString a.isSome,toString b.isSome,visits,probe]
    ++ nums.map toString))

private def postdated : Task :=
  {business with inputs := fun w => business.inputs w ++
    (if w 0 && w 1 then List.replicate 96 (9,TrialCases.tick 9 [] false) else [])}

private def runAll : IO Unit := do
  IO.println ("case,old_pass,new_pass,cuts,probe,rows,tags,copy,push,base,old_group,new_group," ++
    "old_receipts,new_receipts,route,old_extra,new_extra,old_quote,new_quote")
  let x := quote 1 0
  let price := fun name rule fee => checkPacket name business packet proofs rule fee
  price "complete" automatic x
  price "no_copy" automatic (quote 0 0)
  price "receipt_only" {automatic with groupAt := none} x
  price "group_only" {automatic with receiptAt := none} x
  price "both_off" ordinary x
  price "low_volume_fallback" ⟨some 9,some 7⟩ x
  price "tie" automatic (quote 1 96)
  price "above" automatic (quote 1 97)
  price "expensive_write" automatic {x with receipts := {x.receipts with push := 50}}
  let fixed := fun name t d => checkPacket name t d proofs automatic x
  fixed "nonselected_late" GroupBill.late packet
  fixed "revoked_at_2" GroupBill.revoked packet
  fixed "clock_change" {business with currentPermit := fun n =>
    {(business.currentPermit n) with epoch := 2}} packet
  fixed "scope_change" {business with scope := {business.scope with version := 3}} packet
  fixed "missing_tail" business EndWitness.d8
  fixed "inferred_limit" business EndWitness.d7
  fixed "no_authority" {business with currentOrders := fun _ => []} packet
  fixed "bad_line" business {packet with statement := [{DispatchBook.line retry with key := j}]}
  fixed "wrong_key" business {packet with left := events.take 7 ++ [{echo with key := j}], right := copies.take 3}
  fixed "wrong_uid" business {packet with left := events.take 7 ++ [{echo with op := .confirm 99}], right := copies.take 3}
  fixed "tight_budget" {business with budget := 271} packet
  checkPacket "no_proofs" business packet [] automatic x
  fixed "postdated" postdated packet
  checkPacket "postdated_no_copy" postdated packet proofs automatic (quote 0 0)
  fixed "projected" (Horizon.restrict postdated 8) packet

#eval runAll
