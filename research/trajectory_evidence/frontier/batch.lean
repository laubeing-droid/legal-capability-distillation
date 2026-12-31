import FrontRates

open ActionBank BatchCases BookClosure EndWitness TaskBridge ScanCost

-- Evaluate the already defined interpreters. No choice is made from a
-- reference result. The equality check compares whole returned event lists.
private def checkPair (name : String) (t : Task) (d : Packet) (fee : Nat) : IO Unit := do
  let s := tag business 0 3 packet
  let p := FrontResult.prices fee
  let original := indexed t 0 3 d proofs tariff
  let fixed := pinned s t 0 3 d proofs tariff
  let faster := FrontGate.execute s t 0 3 d proofs tariff
  let a := meter false p s t 0 3 d proofs tariff
  let b := meter true p s t 0 3 d proofs tariff
  if fixed != faster || a.1 != fixed || b.1 != fixed then
    throw (IO.userError "different ordered result")
  let fields := [name, toString d.last, toString original.isSome, toString fixed.isSome,
    toString faster.isSome, toString a.2, toString b.2]
  IO.println (String.intercalate "," fields)

#eval show IO Unit from do
  IO.println "case,reported_limit,unbound,old_at_8,new_at_8,old_units,new_units"
  checkPair "complete" business packet 3
  checkPair "costly_retention" business packet 22
  checkPair "tight_budget" {business with budget := 271} packet 3
  checkPair "missing_echo" business d8 3
  checkPair "guessed_limit" business d7 3
  let altered := {packet with statement :=
                    [{DispatchBook.line retry with serial := 8}, DispatchBook.line firstTry]}
  checkPair "bad_serial" business altered 3
