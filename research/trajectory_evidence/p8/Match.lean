import P8Messages
import P8Timing
open P8Messages P8Timing

def edges (n : Nat) := ([(0,0),(0,1),(1,0),(1,1)] : List (Fin 2 × Fin 2)).filterMap fun p =>
  match n / 3 ^ (2*p.1.val+p.2.val) % 3 with
  | 0 => none
  | 1 => some (Edge.mk p.1 p.2 (1:Int))
  | _ => some (Edge.mk p.1 p.2 (-1:Int))

def state (h s : Nat) (i : Fin 2) : Hidden :=
  let r := h / (3^i.val) % 3
  ⟨decide (s / (2^i.val) % 2 = 1), (i.val:Int),decide (r = 1),decide (r = 2)⟩

def graph : IO Unit := do
  for n in List.range 81 do
    let es := edges n
    for h in List.range 9 do
      for s in List.range 4 do
        for k in List.range 4 do
          let r := compute node es (state h s) k
          for i in List.finRange 2 do
            let x := decode (atV r.1 i).value
            let c := x.1.getD 999
            let a := match x.2 with
              | .clear => 0
              | .openCase => 1
              | .veto => 2
            IO.println s!"g,{n},{h},{s},{k},{i.val},{c},{a},{r.2}"

def meterJobs : List Job :=
  [⟨0,0,0,0,false⟩,⟨1,2,0,4,true⟩,⟨3,0,1,6,false⟩,⟨0,1,7,2,true⟩,⟨2,1,1,0,true⟩]

def times : IO Unit := do
  for a in meterJobs do
    for b in meterJobs do
      for c in meterJobs do
        let js := [a,b,c]
        let z := finish (beginAt 2) js
        IO.println s!"t,{work js},{work (js.map speculate)},{z.kv},{z.released}"

def bb (s : Nat) (i : Nat) := decide (s / 2^i % 2 = 1)
def small (n : Nat) : P8Machine.Cell Bool (Fin 2) Bool :=
  ⟨fun s i => bb n (i.val+2*s.toNat),fun s i => bb n (4+i.val+2*s.toNat)⟩

def machine : IO Unit := do
  for n in List.range 256 do
    let a := small n
    let tiny := P8Machine.propose a (fun _ : Fin 1 => false) []
    let test := P8Machine.compileTable a tiny [false,true] true
    let full := P8Machine.compileTable a
      ⟨fun s => if s then 1 else 0,fun i : Fin 2 => decide (i.val = 1)⟩ [false,true] true
    let some (model,initial) := full | throw (IO.userError "full table failed")
    let ys := P8Machine.run (P8Machine.execute model) initial [1,0,1,1]
    let idCode := ys.foldl (fun u b => 2*u+b.toNat) 0
    IO.println s!"m,{n},{test.isSome.toNat},{idCode}"

#eval graph
#eval times
#eval machine
