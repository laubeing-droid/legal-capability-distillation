import TaskBridge
import TrialCases

namespace BatchCases
open ActionBank DispatchBook BookClosure TaskBridge RawReply
open Protocol11 (Key Msg)

def k : Key := ⟨1,1,7,2,10⟩
def j : Key := ⟨1,2,7,2,20⟩
def fire (x : Key) (i w g q : Nat) : Event := ⟨i,w,x,g,.offer x 9 q,true,1⟩
def reply (x : Key) (i g u : Nat) : Event := ⟨i,8,x,g,.confirm u,true,1⟩
def start (x : Key) : Msg := ⟨x,true,.dispatch 0⟩
def yes (x : Key) : List Msg :=
  [start x,⟨x,true,.arrive⟩,⟨x,true,.notice .accepted⟩,⟨x,true,.notice .effective⟩]
def no (x : Key) : List Msg := [start x,⟨x,true,.expire⟩,⟨x,true,.cleared⟩]

def firstTry := fire k 0 2 0 4
def other := fire k 1 8 0 7
def revoke : Event := ⟨3,2,k,0,.clear 0,true,1⟩
def retry := fire k 5 8 1 5
def yes5 := reply k 6 1 5
def echo := reply k 7 1 5
def events :=
  [firstTry,other,⟨2,2,k,0,.timeout,true,1⟩,revoke,⟨4,8,k,1,.restart,true,1⟩,retry,yes5,echo]
def copies := [yes5,retry,revoke,echo]
def packet : Packet := ⟨8,events,copies,[line retry,line firstTry],120⟩
def proofs : List Proof := [⟨0,k,0,3,no k⟩,⟨5,k,1,6,yes k⟩]
def tariff : CheckCost.Tariff := ⟨1,1⟩

def old := TrialCases.trial false 94
def business : Task :=
  ⟨old,2,ScopeCases.second 0 1,⟨1,7,2,fun i => i*10⟩,
     fun w => (old.task.feed w).map (fun x => (0,x)),272, fun n => if n < 5 then 2 else 3,
     fun _ => ⟨1,1,3,[0,1],[10,11]⟩,fun _ => [1,2]⟩

theorem ordered (d : Packet) (xs : List Event)
    (merge : WorkUnion.merge Event.serial d.left d.right = some xs)
    (seq : xs.map Event.serial = List.range d.last) :
    closed d = some xs := by
  have order : xs.Pairwise (fun a b => a.serial ≤ b.serial) := by
    rw [← List.pairwise_map (f := Event.serial) (R := (· ≤ ·)),seq]
    exact List.pairwise_lt_range.imp (fun h => Nat.le_of_lt h)
  have z : xs.mergeSort EventOrder.le = xs :=
    List.mergeSort_of_pairwise (by simpa [EventOrder.le] using order)
  unfold closed EventOrder.close
  rw [merge]
  simp only [bind,Option.bind,z,seq,if_true]

private theorem sorted : closed packet = some events :=
  ordered _ _ (by decide +kernel) (by decide +kernel)

theorem interleaved :
    let b := fire j 1 3 0 6
    let x := [firstTry,b,reply j 2 0 1,reply k 3 0 0]
    let d : Packet := ⟨4,[firstTry,b],[reply j 2 0 1,reply k 3 0 0],[line firstTry,line b],4⟩
    clear [k,j] d = some x ∧ clear [k] d = none ∧
    clear [k,j] {d with statement := [line firstTry,line firstTry]} = none ∧
    picks k .send {} x = [firstTry] ∧ picks j .send {} x = [b] ∧
    (stop k {} x).mode = .sealed 3 ∧ (stop j {} x).mode = .sealed 2 := by
  let b := fire j 1 3 0 6
  let x := [firstTry,b,reply j 2 0 1,reply k 3 0 0]
  let d : Packet := ⟨4,[firstTry,b],[reply j 2 0 1,reply k 3 0 0],[line firstTry,line b],4⟩
  have a : closed d = some x := ordered _ _ (by decide +kernel) (by decide +kernel)
  have b' : closed {d with statement := [line firstTry,line firstTry]} = some x := a
  dsimp only
  simp only [clear]
  rw [a,b']
  decide +kernel

theorem trace :
    closed packet = some events ∧ clear [k] packet = some events ∧
    picks k .send {} events = [firstTry,retry] ∧
    picks k .failed {} events = [revoke] ∧ picks k .success {} events = [yes5] ∧
    attest events proofs = true ∧ total packet events = 149 ∧
    CheckCost.saved proofs packet = 16 ∧ CheckCost.extra tariff packet = 13 ∧
    CheckCost.shared proofs packet events tariff = 178 ∧
    CheckCost.separate proofs packet events = 181 ∧
    CheckCost.shared proofs packet events ⟨5,1⟩ = 182 := by
  simp only [clear,sorted]
  decide +kernel

theorem pending :
    let wait := events.take 3
    let p : Packet := ⟨3,wait,[],[line firstTry],0⟩
    let late := reply k 3 0 0
    let q := {p with last := 4, right := [late]}
    closed p = some wait ∧ clear [k] p = none ∧ outstanding p = 7 ∧
    (stop k {} wait).mode = .waiting 0 ∧
    clear [k] q = some (wait ++ [late]) ∧
    attest (wait ++ [late]) [⟨0,k,0,3,yes k⟩] = true ∧
    attest (wait ++ [late]) [⟨0,k,0,3,(yes k).take 3⟩] = false ∧
    attest (wait ++ [late]) [⟨0,k,0,3,no k⟩] = false := by
  let wait := events.take 3
  let p : Packet := ⟨3,wait,[],[line firstTry],0⟩
  let late := reply k 3 0 0
  let q := {p with last := 4, right := [late]}
  have x : closed p = some wait := ordered _ _ (by decide +kernel) (by decide +kernel)
  have y : closed q = some (wait ++ [late]) := ordered _ _ (by decide +kernel) (by decide +kernel)
  dsimp only
  simp only [clear]
  rw [x,y]
  decide +kernel

theorem combined :
    indexed business 0 3 packet proofs tariff = some events ∧
    indexed {business with budget := 271} 0 3 packet proofs tariff = none ∧
    indexed business 0 3 packet proofs ⟨5,1⟩ = none ∧
    indexed business 0 3 packet [⟨0,k,0,3,no k⟩,⟨5,k,1,6,(yes k).take 3⟩] tariff = none ∧
    indexed business 0 4 packet proofs tariff = none := by
  simp only [indexed,release,sorted]
  decide +kernel

end BatchCases
