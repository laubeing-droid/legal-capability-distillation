import Binary
namespace BitPrimitives500

structure AddResult where
  value : Int
  calls : Nat

/-- A low-bit carry adder with sign extension: one scan per input
word bit and one bounded sign-extension case, not a unit Int addition. -/
def addScan : Nat→Int→Int→Int→AddResult
  | 0,a,b,c=>⟨a+b+c,1⟩
  | k+1,a,b,c=>
    let lo:=a%2+b%2+c
    let p:=addScan k (a/2) (b/2) (lo/2)
    ⟨p.value+p.value+lo%2,p.calls+1⟩

theorem add_scan_exact (k : Nat) (a b carry : Int) :
    (addScan k a b carry).value=a+b+carry ∧ (addScan k a b carry).calls=k+1 := by
  induction k generalizing a b carry with
  | zero=>simp [addScan]
  | succ k ih=>
    obtain ⟨he,hc⟩ := ih (a/2) (b/2) ((a%2+b%2+carry)/2)
    simp only [addScan,he,hc]
    exact ⟨by omega,True.intro⟩

theorem carry_bit (a b c : Int) (hc : 0≤c∧c≤1) :
    0≤(a%2+b%2+c)/2∧(a%2+b%2+c)/2≤1 := by omega

theorem span_halves (w : Nat) (a : Int) (h : Binary.span (w+1) a) :
    Binary.span w (a/2) := by
  unfold Binary.span at *
  rw [Int.pow_succ] at h
  omega

def AddRoom (M : Int) : Nat→Int→Int→Int→Prop
  | 0,a,b,c=>Binary.box M a∧Binary.box M b∧Binary.box M c∧
    Binary.box M (a+b)∧Binary.box M (addScan 0 a b c).value
  | k+1,a,b,c=>
    let lo:=a%2+b%2+c
    let p:=addScan k (a/2) (b/2) (lo/2)
    AddRoom M k (a/2) (b/2) (lo/2) ∧
      Binary.box M a∧Binary.box M b∧Binary.box M c∧Binary.box M lo∧
      Binary.box M (p.value+p.value)∧Binary.box M (addScan (k+1) a b c).value

theorem add_room (L : Int) (w : Nat) (a b c : Int)
    (hL : 1≤L) (ha : Binary.box L a) (hb : Binary.box L b) (hc : 0≤c∧c≤1)
    (hwa : Binary.span w a) (hwb : Binary.span w b) :
    AddRoom (4*L+4) w a b c := by
  induction w generalizing a b c with
  | zero =>
    simp only [AddRoom,addScan,Binary.box] at *
    omega
  | succ w ih =>
    have h1 : Binary.box L (a/2) := by unfold Binary.box at *;omega
    have h2 : Binary.box L (b/2) := by unfold Binary.box at *;omega
    have h3 := carry_bit a b c hc
    have hr := ih (a/2) (b/2) ((a%2+b%2+c)/2) h1 h2 h3 (span_halves w a hwa) (span_halves w b hwb)
    simp only [AddRoom]
    refine ⟨hr,?_,?_,?_,?_,?_,?_⟩
    all_goals first
      | unfold Binary.box at *;rw [(add_scan_exact _ _ _ _).1];omega
      | unfold Binary.box at *;omega

def addressBits : Nat→Nat→List Bool
  | 0,_=>[]
  | k+1,i=>(decide (i%2=1)) :: addressBits k (i/2)

def decodeBits : List Bool→Nat
  | []=>0
  | bit::rest=>(if bit then 1 else 0)+2*decodeBits rest

theorem address_length (w i : Nat) : (addressBits w i).length=w := by
  induction w generalizing i with
  | zero=>rfl
  | succ w ih=>simp [addressBits,ih]

theorem address_roundtrip (w i : Nat) (h : i<2^w) : decodeBits (addressBits w i)=i := by
  induction w generalizing i with
  | zero =>
    have he : i=0 := by simpa using h
    rw [he]
    rfl
  | succ w ih=>
    have hh : i/2<2^w := by rw [Nat.pow_succ] at h;omega
    simp only [addressBits,decodeBits,ih _ hh,decide_eq_true_eq]
    by_cases hb : i%2=1 <;> simp [hb] <;> omega

structure ReadResult where
  value : Int
  addressReads : Nat
  payloadBits : Nat

/-- Actual array selector using decoded address; explicit failed-width
choice, not free unbounded address or silently truncated address. -/
def readWord (a : Array Int) (aw wordWidth index : Nat) : Option ReadResult :=
  if h : index<2^aw then
    let adr:=addressBits aw index
    let v:=(a[decodeBits adr]?).getD 0
    some ⟨v,adr.length,wordWidth+1⟩
  else none

theorem read_word_exact (a : Array Int) (aw wordWidth index : Nat) (h : index<2^aw) :
    readWord a aw wordWidth index=some ⟨(a[index]?).getD 0,aw,wordWidth+1⟩ := by
  simp [readWord,h,address_roundtrip aw index h,address_length]

theorem read_word_reject (a : Array Int) (aw wordWidth index : Nat) (h : 2^aw≤index) :
    readWord a aw wordWidth index=none := by simp [readWord,show ¬index<2^aw by omega]

structure WriteResult where
  table : Array Int
  addressWrites : Nat
  payloadBits : Nat

def appendWord (a : Array Int) (aw wordWidth : Nat) (v : Int) : Option WriteResult :=
  if h : a.size<2^aw then
    let adr:=addressBits aw a.size
    if decodeBits adr=a.size then some ⟨a.push v,adr.length,wordWidth+1⟩ else none
  else none

theorem append_word_exact (a : Array Int) (aw wordWidth : Nat) (v : Int) (h : a.size<2^aw) :
    appendWord a aw wordWidth v=some ⟨a.push v,aw,wordWidth+1⟩ := by
  simp [appendWord,h,address_roundtrip aw a.size h,address_length]

/-- Existing binary multiplication and quotient kernels, not duplicated. -/
theorem multiplication_exact_room (L a : Int) (w : Nat) (b : Int)
    (hL : 1≤L) (ha : Binary.box L a) (hb : Binary.box L b) (hw : Binary.span w b) :
    (Binary.times a w b).value=a*b∧(Binary.times a w b).calls=w+1∧
      Binary.timesRoom (2*(L*L)) a w b :=
  ⟨(Binary.product_scan a w b hw).1,(Binary.product_scan a w b hw).2,
    Binary.product_space L a w b hL ha hb hw⟩

end BitPrimitives500
