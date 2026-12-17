import Reference.BlsG2Uncompress

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
namespace Crypto.BlsG2Uncompress

open EthLib.Base (packBytes)
open EthLib.Cryptography.Bls (BlsError Fp Fp2 G2 tailAllZero)

abbrev ParseResult := Except BlsError G2

def cleared (bytes : Input) : ByteArray :=
  packBytes (bytes.set 0 (bytes[0] &&& 0x1f))

def high (bytes : Input) := Fp.fromBytesBE ((cleared bytes).extract 0 48)
def low (bytes : Input) := Fp.fromBytesBE ((cleared bytes).extract 48 96)
def equation (x : Fp2) := x * x * x + G2.bTwist

def select (head : UInt8) (x : Fp2) (root : Option Fp2) : ParseResult :=
  match root with
  | none => .error .invalidG2Point
  | some y =>
    .ok ⟨x, if (Fp2.signBit y = true) = (head &&& 0x20 ≠ 0) then y else -y, Fp2.one⟩

def pairWith (sqrt : Fp2 → Option Fp2) (head : UInt8) (hi lo : Except BlsError Fp) : ParseResult :=
  match hi, lo with
  | .ok c1, .ok c0 =>
    let x : Fp2 := ⟨c0,c1⟩
    select head x (sqrt (equation x))
  | _, _ => .error .invalidG2Point

def parsePair := pairWith EthLib.Cryptography.Fp2.sqrt

def checkFlags (head : UInt8) (zeroTail : Bool) (finite : ParseResult) : ParseResult :=
  if !(head &&& 0x80 ≠ 0) then .error .invalidG2Point
  else if head &&& 0x40 ≠ 0 then
    if (head &&& 0x20 ≠ 0) || head ≠ 0xc0 || !zeroTail then .error .invalidG2Point
    else .ok EthLib.Cryptography.Bls.G1.zero
  else finite

private def raw (bytes : Input) (parse : ByteArray → Except BlsError Fp)
    (sqrt : Fp2 → Option Fp2) : ParseResult :=
  have head := bytes[0]'(G2.infinityBytes._proof_2)
  let isCompressed := head &&& 0x80 ≠ 0
  let isInfinity := head &&& 0x40 ≠ 0
  let ySign := head &&& 0x20 ≠ 0
  if !isCompressed then .error .invalidG2Point
  else if isInfinity then
    if ySign || head ≠ 0xc0 || !tailAllZero (packBytes bytes) 1 then .error .invalidG2Point
    else .ok EthLib.Cryptography.Bls.G1.zero
  else
    have bs := packBytes (bytes.set 0 (head &&& 0x1f) G2.infinityBytes._proof_2)
    have hi := bs.extract 0 48
    have lo := bs.extract 48 96
    G2.uncompress.match_3 (fun _ _ => ParseResult) (parse hi) (parse lo)
      (fun c1 c0 =>
        have x : Fp2 := ⟨c0,c1⟩
        have rhs := x * x * x + G2.bTwist
        G2.uncompress.match_1 (fun _ => ParseResult) (sqrt rhs)
          (fun _ => .error .invalidG2Point)
          (fun yPos =>
            have yNeg := -yPos
            have y := if (Fp2.signBit yPos = true) = ySign then yPos else yNeg
            .ok ⟨x,y,Fp2.one⟩))
      (fun _ _ => .error .invalidG2Point)

private theorem unfolding_raw : G2.uncompress =
    fun b => raw b Fp.fromBytesBE EthLib.Cryptography.Fp2.sqrt := by rfl

private theorem unpack_root (head : UInt8) (x : Fp2) (root : Option Fp2) :
    G2.uncompress.match_1 (fun _ => ParseResult) root (fun _ => .error .invalidG2Point)
      (fun y => .ok ⟨x, if (Fp2.signBit y = true) = (head &&& 0x20 ≠ 0) then y else -y, Fp2.one⟩) =
    select head x root := by cases root <;> rfl

private theorem unpack_pair (sqrt : Fp2 → Option Fp2) (head : UInt8) (hi lo : Except BlsError Fp) :
    G2.uncompress.match_3 (fun _ _ => ParseResult) hi lo
      (fun c1 c0 => select head ⟨c0,c1⟩ (sqrt (equation ⟨c0,c1⟩)))
      (fun _ _ => .error .invalidG2Point) = pairWith sqrt head hi lo := by
  cases hi <;> cases lo <;> rfl

private theorem raw_agrees (b : Input) (parse : ByteArray → Except BlsError Fp)
    (sqrt : Fp2 → Option Fp2) :
    raw b parse sqrt = checkFlags b[0] (tailAllZero (packBytes b) 1)
      (pairWith sqrt b[0] (parse ((cleared b).extract 0 48)) (parse ((cleared b).extract 48 96))) := by
  simp only [raw, unpack_root, checkFlags, cleared, ← unpack_pair, equation]

/-- The two big-endian field parses consume the imaginary coefficient first. -/
theorem uncompress_eq (b : Input) :
    G2.uncompress b = checkFlags b[0] (tailAllZero (packBytes b) 1)
      (parsePair b[0] (high b) (low b)) := by
  exact (congrFun unfolding_raw b).trans (raw_agrees b Fp.fromBytesBE EthLib.Cryptography.Fp2.sqrt)

theorem uncompressed (b : Input) (bad : b[0] &&& 0x80 = 0) :
    reference b = none := by
  simp only [reference, uncompress_eq, checkFlags, bad, ne_eq, not_true_eq_false,
    decide_false, Bool.not_false, if_true]
  rfl

theorem finite (b : Input) (compressed : b[0] &&& 0x80 ≠ 0) (ordinary : b[0] &&& 0x40 = 0) :
    reference b = (parsePair b[0] (high b) (low b)).toOption.map encodePoint := by
  simp [reference, uncompress_eq, checkFlags, compressed, ordinary]

theorem infinity (b : Input) (compressed : b[0] &&& 0x80 ≠ 0) (flag : b[0] &&& 0x40 ≠ 0) :
    reference b = if b[0] = 0xc0 ∧ tailAllZero (packBytes b) 1 = true
      then some (encodePoint EthLib.Cryptography.Bls.G1.zero) else none := by
  rw [reference, uncompress_eq]
  by_cases eq : b[0] = 0xc0
  · rw [eq]
    cases tailAllZero (packBytes b) 1 <;> rfl
  · simp [checkFlags, compressed, flag, eq, Except.toOption]

#print axioms uncompress_eq
#print axioms finite
#print axioms infinity
end Crypto.BlsG2Uncompress
