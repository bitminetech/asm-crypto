import Proofs.BlsG2Uncompress.Arithmetic
import EthLib.Base.Proofs.Bytes

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
namespace Crypto.BlsG2Uncompress

open BlsFpNeg (FieldElement)
open BlsFp2Add (Element)
open BlsFp6Mul (fromFp fromFp2)
open BlsG2Neg (Point)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Bls (BlsError Fp Fp2)

def masked (b : Input) : Input := b.set 0 (b[0] &&& 0x1f)
def highBytes (b : Input) : FieldElement := (masked b).extract 0 48
def lowBytes (b : Input) : FieldElement := (masked b).extract 48 96

theorem high_exact (b : Input) :
    (cleared b).extract 0 48 = BlsFpFromBytes.inputBytes (highBytes b) :=
  ByteArray.ext ByteArray.data_extract

theorem low_exact (b : Input) :
    (cleared b).extract 48 96 = BlsFpFromBytes.inputBytes (lowBytes b) :=
  ByteArray.ext ByteArray.data_extract

def signWord (head : UInt8) : BitVec 64 :=
  if head &&& 0x20 ≠ 0 then 1 else 0

def finish (head : UInt8) (x : Element) (v : Nat × Nat) : Point :=
  let y := packed v
  ⟨x, if BlsFp2SignBit.reference y.c0 y.c1 = signWord head then y
      else packed (BlsFp2NegStandard.reference y), one⟩

def finiteWith (solve : Element → Option (Nat × Nat)) (head : UInt8) (hi lo : Option FieldElement) : Option Point := do
  let c1 ← hi
  let c0 ← lo
  let x : Element := ⟨c0,c1⟩
  (solve x).map (finish head x)

def finitePath := finiteWith (fun x => BlsFp2Sqrt.reference (rhs x))

private theorem sign_matches (bit : Bool) (head : UInt8) :
    BitVec.ofNat 64 bit.toNat = signWord head ↔ (bit = true) = (head &&& 0x20 ≠ 0) := by
  unfold signWord
  by_cases flag : head &&& 0x20 ≠ 0 <;> cases bit <;> simp [flag]

theorem finish_eq (head : UInt8) (x y : Fp2) :
    finish head (coordinate x) (fromFp2 y) =
      encodePoint ⟨x, if (Fp2.signBit y = true) = (head &&& 0x20 ≠ 0) then y else -y, Fp2.one⟩ := by
  simp only [finish, packed_eq, sign_eq, sign_matches, neg_eq, one_eq, encodePoint]
  split <;> rfl

private theorem root_agrees (head : UInt8) (x : Fp2) (root : Option Fp2) :
    (root.map fromFp2).map (finish head (coordinate x)) =
      (select head x root).toOption.map encodePoint := by
  cases root with
  | none => rfl
  | some y => exact congrArg some (finish_eq head x y)

def parsedField (result : Except BlsError Fp) : Option FieldElement :=
  result.toOption.map fun a => toLE 48 (fromFp a)

theorem finite_with_eq (solve : Element → Option (Nat × Nat)) (sqrt : Fp2 → Option Fp2)
    (agree : ∀ x, solve (coordinate x) = (sqrt (equation x)).map fromFp2)
    (head : UInt8) (hi lo : Except BlsError Fp) :
    finiteWith solve head (parsedField hi) (parsedField lo) =
      (pairWith sqrt head hi lo).toOption.map encodePoint := by
  cases hi with
  | error _ => rfl
  | ok c1 =>
    cases lo with
    | error _ => rfl
    | ok c0 =>
      let x : Fp2 := ⟨c0,c1⟩
      change (solve (coordinate x)).map (finish head (coordinate x)) =
        (select head x (sqrt (equation x))).toOption.map encodePoint
      rw [agree, root_agrees]

theorem finite_agrees (head : UInt8) (hi lo : Except BlsError Fp) :
    finitePath head (parsedField hi) (parsedField lo) =
      (parsePair head hi lo).toOption.map encodePoint :=
  finite_with_eq (fun x => BlsFp2Sqrt.reference (rhs x)) EthLib.Cryptography.Fp2.sqrt root_eq head hi lo

theorem finite_reference (b : Input) (compressed : b[0] &&& 0x80 ≠ 0) (ordinary : b[0] &&& 0x40 = 0) :
    reference b = finitePath b[0] (BlsFpFromBytes.reference (highBytes b))
      (BlsFpFromBytes.reference (lowBytes b)) := by
  rw [finite b compressed ordinary, ← finite_agrees, high, low, high_exact, low_exact]
  rfl

#print axioms high_exact
#print axioms low_exact
#print axioms finish_eq
#print axioms finite_reference
end Crypto.BlsG2Uncompress
