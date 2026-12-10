import Proofs.BlsG1Uncompress.RISCVFiniteReference
import Proofs.BlsG1Uncompress.RISCVImageLiterals

set_option maxRecDepth 20000
namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (Addr Memory)
open Crypto.BlsFpNeg (FieldElement modulus ethlibReference ethlib_agreement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)

def readPoint (m : Memory) (out : Addr) : Crypto.BlsG1Neg.Point :=
  ⟨(readWords m out).bytes, (readWords m (out + 48#64)).bytes, (readWords m (out + 96#64)).bytes⟩

/-- A finite return writes precisely the pinned EthLib projective coordinates. -/
theorem finite_point_read (m : Memory) (out : Addr) (input x : FieldElement) (root : Nat)
    (rootCanonical : root < modulus)
    (xBytes : (readWords m out).bytes = x)
    (yBytes : (readWords m (out + 48#64)).bytes = toLE 48
      (if Crypto.BlsFpSignBit.reference (toLE 48 root) = BitVec.ofNat 64 (decide (input[0] &&& 0x20 ≠ 0)).toNat
        then root else ethlibReference (toLE 48 root)))
    (zBytes : (readWords m (out + 96#64)).bytes = toLE 48 (2 ^ 384 % modulus)) :
    readPoint m out = finitePoint input x root := by
  have canonical : ofLE (toLE 48 root) < modulus := by
    rw [ofLE_toLE, Nat.mod_eq_of_lt (rootCanonical.trans (by decide +kernel : modulus < 256 ^ 48))]
    exact rootCanonical
  rw [readPoint, finitePoint, xBytes, yBytes, zBytes, ethlib_agreement _ canonical]
  split <;> rfl

end Crypto.BlsG1Uncompress.RISCV64
