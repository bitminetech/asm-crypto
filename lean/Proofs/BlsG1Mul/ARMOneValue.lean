import Proofs.BlsG1Mul.ARMOne
import Proofs.BlsG1AddAffine.CopyValues

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.BlsG1Neg.ARM64 (WordGrants copyRegion)
open Crypto.BlsFp2Mul (fieldValue)

theorem one_value (s : State) (delta : BitVec 64) (off : BitVec 12)
    (srcValid : (copyRegion (pool s delta) 3).Valid)
    (dstValid : (copyRegion (destination s off) 3).Valid)
    (disjoint : (copyRegion (pool s delta) 3).Disjoint (copyRegion (destination s off) 3))
    (grants : WordGrants s.mem (pool s delta) (destination s off) 6) :
    fieldValue (runDecoded (oneCode delta off) s).mem (destination s off) =
      fieldValue s.mem (pool s delta) := by
  rw [one_memory s delta off srcValid dstValid disjoint grants]
  have v := Crypto.BlsG1AddAffine.copied_field s.mem (destination s off) (pool s delta) 6 0 (by decide) (by decide)
  simpa [Crypto.BlsFp12Conjugate.copyWords] using v

#print axioms one_value
end Crypto.BlsG1Mul.ARM64
