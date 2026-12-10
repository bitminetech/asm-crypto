import Proofs.BlsG1Mul.ARMOne
import Proofs.AES128CTR.ARM64Registers

set_option autoImplicit false
set_option maxRecDepth 14000

namespace Crypto.BlsG1Mul.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved preservesRegisters decoded_register_frame)
open Crypto.BlsG1Neg.ARM64 (pairCode copyPair)

theorem one_native_saved (s : State) (delta : BitVec 64) (off : BitVec 12) :
    RegisterFrame nativeSaved s (runDecoded (oneCode delta off) s) := by
  apply decoded_register_frame
  simp [oneCode, oneSetup, pairCode, copyPair, preservesRegisters]
  all_goals decide +kernel

#print axioms one_native_saved
end Crypto.BlsG1Mul.ARM64
