import Proofs.BlsG1Mul.ARMZero
import Proofs.AES128CTR.ARM64Registers

set_option autoImplicit false
set_option maxRecDepth 14000

namespace Crypto.BlsG1Mul.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved preservesRegisters decoded_register_frame)

theorem zero_saved (s : State) (off : BitVec 12) :
    RegisterFrame nativeSaved s (runDecoded (zeroCode off) s) := by
  apply decoded_register_frame
  simp only [zeroCode, List.all_cons, List.all_replicate, Bool.and_eq_true, preservesRegisters]
  constructor <;> decide +kernel

#print axioms zero_saved
end Crypto.BlsG1Mul.ARM64
