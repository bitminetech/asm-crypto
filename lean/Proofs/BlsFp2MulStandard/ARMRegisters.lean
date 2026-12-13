import Proofs.BlsFp2MulStandard.ARMReplay
import Proofs.AES128CTR.ARM64Registers
import Proofs.Ed25519PointEncode.ARM64FPCRCode

namespace Crypto.BlsFp2MulStandard.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (preservesRegisters decoded_register_frame)
open Crypto.Ed25519.PointEncode.ARM64 (allFetchesScalar allFetchesScalar_usesCode)

def controlRegisters (n : Nat) : Bool := decide (n = 2 ∨ n = 18 ∨ n = 29 ∨ n = 30)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
theorem code_keeps_control : code.all (preservesRegisters controlRegisters) = true := by
  decide +kernel

theorem serial_keeps_control (s : Arm64.State) (i : BitVec 5) (keep : controlRegisters i.toNat = true) :
    (runDecoded code s).readReg64 (.gpr i) = s.readReg64 (.gpr i) :=
  (decoded_register_frame controlRegisters code s code_keeps_control).regs i keep

set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
theorem scalar_fetches (base : BitVec 64) : allFetchesScalar (image base) = true := by
  rw [allFetchesScalar_usesCode (image base) (image 0#64) rfl]
  decide +kernel

#print axioms serial_keeps_control
#print axioms scalar_fetches

end Crypto.BlsFp2MulStandard.ARM64
