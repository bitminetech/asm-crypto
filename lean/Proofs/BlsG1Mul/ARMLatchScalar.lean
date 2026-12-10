import Proofs.BlsG1Mul.ARMOuterLatch
import Proofs.AES128CTR.ARM64Registers

set_option autoImplicit false
set_option maxRecDepth 12000

namespace Crypto.BlsG1Mul.ARM64
open Arm64
open Crypto.AES128CTR.ARM64 (RegisterFrame preservesRegisters decoded_register_frame)

theorem latch_scalar (s : State) : (afterMulLatch s).readReg64 .x22 = s.readReg64 .x22 := by
  let keep : Nat → Bool := fun r => decide (r = 22)
  have frame : RegisterFrame keep s (afterMulLatch s) := by
    apply decoded_register_frame
    simp [mulLatch, preservesRegisters, keep]
    all_goals decide +kernel
  exact frame.regs 22#5 (by decide)

#print axioms latch_scalar
end Crypto.BlsG1Mul.ARM64
