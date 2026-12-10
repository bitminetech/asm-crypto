import Proofs.BlsG1Mul.RISCVStandardCodeState

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Reg)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

theorem double_anchor_reg (entry s : CPU) (r : Reg) :
    (doubleAnchor entry s).reg r = s.reg r := by
  simp only [doubleAnchor, Crypto.RISCV64.CPU.reg]

theorem double_anchor_mem (entry s : CPU) : (doubleAnchor entry s).mem = s.mem := rfl

theorem double_anchor_stack (entry s : CPU) : activeStack (doubleAnchor entry s) = activeStack s := by
  unfold activeStack
  rw [double_anchor_reg]

#print axioms double_anchor_reg
#print axioms double_anchor_stack
end Crypto.BlsG1Mul.Standard.RISCV64
