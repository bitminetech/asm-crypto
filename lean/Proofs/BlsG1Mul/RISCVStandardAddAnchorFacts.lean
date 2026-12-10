import Proofs.BlsG1Mul.RISCVStandardCodeState

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Reg)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase

set_option maxRecDepth 12000
set_option maxHeartbeats 100000

theorem generic_reg (s : CPU) (pc : BitVec 64) (r : Reg) :
    ({s with pc := pc} : CPU).reg r = s.reg r := by rfl

theorem generic_mem (s : CPU) (pc : BitVec 64) :
    ({s with pc := pc} : CPU).mem = s.mem := rfl

theorem add_anchor_reg (entry s : CPU) (r : Reg) :
    (addAnchor entry s).reg r = s.reg r :=
  generic_reg s (addBase entry.pc) r

theorem add_anchor_mem (entry s : CPU) : (addAnchor entry s).mem = s.mem :=
  generic_mem s (addBase entry.pc)

theorem add_anchor_stack (entry s : CPU) : activeStack (addAnchor entry s) = activeStack s := by
  unfold activeStack
  rw [add_anchor_reg]

#print axioms add_anchor_stack
end Crypto.BlsG1Mul.Standard.RISCV64
