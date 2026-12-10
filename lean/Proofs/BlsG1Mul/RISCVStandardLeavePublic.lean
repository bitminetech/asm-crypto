import Proofs.BlsG1Mul.RISCVStandardLeavePhase

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem leave_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations leave s = observations leave t := by
  have stack : s.regs[2] = t.regs[2] := sp
  simp (config := {decide := true}) [leave_shape, zeroStatus, release, reload, finish,
    Crypto.HMACSHA256.RISCV64.frameSlots, Crypto.HMACSHA256.RISCV64.frameSlot,
    observations, Op.accesses, Op.step, scalar, Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg, pc, stack]

#print axioms leave_public
end Crypto.BlsG1Mul.Standard.RISCV64
