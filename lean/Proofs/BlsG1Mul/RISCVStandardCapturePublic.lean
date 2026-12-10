import Proofs.BlsG1Mul.RISCVStandardCapturePathExact

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations)
open Crypto.Poly1305.RISCV64 (savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem capture_prologue_explicit :
    span 0 14 = scalar (.addi 2 2 (-544#64)) 4 ::
      frameSlots.map (fun slot => scalar (.store .double slot.register 2 (savedOffset 432 slot))
        (if (savedOffset 432 slot).toNat < 512 then 2 else 4)) := by decide +kernel

theorem capture_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations (span 0 14) s ++ observations enterPointers (execute (span 0 14) s) =
      observations (span 0 14) t ++ observations enterPointers (execute (span 0 14) t) := by
  have stack : s.regs[2] = t.regs[2] := sp
  simp (config := {decide := true}) [capture_prologue_explicit, frameSlots, savedOffset,
    enterPointers, execute, observations, Op.accesses, Op.step, scalar, Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.write, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg,
    pc, stack]

#print axioms capture_public
end Crypto.BlsG1Mul.Standard.RISCV64
