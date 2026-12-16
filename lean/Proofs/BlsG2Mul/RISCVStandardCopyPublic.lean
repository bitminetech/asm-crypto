import Proofs.BlsG2Mul.RISCVStandardCopyInfinityExact
import Proofs.BlsG2Mul.RISCVStandardCopyTrace

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem copy_setup_public {s t : CPU} (pc : s.pc = t.pc) :
    observations copyArgs s = observations copyArgs t := by
  simp (config := {decide := true}) [copy_args_exact, observations, Op.accesses, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, pc]

theorem copy_phase_public {s t : CPU} (pc : s.pc = t.pc)
    (stack : s.reg 2#5 = t.reg 2#5) (literal : s.reg 21#5 = t.reg 21#5) :
    observations copyArgs s ++ copyTrace (execute copyArgs s) 36 =
      observations copyArgs t ++ copyTrace (execute copyArgs t) 36 := by
  have a := copy_args_effect s
  have b := copy_args_effect t
  have samepc : (execute copyArgs s).pc = (execute copyArgs t).pc := by rw [a.2.2.2.2.1, b.2.2.2.2.1, pc]
  have dst : (execute copyArgs s).reg 30#5 = (execute copyArgs t).reg 30#5 := by rw [a.2.1, b.2.1, stack]
  have src : (execute copyArgs s).reg 29#5 = (execute copyArgs t).reg 29#5 := by rw [a.1, b.1, literal]
  rw [copy_setup_public pc, copy_trace_public samepc dst src a.2.2.1 b.2.2.1 36 (by decide)]

#print axioms copy_phase_public
end Crypto.BlsG2Mul.Standard.RISCV64
