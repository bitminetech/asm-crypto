import Proofs.BlsG2Mul.RISCVStandardInitInfinityExact
import Proofs.BlsG2Mul.RISCVStandardInitCounter
import Proofs.BlsG2Mul.RISCVStandardCopyTrace

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem init_setup_public {s t : CPU} (pc : s.pc = t.pc) :
    observations initArgs s = observations initArgs t := by
  simp (config := {decide := true}) [init_args_exact, observations, Op.accesses, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, pc]

theorem init_counter_public {s t : CPU} (pc : s.pc = t.pc) :
    observations initCounter s = observations initCounter t := by
  simp (config := {decide := true}) [init_counter_exact, observations, Op.accesses, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses, pc]

theorem init_phase_public {s t : CPU} (pc : s.pc = t.pc)
    (stack : s.reg 2#5 = t.reg 2#5) (literal : s.reg 21#5 = t.reg 21#5) :
    observations initArgs s ++ copyTrace (execute initArgs s) 36 ++ observations initCounter (initializedInfinity s) =
      observations initArgs t ++ copyTrace (execute initArgs t) 36 ++ observations initCounter (initializedInfinity t) := by
  have a := init_args_effect s
  have b := init_args_effect t
  have samepc : (execute initArgs s).pc = (execute initArgs t).pc := by rw [a.2.2.2.2.1, b.2.2.2.2.1, pc]
  have dst : (execute initArgs s).reg 30#5 = (execute initArgs t).reg 30#5 := by rw [a.2.1, b.2.1, stack]
  have src : (execute initArgs s).reg 29#5 = (execute initArgs t).reg 29#5 := by rw [a.1, b.1, literal]
  have regsA := copy_prefix_registers (execute initArgs s) a.2.2.1 36 (by decide)
  have regsB := copy_prefix_registers (execute initArgs t) b.2.2.1 36 (by decide)
  have pcAfter : (initializedInfinity s).pc = (initializedInfinity t).pc := by
    change (copyPrefix (execute initArgs s) 36).pc = (copyPrefix (execute initArgs t) 36).pc
    rw [regsA.pc, regsB.pc, samepc]
  rw [init_setup_public pc, copy_trace_public samepc dst src a.2.2.1 b.2.2.1 36 (by decide), init_counter_public pcAfter]

#print axioms init_phase_public
end Crypto.BlsG2Mul.Standard.RISCV64
