import Proofs.BlsG1Mul.RISCVStandardCallEntry

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem double_setup_public {s t : CPU} (pc : s.pc = t.pc) :
    observations doubleSetup s = observations doubleSetup t := by
  simp (config := {decide := true}) [double_exact, observations, Op.accesses, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, pc]

theorem add_setup_public {s t : CPU} (pc : s.pc = t.pc) :
    observations addArgs s = observations addArgs t := by
  simp (config := {decide := true}) [add_exact, observations, Op.accesses, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, pc]

theorem linked_call_public (target : Int) (off : Nat) {s t : CPU} (pc : s.pc = t.pc) :
    observations [linkedCall target off] s = observations [linkedCall target off] t := by
  simp (config := {decide := true}) [linkedCall, observations, Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, pc]

#print axioms double_setup_public
#print axioms add_setup_public
#print axioms linked_call_public
end Crypto.BlsG1Mul.Standard.RISCV64
