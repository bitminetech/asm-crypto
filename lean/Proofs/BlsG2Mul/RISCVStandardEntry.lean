import Proofs.BlsG2Mul.RISCVStandardBlocks

namespace Crypto.BlsG2Mul.Standard.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)

def enterPointers : List Op :=
  [scalar (.add 9 0 12) 2, scalar (.add 20 0 10) 2, scalar (.add 18 0 11) 2,
   scalar (.auipc 21 (-8192#64)) 4, scalar (.addi 21 21 (-318#64)) 4]

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem pointers_image : span 14 5 = enterPointers := by decide +kernel

theorem pointers_effect (s : CPU) :
    let t := execute enterPointers s
    t.reg 9#5 = s.reg 12#5 ∧ t.reg 20#5 = s.reg 10#5 ∧
      t.reg 18#5 = s.reg 11#5 ∧ t.reg 21#5 = s.pc + -8504#64 ∧
      t.reg 2#5 = s.reg 2#5 ∧ t.mem = s.mem ∧ t.pc = s.pc + 14#64 := by
  simp (config := {decide := true}) [enterPointers, execute, Op.step, scalar, Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg, BitVec.add_assoc]

theorem literal_address (s : CPU) (entry : Crypto.RISCV64.Addr)
    (pc : s.pc = entry + 56#64) :
    (execute enterPointers s).reg 21#5 =
      entry + BitVec.ofInt 64 Crypto.BlsG2MulProfileImage.riscvInfinityDelta := by
  rw [(pointers_effect s).2.2.2.1, pc, BitVec.add_assoc]
  rfl

#print axioms literal_address
#print axioms pointers_image
#print axioms pointers_effect
end Crypto.BlsG2Mul.Standard.RISCV64
