import Proofs.BlsG1Mul.RISCVStandardCopy

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Reg)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem transfer_effect (s : CPU) :
    execute copyTransfer s =
      { (s.put 28#5 (s.mem.read64 (s.reg 29#5))).write
          (s.mem.write64 (s.reg 30#5) (s.mem.read64 (s.reg 29#5))) with pc := s.pc + 8#64 } := by
  simp (config := {decide := true}) [transfer_exact, execute, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.write, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.reg, Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store, BitVec.add_assoc]

theorem copy_advance_effect (s : CPU) :
    execute copyAdvance s =
      {((s.put 29#5 (s.reg 29#5 + 8#64)).put 30#5 (s.reg 30#5 + 8#64)).put
        7#5 (s.reg 7#5 - 1#64) with pc := s.pc + 6#64} := by
  simp (config := {decide := true}) [copy_advance_exact, execute, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg,
    BitVec.add_assoc, BitVec.sub_eq_add_neg]

theorem copy_branch_effect (s : CPU) :
    execute copyBranch s =
      if s.reg 7#5 != 0#64 then {s with pc := s.pc - 14#64}
      else {s with pc := s.pc + 4#64} := by
  simp (config := {decide := true}) [copy_branch_exact, execute, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Branch.taken, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg]
  split <;> simp_all [BitVec.sub_eq_add_neg]

#print axioms transfer_effect
#print axioms copy_advance_effect
#print axioms copy_branch_effect
end Crypto.BlsG1Mul.Standard.RISCV64
