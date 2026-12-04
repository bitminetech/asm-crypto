import Proofs.BlsFp12Conjugate.RISCVCode
import Proofs.AES128CTR.RISCV64Transpose

namespace Crypto.BlsFp12Conjugate.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.AES128CTR.RISCV64 (runDecoded)

def source (s : CPU) := s.reg 29#5
def target (s : CPU) := s.reg 30#5

@[local simp] private theorem reg_projection (s : CPU) (pc : BitVec 64) (m : Arm64.Memory) (r : BitVec 5) :
    (CPU.mk pc s.regs m).reg r = s.reg r := rfl

@[local simp] private theorem reg_after_put (s : CPU) (pc : BitVec 64) (m : Arm64.Memory)
    (w r : BitVec 5) (v : BitVec 64) : (CPU.mk pc (s.put w v).regs m).reg r = (s.put w v).reg r := rfl

set_option maxRecDepth 9000 in
theorem copy_iteration (s : CPU) :
    let out := runDecoded copyLoop s
    out.mem = s.mem.write64 (target s) (s.mem.read64 (source s)) ∧
    source out = source s + 8#64 ∧ target out = target s + 8#64 ∧
    out.reg 7#5 = s.reg 7#5 - 1#64 ∧
    out.pc = (if s.reg 7#5 = 1#64 then s.pc + 18#64 else s.pc) ∧
    out.reg 2#5 = s.reg 2#5 ∧ out.reg 9#5 = s.reg 9#5 ∧ out.reg 18#5 = s.reg 18#5 := by
  have zero : s.reg 0#5 = 0#64 := rfl
  have test : s.reg 7#5 + 18446744073709551615#64 = 0#64 ↔ s.reg 7#5 = 1#64 := by
    generalize s.reg 7#5 = value
    bv_decide
  by_cases last : s.reg 7#5 = 1#64 <;>
  simp (config := {decide := true}) [source, target, copyLoop, runDecoded,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Branch.taken, Crypto.RISCV64.reg_put, zero,
    BitVec.sub_eq_add_neg, BitVec.add_assoc, test, last, Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store]


end Crypto.BlsFp12Conjugate.RISCV64
