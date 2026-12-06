import Proofs.BlsSecretKey.RISCVInput
import Proofs.ModularAdd.RISCVEffects

namespace Crypto.BlsSecretKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.P256.ModAdd.RISCV64 (flagWord writeLimbs wordAt)

theorem test_effect (s : CPU) (borrow nonzero : Bool)
    (below : s.reg 5#5 = flagWord borrow) (hasValue : s.reg 30#5 = flagWord nonzero) :
    let out := execute test s
    out.pc = s.pc + (if borrow && nonzero then 8#64 else 20#64) ∧
      out.regs = (s.put 5#5 (flagWord (borrow && nonzero))).regs ∧ out.mem = s.mem := by
  cases borrow <;> cases nonzero <;>
    simp (config := {decide := true}) [test, execute, Op.step, scalar, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      CPU.advance, below, hasValue, flagWord, BitVec.add_assoc] <;> rfl

def accepted (s : CPU) : CPU :=
  let out := s.put 10#5 0#64
  { out with
    pc := s.reg 1#5 &&& 18446744073709551614#64
    mem := writeLimbs s.mem (s.reg 11#5) (inputValues s) }

def rejected (s : CPU) : CPU :=
  { (s.put 10#5 4#64) with pc := s.reg 1#5 &&& 18446744073709551614#64 }

theorem success_effect (s : CPU) : execute success s = accepted s := by
  simp (config := {decide := true}) [success, execute, Op.step, scalar,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.store, CPU.advance, CPU.put, CPU.write, accepted, inputValues, writeLimbs,
    Crypto.HMACSHA256.ARM64.writeWords, wordAt, CPU.reg] <;> rfl

theorem failure_effect (s : CPU) : execute failure s = rejected s := by
  simp (config := {decide := true}) [failure, execute, Op.step, scalar, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, rejected, CPU.reg]

end Crypto.BlsSecretKey.RISCV64
