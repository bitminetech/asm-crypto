import Proofs.KzgBitReversal.RISCV64Code
import Proofs.KzgBitReversal.ReverseLoop
import Proofs.X25519Add.RISCV64Frames

namespace Crypto.KzgBitReversal.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (execute_append)

@[local simp] private theorem zero_register (s : CPU) : s.reg 0#5 = 0#64 :=
  Crypto.RISCV64.reg_zero s

@[local simp] private theorem register_projection (s : CPU) (pc : Addr) (mem : Arm64.Memory)
    (r : BitVec 5) : (CPU.mk pc s.regs mem).reg r = s.reg r := rfl

@[local simp] private theorem register_after_put (s : CPU) (pc : Addr) (mem : Arm64.Memory)
    (w r : BitVec 5) (value : Addr) :
    (CPU.mk pc (s.put w value).regs mem).reg r = (s.put w value).reg r := rfl

def logFinish : List Op := logStep.take 2
def reverseFinish : List Op := reverseStep.take 1

theorem zero_size_effect (s : CPU) :
    let out := zeroSize.step s
    out.pc = (if s.reg 12#5 = 0#64 then s.pc + 98 else s.pc + 2) ∧
      out.regs = s.regs ∧ out.mem = s.mem := by
  by_cases zero : s.reg 12#5 = 0#64 <;>
    simp [zeroSize, Op.step, Crypto.X25519.Add.RISCV64.scalar, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken,
      Crypto.RISCV64.CPU.advance, zero]

theorem log_continue (s : CPU) (nonzero : s.reg 6#5 >>> (1 : Nat) ≠ 0#64) :
    let out := execute logStep s
    out.pc = s.pc ∧ out.reg 6#5 = s.reg 6#5 >>> (1 : Nat) ∧ out.reg 5#5 = s.reg 5#5 + 1 ∧
      out.mem = s.mem := by
  simp (config := {decide := true}) [logStep, execute, Op.step, Crypto.X25519.Add.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Branch.taken, BitVec.add_assoc, nonzero]

theorem log_finish (s : CPU) (zero : s.reg 6#5 >>> (1 : Nat) = 0#64) :
    let out := execute logFinish s
    out.pc = s.pc + 12 ∧ out.reg 6#5 = 0#64 ∧ out.reg 5#5 = s.reg 5#5 ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [logFinish, logStep, execute, Op.step, Crypto.X25519.Add.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Branch.taken, BitVec.add_assoc, zero]

theorem reverse_continue (s : CPU) (nonzero : s.reg 16#5 ≠ 0#64) :
    let out := execute reverseStep s
    out.pc = s.pc ∧ out.reg 15#5 = s.reg 15#5 >>> (1 : Nat) ∧ out.reg 16#5 = s.reg 16#5 - 1 ∧
      out.reg 17#5 = (s.reg 17#5 <<< (1 : Nat)) ||| (s.reg 15#5 &&& 1) ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [reverseStep, execute, Op.step, Crypto.X25519.Add.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Branch.taken, BitVec.add_assoc, nonzero, BitVec.sub_eq_add_neg]

theorem reverse_finish (s : CPU) (zero : s.reg 16#5 = 0#64) :
    let out := execute reverseFinish s
    out.pc = s.pc + 20 ∧ out.regs = s.regs ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [reverseFinish, reverseStep, execute, Op.step,
    Crypto.X25519.Add.RISCV64.scalar, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken, zero]

theorem addresses_effect (s : CPU) :
    let out := execute addresses s
    out.pc = s.pc + 14 ∧ out.reg 15#5 = s.reg 10#5 + s.reg 14#5 * s.reg 12#5 ∧
      out.reg 16#5 = s.reg 10#5 + s.reg 17#5 * s.reg 12#5 ∧ out.reg 28#5 = s.reg 12#5 ∧
      out.mem = s.mem := by
  have product (a b : Addr) : BitVec.ofNat 64 (a.toNat * b.toNat) = a * b := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_mul]
  simp (config := {decide := true}) [addresses, execute, Op.step, Crypto.X25519.Add.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    BitVec.add_assoc, product]
  exact ⟨BitVec.add_comm _ _, BitVec.add_comm _ _⟩

end Crypto.KzgBitReversal.RISCV64
