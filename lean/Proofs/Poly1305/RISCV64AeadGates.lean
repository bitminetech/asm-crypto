import Proofs.Poly1305.RISCV64Blocks
import Proofs.Poly1305.RISCV64Fragments
import Proofs.Poly1305.Composition

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU)

def sealCountSetup : List Op :=
  [scalar (.load .double 22#5 19#5 16#64) 4]

def openTagLength : List Op :=
  [scalar (.addi 10#5 0#5 6#64) 2, scalar (.load .double 22#5 19#5 16#64) 4,
   scalar (.addi 5#5 0#5 16#64) 2, scalar (.branch .ltu 22#5 5#5 188#64) 4]

def openTextCount : List Op := [.core (.core (.sub 22#5 22#5 5#5))]

def aeadCapacity (minimum displacement : Word) (constantWidth : Nat) : List Op :=
  [scalar (.addi 10#5 0#5 1#64) 2, scalar (.load .double 5#5 21#5 0#64) 4,
   scalar (.addi 6#5 0#5 minimum) constantWidth, scalar (.branch .ltu 5#5 6#5 displacement) 4]

def capacityAgainstCount (displacement : Word) : List Op :=
  [.core (.core (.sub 5#5 5#5 6#5)), scalar (.branch .ltu 5#5 22#5 displacement) 4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem gates_checked :
    checkFragment encryptInstructions 0x28 sealCountSetup = true ∧
    checkFragment encryptInstructions 0x3c [scalar (.branch .ltu 5#5 22#5 0x98#64) 4] = true ∧
    checkFragment encryptInstructions 0x2c ((aeadCapacity 40#64 0xa0#64 4).drop 1) = true ∧
    checkFragment encryptInstructions 0x38 (capacityAgainstCount 0x98#64) = true ∧
    checkFragment decryptInstructions 0x26 openTagLength = true ∧
    checkFragment decryptInstructions 0x32 openTextCount = true ∧
    checkFragment decryptInstructions 0x36 (aeadCapacity 24#64 0xac#64 2) = true ∧
    checkFragment decryptInstructions 0x42 (capacityAgainstCount 0xa4#64) = true := by
  decide +kernel

def textLength (s : CPU) : Word := s.mem.read64 (s.reg 19#5 + 16#64)
def outputCapacity (s : CPU) : Word := s.mem.read64 (s.reg 21#5)

private theorem zero_reg (s : CPU) : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s

set_option maxHeartbeats 2000000 in
theorem open_tag_length_effect (s : CPU) :
    let out := execute openTagLength s
    out.pc = s.pc + (if (textLength s).toNat < 16 then 196#64 else 12#64) ∧
      out.reg 10#5 = 6#64 ∧ out.reg 22#5 = textLength s ∧ out.reg 5#5 = 16#64 ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [openTagLength, textLength, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
    Crypto.RISCV64.Branch.taken, zero_reg, BitVec.ult_eq_decide, BitVec.add_assoc]
  all_goals split <;> simp_all [BitVec.add_assoc, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put,
    Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.write]

theorem open_text_count_effect (s : CPU) :
    let out := execute openTextCount s
    out.reg 22#5 = s.reg 22#5 - s.reg 5#5 ∧ out.pc = s.pc + 4#64 ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [openTextCount, execute, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put,
    Crypto.RISCV64.CPU.reg]

set_option maxHeartbeats 2000000 in
theorem capacity_effect (s : CPU) (minimum displacement : Word) (width : Nat) :
    let out := execute (aeadCapacity minimum displacement width) s
    out.pc = s.pc + (if (outputCapacity s).toNat < minimum.toNat then 6#64 + BitVec.ofNat 64 width + displacement else 6#64 + BitVec.ofNat 64 width + 4#64) ∧
      out.reg 10#5 = 1#64 ∧ out.reg 5#5 = outputCapacity s ∧ out.reg 6#5 = minimum ∧
      out.reg 22#5 = s.reg 22#5 ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [aeadCapacity, outputCapacity, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
    Crypto.RISCV64.Branch.taken, zero_reg, BitVec.ult_eq_decide, BitVec.add_assoc]
  all_goals split <;> simp_all [BitVec.add_assoc, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put,
    Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.write]

theorem capacity_against_count_effect (s : CPU) (displacement : Word) :
    let avail := s.reg 5#5 - s.reg 6#5
    let out := execute (capacityAgainstCount displacement) s
    out.pc = s.pc + (if avail.toNat < (s.reg 22#5).toNat then 4#64 + displacement else 8#64) ∧
      out.reg 10#5 = s.reg 10#5 ∧ out.reg 22#5 = s.reg 22#5 ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [capacityAgainstCount, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken,
    BitVec.ult_eq_decide, BitVec.add_assoc]
  all_goals split <;> simp_all [BitVec.add_assoc, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put,
    Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.write]

end Crypto.Poly1305.RISCV64
