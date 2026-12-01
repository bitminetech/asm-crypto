import Proofs.Poly1305.RISCV64AeadCode

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU Access)

def aadSource (s : CPU) : Word := s.mem.read64 (s.reg 20#5 + 8#64) + s.reg 20#5
def aadCount (s : CPU) : Word := s.mem.read64 (s.reg 20#5 + 16#64)
def textSource (s : CPU) : Word := s.mem.read64 (s.reg 19#5 + 8#64) + s.reg 19#5
def cipherOutput (s : CPU) : Word := s.reg 21#5 + 24#64
def polyState (s : CPU) : Word := s.reg 2#5 + 64#64
def lengthSource (s : CPU) : Word := s.reg 2#5 + 128#64
def tagDestination (s : CPU) : Word := s.reg 2#5 + 144#64

private theorem zero_reg (s : CPU) : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem seal_cipher_args_effect (s : CPU) :
    let out := execute sealCipherArgs s
    out.pc = s.pc + 20#64 ∧ out.mem = s.mem ∧
    out.reg 10#5 = s.reg 9#5 ∧ out.reg 11#5 = s.reg 18#5 ∧ out.reg 12#5 = 1#64 ∧
    out.reg 13#5 = textSource s ∧ out.reg 14#5 = cipherOutput s ∧ out.reg 15#5 = s.reg 22#5 ∧
    out.reg 23#5 = cipherOutput s := by
  simp (config := {decide := true}) [sealCipherArgs, execute, scalar, moveReg, loadImmediate, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.load, zero_reg, textSource, cipherOutput, BitVec.add_assoc]

theorem open_cipher_record_effect (s : CPU) :
    let out := execute openCipherRecord s
    out.pc = s.pc + 6#64 ∧ out.mem = s.mem ∧ out.reg 23#5 = textSource s := by
  simp (config := {decide := true}) [openCipherRecord, execute, scalar, moveReg, loadImmediate, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.load, zero_reg, textSource, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem open_cipher_args_effect (s : CPU) :
    let out := execute openCipherArgs s
    out.pc = s.pc + 14#64 ∧ out.mem = s.mem ∧
    out.reg 10#5 = s.reg 9#5 ∧ out.reg 11#5 = s.reg 18#5 ∧ out.reg 12#5 = 1#64 ∧
    out.reg 13#5 = s.reg 23#5 ∧ out.reg 14#5 = cipherOutput s ∧ out.reg 15#5 = s.reg 22#5 := by
  simp (config := {decide := true}) [openCipherArgs, execute, scalar, moveReg, loadImmediate, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    zero_reg, cipherOutput, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem aad_args_effect (s : CPU) :
    let out := execute aeadAadArgs s
    out.pc = s.pc + 14#64 ∧ out.mem = s.mem ∧
    out.reg 10#5 = polyState s ∧ out.reg 11#5 = aadSource s ∧ out.reg 12#5 = aadCount s ∧ out.reg 13#5 = 1#64 := by
  simp (config := {decide := true}) [aeadAadArgs, execute, scalar, moveReg, loadImmediate, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.load, zero_reg, polyState, aadSource, aadCount, BitVec.add_assoc]

theorem data_args_effect (s : CPU) :
    let out := execute aeadDataArgs s
    out.pc = s.pc + 8#64 ∧ out.mem = s.mem ∧ out.reg 10#5 = polyState s ∧
    out.reg 11#5 = s.reg 23#5 ∧ out.reg 12#5 = s.reg 22#5 ∧ out.reg 13#5 = 1#64 := by
  simp (config := {decide := true}) [aeadDataArgs, execute, scalar, moveReg, loadImmediate, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    zero_reg, polyState, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem lengths_args_effect (s : CPU) :
    let out := execute aeadLengthsArgs s
    out.pc = s.pc + 16#64 ∧
    out.mem = (s.mem.write64 (lengthSource s) (aadCount s)).write64 (lengthSource s + 8#64) (s.reg 22#5) ∧
    out.reg 10#5 = polyState s ∧ out.reg 11#5 = lengthSource s ∧ out.reg 12#5 = 16#64 ∧ out.reg 13#5 = 1#64 := by
  simp (config := {decide := true}) [aeadLengthsArgs, execute, scalar, moveReg, loadImmediate, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store, zero_reg, polyState, lengthSource, aadCount, BitVec.add_assoc]

theorem emit_args_effect (s : CPU) :
    let out := execute aeadEmitArgs s
    out.pc = s.pc + 4#64 ∧ out.mem = s.mem ∧ out.reg 10#5 = polyState s ∧ out.reg 11#5 = tagDestination s := by
  simp (config := {decide := true}) [aeadEmitArgs, execute, scalar, moveReg, loadImmediate, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    zero_reg, polyState, tagDestination, BitVec.add_assoc]

theorem seal_tag_start_effect (s : CPU) :
    let out := execute sealTagStart s
    out.pc = s.pc + 6#64 ∧ out.mem = s.mem ∧ out.reg 6#5 = s.reg 23#5 + s.reg 22#5 ∧ out.reg 7#5 = 0#64 := by
  simp (config := {decide := true}) [sealTagStart, execute, scalar, moveReg, loadImmediate, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    zero_reg, BitVec.add_assoc]

theorem open_tag_start_effect (s : CPU) :
    let out := execute openTagStart s
    out.pc = s.pc + 8#64 ∧ out.mem = s.mem ∧ out.reg 6#5 = s.reg 23#5 + s.reg 22#5 ∧
    out.reg 7#5 = 0#64 ∧ out.reg 30#5 = 0#64 := by
  simp (config := {decide := true}) [openTagStart, sealTagStart, execute, scalar, moveReg, loadImmediate, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    zero_reg, BitVec.add_assoc]

set_option maxHeartbeats 3200000 in
theorem seal_header_effect (s : CPU) :
    let out := execute sealHeader s
    out.pc = s.pc + 16#64 ∧ out.reg 10#5 = 0#64 ∧
    out.mem = (s.mem.write64 (s.reg 21#5 + 8#64) 24#64).write64 (s.reg 21#5 + 16#64) (s.reg 22#5 + 16#64) := by
  simp (config := {decide := true}) [sealHeader, execute, scalar, moveReg, loadImmediate, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.store, zero_reg, BitVec.add_assoc]

theorem open_header_effect (s : CPU) :
    let out := execute openHeader s
    out.pc = s.pc + 12#64 ∧ out.reg 10#5 = 0#64 ∧
    out.mem = (s.mem.write64 (s.reg 21#5 + 8#64) 24#64).write64 (s.reg 21#5 + 16#64) (s.reg 22#5) := by
  simp (config := {decide := true}) [openHeader, execute, scalar, moveReg, loadImmediate, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.store, zero_reg, BitVec.add_assoc]

end Crypto.Poly1305.RISCV64
