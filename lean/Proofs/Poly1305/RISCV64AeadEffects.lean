import Proofs.Poly1305.RISCV64AeadCode

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside)

def aadSource (s : CPU) : Word := s.mem.read64 (s.reg 20#5 + 8#64) + s.reg 20#5
def aadCount (s : CPU) : Word := s.mem.read64 (s.reg 20#5 + 16#64)
def textSource (s : CPU) : Word := s.mem.read64 (s.reg 19#5 + 8#64) + s.reg 19#5
def cipherOutput (s : CPU) : Word := s.reg 21#5 + 24#64
def polyState (s : CPU) : Word := s.reg 2#5 + 64#64
def lengthSource (s : CPU) : Word := s.reg 2#5 + 128#64
def tagDestination (s : CPU) : Word := s.reg 2#5 + 144#64

def aeadControlMemory (m : Arm64.Memory) (sp count : Word) : Arm64.Memory :=
  writeWords m sp (fun i => if i = 0 then count else 1#64) 2

theorem aead_control_memory_count (m : Arm64.Memory) (sp count : Word) :
    (aeadControlMemory m sp count).read64 sp = count := by
  simpa [aeadControlMemory] using writeWords_word m sp (fun i => if i = 0 then count else 1#64)
    2 0 (by decide) (by decide)

theorem aead_control_memory_pad (m : Arm64.Memory) (sp count : Word) :
    (aeadControlMemory m sp count).read64 (sp + 8#64) = 1#64 :=
  writeWords_word m sp (fun i => if i = 0 then count else 1#64) 2 1 (by decide) (by decide)

theorem aead_control_memory_outside (m : Arm64.Memory) (sp count p : Word) (apart : 16 ≤ (p - sp).toNat) :
    (aeadControlMemory m sp count).cells p = m.cells p :=
  writeWords_outside _ _ _ 2 _ apart

def xorArgsMemory (s : CPU) : Arm64.Memory :=
  (s.mem.write32 (s.reg 2#5 + 128#64) 1#32).write64 (s.reg 2#5 + 136#64) (s.reg 22#5)

private theorem zero_reg (s : CPU) : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem seal_cipher_args_effect (s : CPU)
    (source : (s.mem.write32 (s.reg 2#5 + 128#64) 1#32).read64 (s.reg 19#5 + 8#64) =
      s.mem.read64 (s.reg 19#5 + 8#64)) :
    let out := execute sealCipherArgs s
    out.pc = s.pc + 26#64 ∧ out.mem = xorArgsMemory s ∧
    out.reg 10#5 = s.reg 9#5 ∧ out.reg 11#5 = s.reg 18#5 ∧ out.reg 12#5 = s.reg 2#5 + 128#64 ∧
    out.reg 13#5 = textSource s ∧ out.reg 14#5 = s.reg 2#5 + 136#64 ∧ out.reg 15#5 = cipherOutput s ∧
    out.reg 23#5 = cipherOutput s := by
  simp (config := {decide := true}) [sealCipherArgs, execute, scalar, moveReg, loadImmediate, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store, xorArgsMemory, zero_reg, source, textSource, cipherOutput, BitVec.add_assoc]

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
    out.pc = s.pc + 20#64 ∧ out.mem = xorArgsMemory s ∧
    out.reg 10#5 = s.reg 9#5 ∧ out.reg 11#5 = s.reg 18#5 ∧ out.reg 12#5 = s.reg 2#5 + 128#64 ∧
    out.reg 13#5 = s.reg 23#5 ∧ out.reg 14#5 = s.reg 2#5 + 136#64 ∧ out.reg 15#5 = cipherOutput s := by
  simp (config := {decide := true}) [openCipherArgs, execute, scalar, moveReg, loadImmediate, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.store, xorArgsMemory, zero_reg, cipherOutput, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem aad_args_effect (s : CPU) :
    let out := execute aeadAadArgs s
    out.pc = s.pc + 20#64 ∧ out.mem = aeadControlMemory s.mem (s.reg 2#5) (aadCount s) ∧
    out.reg 10#5 = polyState s ∧ out.reg 11#5 = aadSource s ∧ out.reg 12#5 = s.reg 2#5 := by
  simp (config := {decide := true}) [aeadAadArgs, aeadControlArgs, aeadControlMemory, writeWords, Crypto.RISCV64.Width.store, execute, scalar, moveReg, loadImmediate, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.load, zero_reg, polyState, aadSource, aadCount, BitVec.add_assoc]

theorem data_args_effect (s : CPU) :
    let out := execute aeadDataArgs s
    out.pc = s.pc + 14#64 ∧ out.mem = aeadControlMemory s.mem (s.reg 2#5) (s.reg 22#5) ∧ out.reg 10#5 = polyState s ∧
    out.reg 11#5 = s.reg 23#5 ∧ out.reg 12#5 = s.reg 2#5 := by
  simp (config := {decide := true}) [aeadDataArgs, aeadControlArgs, aeadControlMemory, writeWords, Crypto.RISCV64.Width.store, execute, scalar, moveReg, loadImmediate, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    zero_reg, polyState, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem lengths_args_effect (s : CPU) :
    let out := execute aeadLengthsArgs s
    out.pc = s.pc + 22#64 ∧
    out.mem = aeadControlMemory ((s.mem.write64 (lengthSource s) (aadCount s)).write64
      (lengthSource s + 8#64) (s.reg 22#5)) (s.reg 2#5) 16#64 ∧
    out.reg 10#5 = polyState s ∧ out.reg 11#5 = lengthSource s ∧ out.reg 12#5 = s.reg 2#5 := by
  simp (config := {decide := true}) [aeadLengthsArgs, aeadControlArgs, aeadControlMemory, writeWords, Crypto.RISCV64.Width.store, execute, scalar, moveReg, loadImmediate, Op.step,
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
