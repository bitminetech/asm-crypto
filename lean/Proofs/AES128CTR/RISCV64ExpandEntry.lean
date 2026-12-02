import Proofs.AES128CTR.RISCV64RegisterFrame
import Proofs.AES128CTR.KeySchedule
import Proofs.Poly1305.RISCV64CallerFrame

namespace Crypto.AES128CTR.RISCV64

set_option maxRecDepth 8192

open Crypto.RISCV64 (CPU Reg)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave caller_enter_execution reservedStack savedBase)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar op width)

def expandPC (base : BitVec 64) (offset : Nat) : BitVec 64 :=
  base + BitVec.ofNat 64 (expandOffset + offset)

def expandArguments : List Op := [scalar (.add 9 0 10) 2, scalar (.add 18 0 11) 2]

def expandCopyWord (offset : BitVec 64) : List Op :=
  [scalar (.load .double 5 9 offset) 4, scalar (.store .double 5 2 offset) 2]

def expandInitialize : List Op :=
  [scalar (.addi 19 0 4) 2, scalar (.auipc 20 0x1000) 4, scalar (.addi 20 20 0x21c) 4]

def expandSetup : List Op := expandArguments ++ expandCopyWord 0 ++ expandCopyWord 8 ++ expandInitialize

set_option maxRecDepth 8192 in
theorem expand_frame_code_bound :
    (expandInstructions.take 14).mapM decodeChunk = some ((callerEnter 240).map Op.core) ∧
    ((expandInstructions.drop 14).take 9).mapM decodeChunk = some expandSetup ∧
    (expandInstructions.drop (expandInstructions.length - 15)).mapM decodeChunk = some ((callerLeave 240).map Op.core) := by
  decide +kernel

theorem expand_round_constants_bound (i : Fin 10) :
    literals[i.val]?.map UInt8.toBitVec = some ((Nat.repeat EthLib.Cryptography.Aes.xtimes i.val 1).toBitVec) := by
  fin_cases i <;> decide +kernel

theorem expand_pc_plus (base : BitVec 64) (offset bytes : Nat) :
    expandPC base offset + BitVec.ofNat 64 bytes = expandPC base (offset + bytes) := by
  rw [expandPC, expandPC, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]

theorem expand_arguments_effect (s : CPU) :
    runDecoded expandArguments s = ((s.advance 4).put 9#5 (s.reg 10#5)).put 18#5 (s.reg 11#5) := by
  simp (config := {decide := true}) [expandArguments, runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put]
  simp [Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, BitVec.add_assoc,
    show s.reg 0#5 = 0#64 from rfl]

theorem expand_copy_effect (s : CPU) (offset : BitVec 64) :
    let value := s.mem.read64 (s.reg 9#5 + offset)
    runDecoded (expandCopyWord offset) s = ((s.advance 6).put 5#5 value).write
      (s.mem.write64 (s.reg 2#5 + offset) value) := by
  simp (config := {decide := true}) [expandCopyWord, runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store,
    Crypto.RISCV64.reg_put]
  simp [Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.write, BitVec.add_assoc]

private theorem expand_initialize_effect (s : CPU) :
    runDecoded expandInitialize s = ((s.advance 10).put 19#5 4#64).put 20#5 (s.pc + 0x121e#64) := by
  simp (config := {decide := true}) [expandInitialize, runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, BitVec.add_assoc]
  simp [Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, BitVec.add_assoc,
    show s.reg 0#5 = 0#64 from rfl]

def expandEnter (s : CPU) : CPU := Crypto.Poly1305.RISCV64.execute (callerEnter 240) s
def expandPrepare (s : CPU) : CPU := runDecoded expandSetup (expandEnter s)
def expandStack (s : CPU) : BitVec 64 := reservedStack s 240
def expandSavedMemory (s : CPU) : Crypto.RISCV64.Memory :=
  writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13

attribute [local irreducible] runDecoded

private theorem expand_setup_effect (s : CPU) :
    let out := runDecoded expandSetup s
    let copied := s.mem.write64 (s.reg 2#5) (s.mem.read64 (s.reg 10#5))
    out.reg 9#5 = s.reg 10#5 ∧ out.reg 18#5 = s.reg 11#5 ∧ out.reg 19#5 = 4#64 ∧
    out.reg 20#5 = s.pc + 0x122e#64 ∧ out.reg 2#5 = s.reg 2#5 ∧
    out.mem = copied.write64 (s.reg 2#5 + 8#64) (copied.read64 (s.reg 10#5 + 8#64)) ∧
    out.pc = s.pc + 26#64 := by
  simp only [expandSetup, run_append, expand_arguments_effect, expand_copy_effect, expand_initialize_effect]
  simp (config := {decide := true}) [Crypto.RISCV64.reg_put, BitVec.add_assoc]

set_option maxHeartbeats 650000 in
theorem expand_prepare_effect (base : BitVec 64) (s : CPU) (pc : s.pc = expandPC base 0) :
    let out := expandPrepare s
    let saved := expandSavedMemory s
    let copied := saved.write64 (expandStack s) (saved.read64 (s.reg 10#5))
    out.reg 9#5 = s.reg 10#5 ∧ out.reg 18#5 = s.reg 11#5 ∧ out.reg 19#5 = 4#64 ∧
    out.reg 20#5 = base + BitVec.ofNat 64 literalsOffset ∧ out.reg 2#5 = expandStack s ∧
    out.mem = copied.write64 (expandStack s + 8#64) (copied.read64 (s.reg 10#5 + 8#64)) ∧
    out.pc = expandPC base 0x36 := by
  let entered := expandEnter s
  obtain ⟨regs, position, memory⟩ := caller_enter_execution s 240
  have reg (r : Reg) : entered.reg r = (s.put 2#5 (expandStack s)).reg r := by
    unfold Crypto.RISCV64.CPU.reg
    rw [show entered.regs = _ from regs]
    rfl
  have stack : entered.reg 2#5 = expandStack s := by
    rw [reg]
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
  have key : entered.reg 10#5 = s.reg 10#5 := by
    rw [reg]
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
  have schedule : entered.reg 11#5 = s.reg 11#5 := by
    rw [reg]
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
  obtain ⟨keyReg, scheduleReg, count, constants, sp, mem, cursor⟩ := expand_setup_effect entered
  dsimp only [expandPrepare]
  refine ⟨keyReg.trans key, scheduleReg.trans schedule, count, ?_, sp.trans stack, ?_, ?_⟩
  · rw [constants, show entered.pc = s.pc + 28#64 from position, pc, expand_pc_plus base 0 28]
    exact expand_pc_plus base 28 0x122e
  · rw [mem, show entered.mem = expandSavedMemory s from memory, stack, key]
  · rw [cursor, show entered.pc = s.pc + 28#64 from position, pc, expand_pc_plus base 0 28]
    exact expand_pc_plus base 28 26

end Crypto.AES128CTR.RISCV64
