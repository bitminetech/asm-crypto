import Proofs.Poly1305.ARM64AeadGates
import Proofs.Poly1305.ARM64MacFragments
import Proofs.Poly1305.ARM64Replay

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)

def sealImage := routineImage encryptInstructions
def openImage := routineImage decryptInstructions

def aeadBlockArgs : List Arm64.Instr :=
  [macMove .x0 .x19, .str .W32 .xzr (.Offset .sp 128#64),
   addImm .x1 .sp 128, macMove .x2 .x20, addImm .x3 .sp 0]

def aeadInitArgs : List Arm64.Instr := [addImm .x1 .sp 64, addImm .x0 .sp 0]

def aeadXorCounter : Arm64.Instr := .moveWide .W32 .MOVZ .x9 1 0

def sealCipherArgs : List Arm64.Instr :=
  [addImm .x25 .x23 24, macMove .x0 .x19, macMove .x1 .x20, aeadXorCounter, .str .W32 .x9 (.Offset .sp 128#64), addImm .x2 .sp 128, readWord .x3 .x21 8,
   macAdd .x3 .x21 .x3, .str .W64 .x24 (.Offset .sp 136#64),
   addImm .x4 .sp 136, macMove .x5 .x25]

def openCiphertext : List Arm64.Instr := [readWord .x25 .x21 8, macAdd .x25 .x21 .x25]

def openCipherArgs : List Arm64.Instr :=
  [macMove .x0 .x19, macMove .x1 .x20, aeadXorCounter, .str .W32 .x9 (.Offset .sp 128#64), addImm .x2 .sp 128, macMove .x3 .x25,
   .str .W64 .x24 (.Offset .sp 136#64), addImm .x4 .sp 136, addImm .x5 .x23 24]

def aeadControlArgs : List Arm64.Instr :=
  [addImm .x9 .sp 0, .stp .W64 .x2 .x3 (.Offset .x9 0), macMove .x2 .x9]

def aeadControlMemory (m : Arm64.Memory) (sp count : Word) : Arm64.Memory :=
  writeWords m sp (fun i => if i = 0 then count else 1#64) 2

def aeadAadArgs : List Arm64.Instr :=
  [addImm .x0 .sp 64, readWord .x1 .x22 8, macAdd .x1 .x22 .x1, readWord .x2 .x22 16, setReg .x3 1] ++ aeadControlArgs

def aeadDataArgs : List Arm64.Instr :=
  [addImm .x0 .sp 64, macMove .x1 .x25, macMove .x2 .x24, setReg .x3 1] ++ aeadControlArgs

def aeadLengthsArgs : List Arm64.Instr :=
  [readWord .x9 .x22 16, addImm .x10 .sp 128, .stp .W64 .x9 .x24 (.Offset .x10 0),
   addImm .x0 .sp 64, addImm .x1 .sp 128, setReg .x2 16, setReg .x3 1] ++ aeadControlArgs

def aeadEmitArgs : List Arm64.Instr := [addImm .x0 .sp 64, addImm .x1 .sp 144]

def sealOutput : List Arm64.Instr :=
  [addImm .x9 .sp 144, .ldp .W64 false .x9 .x10 (.Offset .x9 0), macAdd .x11 .x25 .x24,
   .str .X64 .x9 (.Offset .x11 0), .str .X64 .x10 (.Offset .x11 8),
   setReg .x9 24, .str .X64 .x9 (.Offset .x23 8), addImm .x9 .x24 16,
   .str .X64 .x9 (.Offset .x23 16), setReg .x0 0]

def openOutput : List Arm64.Instr :=
  [setReg .x9 24, .str .X64 .x9 (.Offset .x23 8), .str .X64 .x24 (.Offset .x23 16), setReg .x0 0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 17000000 in
theorem aead_fragments_checked :
    checkStraightLine sealImage 0x50 aeadBlockArgs = true ∧
    checkStraightLine openImage 0x5c aeadBlockArgs = true ∧
    checkStraightLine sealImage 0x68 aeadInitArgs = true ∧
    checkStraightLine openImage 0x74 aeadInitArgs = true ∧
    checkStraightLine sealImage 0x74 sealCipherArgs = true ∧
    checkStraightLine openImage 0x80 openCiphertext = true ∧
    checkStraightLine sealImage 0xa4 aeadAadArgs = true ∧
    checkStraightLine openImage 0x88 aeadAadArgs = true ∧
    checkStraightLine sealImage 0xc8 aeadDataArgs = true ∧
    checkStraightLine openImage 0xac aeadDataArgs = true ∧
    checkStraightLine sealImage 0xe8 aeadLengthsArgs = true ∧
    checkStraightLine openImage 0xcc aeadLengthsArgs = true ∧
    checkStraightLine sealImage 0x114 aeadEmitArgs = true ∧
    checkStraightLine openImage 0xf8 aeadEmitArgs = true ∧
    checkStraightLine sealImage 0x120 sealOutput = true ∧
    checkStraightLine openImage 0x12c openCipherArgs = true ∧
    checkStraightLine openImage 0x154 openOutput = true := by decide +kernel

def cipherInputs (s : Arm64.State) (text : Word) : Word := s.mem.read64 (text + 8#64)
def aeadAadCount (s : Arm64.State) : Word := s.mem.read64 (s.readReg64 .x22 + 16#64)

private theorem scalar_sp (s : Arm64.State) (p : Arm64.PState) : (s.setPState p).sp = s.sp := by cases s; rfl

macro "aead_scalar" : tactic => `(tactic|
  simp (config := {decide := true}) [runDecoded, macMove, macAdd, addImm, readWord, setReg, Arm64.execInstWithSvc,
    Arm64.evalLogical, Arm64.execMoveWide, Arm64.execLdr, Arm64.evalAddSub, Arm64.execAddSubImm,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64, Arm64.evalAddrMode,
    Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.Memory.readSized,
    Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x9, Arm64.Reg.x10,
    Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x23, Arm64.Reg.x24, Arm64.Reg.x25,
    addWithCarry64_add, BitVec.add_assoc])

theorem aead_block_args_effect (s : Arm64.State) (aligned : s.spAligned = true)
    (write : s.mem.canWrite (s.sp + 128#64) 4 = true) :
    let out := runDecoded aeadBlockArgs s
    out.readReg64 .x0 = s.readReg64 .x19 ∧ out.readReg64 .x1 = s.sp + 128#64 ∧
      out.readReg64 .x2 = s.readReg64 .x20 ∧ out.readReg64 .x3 = s.sp ∧ out.mem = s.mem.write32 (s.sp + 128#64) 0#32 ∧
      out.sp = s.sp ∧ out.pc = s.pc + 20#64 ∧ out.status = s.status := by
  simp (config := {decide := true}) [aeadBlockArgs, runDecoded, macMove, addImm,
    Arm64.execInstWithSvc, Arm64.evalLogical, Arm64.evalAddSub, Arm64.execStr,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
    Arm64.MemWidth.bytes, Arm64.Memory.writeSized, Arm64.State.setMem, aligned, write,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift32, Arm64.shift64,
    Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x19, Arm64.Reg.x20,
    addWithCarry64_add, BitVec.add_assoc]
  cases s
  simp [Arm64.State.setPC, Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.State.readReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]

theorem aead_init_args_effect (s : Arm64.State) :
    let out := runDecoded aeadInitArgs s
    out.readReg64 .x1 = s.sp + 64#64 ∧ out.readReg64 .x0 = s.sp ∧ out.mem = s.mem ∧
      out.sp = s.sp ∧ out.pc = s.pc + 8#64 ∧ out.status = s.status := by
  simp only [aeadInitArgs]
  aead_scalar

def xorArgsMemory (s : Arm64.State) : Arm64.Memory :=
  (s.mem.write32 (s.sp + 128#64) 1#32).write64 (s.sp + 136#64) (s.readReg64 .x24)

private theorem xorSlotDelta (sp i : Word) :
    sp + 128#64 + i - (sp + 136#64) = i - 8#64 := by
  have bytes : (128#64 : Word) + -(136#64) = -(8#64) := by decide
  rw [← BitVec.sub_sub, BitVec.add_assoc, BitVec.add_comm sp, BitVec.add_sub_cancel, BitVec.add_comm 128#64]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, bytes]

set_option maxHeartbeats 3500000 in
theorem xorArgsMemory_counter (s : Arm64.State) :
    (xorArgsMemory s).read32 (s.sp + 128#64) = 1#32 := by
  unfold xorArgsMemory
  trans (s.mem.write32 (s.sp + 128#64) 1#32).read32 (s.sp + 128#64)
  · apply read32_of_cells
    intro i
    apply write64_cells_outside
    rw [xorSlotDelta, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have fit := i.isLt
    rw [Nat.mod_eq_of_lt (by omega : i.val < 2 ^ 64)]
    change 8 ≤ (2 ^ 64 - 8 + i.val) % 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · exact read32_write32 _ _ _

theorem xorArgsMemory_count (s : Arm64.State) :
    (xorArgsMemory s).read64 (s.sp + 136#64) = s.readReg64 .x24 := by
  unfold xorArgsMemory
  simpa [writeWords] using writeWords_word _ _ (fun _ => s.readReg64 .x24) 1 0 (by decide) (by decide)

theorem xorArgsMemory_frame (s : Arm64.State) (p : Word)
    (before : (p - s.sp).toNat < 128 ∨ 144 ≤ (p - s.sp).toNat) :
    (xorArgsMemory s).cells p = s.mem.cells p := by
  unfold xorArgsMemory
  have bound (i : Nat) (range : 128 ≤ i ∧ i ≤ 136) : 8 ≤ (p - (s.sp + BitVec.ofNat 64 i)).toNat := by
    have iFit : i < 2 ^ 64 := by omega
    rw [← BitVec.sub_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt iFit]
    have pFit := BitVec.isLt (p - s.sp)
    rcases before with h | h
    · have value : 2 ^ 64 - i + (p - s.sp).toNat < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt value]; omega
    · have h' : i ≤ (p - s.sp).toNat := by omega
      have value : 2 ^ 64 - i + (p - s.sp).toNat = 2 ^ 64 + ((p - s.sp).toNat - i) := by omega
      rw [value, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
  rw [write64_cells_outside, write32_cells_outside]
  · exact (by decide : 4 ≤ 8).trans (bound 128 (by decide))
  · exact bound 136 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 14000000 in
theorem seal_cipher_args_effect (s : Arm64.State) (aligned : s.spAligned = true)
    (counter : s.mem.canWrite (s.sp + 128#64) 4 = true)
    (count : s.mem.canWrite (s.sp + 136#64) 8 = true)
    (read : s.mem.canRead (s.readReg64 .x21 + 8#64) 8 = true)
    (offset : (s.mem.write32 (s.sp + 128#64) 1#32).read64 (s.readReg64 .x21 + 8#64) =
      s.mem.read64 (s.readReg64 .x21 + 8#64)) :
    let out := runDecoded sealCipherArgs s
    out.readReg64 .x0 = s.readReg64 .x19 ∧ out.readReg64 .x1 = s.readReg64 .x20 ∧
      out.readReg64 .x2 = s.sp + 128#64 ∧ out.readReg64 .x3 = s.readReg64 .x21 + cipherInputs s (s.readReg64 .x21) ∧
      out.readReg64 .x4 = s.sp + 136#64 ∧ out.readReg64 .x5 = s.readReg64 .x23 + 24#64 ∧
      out.readReg64 .x25 = s.readReg64 .x23 + 24#64 ∧ out.mem = xorArgsMemory s ∧ out.sp = s.sp ∧
      out.pc = s.pc + 44#64 ∧ out.status = s.status := by
  unfold Arm64.State.spAligned at aligned
  have aligned' : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp aligned
  have countKeep : s.mem.canWrite (s.sp + 136#64) 8 ≠ false := by simp [count]
  have write := canWrite_write32 s.mem (s.sp + 128#64) 1#32 (s.sp + 136#64) 8
  have readable := canRead_write32 s.mem (s.sp + 128#64) 1#32 _ _ read
  simp (config := {decide := true}) [sealCipherArgs, aeadXorCounter, xorArgsMemory, cipherInputs,
    runDecoded, macMove, macAdd, addImm, readWord, Arm64.execInstWithSvc, Arm64.evalLogical, Arm64.execMoveWide,
    Arm64.execStr, Arm64.execLdr, Arm64.evalAddSub, Arm64.execAddSubImm, Arm64.State.setMem, Arm64.MemWidth.bytes,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift32, Arm64.shift64, Arm64.evalAddrMode,
    Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.Memory.readSized,
    Arm64.Memory.writeSized, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4,
    Arm64.Reg.x5, Arm64.Reg.x9, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x23, Arm64.Reg.x24,
    Arm64.Reg.x25, Arm64.State.spAligned, aligned, counter, count, write, addWithCarry64_add, BitVec.add_assoc, read, readable, offset]
  all_goals
    simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC,
      Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x21, Arm64.Reg.x24,
      aligned, counter, count, BitVec.add_assoc] at read offset readable ⊢
  all_goals simp [readable, offset, aligned', countKeep, BitVec.add_assoc]

theorem open_ciphertext_effect (s : Arm64.State) (read : s.mem.canRead (s.readReg64 .x21 + 8#64) 8 = true) :
    let out := runDecoded openCiphertext s
    out.readReg64 .x25 = s.readReg64 .x21 + cipherInputs s (s.readReg64 .x21) ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.pc = s.pc + 8#64 ∧ out.status = s.status := by
  simp only [openCiphertext, cipherInputs]
  have readOffset : s.mem.canRead (s.readReg64 (.gpr 21#5) + 8#64) 8 = true := read
  aead_scalar
  all_goals simp [readOffset, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 14000000 in
theorem open_cipher_args_effect (s : Arm64.State) (aligned : s.spAligned = true)
    (counter : s.mem.canWrite (s.sp + 128#64) 4 = true)
    (count : s.mem.canWrite (s.sp + 136#64) 8 = true)
 :
    let out := runDecoded openCipherArgs s
    out.readReg64 .x0 = s.readReg64 .x19 ∧ out.readReg64 .x1 = s.readReg64 .x20 ∧
      out.readReg64 .x2 = s.sp + 128#64 ∧ out.readReg64 .x3 = s.readReg64 .x25 ∧
      out.readReg64 .x4 = s.sp + 136#64 ∧ out.readReg64 .x5 = s.readReg64 .x23 + 24#64 ∧
      out.mem = xorArgsMemory s ∧ out.sp = s.sp ∧
      out.pc = s.pc + 36#64 ∧ out.status = s.status := by
  unfold Arm64.State.spAligned at aligned
  have write := canWrite_write32 s.mem (s.sp + 128#64) 1#32 (s.sp + 136#64) 8
  simp (config := {decide := true}) [openCipherArgs, aeadXorCounter, xorArgsMemory, cipherInputs,
    runDecoded, macMove, macAdd, addImm, readWord, Arm64.execInstWithSvc, Arm64.evalLogical, Arm64.execMoveWide,
    Arm64.execStr, Arm64.execLdr, Arm64.evalAddSub, Arm64.execAddSubImm, Arm64.State.setMem, Arm64.MemWidth.bytes,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift32, Arm64.shift64, Arm64.evalAddrMode,
    Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.Memory.readSized,
    Arm64.Memory.writeSized, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4,
    Arm64.Reg.x5, Arm64.Reg.x9, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x23, Arm64.Reg.x24,
    Arm64.Reg.x25, Arm64.State.spAligned, aligned, counter, count, write, addWithCarry64_add, BitVec.add_assoc]
  all_goals
    simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC,
      Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x24, aligned, counter,
      count, BitVec.add_assoc] at *


set_option maxRecDepth 8192 in
set_option maxHeartbeats 9500000 in
theorem aead_aad_args_effect (s : Arm64.State)
    (offset : s.mem.canRead (s.readReg64 .x22 + 8#64) 8 = true)
    (count : s.mem.canRead (s.readReg64 .x22 + 16#64) 8 = true)
    (low : s.mem.canWrite s.sp 8 = true) (high : s.mem.canWrite (s.sp + 8#64) 8 = true) :
    let out := runDecoded aeadAadArgs s
    out.readReg64 .x0 = s.sp + 64#64 ∧ out.readReg64 .x1 = s.readReg64 .x22 + cipherInputs s (s.readReg64 .x22) ∧
      out.readReg64 .x2 = s.sp ∧ out.mem = aeadControlMemory s.mem s.sp (aeadAadCount s) ∧
      out.sp = s.sp ∧ out.pc = s.pc + 32#64 ∧ out.status = s.status := by
  have readOffset : s.mem.canRead (s.readReg64 (.gpr 22#5) + 8#64) 8 = true := offset
  have readCount : s.mem.canRead (s.readReg64 (.gpr 22#5) + 16#64) 8 = true := count
  simp only [aeadAadArgs, aeadControlArgs, cipherInputs, aeadAadCount, aeadControlMemory, writeWords]
  aead_scalar
  all_goals simp [Arm64.execStp, Arm64.evalAddrMode, Arm64.Memory.writeSized, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.Reg.x9, Arm64.Reg.x2, Arm64.Reg.x3, readOffset, readCount, low, high,
    BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9500000 in
theorem aead_data_args_effect (s : Arm64.State)
    (low : s.mem.canWrite s.sp 8 = true) (high : s.mem.canWrite (s.sp + 8#64) 8 = true) :
    let out := runDecoded aeadDataArgs s
    out.readReg64 .x0 = s.sp + 64#64 ∧ out.readReg64 .x1 = s.readReg64 .x25 ∧
      out.readReg64 .x2 = s.sp ∧ out.mem = aeadControlMemory s.mem s.sp (s.readReg64 .x24) ∧
      out.sp = s.sp ∧ out.pc = s.pc + 28#64 ∧ out.status = s.status := by
  simp only [aeadDataArgs, aeadControlArgs, aeadControlMemory, writeWords]
  aead_scalar
  all_goals simp [Arm64.execStp, Arm64.evalAddrMode, Arm64.Memory.writeSized, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.Reg.x9, Arm64.Reg.x2, Arm64.Reg.x3, low, high, BitVec.add_assoc]

theorem aead_emit_args_effect (s : Arm64.State) :
    let out := runDecoded aeadEmitArgs s
    out.readReg64 .x0 = s.sp + 64#64 ∧ out.readReg64 .x1 = s.sp + 144#64 ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.pc = s.pc + 8#64 ∧ out.status = s.status := by
  simp only [aeadEmitArgs]
  aead_scalar

def aeadLengthsMemory (s : Arm64.State) : Arm64.Memory :=
  writeWords s.mem (s.sp + 128#64)
    (fun i => if i = 0 then aeadAadCount s else s.readReg64 .x24) 2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem aead_lengths_args_effect (s : Arm64.State)
    (count : s.mem.canRead (s.readReg64 .x22 + 16#64) 8 = true)
    (low : s.mem.canWrite (s.sp + 128#64) 8 = true)
    (high : s.mem.canWrite (s.sp + 136#64) 8 = true)
    (ctrlLow : s.mem.canWrite s.sp 8 = true) (ctrlHigh : s.mem.canWrite (s.sp + 8#64) 8 = true) :
    let out := runDecoded aeadLengthsArgs s
    out.readReg64 .x0 = s.sp + 64#64 ∧ out.readReg64 .x1 = s.sp + 128#64 ∧
      out.readReg64 .x2 = s.sp ∧
      out.mem = aeadControlMemory (aeadLengthsMemory s) s.sp 16#64 ∧ out.sp = s.sp ∧ out.pc = s.pc + 40#64 ∧ out.status = s.status := by
  simp (config := {decide := true}) [aeadLengthsArgs, aeadControlArgs, aeadControlMemory, aeadLengthsMemory, aeadAadCount, writeWords, runDecoded,
    readWord, addImm, setReg, macMove, Arm64.execInstWithSvc, Arm64.execStp, Arm64.execLdr, Arm64.execMoveWide,
    Arm64.evalAddSub, Arm64.execAddSubImm, Arm64.evalAddrMode, Arm64.checkAddrSPAligned,
    Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.Memory.readSized, Arm64.Memory.writeSized,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3,
    Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x22, Arm64.Reg.x24, addWithCarry64_add, count, low, high,
    Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, ctrlLow, ctrlHigh, canWrite_write64,
    BitVec.add_assoc]

def aeadOutputHeader (m : Arm64.Memory) (p size : Word) : Arm64.Memory :=
  (m.write64 (p + 8#64) 24#64).write64 (p + 16#64) size

def sealTagTarget (s : Arm64.State) : Word := s.readReg64 .x25 + s.readReg64 .x24

def sealOutputMemory (s : Arm64.State) : Arm64.Memory :=
  let tag := sealTagTarget s
  let stored := (s.mem.write64 tag (s.mem.read64 (s.sp + 144#64))).write64 (tag + 8#64)
    (s.mem.read64 (s.sp + 152#64))
  aeadOutputHeader stored (s.readReg64 .x23) (s.readReg64 .x24 + 16#64)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem seal_output_effect (s : Arm64.State)
    (readyLow : s.mem.canRead (s.sp + 144#64) 8 = true)
    (readyHigh : s.mem.canRead (s.sp + 152#64) 8 = true)
    (targetLow : s.mem.canWrite (sealTagTarget s) 8 = true)
    (targetHigh : s.mem.canWrite (sealTagTarget s + 8#64) 8 = true)
    (offset : s.mem.canWrite (s.readReg64 .x23 + 8#64) 8 = true)
    (count : s.mem.canWrite (s.readReg64 .x23 + 16#64) 8 = true) :
    let out := runDecoded sealOutput s
    out.mem = sealOutputMemory s ∧ out.readReg64 .x0 = 0#64 ∧ out.sp = s.sp ∧
      out.pc = s.pc + 40#64 ∧ out.status = s.status := by
  simp only [sealTagTarget, Arm64.Reg.x25, Arm64.Reg.x24, BitVec.add_assoc] at targetLow targetHigh
  simp (config := {decide := true}) [sealOutput, sealOutputMemory, sealTagTarget, aeadOutputHeader, runDecoded,
    macAdd, addImm, setReg, Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execStr, Arm64.execMoveWide,
    Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
    Arm64.checkRegSPAligned, Arm64.Memory.readSized, Arm64.Memory.writeSized, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.Reg.x0, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x23, Arm64.Reg.x24,
    Arm64.Reg.x25, Arm64.shiftVal, Arm64.shift64, addWithCarry64_add, canWrite_write64, readyLow, readyHigh,
    targetLow, targetHigh, offset, count, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem open_output_effect (s : Arm64.State)
    (offset : s.mem.canWrite (s.readReg64 .x23 + 8#64) 8 = true)
    (count : s.mem.canWrite (s.readReg64 .x23 + 16#64) 8 = true) :
    let out := runDecoded openOutput s
    out.mem = aeadOutputHeader s.mem (s.readReg64 .x23) (s.readReg64 .x24) ∧
      out.readReg64 .x0 = 0#64 ∧ out.sp = s.sp ∧ out.pc = s.pc + 16#64 ∧ out.status = s.status := by
  simp (config := {decide := true}) [openOutput, aeadOutputHeader, runDecoded,
    setReg, Arm64.execInstWithSvc, Arm64.execStr, Arm64.execMoveWide, Arm64.evalAddrMode,
    Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.Memory.writeSized,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x0, Arm64.Reg.x9, Arm64.Reg.x23, Arm64.Reg.x24,
    canWrite_write64, offset, count, BitVec.add_assoc]

end Crypto.Poly1305.ARM64
