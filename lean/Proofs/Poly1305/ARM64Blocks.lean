import Proofs.Poly1305.ARM64BlockMultiply
import Proofs.ARM64.ImportedCounter

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)

def addImm (dst src : Arm64.Reg) (imm : BitVec 12) := Arm64.Instr.addSubImm .W64 .ADD dst src imm false
def subImm (dst src : Arm64.Reg) (imm : BitVec 12) := Arm64.Instr.addSubImm .W64 .SUB dst src imm false
def readWord (dst src : Arm64.Reg) (off : Word) := Arm64.Instr.ldr .W64 .X64 false dst (.Offset src off)
def setReg (dst : Arm64.Reg) (value : BitVec 16) := Arm64.Instr.moveWide .W64 .MOVZ dst value 0

@[local simp] private theorem sp_set_pstate (s : Arm64.State) (p : Arm64.PState) :
    (s.setPState p).sp = s.sp := by cases s; rfl

@[local simp] private theorem sp_set_mem (s : Arm64.State) (m : Arm64.Memory) :
    (s.setMem m).sp = s.sp := by cases s; rfl

def blocksEnter : List Arm64.Instr :=
  [subImm .sp .sp 16,
   .ldp .W64 false .x4 .x5 (.Offset .x0 0), readWord .x6 .x0 16,
   .ldp .W64 false .x7 .x8 (.Offset .x0 24), readWord .x13 .x0 40,
   .ldp .W64 false .x2 .x15 (.Offset .x2 0)]

def blocksGuard : List Arm64.Instr :=
  [.cbz .W64 false .x2 180#64,
   .addSubImm .W64 .SUBS .xzr .x2 16 false,
   .bCond .CS 40#64]

def clearTail : List Arm64.Instr := [.stp .W64 .xzr .xzr (.Offset .sp 0), setReg .x9 0]

def copyTailByte : List Arm64.Instr :=
  [.ldr .W32 .B8 false .x10 (.RegOffset .x1 .x9 .UXTX 0),
   .str .B8 .x10 (.RegOffset .sp .x9 .UXTX 0),
   addImm .x9 .x9 1,
   .addSubShift .W64 .SUBS .xzr .x9 .x2 .LSL 0,
   .bCond .CC (-16#64)]

def selectTail : List Arm64.Instr := [addImm .x1 .sp 0, setReg .x2 16]

def blockInput : List Arm64.Instr :=
  [readWord .x9 .x1 0, readWord .x10 .x1 8, addImm .x1 .x1 16, subImm .x2 .x2 16]

def repeatBlocks : Arm64.Instr := .b (-176#64)

def blocksFinish : List Arm64.Instr :=
  [.stp .W64 .x4 .x5 (.Offset .x0 0), .str .X64 .x6 (.Offset .x0 16), setReg .x0 0, addImm .sp .sp 16, .ret .lr]

def blocksProgram : List Arm64.Instr :=
  blocksEnter ++ blocksGuard ++ clearTail ++ copyTailByte ++ selectTail ++ blockInput ++
    blockAdd ++ blockMultiply ++ blockFold ++ [repeatBlocks] ++ blocksFinish

theorem blocks_program_decoded : blocksInstructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some blocksProgram := by
  decide +kernel

structure BlocksState (s : Arm64.State) : Prop where
  readWords : ∀ i < 6, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (8 * i)) 8 = true
  writeWords : ∀ i < 3, s.mem.canWrite (s.readReg64 .x0 + BitVec.ofNat 64 (8 * i)) 8 = true
  controlLow : s.mem.canRead (s.readReg64 .x2) 8 = true
  controlHigh : s.mem.canRead (s.readReg64 .x2 + 8#64) 8 = true
  frame : (s.sp - 16#64).toNat % 16 = 0

def blocksCountWord (s : Arm64.State) : Word := s.mem.read64 (s.readReg64 .x2)
def blocksPadWord (s : Arm64.State) : Word := s.mem.read64 (s.readReg64 .x2 + 8#64)
def blocksInputCount (s : Arm64.State) : Nat := (blocksCountWord s).toNat

def limb (s : Arm64.State) (i : Nat) : Word := s.mem.read64 (s.readReg64 .x0 + BitVec.ofNat 64 (8 * i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7200000 in
theorem enter_blocks (s : Arm64.State) (entry : BlocksState s) :
    let out := runDecoded blocksEnter s
    out.readReg64 .x4 = limb s 0 ∧ out.readReg64 .x5 = limb s 1 ∧ out.readReg64 .x6 = limb s 2 ∧
    out.readReg64 .x7 = limb s 3 ∧ out.readReg64 .x8 = limb s 4 ∧ out.readReg64 .x13 = limb s 5 ∧
    out.readReg64 .x15 = blocksPadWord s ∧ out.readReg64 .x0 = s.readReg64 .x0 ∧
    out.readReg64 .x1 = s.readReg64 .x1 ∧ out.readReg64 .x2 = blocksCountWord s ∧
    out.readReg64 .lr = s.readReg64 .lr ∧ out.sp = s.sp - 16#64 ∧ out.mem = s.mem ∧
    out.pc = s.pc + 24#64 ∧ out.status = s.status := by
  have h0 := entry.readWords 0 (by decide)
  have h1 := entry.readWords 1 (by decide)
  have h2 := entry.readWords 2 (by decide)
  have r0 := entry.readWords 3 (by decide)
  have r1 := entry.readWords 4 (by decide)
  have scaled := entry.readWords 5 (by decide)
  have reserve : (Arm64.AddWithCarry64 s.sp 18446744073709551599#64 true).1 = s.sp - 16#64 :=
    addWithCarry64_sub s.sp 16#64
  simp only [Nat.reduceMul, BitVec.add_zero] at h0 h1 h2 r0 r1 scaled
  simp (config := {decide := true}) [blocksEnter, subImm, readWord, runDecoded, limb,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execLdr, Arm64.execLdp,
    Arm64.evalAddSub, Arm64.evalLogical, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
    Arm64.checkRegSPAligned, Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3,
    Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x13,
    Arm64.Reg.x15, Arm64.Reg.lr, Arm64.shiftVal, Arm64.shift64, reserve, BitVec.add_assoc,
    h0, h1, h2, r0, r1, scaled, blocksCountWord, blocksPadWord, entry.controlLow, entry.controlHigh]

theorem blocks_zero (s : Arm64.State) (zero : s.readReg64 .x2 = 0#64) :
    execute (.cbz .W64 false .x2 180#64) s = s.setPC (s.pc + 180#64) := by
  simp [execute, Arm64.execInstWithSvc, Arm64.State.readReg, zero]

theorem blocks_nonzero (s : Arm64.State) (nonzero : s.readReg64 .x2 ≠ 0#64) :
    execute (.cbz .W64 false .x2 180#64) s = s.advancePC := by
  simp [execute, Arm64.execInstWithSvc, Arm64.State.readReg, nonzero]

theorem select_full_block (s : Arm64.State) :
    let out := runDecoded (blocksGuard.drop 1) s
    out.pc = s.pc + (if 16 ≤ (s.readReg64 .x2).toNat then 44#64 else 8#64) ∧
    out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧ ∀ r, out.readReg64 r = s.readReg64 r := by
  have carry := carry64_sub_ge (s.readReg64 .x2) 16#64
  change (Arm64.AddWithCarry64 (s.readReg64 .x2) 18446744073709551599#64 true).2.c =
    decide (16 ≤ (s.readReg64 .x2).toNat) at carry
  simp only [blocksGuard, List.drop_succ_cons, List.drop_zero]
  simp [runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.ConditionHolds,
    Arm64.State.readReg, Arm64.State.writeReg, carry, BitVec.add_assoc]
  all_goals split <;> simp_all [BitVec.add_assoc]

def paddedTail (s : Arm64.State) : Arm64.Memory := (s.mem.write64 s.sp 0).write64 (s.sp + 8#64) 0

theorem clear_tail (s : Arm64.State) (aligned : s.spAligned = true)
    (low : s.mem.canWrite s.sp 8 = true) (high : s.mem.canWrite (s.sp + 8#64) 8 = true) :
    let out := runDecoded clearTail s
    out.mem = paddedTail s ∧ out.readReg64 .x9 = 0 ∧ out.sp = s.sp ∧ out.status = s.status ∧
    out.pc = s.pc + 8#64 := by
  simp [clearTail, setReg, runDecoded, paddedTail, Arm64.execInstWithSvc, Arm64.execStp,
    Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.evalAddrMode,
    Arm64.Memory.writeSized, Arm64.execMoveWide, Arm64.State.writeReg, aligned, low, high,
    Arm64.Reg.x9, BitVec.add_assoc]

structure TailCopyEntry (s : Arm64.State) : Prop where
  aligned : s.spAligned = true
  valid : (s.readReg64 .x9).toNat < (s.readReg64 .x2).toNat
  count : (s.readReg64 .x2).toNat < 16
  source : s.mem.canRead (s.readReg64 .x1 + s.readReg64 .x9) 1 = true
  target : s.mem.canWrite (s.sp + s.readReg64 .x9) 1 = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8800000 in
theorem copy_tail_byte (s : Arm64.State) (entry : TailCopyEntry s) :
    let i := s.readReg64 .x9
    let out := runDecoded copyTailByte s
    out.mem = s.mem.write8 (s.sp + i) (s.mem.read8 (s.readReg64 .x1 + i)) ∧
    out.readReg64 .x9 = i + 1#64 ∧
    out.pc = (if (i + 1#64).toNat < (s.readReg64 .x2).toNat then s.pc else s.pc + 20#64) ∧
    out.sp = s.sp ∧ out.status = s.status ∧ out.readReg64 .x1 = s.readReg64 .x1 ∧
    out.readReg64 .x2 = s.readReg64 .x2 := by
  have aligned := entry.aligned
  have source := entry.source
  have target := entry.target
  have add := addWithCarry64_add (s.readReg64 .x9) 1#64
  have compare := carry64_sub_ge (s.readReg64 .x9 + 1#64) (s.readReg64 .x2)
  simp (config := {decide := true}) [copyTailByte, addImm, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLdr, Arm64.execStr, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.ConditionHolds,
    Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.evalAddrMode,
    Arm64.extendVal, Arm64.Memory.readSized, Arm64.Memory.writeSized, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.shiftVal, Arm64.shift64, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x9, Arm64.Reg.x10,
    aligned, source, target, add, compare, BitVec.add_assoc, BitVec.truncate_eq_setWidth]
  all_goals split <;> simp_all [BitVec.add_assoc]

set_option maxHeartbeats 3800000 in
theorem select_tail (s : Arm64.State) :
    let out := runDecoded selectTail s
    out.readReg64 .x1 = s.sp ∧ out.readReg64 .x2 = 16#64 ∧
    out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 8#64 := by
  simp [selectTail, addImm, setReg, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.execMoveWide, Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x1,
    Arm64.Reg.x2, addWithCarry64_add, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8400000 in
theorem block_input (s : Arm64.State)
    (lo : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (hi : s.mem.canRead (s.readReg64 .x1 + 8#64) 8 = true) :
    let data := s.readReg64 .x1
    let out := runDecoded blockInput s
    out.readReg64 .x9 = s.mem.read64 data ∧ out.readReg64 .x10 = s.mem.read64 (data + 8#64) ∧
    out.readReg64 .x1 = data + 16#64 ∧ out.readReg64 .x2 = s.readReg64 .x2 - 16#64 ∧
    out.mem = s.mem ∧ out.status = s.status ∧ out.sp = s.sp ∧ out.pc = s.pc + 16#64 := by
  have subtract : (Arm64.AddWithCarry64 (s.readReg64 .x2) 18446744073709551599#64 true).1 =
      s.readReg64 .x2 - 16#64 := addWithCarry64_sub (s.readReg64 .x2) 16#64
  simp (config := {decide := true}) [blockInput, readWord, addImm, subImm, runDecoded,
    Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.evalAddrMode,
    Arm64.Memory.readSized, Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x1, Arm64.Reg.x2,
    Arm64.Reg.x9, Arm64.Reg.x10, addWithCarry64_add, subtract, lo, hi, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8500000 in
theorem finish_blocks (s : Arm64.State)
    (lo : s.mem.canWrite (s.readReg64 .x0) 8 = true)
    (mid : s.mem.canWrite (s.readReg64 .x0 + 8#64) 8 = true)
    (hi : s.mem.canWrite (s.readReg64 .x0 + 16#64) 8 = true) :
    let p := s.readReg64 .x0
    let out := runDecoded blocksFinish s
    out.mem = ((s.mem.write64 p (s.readReg64 .x4)).write64 (p + 8#64) (s.readReg64 .x5)).write64
      (p + 16#64) (s.readReg64 .x6) ∧ out.sp = s.sp + 16#64 ∧
      out.pc = s.readReg64 .lr ∧ out.status = s.status ∧ out.readReg64 .x0 = 0#64 := by
  simp (config := {decide := true}) [blocksFinish, setReg, Arm64.execMoveWide, addImm, runDecoded, Arm64.execInstWithSvc,
    Arm64.execStp, Arm64.execStr, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned,
    Arm64.evalAddrMode, Arm64.Memory.writeSized, Arm64.Reg.x0, Arm64.Reg.x4, Arm64.Reg.x5,
    Arm64.Reg.x6, Arm64.Reg.lr, addWithCarry64_add, lo, mid, hi]

def stableBlockRegs : List Arm64.Reg :=
  [.x0, .x3, .x4, .x5, .x6, .x7, .x8, .x13, .x15, .lr]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8400000 in
theorem clear_tail_registers (s : Arm64.State) (aligned : s.spAligned = true)
    (low : s.mem.canWrite s.sp 8 = true) (high : s.mem.canWrite (s.sp + 8#64) 8 = true)
    (r : Arm64.Reg) (member : r ∈ .x1 :: .x2 :: stableBlockRegs) :
    (runDecoded clearTail s).readReg64 r = s.readReg64 r := by
  simp only [stableBlockRegs, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals simp (config := {decide := true}) [clearTail, setReg, runDecoded, Arm64.execInstWithSvc,
    Arm64.execStp, Arm64.execMoveWide, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
    Arm64.checkRegSPAligned, Arm64.evalAddrMode, Arm64.State.writeReg, Arm64.Memory.writeSized,
    Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5,
    Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x13, Arm64.Reg.x15,
    Arm64.Reg.lr, aligned, low, high]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 14500000 in
theorem copy_tail_registers (s : Arm64.State) (entry : TailCopyEntry s) (r : Arm64.Reg) (member : r ∈ stableBlockRegs) :
    (runDecoded copyTailByte s).readReg64 r = s.readReg64 r := by
  have aligned := entry.aligned
  have source := entry.source
  have target := entry.target
  have add := addWithCarry64_add (s.readReg64 .x9) 1#64
  have compare := carry64_sub_ge (s.readReg64 .x9 + 1#64) (s.readReg64 .x2)
  simp only [stableBlockRegs, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals simp (config := {decide := true}) [copyTailByte, addImm, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLdr, Arm64.execStr, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.ConditionHolds,
    Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.evalAddrMode,
    Arm64.extendVal, Arm64.Memory.readSized, Arm64.Memory.writeSized, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.shiftVal, Arm64.shift64, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3,
    Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10,
    Arm64.Reg.x13, Arm64.Reg.x15, Arm64.Reg.lr, aligned, source, target, add, compare, BitVec.truncate_eq_setWidth]
  all_goals split <;> simp_all

set_option maxHeartbeats 4200000 in
theorem select_tail_registers (s : Arm64.State) (r : Arm64.Reg) (member : r ∈ stableBlockRegs) :
    (runDecoded selectTail s).readReg64 r = s.readReg64 r := by
  simp only [stableBlockRegs, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals simp (config := {decide := true}) [selectTail, addImm, setReg, runDecoded,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execMoveWide, Arm64.evalAddSub, Arm64.State.writeReg,
    Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5,
    Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x13, Arm64.Reg.x15, Arm64.Reg.lr]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8800000 in
theorem block_input_registers (s : Arm64.State)
    (lo : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (hi : s.mem.canRead (s.readReg64 .x1 + 8#64) 8 = true)
    (r : Arm64.Reg) (member : r ∈ stableBlockRegs) :
    (runDecoded blockInput s).readReg64 r = s.readReg64 r := by
  simp only [stableBlockRegs, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals simp (config := {decide := true}) [blockInput, readWord, addImm, subImm, runDecoded,
    Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.evalAddrMode,
    Arm64.Memory.readSized, Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x0, Arm64.Reg.x1,
    Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8,
    Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x13, Arm64.Reg.x15, Arm64.Reg.lr, lo, hi, addWithCarry64_add]

end Crypto.Poly1305.ARM64
