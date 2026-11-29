import Proofs.HKDFSHA256.ARM64ExpandCode

namespace Crypto.HKDFSHA256.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (Addr decodeRange runRange)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_outside)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def counterByteAddress (s : Arm64.State) : Addr :=
  s.readReg64 .x21 + 128#64 + s.readReg64 .x25

def counterWritten (s : Arm64.State) : Arm64.State :=
  let counter := s.readReg64 .x24
  let flags := (Arm64.AddWithCarry64 counter (~~~1#64) true).2
  let t := s.setMem (s.mem.write8 (counterByteAddress s) (counter.truncate 8))
  let t := t.writeReg64 .x9 (s.readReg64 .x21 + 128#64)
  (t.setPState flags).setPC (s.pc + if counter = 1#64 then 16#64 else 40#64)

theorem expand_write_counter (s : Arm64.State)
    (write : s.mem.canWrite (counterByteAddress s) 1 = true) :
    runRange expand 0xf0 4 s = some (counterWritten s) := by
  have decoded : decodeRange expand 0xf0 4 = some [
    .addSubImm .W64 .ADD .x9 .x21 128#12 false,
    .str .B8 .x24 (.RegOffset .x9 .x25 .UXTX 0),
    .addSubImm .W64 .SUBS .xzr .x24 1#12 false,
    .bCond .NE 28#64] := by decide +kernel
  have zero (counter : Addr) : (Arm64.AddWithCarry64 counter 18446744073709551614#64 true).2.z = (counter == 1#64) := by
    change ((Arm64.AddWithCarry64 counter (~~~1#64) true).1 == 0#64) = _
    rw [addWithCarry64_sub]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · intro h
      calc counter = (counter - 1#64) + 1#64 := (BitVec.sub_add_cancel _ _).symm
        _ = 1#64 := by rw [h, BitVec.zero_add]
    · rintro rfl
      rfl
  rw [runRange, decoded, Option.map_some, Option.some.injEq]
  change s.mem.canWrite (s.regs.regs 21#5 + 128#64 + s.regs.regs 25#5) 1 = true at write
  simp (config := {decide := true}) [counterWritten, counterByteAddress, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.execStr, Arm64.evalAddSub, Arm64.evalAddrMode, Arm64.AddrMode.baseReg,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.MemWidth.bytes, Arm64.Memory.writeSized,
    Arm64.extendVal,
    Arm64.State.writeReg, Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.readReg64,
    Arm64.State.setMem, Arm64.State.setPC, Arm64.State.setPState, Arm64.State.advancePC,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x9, Arm64.Reg.x21, Arm64.Reg.x24, Arm64.Reg.x25,
    Arm64.ConditionHolds, addWithCarry64_add, BitVec.add_assoc, BitVec.truncate_eq_setWidth, zero]
  all_goals
    try simp [← BitVec.add_assoc, write]
    by_cases first : s.regs.regs 24#5 = 1#64 <;> simp [first, BitVec.add_assoc] <;> rfl

def innerHeader (s : Arm64.State) (first : Bool) : Arm64.State :=
  let addr := s.readReg64 .x21
  let last := s.readReg64 .x25 + (if first then 65#64 else 97#64)
  let memory := (s.mem.write64 (addr + 16#64) (if first then 56#64 else 24#64)).write64 (addr + 24#64) last
  ((s.setMem memory).writeReg64 .x9 last).setPC (s.pc + 16#64)

theorem expand_inner_header (s : Arm64.State) (first : Bool)
    (writeOff : s.mem.canWrite (s.readReg64 .x21 + 16#64) 8 = true)
    (writeCount : s.mem.canWrite (s.readReg64 .x21 + 24#64) 8 = true) :
    runRange expand (if first then 0x100 else 0x118) 4 s = some (innerHeader s first) := by
  let code : List Arm64.Instr := [
    .moveWide .W64 .MOVZ .x9 (if first then 56#16 else 24#16) 0,
    .str .X64 .x9 (.Offset .x21 16#64),
    .addSubImm .W64 .ADD .x9 .x25 (if first then 65#12 else 97#12) false,
    .str .X64 .x9 (.Offset .x21 24#64)]
  have decoded : decodeRange expand (if first then 0x100 else 0x118) 4 = some code := by
    cases first <;> decide +kernel
  rw [runRange, decoded, Option.map_some, Option.some.injEq]
  change s.mem.canWrite (s.regs.regs 21#5 + 16#64) 8 = true at writeOff
  change s.mem.canWrite (s.regs.regs 21#5 + 24#64) 8 = true at writeCount
  cases first
  all_goals
    simp (config := {decide := true}) [code, innerHeader, runDecoded, Arm64.execInstWithSvc,
      Arm64.execMoveWide, Arm64.execStr, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.writeReg,
      Arm64.State.readReg, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
      Arm64.evalAddrMode, Arm64.MemWidth.bytes, Arm64.Memory.writeSized, Arm64.State.readReg64,
      Arm64.State.writeReg64, Arm64.State.setMem, Arm64.State.setPC, Arm64.State.advancePC,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x9, Arm64.Reg.x21, Arm64.Reg.x25,
      addWithCarry64_add, BitVec.add_assoc, writeOff, writeCount]
    funext i
    by_cases h : i = 9#5 <;> simp [h]

def firstPadArguments (s : Arm64.State) : Arm64.State :=
  (s.writeReg64 .x8 (s.readReg64 .x21 + 64#64)).setPC (s.pc + 44#64)

theorem expand_first_pad_arguments (s : Arm64.State) :
    runRange expand 0x110 2 s = some (firstPadArguments s) := by
  have decoded : decodeRange expand 0x110 2 = some [
    .addSubImm .W64 .ADD .x8 .x21 64#12 false,
    .b 40#64] := by decide +kernel
  rw [runRange, decoded, Option.map_some, Option.some.injEq]
  simp [runDecoded, firstPadArguments, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.setPC,
    addWithCarry64_add, BitVec.add_assoc]

def padKeyPointer (s : Arm64.State) : Arm64.State :=
  (s.writeReg64 .x12 (s.sp + 96#64)).setPC (s.pc + 4#64)

theorem expand_pad_key_pointer (s : Arm64.State) :
    runRange expand 0x13c 1 s = some (padKeyPointer s) := by
  have decoded : decodeRange expand 0x13c 1 = some [
    .addSubImm .W64 .ADD .x12 .sp 96#12 false] := by decide +kernel
  rw [runRange, decoded, Option.map_some, Option.some.injEq]
  simp [runDecoded, padKeyPointer, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.setPC,
    addWithCarry64_add]

private def previousPair (stackOffset scratchOffset : Addr) : List Arm64.Instr := [
  .ldp .W64 false .x9 .x10 (.Offset .sp stackOffset),
  .stp .W64 .x9 .x10 (.Offset .x21 scratchOffset)]

def graftPreviousPair (s : Arm64.State) (stackOffset scratchOffset : Addr) : Arm64.State :=
  let first := s.mem.read64 (s.sp + stackOffset)
  let second := s.mem.read64 (s.sp + stackOffset + 8#64)
  let dst := s.readReg64 .x21 + scratchOffset
  let memory := (s.mem.write64 dst first).write64 (dst + 8#64) second
  (((s.setMem memory).writeReg64 .x9 first).writeReg64 .x10 second).setPC (s.pc + 8#64)

private theorem previous_pair (s : Arm64.State) (stackOffset scratchOffset : Addr)
    (align : s.spAligned = true)
    (r0 : s.mem.canRead (s.sp + stackOffset) 8 = true)
    (r1 : s.mem.canRead (s.sp + stackOffset + 8#64) 8 = true)
    (w0 : s.mem.canWrite (s.readReg64 .x21 + scratchOffset) 8 = true)
    (w1 : s.mem.canWrite (s.readReg64 .x21 + scratchOffset + 8#64) 8 = true) :
    runDecoded (previousPair stackOffset scratchOffset) s = graftPreviousPair s stackOffset scratchOffset := by
  simp only [BitVec.add_assoc] at r1 w1
  change s.mem.canWrite (s.regs.regs 21#5 + scratchOffset) 8 = true at w0
  change s.mem.canWrite (s.regs.regs 21#5 + (scratchOffset + 8#64)) 8 = true at w1
  simp (config := {decide := true}) [previousPair, graftPreviousPair, runDecoded,
    Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execStp, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
    Arm64.MemWidth.bytes, Arm64.Memory.readSized, Arm64.Memory.writeSized, Arm64.State.readReg64,
    Arm64.State.writeReg64, Arm64.State.setMem, Arm64.State.advancePC, Arm64.State.setPC,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x21,
    align, r0, r1, w0, w1, BitVec.add_assoc]

theorem expand_first_previous_pair (s : Arm64.State)
    (align : s.spAligned = true)
    (r0 : s.mem.canRead (s.sp + 160#64) 8 = true)
    (r1 : s.mem.canRead (s.sp + 168#64) 8 = true)
    (w0 : s.mem.canWrite (s.readReg64 .x21 + 96#64) 8 = true)
    (w1 : s.mem.canWrite (s.readReg64 .x21 + 104#64) 8 = true) :
    runRange expand 0x128 2 s = some (graftPreviousPair s 160#64 96#64) := by
  have decoded : decodeRange expand 0x128 2 = some (previousPair 160#64 96#64) := by decide +kernel
  rw [runRange, decoded, Option.map_some]
  exact congrArg some (previous_pair s _ _ align r0 (by simpa [BitVec.add_assoc] using r1) w0
    (by simpa [BitVec.add_assoc] using w1))

theorem expand_second_previous_pair (s : Arm64.State)
    (align : s.spAligned = true)
    (r0 : s.mem.canRead (s.sp + 176#64) 8 = true)
    (r1 : s.mem.canRead (s.sp + 184#64) 8 = true)
    (w0 : s.mem.canWrite (s.readReg64 .x21 + 112#64) 8 = true)
    (w1 : s.mem.canWrite (s.readReg64 .x21 + 120#64) 8 = true) :
    runRange expand 0x130 2 s = some (graftPreviousPair s 176#64 112#64) := by
  have decoded : decodeRange expand 0x130 2 = some (previousPair 176#64 112#64) := by decide +kernel
  rw [runRange, decoded, Option.map_some]
  exact congrArg some (previous_pair s _ _ align r0 (by simpa [BitVec.add_assoc] using r1) w0
    (by simpa [BitVec.add_assoc] using w1))

def laterPadArguments (s : Arm64.State) : Arm64.State :=
  (s.writeReg64 .x8 (s.readReg64 .x21 + 32#64)).setPC (s.pc + 4#64)

theorem expand_later_pad_arguments (s : Arm64.State) :
    runRange expand 0x138 1 s = some (laterPadArguments s) := by
  have decoded : decodeRange expand 0x138 1 = some [
    .addSubImm .W64 .ADD .x8 .x21 32#12 false] := by decide +kernel
  rw [runRange, decoded, Option.map_some, Option.some.injEq]
  simp [runDecoded, laterPadArguments, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.setPC,
    addWithCarry64_add]

end Crypto.HKDFSHA256.ARM64
