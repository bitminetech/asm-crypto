import Proofs.HKDFSHA256.ARM64ExpandCode

namespace Crypto.HKDFSHA256.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (Addr decodeRange runRange)

set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

def seedHeader (s : Arm64.State) : Arm64.State :=
  let scratch := s.readReg64 .x21
  let out := s.readReg64 .x22
  let cap := s.mem.read64 scratch - 8#64
  let memory := ((s.mem.write64 (out + 8#64) 24#64).write64
    (out + 16#64) (s.readReg64 .x23)).write64 (scratch + 8#64) cap
  ((s.setMem memory).writeReg64 .x9 cap).setPC (s.pc + 24#64)

def seedState (s : Arm64.State) : Arm64.State :=
  let out := s.readReg64 .x22
  let t := s.writeReg64 .x24 1#64
  let t := (t.writeReg64 .x26 0#64).writeReg64 .x27 (out + 24#64)
  let t := (t.writeReg64 .x28 0x3636363636363636#64).writeReg64 .x9 0x0101010101010101#64
  t.setPC (s.pc + 24#64)

theorem expand_seed_header (s : Arm64.State)
    (read : s.mem.canRead (s.readReg64 .x21) 8 = true)
    (writeOff : s.mem.canWrite (s.readReg64 .x22 + 8#64) 8 = true)
    (writeCount : s.mem.canWrite (s.readReg64 .x22 + 16#64) 8 = true)
    (writeInner : s.mem.canWrite (s.readReg64 .x21 + 8#64) 8 = true)
    (capacity : ((s.mem.write64 (s.readReg64 .x22 + 8#64) 24#64).write64
      (s.readReg64 .x22 + 16#64) (s.readReg64 .x23)).read64 (s.readReg64 .x21) =
      s.mem.read64 (s.readReg64 .x21)) :
    runRange expand 0xb8 6 s = some (seedHeader s) := by
  have decoded : decodeRange expand 0xb8 6 = some [
    .moveWide .W64 .MOVZ .x9 24#16 0,
    .str .X64 .x9 (.Offset .x22 8#64),
    .str .X64 .x23 (.Offset .x22 16#64),
    .ldr .W64 .X64 false .x9 (.Offset .x21 0#64),
    .addSubImm .W64 .SUB .x9 .x9 8#12 false,
    .str .X64 .x9 (.Offset .x21 8#64)] := by decide +kernel
  rw [runRange, decoded, Option.map_some, Option.some.injEq]
  change s.mem.canRead (s.regs.regs 21#5) 8 = true at read
  change s.mem.canWrite (s.regs.regs 22#5 + 8#64) 8 = true at writeOff
  change s.mem.canWrite (s.regs.regs 22#5 + 16#64) 8 = true at writeCount
  change s.mem.canWrite (s.regs.regs 21#5 + 8#64) 8 = true at writeInner
  change ((s.mem.write64 (s.regs.regs 22#5 + 8#64) 24#64).write64
    (s.regs.regs 22#5 + 16#64) (s.regs.regs 23#5)).read64 (s.regs.regs 21#5) = _ at capacity
  have permitted : ((s.mem.write64 (s.regs.regs 22#5 + 8#64) 24#64).write64
    (s.regs.regs 22#5 + 16#64) (s.regs.regs 23#5)).canRead (s.regs.regs 21#5) 8 = true :=
    canRead_write64 _ _ _ _ _ (canRead_write64 _ _ _ _ _ read)
  have subtract (cap : Addr) :
      (Arm64.AddWithCarry64 cap 18446744073709551607#64 true).1 = cap - 8#64 := addWithCarry64_sub cap 8#64
  simp (config := {decide := true}) [seedHeader, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLdr, Arm64.execStr, Arm64.execMoveWide, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.MemWidth.bytes, Arm64.Memory.readSized,
    Arm64.Memory.writeSized, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setMem,
    Arm64.State.setPC, Arm64.State.advancePC, Arm64.RegFile.write, Arm64.RegFile.read,
    Arm64.Reg.x9, Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x23, BitVec.add_assoc, subtract,
    permitted, capacity, writeOff, writeCount, writeInner]
  all_goals
    congr 2
    funext i
    by_cases h : i = 9#5 <;> simp [h]

theorem expand_seed_registers (s : Arm64.State) :
    runRange expand 0xd0 6 s = some (seedState s) := by
  have decoded : decodeRange expand 0xd0 6 = some [
    .moveWide .W64 .MOVZ .x24 1#16 0,
    .moveWide .W64 .MOVZ .x26 0#16 0,
    .addSubImm .W64 .ADD .x27 .x22 24#12 false,
    .moveWide .W64 .MOVZ .x28 54#16 0,
    .logicalImm .W64 .ORR .x9 .xzr 0x0101010101010101#64,
    .dataProc3 .W64 .MADD .x28 .x28 .x9 .xzr] := by decide +kernel
  rw [runRange, decoded, Option.map_some, Option.some.injEq]
  simp (config := {decide := true}) [seedState, runDecoded, Arm64.execInstWithSvc,
    Arm64.execMoveWide, Arm64.execLogicalImm, Arm64.execDataProc3, Arm64.execAddSubImm,
    Arm64.evalLogical, Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC, Arm64.State.advancePC,
    Arm64.RegFile.write, Arm64.RegFile.read, Arm64.Reg.x9, Arm64.Reg.x22, Arm64.Reg.x24,
    Arm64.Reg.x26, Arm64.Reg.x27, Arm64.Reg.x28, BitVec.add_assoc, addWithCarry64_add]
  funext i
  by_cases k : i = 9#5 <;> by_cases h : i = 28#5 <;> simp [k, h]

def loopGuard (s : Arm64.State) : Arm64.State :=
  let count := s.readReg64 .x23
  let produced := s.readReg64 .x26
  let flags := (Arm64.AddWithCarry64 produced (~~~count) true).2
  (s.setPState flags).setPC (s.pc + if count.toNat ≤ produced.toNat then 248#64 else 8#64)

theorem expand_loop_guard (s : Arm64.State) :
    runRange expand 0xe8 2 s = some (loopGuard s) := by
  have decoded : decodeRange expand 0xe8 2 = some [
    .addSubShift .W64 .SUBS .xzr .x26 .x23 .LSL 0, .bCond .CS 244#64] := by decide +kernel
  rw [runRange, decoded, Option.map_some, Option.some.injEq]
  simp (config := {decide := true}) [runDecoded, loopGuard, Arm64.execInstWithSvc,
    Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.State.setPState, Arm64.State.setPC, Arm64.State.advancePC,
    Arm64.ConditionHolds, carry64_sub_ge, BitVec.add_assoc]
  split <;> rfl

def stepCounter (s : Arm64.State) : Arm64.State :=
  let withProgress := s.writeReg64 .x26 (s.readReg64 .x26 + 32#64)
  (withProgress.writeReg64 .x24 (s.readReg64 .x24 + 1#64)).setPC (s.pc - 236#64)

theorem expand_step_counter (s : Arm64.State) :
    runRange expand 0x1d4 3 s = some (stepCounter s) := by
  have decoded : decodeRange expand 0x1d4 3 = some [
    .addSubImm .W64 .ADD .x26 .x26 32#12 false,
    .addSubImm .W64 .ADD .x24 .x24 1#12 false,
    .b (-244#64)] := by decide +kernel
  rw [runRange, decoded, Option.map_some, Option.some.injEq]
  simp (config := {decide := true}) [runDecoded, stepCounter, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.readReg64, Arm64.State.setPC, Arm64.State.advancePC, Arm64.RegFile.write,
    Arm64.RegFile.read, Arm64.Reg.x24, Arm64.Reg.x26, addWithCarry64_add, BitVec.sub_eq_add_neg,
    BitVec.add_assoc]

def outputCopyArguments (s : Arm64.State) : Arm64.State :=
  let produced := s.readReg64 .x26
  let remaining := s.readReg64 .x23 - produced
  let flags := (Arm64.AddWithCarry64 remaining (~~~32#64) true).2
  let count := if remaining.toNat < 32 then remaining else 32#64
  let t := (s.writeReg64 .x7 count).writeReg64 .x10 32#64
  let t := (t.writeReg64 .x8 (s.readReg64 .x27 + produced)).writeReg64 .x6 (s.sp + 160#64)
  (t.setPState flags).setPC (s.pc + 24#64)

theorem expand_output_copy_arguments (s : Arm64.State) :
    runRange expand 0x190 6 s = some (outputCopyArguments s) := by
  have decoded : decodeRange expand 0x190 6 = some [
    .addSubShift .W64 .SUB .x7 .x23 .x26 .LSL 0,
    .moveWide .W64 .MOVZ .x10 32#16 0,
    .addSubShift .W64 .SUBS .xzr .x7 .x10 .LSL 0,
    .condSelect .W64 .CSEL .x7 .x7 .x10 .CC,
    .addSubShift .W64 .ADD .x8 .x27 .x26 .LSL 0,
    .addSubImm .W64 .ADD .x6 .sp 160#12 false] := by decide +kernel
  rw [runRange, decoded, Option.map_some, Option.some.injEq]
  let rem : Addr := s.regs.regs 23#5 - s.regs.regs 26#5
  have c (r : Addr) : (Arm64.AddWithCarry64 r 18446744073709551583#64 true).2.c = decide (32 ≤ r.toNat) :=
    carry64_sub_ge r 32#64
  simp (config := {decide := true}) [outputCopyArguments, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.execAddSubShift, Arm64.execCondSelect, Arm64.execMoveWide,
    Arm64.evalAddSub, Arm64.ConditionHolds, Arm64.shiftVal, Arm64.shift64,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.readReg64,
    Arm64.State.setPC, Arm64.State.setPState, Arm64.State.advancePC, Arm64.RegFile.write, Arm64.RegFile.read,
    Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x10, Arm64.Reg.x23, Arm64.Reg.x26, Arm64.Reg.x27,
    addWithCarry64_add, addWithCarry64_sub, BitVec.add_assoc, c]
  by_cases short : rem.toNat < 32
  all_goals
    have carry : (32 ≤ rem.toNat) ↔ ¬ rem.toNat < 32 := by omega
    try simp [rem] at carry short
    try simp [short, carry]
    funext i
    by_cases h : i = 7#5 <;> by_cases j : i = 10#5 <;> simp [h, j]

end Crypto.HKDFSHA256.ARM64
