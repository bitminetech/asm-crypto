import Proofs.HKDFSHA256.ARM64ExpandLoop
import Proofs.HMACSHA256.ARM64StraightTrace
import Proofs.ARM64.ImportedArithmetic

namespace Crypto.HKDFSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference
open Crypto.HMACSHA256.ARM64 (Addr decodeRange rangeEvents runRange decodedEvents decodedEvents_append
  range_agree_on rangeDependenciesWithin run_range_running_before run_range_end routineAddress)

set_option maxRecDepth 8192
set_option maxHeartbeats 4700000

private theorem run_decoded_append (a b : List Arm64.Instr) (s : Arm64.State) :
    runDecoded (a ++ b) s = runDecoded b (runDecoded a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i rest ih =>
    change runDecoded (rest ++ b) (Arm64.execInstWithSvc Arm64.noSyscalls i s) = _
    rw [ih]
    rfl

/-- Conditional branches finish the checked range. The preceding instructions
must have public addresses and the actual branch destination must agree. -/
theorem branch_range_agree {off count : Nat} {front : List Arm64.Instr} {last : Arm64.Instr}
    {a b outA outB : Arm64.State} {before : List Arm64.Reg}
    (decodedFront : decodeRange expand off count = some front)
    (full : decodeRange expand off (count + 1) = some (front ++ [last]))
    (deps : rangeDependenciesWithin expand off count before [] = true)
    (left : runRange expand off (count + 1) a = some outA)
    (right : runRange expand off (count + 1) b = some outB)
    (pc : a.pc = b.pc) (sp : a.sp = b.sp) (inputs : RegistersAgree before a b)
    (runningA : (runDecoded front a).status = .Running)
    (runningB : (runDecoded front b).status = .Running)
    (prefixPC : (runDecoded front a).pc = (runDecoded front b).pc)
    (prefixSP : (runDecoded front a).sp = (runDecoded front b).sp)
    (outPC : outA.pc = outB.pc) (outSP : outA.sp = outB.sp)
    (noData : ∀ t, dataAccesses last t = []) :
    rangeEvents expand off (count + 1) a = rangeEvents expand off (count + 1) b := by
  have prep (s : Arm64.State) : runRange expand off count s = some (runDecoded front s) := by
    simp only [runRange, decodedFront, Option.map_some]
  have fixed := (range_agree_on deps (prep a) (prep b) runningA runningB pc sp inputs).1
  simp only [rangeEvents, decodedFront, Option.getD_some] at fixed
  simp only [runRange, full, Option.map_some, Option.some.injEq, run_decoded_append] at left right
  have final : instructionObservation last (runDecoded front a) =
      instructionObservation last (runDecoded front b) := by
    simp only [instructionObservation, InstructionObservation.mk.injEq, noData, true_and, and_true]
    exact ⟨prefixPC, (congrArg Arm64.State.pc left).trans (outPC.trans (congrArg Arm64.State.pc right).symm),
      prefixSP, (congrArg Arm64.State.sp left).trans (outSP.trans (congrArg Arm64.State.sp right).symm)⟩
  simp only [rangeEvents, full, Option.getD_some, decodedEvents_append, fixed, decodedEvents, final]

private def loopCompare : List Arm64.Instr :=
  [.addSubShift .W64 .SUBS .xzr .x26 .x23 .LSL 0]

theorem expand_loop_guard_trace {a b : Arm64.State}
    (pc : a.pc = b.pc) (sp : a.sp = b.sp)
    (actual : (loopGuard a).pc = (loopGuard b).pc)
    (liveA : a.status = .Running) (liveB : b.status = .Running) :
    rangeEvents expand 0xe8 2 a = rangeEvents expand 0xe8 2 b := by
  apply branch_range_agree (front := loopCompare) (last := .bCond .CS 244#64) (before := [])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (expand_loop_guard a) (expand_loop_guard b) pc sp (by simp [RegistersAgree]) liveA liveB
  · exact congrArg (· + 4#64) pc
  · exact sp
  · exact actual
  · exact sp
  · intro _
    rfl



private def lengthCompare : List Arm64.Instr :=
  [.moveWide .W64 .MOVZ .x0 2#16 0,
   .moveWide .W64 .MOVZ .x9 8160#16 0,
   .addSubShift .W64 .SUBS .xzr .x23 .x9 .LSL 0]

theorem expand_length_trace {a b : Arm64.State}
    (pc : a.pc = b.pc) (sp : a.sp = b.sp)
    (length : a.readReg64 .x23 = b.readReg64 .x23)
    (liveA : a.status = .Running) (liveB : b.status = .Running) :
    rangeEvents expand 0x30 4 a = rangeEvents expand 0x30 4 b := by
  have finalPC : (lengthChecked a).pc = (lengthChecked b).pc := by
    change a.pc + (if 8160 < (a.readReg64 .x23).toNat then 436#64 else 16#64) =
      b.pc + (if 8160 < (b.readReg64 .x23).toNat then 436#64 else 16#64)
    rw [pc, length]
  apply branch_range_agree (front := lengthCompare) (last := .bCond .HI 424#64) (before := [])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (expand_length_guard a) (expand_length_guard b) pc sp (by simp [RegistersAgree]) liveA liveB
  · change a.pc + 4#64 + 4#64 + 4#64 = b.pc + 4#64 + 4#64 + 4#64
    rw [pc]
  · exact sp
  · exact finalPC
  · exact sp
  · intro _
    rfl

theorem expand_capacity_count_trace (check : CapacityCheck) {a b : Arm64.State}
    (pc : a.pc = b.pc) (sp : a.sp = b.sp)
    (remaining : a.readReg64 .x9 = b.readReg64 .x9)
    (count : a.readReg64 check.count = b.readReg64 check.count)
    (liveA : a.status = .Running) (liveB : b.status = .Running) :
    rangeEvents expand (check.offset + 12) 2 a = rangeEvents expand (check.offset + 12) 2 b := by
  have finalPC : (capacityCounted check a).pc = (capacityCounted check b).pc := by
    simp only [capacityCounted, Arm64.State.setPC, Arm64.State.setPState, pc, remaining, count]
  apply branch_range_agree
    (front := [.addSubShift .W64 .SUBS .xzr .x9 check.count .LSL 0])
    (last := .bCond .CC (BitVec.ofNat 64 (0x1e4 - (check.offset + 16)))) (before := [])
    (by cases check <;> decide +kernel) (by cases check <;> decide +kernel) (by cases check <;> decide +kernel)
    (expand_capacity_counted check a) (expand_capacity_counted check b) pc sp (by simp [RegistersAgree]) liveA liveB
  · exact congrArg (· + 4#64) pc
  · exact sp
  · exact finalPC
  · exact sp
  · intro _
    rfl

theorem expand_capacities_trace (check : CapacityCheck) {a b : Arm64.State}
    (pc : a.pc = b.pc) (sp : a.sp = b.sp)
    (ptr : a.readReg64 check.pointer = b.readReg64 check.pointer)
    (cap : a.mem.read64 (a.readReg64 check.pointer) = b.mem.read64 (b.readReg64 check.pointer))
    (count : a.readReg64 check.count = b.readReg64 check.count)
    (liveA : a.status = .Running) (liveB : b.status = .Running)
    (readA : a.mem.canRead (a.readReg64 check.pointer) 8 = true)
    (readB : b.mem.canRead (b.readReg64 check.pointer) 8 = true) :
    capacityEvents check a = capacityEvents check b := by
  let load : Arm64.Instr := .ldr .W64 .X64 false .x9 (.Offset check.pointer 0#64)
  let subtract : Arm64.Instr := .addSubImm .W64 .SUBS .x9 .x9 check.overhead false
  let code := [load, subtract]
  have finalPC : (capacityAvailable check a).pc = (capacityAvailable check b).pc := by
    simp only [capacityAvailable, Arm64.State.setPC, Arm64.State.setPState, pc, cap]
  have loadStep (s : Arm64.State) (read : s.mem.canRead (s.readReg64 check.pointer) 8 = true) :
      Arm64.execInstWithSvc Arm64.noSyscalls load s =
        (s.writeReg64 .x9 (s.mem.read64 (s.readReg64 check.pointer))).setPC (s.pc + 4#64) := by
    cases check <;>
      simp [load, CapacityCheck.pointer, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.State.writeReg,
        Arm64.State.readReg, Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
        Arm64.AddrMode.baseReg, Arm64.MemWidth.bytes, Arm64.Memory.readSized,
        Arm64.State.setPC, Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.State.readReg64,
        Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x9, Arm64.Reg.x21, Arm64.Reg.x22] at read ⊢
    all_goals simp only [read, Bool.true_eq_false, false_implies]
  have prefixA : (runDecoded code a).status = .Running := by
    change (Arm64.execInstWithSvc Arm64.noSyscalls subtract
      (Arm64.execInstWithSvc Arm64.noSyscalls load a)).status = _
    rw [loadStep a readA]
    exact liveA
  have prefixB : (runDecoded code b).status = .Running := by
    change (Arm64.execInstWithSvc Arm64.noSyscalls subtract
      (Arm64.execInstWithSvc Arm64.noSyscalls load b)).status = _
    rw [loadStep b readB]
    exact liveB
  have endPC (s : Arm64.State) (rd : s.mem.canRead (s.readReg64 check.pointer) 8 = true) :
      (runDecoded code s).pc = s.pc + 4#64 + 4#64 := by
    change (Arm64.execInstWithSvc Arm64.noSyscalls subtract (Arm64.execInstWithSvc Arm64.noSyscalls load s)).pc = _
    rw [loadStep s rd]
    rfl
  have endSP (s : Arm64.State) (rd : s.mem.canRead (s.readReg64 check.pointer) 8 = true) :
      (runDecoded code s).sp = s.sp := by
    change (Arm64.execInstWithSvc Arm64.noSyscalls subtract (Arm64.execInstWithSvc Arm64.noSyscalls load s)).sp = _
    rw [loadStep s rd]
    rfl
  have front : rangeEvents expand check.offset 3 a = rangeEvents expand check.offset 3 b := by
    apply branch_range_agree (front := code)
      (last := .bCond .CC (BitVec.ofNat 64 (0x1e4 - (check.offset + 8)))) (before := [check.pointer])
      (by cases check <;> decide +kernel) (by cases check <;> decide +kernel) (by cases check <;> decide +kernel)
      (expand_capacity_available check a readA) (expand_capacity_available check b readB) pc sp
      (by intro r present; obtain rfl := List.mem_singleton.mp present; exact ptr) prefixA prefixB
    · rw [endPC a readA, endPC b readB, pc]
    · rw [endSP a readA, endSP b readB, sp]
    · exact finalPC
    · exact sp
    · intro _
      rfl
  have suffix := expand_capacity_count_trace check finalPC sp
    (by change (capacityAvailable check a).readReg64 .x9 = (capacityAvailable check b).readReg64 .x9
        simp [capacityAvailable, cap, Arm64.Reg.x9])
    (by cases check <;>
        simpa [capacityAvailable, CapacityCheck.count, Arm64.Reg.x9, Arm64.Reg.x25, Arm64.Reg.x23] using count)
    liveA liveB
  simp only [capacityEvents, front, cap, suffix]

private def counterPrefix : List Arm64.Instr := [
  .addSubImm .W64 .ADD .x9 .x21 128#12 false,
  .str .B8 .x24 (.RegOffset .x9 .x25 .UXTX 0),
  .addSubImm .W64 .SUBS .xzr .x24 1#12 false]

private theorem execute_counter_prefix (s : Arm64.State)
    (allowed : s.mem.canWrite (counterByteAddress s) 1 = true) :
    runDecoded counterPrefix s = ((counterWritten s).setPC (s.pc + 12#64)) := by
  change s.mem.canWrite (s.regs.regs 21#5 + 128#64 + s.regs.regs 25#5) 1 = true at allowed
  simp (config := {decide := true}) [counterPrefix, counterWritten, counterByteAddress, runDecoded,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execStr, Arm64.evalAddSub, Arm64.evalAddrMode,
    Arm64.AddrMode.baseReg, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.MemWidth.bytes,
    Arm64.Memory.writeSized, Arm64.extendVal, Arm64.State.writeReg, Arm64.State.readReg,
    Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.setMem, Arm64.State.setPC,
    Arm64.State.setPState, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Reg.x9, Arm64.Reg.x21, Arm64.Reg.x24, Arm64.Reg.x25, Arm64.ConditionHolds,
    addWithCarry64_add, BitVec.truncate_eq_setWidth, BitVec.add_assoc]
  simp only [← BitVec.add_assoc, allowed, Bool.true_eq_false, if_false]
  simp (config := {decide := true}) [BitVec.add_assoc]

theorem expand_counter_trace {a b : Arm64.State}
    (pc : a.pc = b.pc) (sp : a.sp = b.sp) (scratch : a.readReg64 .x21 = b.readReg64 .x21)
    (count : a.readReg64 .x25 = b.readReg64 .x25) (block : a.readReg64 .x24 = b.readReg64 .x24)
    (liveA : a.status = .Running) (liveB : b.status = .Running)
    (writeA : a.mem.canWrite (counterByteAddress a) 1 = true)
    (writeB : b.mem.canWrite (counterByteAddress b) 1 = true) :
    rangeEvents expand 0xf0 4 a = rangeEvents expand 0xf0 4 b := by
  have prefixA := execute_counter_prefix a writeA
  have prefixB := execute_counter_prefix b writeB
  have nextPC : (counterWritten a).pc = (counterWritten b).pc := by
    change a.pc + (if a.readReg64 .x24 = 1#64 then 16#64 else 40#64) =
      b.pc + (if b.readReg64 .x24 = 1#64 then 16#64 else 40#64)
    rw [pc, block]
  apply branch_range_agree (front := counterPrefix) (last := .bCond .NE 28#64) (before := [.x21, .x25])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (expand_write_counter a writeA) (expand_write_counter b writeB) pc sp
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact scratch
    · exact count
  · rw [prefixA]
    exact liveA
  · rw [prefixB]
    exact liveB
  · rw [prefixA, prefixB]
    exact congrArg (· + 12#64) pc
  · rw [prefixA, prefixB]
    exact sp
  · exact nextPC
  · exact sp
  · intro _
    rfl


theorem expand_output_arguments_trace {a b : Arm64.State}
    (pc : a.pc = b.pc) (sp : a.sp = b.sp)
    (length : a.readReg64 .x23 = b.readReg64 .x23)
    (produced : a.readReg64 .x26 = b.readReg64 .x26)
    (dst : a.readReg64 .x27 = b.readReg64 .x27) :
    rangeEvents expand 0x190 6 a = rangeEvents expand 0x190 6 b := by
  have code : decodeRange expand 0x190 6 = some [
    .addSubShift .W64 .SUB .x7 .x23 .x26 .LSL 0,
    .moveWide .W64 .MOVZ .x10 32#16 0,
    .addSubShift .W64 .SUBS .xzr .x7 .x10 .LSL 0,
    .condSelect .W64 .CSEL .x7 .x7 .x10 .CC,
    .addSubShift .W64 .ADD .x8 .x27 .x26 .LSL 0,
    .addSubImm .W64 .ADD .x6 .sp 160#12 false] := by decide +kernel
  change a.regs.regs 23#5 = b.regs.regs 23#5 at length
  change a.regs.regs 26#5 = b.regs.regs 26#5 at produced
  change a.regs.regs 27#5 = b.regs.regs 27#5 at dst
  simp (config := {decide := true}) [rangeEvents, code, decodedEvents, instructionObservation, dataAccesses,
    Arm64.execInstWithSvc, Arm64.execCondSelect, Arm64.execAddSubImm, Arm64.execAddSubShift, Arm64.execMoveWide,
    Arm64.evalAddSub, Arm64.ConditionHolds, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC, Arm64.State.setPState, Arm64.State.advancePC,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x10,
    Arm64.Reg.x23, Arm64.Reg.x26, Arm64.Reg.x27, pc, sp, length, produced, dst, BitVec.add_assoc]

end Crypto.HKDFSHA256.ARM64
