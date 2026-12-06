import Proofs.AES128GCMAD.Code
import Proofs.Poly1305.ARM64CallerFrame
import Proofs.Poly1305.ARM64Replay
import Proofs.HMACSHA256.ARM64Guard

namespace Crypto.AES128GCMAD.ARM64

open Arm64
open Crypto.ARM64.Imported (addWithCarry64_sub carry64_sub_ge runDecoded)
open Crypto.HMACSHA256.ARM64 (branch_step)
open Crypto.Poly1305.ARM64 (callerEnter callerLeave checkStraightLine routineImage)

def locals : BitVec 12 := 816#12
def leaveOffset : Nat := 0x188

private def move (dst src : Reg) : Instr := .logicalShift .W64 .ORR dst .xzr src .LSL 0

def inputHeader : List Instr :=
  [move .x19 .x0, move .x20 .x1, move .x21 .x2, move .x22 .x3, move .x23 .x4,
   .moveWide .W64 .MOVZ .x0 3#16 0, .ldr .W64 .X64 false .x24 (.Offset .x21 16)]

def outputHeader : List Instr :=
  [.moveWide .W64 .MOVZ .x0 1#16 0, .ldr .W64 .X64 false .x9 (.Offset .x23 0)]

def inputLengthCheck : List Instr :=
  [.addSubImm .W64 .SUBS .x24 .x24 16#12 false, .bCond .CC 0x148#64]

def capacityCheck : List Instr :=
  [.addSubImm .W64 .SUBS .x9 .x9 24#12 false, .bCond .CC 0x138#64]

def outputCountCheck : List Instr :=
  [.addSubShift .W64 .SUBS .xzr .x9 .x24 .LSL 0, .bCond .CC 0x130#64]

set_option maxRecDepth 10000 in
theorem guard_layout :
    checkStraightLine (routineImage instructions) 0 (callerEnter locals ++ inputHeader ++ inputLengthCheck) = true ∧
    checkStraightLine (routineImage instructions) 0x44 (outputHeader ++ capacityCheck) = true ∧
    checkStraightLine (routineImage instructions) 0x54 outputCountCheck = true ∧
    checkStraightLine (routineImage instructions) leaveOffset (callerLeave locals) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
theorem input_header_effect (s : State)
    (readable : s.mem.canRead (s.readReg64 .x2 + 16#64) 8 = true) :
    let out := runDecoded inputHeader s
    out.readReg64 .x19 = s.readReg64 .x0 ∧ out.readReg64 .x20 = s.readReg64 .x1 ∧
      out.readReg64 .x21 = s.readReg64 .x2 ∧ out.readReg64 .x22 = s.readReg64 .x3 ∧
      out.readReg64 .x23 = s.readReg64 .x4 ∧ out.readReg64 .x0 = 3#64 ∧
      out.readReg64 .x24 = s.mem.read64 (s.readReg64 .x2 + 16#64) ∧
      out.sp = s.sp ∧ out.mem = s.mem ∧ out.pc = s.pc + 28#64 ∧ out.status = s.status := by
  simp only [Reg.x2] at readable
  simp (config := {decide := true}) [inputHeader, move, runDecoded, execInstWithSvc, execLdr,
    execMoveWide, evalLogical, State.readReg, State.writeReg, shiftVal, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized,
    Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.x19, Reg.x20, Reg.x21, Reg.x22, Reg.x23, Reg.x24,
    readable, BitVec.add_assoc]

set_option maxRecDepth 8000 in
theorem output_header_effect (s : State)
    (readable : s.mem.canRead (s.readReg64 .x23) 8 = true) :
    let out := runDecoded outputHeader s
    out.readReg64 .x0 = 1#64 ∧ out.readReg64 .x9 = s.mem.read64 (s.readReg64 .x23) ∧
      out.readReg64 .x24 = s.readReg64 .x24 ∧ out.sp = s.sp ∧
      out.mem = s.mem ∧ out.pc = s.pc + 8#64 ∧ out.status = s.status := by
  simp only [Reg.x23] at readable
  simp (config := {decide := true}) [outputHeader, runDecoded, execInstWithSvc, execLdr, execMoveWide,
    State.writeReg, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, Memory.readSized, Reg.x0, Reg.x9, Reg.x23, Reg.x24, readable, BitVec.add_assoc]

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2500000 in
theorem output_header_keeps (s : State) (r : Reg) (otherCode : r ≠ .x0) (otherCapacity : r ≠ .x9)
    (readable : s.mem.canRead (s.readReg64 .x23) 8 = true) :
    (runDecoded outputHeader s).readReg64 r = s.readReg64 r := by
  cases r with
  | sp => exact (output_header_effect s readable).2.2.2.1
  | xzr => rfl
  | gpr i =>
    have notCode : i ≠ 0#5 := fun h => otherCode (congrArg Reg.gpr h)
    have notCapacity : i ≠ 9#5 := fun h => otherCapacity (congrArg Reg.gpr h)
    have readableBytes : s.mem.canRead (s.regs.regs 23#5) 8 = true := by
      simpa [Reg.x23, State.readReg64, RegFile.read] using readable
    simp (config := {decide := true}) [outputHeader, runDecoded, execInstWithSvc, execLdr, execMoveWide,
      State.writeReg, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized,
      Reg.x0, Reg.x9, Reg.x23, readableBytes, State.readReg64, State.writeReg64, State.advancePC,
      RegFile.read, RegFile.write, notCode, notCapacity]

private theorem branch_pc (s : State) (a b taken : BitVec 64) :
    let flags := (AddWithCarry64 a (~~~b) true).2
    (execInstWithSvc noSyscalls (.bCond .CC taken) ((s.setPC (s.pc + 4#64)).setPState flags)).pc =
      if a.toNat < b.toNat then s.pc + 4#64 + taken else s.pc + 4#64 + 4#64 := by
  dsimp only
  rw [branch_step]
  simp only [State.setPC, State.setPState, carry64_sub_ge]
  by_cases h : a.toNat < b.toNat <;> simp [h, Nat.not_le.mpr, Nat.le_of_not_gt]

private theorem sub_step (s : State) (index : BitVec 5) (amount : BitVec 12) :
    execInstWithSvc noSyscalls (.addSubImm .W64 .SUBS (.gpr index) (.gpr index) amount false) s =
      let src := s.readReg64 (.gpr index)
      let rhs := amount.zeroExtend 64
      let flags := (AddWithCarry64 src (~~~rhs) true).2
      ((s.writeReg64 (.gpr index) (src - rhs)).setPState flags).advancePC := by
  let src := s.readReg64 (.gpr index)
  let rhs := amount.zeroExtend 64
  have value := addWithCarry64_sub src rhs
  change ((s.writeReg64 (.gpr index) (AddWithCarry64 src (~~~rhs) true).1)
    |>.setPState (AddWithCarry64 src (~~~rhs) true).2).advancePC = _
  rw [value]

private theorem unsigned_gate (s : State) (index : BitVec 5) (amount : BitVec 12) (taken : BitVec 64)
    (general : index ≠ 31#5) :
    let r : Reg := .gpr index
    let out := runDecoded [.addSubImm .W64 .SUBS r r amount false, .bCond .CC taken] s
    out.pc = (if (s.readReg64 r).toNat < (amount.zeroExtend 64).toNat then s.pc + 4#64 + taken else s.pc + 8#64) ∧
    out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧
    out.readReg64 r = s.readReg64 r - amount.zeroExtend 64 := by
  simp only [runDecoded, sub_step]
  obtain next := branch_pc (s.writeReg64 (.gpr index)
    (s.readReg64 (.gpr index) - amount.zeroExtend 64))
    (s.readReg64 (.gpr index)) (amount.zeroExtend 64) taken
  constructor
  · simpa [State.advancePC, State.setPC, State.setPState, State.writeReg64, State.writeReg,
      BitVec.add_assoc] using next
  · simp [branch_step, State.setPC, State.setPState, State.advancePC, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write, general]

private theorem unsigned_gate_keeps (s : State) (index : BitVec 5) (amount : BitVec 12) (taken : BitVec 64)
    (r : Reg) (distinct : r ≠ .gpr index) :
    let dst : Reg := .gpr index
    (runDecoded [.addSubImm .W64 .SUBS dst dst amount false, .bCond .CC taken] s).readReg64 r =
      s.readReg64 r := by
  simp only [runDecoded, sub_step, branch_step]
  cases r with
  | gpr position =>
    have distinctIndex : position ≠ index := fun h => distinct (congrArg Reg.gpr h)
    split <;> by_cases unused : index = 31#5 <;>
      simp [State.readReg64, State.writeReg64, State.setPC, State.setPState, State.advancePC,
        RegFile.read, RegFile.write, distinctIndex, unused]
  | sp | xzr => split <;> rfl

theorem sealed_length_effect (s : State) :
    let out := runDecoded inputLengthCheck s
    out.pc = (if (s.readReg64 .x24).toNat < 16 then s.pc + 0x14c#64 else s.pc + 8#64) ∧
    out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧
    out.readReg64 .x24 = s.readReg64 .x24 - 16#64 := by
  simpa only [inputLengthCheck, Reg.x24, BitVec.reduceToNat, BitVec.reduceZeroExtend, BitVec.add_assoc, BitVec.reduceAdd]
    using unsigned_gate s 24#5 16#12 0x148#64 (by decide)

theorem capacity_effect (s : State) :
    let out := runDecoded capacityCheck s
    out.pc = (if (s.readReg64 .x9).toNat < 24 then s.pc + 0x13c#64 else s.pc + 8#64) ∧
    out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧
    out.readReg64 .x9 = s.readReg64 .x9 - 24#64 := by
  simpa only [capacityCheck, Reg.x9, BitVec.reduceToNat, BitVec.reduceZeroExtend, BitVec.add_assoc, BitVec.reduceAdd]
    using unsigned_gate s 9#5 24#12 0x138#64 (by decide)

theorem sealed_length_check_keeps (s : State) (r : Reg) (other : r ≠ .x24) :
    (runDecoded inputLengthCheck s).readReg64 r = s.readReg64 r :=
  unsigned_gate_keeps s 24#5 16#12 0x148#64 r other

theorem capacity_check_keeps (s : State) (r : Reg) (other : r ≠ .x9) :
    (runDecoded capacityCheck s).readReg64 r = s.readReg64 r :=
  unsigned_gate_keeps s 9#5 24#12 0x138#64 r other

private theorem compare_step (s : State) :
    execInstWithSvc noSyscalls (.addSubShift .W64 .SUBS .xzr .x9 .x24 .LSL 0) s =
      let flags := (AddWithCarry64 (s.readReg64 .x9) (~~~s.readReg64 .x24) true).2
      (s.setPState flags).advancePC := by
  simp [execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, State.writeReg64]

theorem output_count_effect (s : State) :
    let out := runDecoded outputCountCheck s
    out.pc = (if (s.readReg64 .x9).toNat < (s.readReg64 .x24).toNat
      then s.pc + 0x134#64 else s.pc + 8#64) ∧
    out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧
    out.readReg64 .x0 = s.readReg64 .x0 := by
  simp only [outputCountCheck, runDecoded, compare_step]
  have next := branch_pc s (s.readReg64 .x9) (s.readReg64 .x24) 0x130#64
  constructor
  · simpa [State.advancePC, State.setPC, State.setPState, BitVec.add_assoc] using next
  · simp [branch_step, State.setPC, State.setPState, State.advancePC, State.readReg64]

theorem output_count_check_keeps (s : State) (r : Reg) :
    (runDecoded outputCountCheck s).readReg64 r = s.readReg64 r := by
  simp only [outputCountCheck, runDecoded, compare_step, branch_step]
  split <;> rfl

theorem short_sealed_effect (s : State)
    (readable : s.mem.canRead (s.readReg64 .x2 + 16#64) 8 = true)
    (short : (s.mem.read64 (s.readReg64 .x2 + 16#64)).toNat < 16) :
    let out := runDecoded inputLengthCheck (runDecoded inputHeader s)
    out.pc = s.pc + 0x168#64 ∧ out.readReg64 .x0 = 3#64 ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status := by
  let loaded := runDecoded inputHeader s
  obtain ⟨_, _, _, _, _, status, count, stack, memory, pc, live⟩ := input_header_effect s readable
  obtain ⟨branch, afterMemory, afterStack, afterLive, _⟩ := sealed_length_effect loaded
  change loaded.readReg64 .x24 = _ at count
  have saved := unsigned_gate_keeps loaded 24#5 16#12 0x148#64 .x0 (by decide)
  change (runDecoded inputLengthCheck loaded).readReg64 .x0 = loaded.readReg64 .x0 at saved
  refine ⟨?_, saved.trans status, afterMemory.trans memory, afterStack.trans stack, afterLive.trans live⟩
  rw [branch, count, if_pos short, pc]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

end Crypto.AES128GCMAD.ARM64
