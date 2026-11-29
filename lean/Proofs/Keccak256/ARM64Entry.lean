import Proofs.Keccak256.ARM64Zeroing
import Proofs.ARM64.ImportedArithmetic

namespace Crypto.Keccak256.ARM64

open Crypto.ARM64.Imported

def prologue : List Arm64.Instr :=
  [.addSubImm .W64 .SUB .sp .sp 400#12 false,
   .ldr .W64 .X64 false .x2 (.Offset .x0 8#64),
   .ldr .W64 .X64 false .x3 (.Offset .x0 16#64),
   .addSubShift .W64 .ADD .x2 .x0 .x2 .LSL 0,
   .moveWide .W64 .MOVZ .x4 0#16 0]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem prologue_decoded : [0, 4, 8, 12, 16].map decodeAt = prologue.map some := by decide +kernel

set_option maxRecDepth 5000 in
theorem prologue_effect (cpu : Arm64.State)
    (offset : cpu.mem.canRead (cpu.readReg64 .x0 + 8#64) 8 = true)
    (count : cpu.mem.canRead (cpu.readReg64 .x0 + 16#64) 8 = true) :
    let out := runRoundCode prologue cpu
    let input := cpu.readReg64 .x0
    out.pc = cpu.pc + 20#64 ∧
    out.sp = cpu.sp - 400#64 ∧
    out.readReg64 .x2 = input + cpu.mem.read64 (input + 8#64) ∧
    out.readReg64 .x3 = cpu.mem.read64 (input + 16#64) ∧
    out.readReg64 .x4 = 0#64 ∧
    out.readReg64 .x1 = cpu.readReg64 .x1 ∧
    out.readReg64 .lr = cpu.readReg64 .lr ∧
    out.status = cpu.status ∧ out.mem = cpu.mem := by
  have subtract (sp : Address) :
      (Arm64.AddWithCarry64 sp 0xfffffffffffffe6f#64 true).1 = sp - 400#64 :=
    addWithCarry64_sub sp 400#64
  have withStack (cpu : Arm64.State) (v : Address) (i : BitVec 5) :
      (cpu.writeReg64 .sp v).readReg64 (.gpr i) = cpu.readReg64 (.gpr i) := by
    cases cpu
    rfl
  have memSp (cpu : Arm64.State) (v : Address) : (cpu.writeReg64 .sp v).mem = cpu.mem := by cases cpu; rfl
  have statusSp (cpu : Arm64.State) (v : Address) : (cpu.writeReg64 .sp v).status = cpu.status := by cases cpu; rfl
  have pcSp (cpu : Arm64.State) (v : Address) : (cpu.writeReg64 .sp v).pc = cpu.pc := by cases cpu; rfl
  have stackSp (cpu : Arm64.State) (v : Address) : (cpu.writeReg64 .sp v).sp = v := by cases cpu; rfl
  simp (config := { decide := true }) [runRoundCode, prologue, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.execMoveWide, Arm64.execLdr, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.readSized,
    Arm64.State.writeReg, Arm64.State.readReg, Arm64.shiftVal, Arm64.shift64, Arm64.Reg.x0, Arm64.Reg.x1,
    Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.lr, withStack, memSp, statusSp, pcSp, stackSp,
    subtract, addWithCarry64_add, BitVec.add_assoc, offset, count]

def blockGuard : List Arm64.Instr :=
  [.addSubImm .W64 .SUBS .xzr .x3 136#12 false, .bCond .CS 108#64]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem guard_decoded : [0x48, 0x4c].map decodeAt = blockGuard.map some := by decide +kernel

theorem block_guard_effect (cpu : Arm64.State) :
    let count := cpu.readReg64 .x3
    let flags := (Arm64.AddWithCarry64 count (~~~136#64) true).2
    runRoundCode blockGuard cpu = (cpu.setPState flags).setPC
      (cpu.pc + (if 136 ≤ count.toNat then 112#64 else 8#64)) := by
  have carry (x : Address) :
      (Arm64.AddWithCarry64 x 0xffffffffffffff77#64 true).2.c = decide (136 ≤ x.toNat) :=
    carry64_sub_ge x 136#64
  by_cases enough : 136 ≤ (cpu.readReg64 .x3).toNat <;>
    simp (config := { decide := true }) [runRoundCode, blockGuard, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub, Arm64.ConditionHolds, Arm64.State.readReg, Arm64.State.writeReg, enough,
      carry, BitVec.add_assoc]
  all_goals cases cpu; simp [Arm64.State.advancePC, Arm64.State.setPC, BitVec.add_assoc]

def preparePermutation : List Arm64.Instr :=
  [.addSubImm .W64 .ADD .x2 .x2 136#12 false,
   .addSubImm .W64 .SUB .x3 .x3 136#12 false,
   .adr false .x6 0x4e0#64,
   .moveWide .W64 .MOVZ .x5 24#16 0]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem prepare_decoded : [0xd8, 0xdc, 0xe0, 0xe4].map decodeAt = preparePermutation.map some := by decide +kernel

set_option maxRecDepth 5000 in
theorem prepare_effect (cpu : Arm64.State) :
    runRoundCode preparePermutation cpu =
      (((((cpu.writeReg64 .x2 (cpu.readReg64 .x2 + 136#64)).writeReg64
        .x3 (cpu.readReg64 .x3 - 136#64)).writeReg64 .x6 (cpu.pc + 0x4e8#64)).writeReg64
          .x5 24#64)).setPC (cpu.pc + 16#64) := by
  have subtract (count : Address) :
      (Arm64.AddWithCarry64 count 0xffffffffffffff77#64 true).1 = count - 136#64 :=
    addWithCarry64_sub count 136#64
  simp (config := { decide := true }) [runRoundCode, preparePermutation, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.execMoveWide, Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x2,
    Arm64.Reg.x3, Arm64.Reg.x5, Arm64.Reg.x6, addWithCarry64_add, subtract, BitVec.add_assoc,
    Arm64.State.setPC, Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.RegFile.write,
    Arm64.State.readReg64, Arm64.RegFile.read]

end Crypto.Keccak256.ARM64
