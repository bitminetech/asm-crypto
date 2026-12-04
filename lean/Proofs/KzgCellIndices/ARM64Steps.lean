import Proofs.KzgCellIndices.Decoded
import Proofs.ARM64.ImportedArithmetic
import Proofs.ARM64.ImportedTailCopy

namespace Crypto.KzgCellIndices.ARM64

open Crypto.ARM64.Imported

abbrev execute := Arm64.execInstWithSvc Arm64.noSyscalls

def guardEmpty : Arm64.Instr := .cbz .W64 false .x1 24

def readIndex : Arm64.Instr := .ldr .W64 .X64 false .x9 (.PostIndex .x0 8)

def compareIndex : Arm64.Instr := .addSubImm .W64 .SUBS .xzr .x9 128 false

def branchInvalid : Arm64.Instr := .bCond .CS 20

def decrement : Arm64.Instr := .addSubImm .W64 .SUBS .x1 .x1 1 false

def branchRemaining : Arm64.Instr := .bCond .NE (-16)

def returnCode (status : BitVec 16) : List Arm64.Instr :=
  [.moveWide .W64 .MOVZ .x0 status 0, .ret .lr]

theorem guard_effect (s : Arm64.State) :
    execute guardEmpty s =
      s.setPC (s.pc + if s.readReg64 .x1 = 0#64 then 24 else 4) := by
  by_cases empty : s.readReg64 .x1 = 0#64
  all_goals
    simp [guardEmpty, execute, Arm64.execInstWithSvc, Arm64.State.readReg,
      empty, Arm64.State.advancePC, Arm64.State.setPC]

set_option maxHeartbeats 1000000 in
theorem load_effect (s : Arm64.State)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true) :
    execute readIndex s =
      ((s.writeReg64 .x0 (s.readReg64 .x0 + 8)).writeReg64 .x9
        (s.mem.read64 (s.readReg64 .x0))).advancePC := by
  simp only [Arm64.Reg.x0] at readable
  simp (config := {decide := true}) [readIndex, execute, Arm64.execInstWithSvc, Arm64.execLdr,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.evalAddrMode, Arm64.State.writeReg,
    Arm64.Memory.readSized, Arm64.Reg.x0, Arm64.Reg.x9, readable]

set_option maxHeartbeats 2000000 in
theorem compare_effect (s : Arm64.State) :
    runDecoded [compareIndex, branchInvalid] s =
      (s.setPState (Arm64.AddWithCarry64 (s.readReg64 .x9) (~~~(128#64)) true).2).setPC
        (s.pc + if 128 ≤ (s.readReg64 .x9).toNat then 24 else 8) := by
  have carry : (Arm64.AddWithCarry64 (s.readReg64 (.gpr 9#5))
      18446744073709551487#64 true).2.c = decide (128 ≤ (s.readReg64 .x9).toNat) :=
    carry64_sub_ge (s.readReg64 .x9) 128#64
  by_cases tooHigh : 128 ≤ (s.readReg64 .x9).toNat
  all_goals
    simp [compareIndex, branchInvalid, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub, Arm64.ConditionHolds, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.Reg.x9, carry, tooHigh, Arm64.State.setPState, Arm64.State.advancePC,
      Arm64.State.setPC, BitVec.add_assoc]

private theorem decrement_z (word : BitVec 64) :
    (Arm64.AddWithCarry64 word (~~~(1#64)) true).2.z = (word - 1#64 == 0#64) := by
  change ((Arm64.AddWithCarry64 word (~~~(1#64)) true).1 == 0#64) = _
  rw [addWithCarry64_sub]

set_option maxHeartbeats 2000000 in
theorem decrement_effect (s : Arm64.State) :
    let count := s.readReg64 .x1
    let flags := (Arm64.AddWithCarry64 count (~~~(1#64)) true).2
    runDecoded [decrement, branchRemaining] s =
      ((s.writeReg64 .x1 (count - 1#64)).setPState flags).setPC
        (s.pc + if count - 1#64 = 0#64 then 8 else -12) := by
  have subEq : (Arm64.AddWithCarry64 (s.readReg64 (.gpr 1#5))
      18446744073709551614#64 true).1 = s.readReg64 (.gpr 1#5) - 1#64 :=
    addWithCarry64_sub (s.readReg64 .x1) 1#64
  have zEq : (Arm64.AddWithCarry64 (s.readReg64 (.gpr 1#5))
      18446744073709551614#64 true).2.z = (s.readReg64 (.gpr 1#5) - 1#64 == 0#64) :=
    decrement_z (s.readReg64 .x1)
  by_cases last : s.readReg64 (.gpr 1#5) - 1#64 = 0#64
  all_goals
    simp [decrement, branchRemaining, runDecoded, Arm64.execInstWithSvc, Arm64.evalAddSub,
      Arm64.execAddSubImm, Arm64.ConditionHolds, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.Reg.x1, subEq, zEq, last, Arm64.State.setPState,
      Arm64.State.advancePC, Arm64.State.setPC, BitVec.add_assoc]

end Crypto.KzgCellIndices.ARM64
