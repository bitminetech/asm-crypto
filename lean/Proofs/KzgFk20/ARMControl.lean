import Proofs.ARM64.ImportedArithmetic
import Proofs.KzgFk20.ARMOperations

namespace Crypto.Kzg.Fk20.ARM64
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 22000
set_option maxHeartbeats 3500000

set_option linter.unusedSimpArgs false

def Control (s t : State) (offset depth stride cursor : BitVec 64) : Prop :=
  t.status = s.status ∧ t.sp = s.sp ∧ t.mem = s.mem ∧ t.pc = s.pc + offset ∧
  t.readReg64 .x19 = s.readReg64 .x19 ∧
  t.readReg64 .x20 = s.readReg64 .x20 ∧
  t.readReg64 .x21 = s.readReg64 .x21 ∧
  t.readReg64 .x22 = s.readReg64 .x22 ∧
  t.readReg64 .x23 = depth ∧
  t.readReg64 .x24 = stride ∧
  t.readReg64 .x25 = cursor ∧
  t.readReg64 .x26 = s.readReg64 .x26 ∧
  t.readReg64 .x27 = s.readReg64 .x27 ∧
  t.readReg64 .x28 = s.readReg64 .x28 ∧
  t.readReg64 .x29 = s.readReg64 .x29 ∧
  t.readReg64 .x30 = s.readReg64 .x30

theorem linearNext_effect (s : State) :
    Control s (runDecoded linearNext s) (if s.readReg64 .x25 + 1#64 < 64#64 then (-76#64) else 12#64)
      (s.readReg64 .x23) (s.readReg64 .x24) (s.readReg64 .x25 + 1#64) := by
  have cmp (x : BitVec 64) : (AddWithCarry64 x 18446744073709551551#64 true).2.c = decide (64 ≤ x.toNat) := carry64_sub_ge x 64#64
  simp (config := {decide := true}) [Control,linearNext_bytes,linearNextOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,cmp,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem padNext_effect (s : State) :
    Control s (runDecoded padNext s) (if s.readReg64 .x25 + 1#64 < 128#64 then (-96#64) else 12#64)
      (s.readReg64 .x23) (s.readReg64 .x24) (s.readReg64 .x25 + 1#64) := by
  have cmp (x : BitVec 64) : (AddWithCarry64 x 18446744073709551487#64 true).2.c = decide (128 ≤ x.toNat) := carry64_sub_ge x 128#64
  simp (config := {decide := true}) [Control,padNext_bytes,padNextOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,cmp,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem compressNext_effect (s : State) :
    Control s (runDecoded compressNext s) (if s.readReg64 .x25 + 1#64 < 128#64 then (-20#64) else 12#64)
      (s.readReg64 .x23) (s.readReg64 .x24) (s.readReg64 .x25 + 1#64) := by
  have cmp (x : BitVec 64) : (AddWithCarry64 x 18446744073709551487#64 true).2.c = decide (128 ≤ x.toNat) := carry64_sub_ge x 128#64
  simp (config := {decide := true}) [Control,compressNext_bytes,compressNextOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,cmp,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega


end Crypto.Kzg.Fk20.ARM64
