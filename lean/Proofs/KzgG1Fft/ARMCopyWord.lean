import Proofs.ARM64.ImportedArithmetic
import Proofs.KzgG1Fft.ARMOperations

namespace Crypto.Kzg.G1Fft.ARM64
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 22000
set_option maxHeartbeats 3500000

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 4800000

def CopyKept (s t : State) : Prop :=
  t.status = s.status ∧
  t.sp = s.sp ∧
  t.readReg64 .x19 = s.readReg64 .x19 ∧
  t.readReg64 .x20 = s.readReg64 .x20 ∧
  t.readReg64 .x21 = s.readReg64 .x21 ∧
  t.readReg64 .x22 = s.readReg64 .x22 ∧
  t.readReg64 .x23 = s.readReg64 .x23 ∧
  t.readReg64 .x24 = s.readReg64 .x24 ∧
  t.readReg64 .x25 = s.readReg64 .x25 ∧
  t.readReg64 .x26 = s.readReg64 .x26 ∧
  t.readReg64 .x27 = s.readReg64 .x27 ∧
  t.readReg64 .x28 = s.readReg64 .x28 ∧
  t.readReg64 .x29 = s.readReg64 .x29 ∧
  t.readReg64 .x30 = s.readReg64 .x30

theorem copy_start (s : State) :
    let t := runDecoded copyStart s
    CopyKept s t ∧ t.mem = s.mem ∧ t.pc = s.pc + 8#64 ∧
    t.readReg64 .x9 = s.readReg64 .x22 + 144#64 ∧ t.readReg64 .x10 = 0#64 := by
  simp (config := {decide := true}) [CopyKept,copyStart_bytes,copyStartOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]

theorem copy_effect (s : State)
    (read : s.mem.canRead (s.readReg64 .x9 + s.readReg64 .x10) 8 = true)
    (write : s.mem.canWrite (s.readReg64 .x26 + s.readReg64 .x10) 8 = true) :
    let t := runDecoded copy s
    CopyKept s t ∧
    t.mem = s.mem.write64 (s.readReg64 .x26 + s.readReg64 .x10) (s.mem.read64 (s.readReg64 .x9 + s.readReg64 .x10)) ∧
    t.readReg64 .x9 = s.readReg64 .x9 ∧ t.readReg64 .x10 = s.readReg64 .x10 + 8#64 ∧
    t.pc = (if s.readReg64 .x10 + 8#64 < 144#64 then s.pc else s.pc + 20#64) := by
  have cmp (v : BitVec 64) : (AddWithCarry64 v 18446744073709551471#64 true).2.c = decide (144 ≤ v.toNat) := carry64_sub_ge v 144#64
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x9,Reg.x10,Reg.x26] at read write
  simp (config := {decide := true}) [CopyKept,copy_bytes,copyOps,runDecoded,execInstWithSvc,execLdr,execStr,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,extendVal,State.writeReg,State.readReg,
    Memory.readSized,Memory.writeSized,execAddSubImm,evalAddSub,addWithCarry64_add,cmp,carry64_sub_ge,
    State.setPState,ConditionHolds,State.setMem,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,State.advancePC,State.setPC,read,write,BitVec.add_assoc,BitVec.lt_def]
  all_goals split <;> simp_all <;> try omega

#print axioms copy_effect
end Crypto.Kzg.G1Fft.ARM64
