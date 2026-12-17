import Proofs.ARM64.ImportedArithmetic
import Proofs.KzgG1Lincomb.ARMOperations

namespace Crypto.Kzg.G1Lincomb.ARM64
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

theorem initWord_effect (s : State)
    (read : s.mem.canRead (s.readReg64 .x11 + s.readReg64 .x9) 8 = true)
    (write : s.mem.canWrite (s.readReg64 .x19 + s.readReg64 .x9) 8 = true) :
    let t := runDecoded initWord s
    CopyKept s t ∧
    t.mem = s.mem.write64 (s.readReg64 .x19 + s.readReg64 .x9) (s.mem.read64 (s.readReg64 .x11 + s.readReg64 .x9)) ∧
    t.readReg64 .x11 = s.readReg64 .x11 ∧ t.readReg64 .x9 = s.readReg64 .x9 + 8#64 ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.pc = (if s.readReg64 .x9 + 8#64 < 144#64 then s.pc else s.pc + 20#64) := by
  have cmp (v : BitVec 64) : (AddWithCarry64 v 18446744073709551471#64 true).2.c = decide (144 ≤ v.toNat) := carry64_sub_ge v 144#64
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x11,Reg.x9,Reg.x19] at read write
  simp (config := {decide := true}) [CopyKept,initWord_bytes,initWordOps,runDecoded,execInstWithSvc,execLdr,execStr,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,extendVal,State.writeReg,State.readReg,
    Memory.readSized,Memory.writeSized,execAddSubImm,evalAddSub,addWithCarry64_add,cmp,carry64_sub_ge,
    State.setPState,ConditionHolds,State.setMem,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,State.advancePC,State.setPC,read,write,BitVec.add_assoc,BitVec.lt_def]
  all_goals split <;> simp_all <;> try omega

theorem clearWord_effect (s : State)
    (read : s.mem.canRead (s.readReg64 .x11 + s.readReg64 .x9) 8 = true)
    (write : s.mem.canWrite (s.readReg64 .x13 + s.readReg64 .x9) 8 = true) :
    let t := runDecoded clearWord s
    CopyKept s t ∧
    t.mem = s.mem.write64 (s.readReg64 .x13 + s.readReg64 .x9) (s.mem.read64 (s.readReg64 .x11 + s.readReg64 .x9)) ∧
    t.readReg64 .x11 = s.readReg64 .x11 ∧ t.readReg64 .x9 = s.readReg64 .x9 + 8#64 ∧
    t.readReg64 .x13 = s.readReg64 .x13 ∧
    t.pc = (if s.readReg64 .x9 + 8#64 < 144#64 then s.pc else s.pc + 20#64) := by
  have cmp (v : BitVec 64) : (AddWithCarry64 v 18446744073709551471#64 true).2.c = decide (144 ≤ v.toNat) := carry64_sub_ge v 144#64
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x11,Reg.x9,Reg.x13] at read write
  simp (config := {decide := true}) [CopyKept,clearWord_bytes,clearWordOps,runDecoded,execInstWithSvc,execLdr,execStr,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,extendVal,State.writeReg,State.readReg,
    Memory.readSized,Memory.writeSized,execAddSubImm,evalAddSub,addWithCarry64_add,cmp,carry64_sub_ge,
    State.setPState,ConditionHolds,State.setMem,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,State.advancePC,State.setPC,read,write,BitVec.add_assoc,BitVec.lt_def]
  all_goals split <;> simp_all <;> try omega

theorem bucketWord_effect (s : State)
    (read : s.mem.canRead (s.readReg64 .x23 + s.readReg64 .x9) 8 = true)
    (write : s.mem.canWrite (s.readReg64 .x26 + s.readReg64 .x9) 8 = true) :
    let t := runDecoded bucketWord s
    CopyKept s t ∧
    t.mem = s.mem.write64 (s.readReg64 .x26 + s.readReg64 .x9) (s.mem.read64 (s.readReg64 .x23 + s.readReg64 .x9)) ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧ t.readReg64 .x9 = s.readReg64 .x9 + 8#64 ∧
    t.readReg64 .x26 = s.readReg64 .x26 ∧
    t.pc = (if s.readReg64 .x9 + 8#64 < 144#64 then s.pc else s.pc + 20#64) := by
  have cmp (v : BitVec 64) : (AddWithCarry64 v 18446744073709551471#64 true).2.c = decide (144 ≤ v.toNat) := carry64_sub_ge v 144#64
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x23,Reg.x9,Reg.x26] at read write
  simp (config := {decide := true}) [CopyKept,bucketWord_bytes,bucketWordOps,runDecoded,execInstWithSvc,execLdr,execStr,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,extendVal,State.writeReg,State.readReg,
    Memory.readSized,Memory.writeSized,execAddSubImm,evalAddSub,addWithCarry64_add,cmp,carry64_sub_ge,
    State.setPState,ConditionHolds,State.setMem,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,State.advancePC,State.setPC,read,write,BitVec.add_assoc,BitVec.lt_def]
  all_goals split <;> simp_all <;> try omega

theorem runningWord_eq : runningWord = bucketWord := by rw [runningWord_bytes,bucketWord_bytes];rfl

theorem partialWord_eq : partialWord = bucketWord := by rw [partialWord_bytes,bucketWord_bytes];rfl

theorem totalWord_eq : totalWord = bucketWord := by rw [totalWord_bytes,bucketWord_bytes];rfl

theorem twiceWord_eq : twiceWord = bucketWord := by rw [twiceWord_bytes,bucketWord_bytes];rfl

#print axioms bucketWord_effect
end Crypto.Kzg.G1Lincomb.ARM64
