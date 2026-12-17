import Proofs.KzgG1Lincomb.ARMDigit
import Proofs.KzgG1Lincomb.ARMCopyTrace
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 5400000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.ARM64
variable {s t : Arm64.State}

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

theorem scanDigit_public (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (dest : (runDecoded scanDigit s).pc = (runDecoded scanDigit t).pc)
    (a : s.readReg64 .x22 = t.readReg64 .x22) (b : s.readReg64 .x24 = t.readReg64 .x24) (c : s.readReg64 .x25 = t.readReg64 .x25)
    (rs : s.mem.canRead (s.readReg64 .x22 + ((s.readReg64 .x24 <<< 5) + s.readReg64 .x25)) 1 = true) (rt : t.mem.canRead (t.readReg64 .x22 + ((t.readReg64 .x24 <<< 5) + t.readReg64 .x25)) 1 = true) :
    decodedEvents scanDigit s = decodedEvents scanDigit t ∧ (decodedEvents scanDigit s).length = 3 := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x22,Reg.x24,Reg.x25] at a b c rs rt
  rw [a,b,c] at rs
  simp (config := {decide := true}) [scanDigit_bytes,scanDigitOps,pc,a,b,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write,c,rs,rt,Reg.x22,Reg.x24,Reg.x25,shiftVal,shift64,addWithCarry64_add,BitVec.add_assoc,runDecoded,execLdr,execStr,checkAddrSPAligned,checkRegSPAligned,
     AddrMode.baseReg,evalAddrMode,extendVal,Memory.readSized,Memory.writeSized,State.setPState,
     ConditionHolds,State.setMem] at dest ⊢
  all_goals first | exact ⟨dest,by split_ifs <;> rfl⟩ | exact dest | split_ifs <;> rfl

theorem bucketDigit_public (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (dest : (runDecoded bucketDigit s).pc = (runDecoded bucketDigit t).pc)
    (a : s.readReg64 .x22 = t.readReg64 .x22) (b : s.readReg64 .x24 = t.readReg64 .x24) (c : s.readReg64 .x25 = t.readReg64 .x25)
    (rs : s.mem.canRead (s.readReg64 .x22 + ((s.readReg64 .x24 <<< 5) + s.readReg64 .x25)) 1 = true) (rt : t.mem.canRead (t.readReg64 .x22 + ((t.readReg64 .x24 <<< 5) + t.readReg64 .x25)) 1 = true) :
    decodedEvents bucketDigit s = decodedEvents bucketDigit t ∧ (decodedEvents bucketDigit s).length = 3 := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x22,Reg.x24,Reg.x25] at a b c rs rt
  rw [a,b,c] at rs
  simp (config := {decide := true}) [bucketDigit_bytes,bucketDigitOps,pc,a,b,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write,c,rs,rt,Reg.x22,Reg.x24,Reg.x25,shiftVal,shift64,addWithCarry64_add,BitVec.add_assoc,runDecoded,execLdr,execStr,checkAddrSPAligned,checkRegSPAligned,
     AddrMode.baseReg,evalAddrMode,extendVal,Memory.readSized,Memory.writeSized,State.setPState,
     ConditionHolds,State.setMem] at dest ⊢
  all_goals first | exact ⟨dest,by split_ifs <;> rfl⟩ | exact dest | split_ifs <;> rfl

#print axioms bucketDigit_public
end Crypto.Kzg.G1Lincomb.ARM64
