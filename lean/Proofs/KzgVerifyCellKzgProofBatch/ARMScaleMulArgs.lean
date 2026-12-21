import Proofs.KzgVerifyCellKzgProofBatch.ARMScalePowerArgs
import Proofs.KzgVerifyCellKzgProofBatch.PowerBounds
import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightArgs

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 5200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Scale
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def mulArgs (s : State) := runDecoded (code .mul) s
def powerAddr (s : State) := s.mem.read64 (s.sp + 40#64) + (s.readReg64 .x27 <<< 5)
def resultAddr (s : State) := s.mem.read64 (s.sp + 64#64) + (s.readReg64 .x27 <<< 5)

structure MulRead (s : State) : Prop where
  aligned : s.spAligned = true
  source : s.mem.canRead (s.sp + 40#64) 8 = true
  result : s.mem.canRead (s.sp + 64#64) 8 = true

theorem mulArgs_effect (s : State) (h : MulRead s) :
    let t := mulArgs s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.pc = s.pc + 20#64 ∧
    t.readReg64 .x0 = powerAddr s ∧
    t.readReg64 .x1 = s.readReg64 .x28 ∧
    t.readReg64 .x2 = resultAddr s ∧
    t.readReg64 .x27 = s.readReg64 .x27 ∧ t.readReg64 .x28 = s.readReg64 .x28 := by
  obtain ⟨aligned,one,two⟩ := h
  simp [State.spAligned] at aligned
  simp (config := {decide := true}) [*,mulArgs,Arrays.Keep,runDecoded,powerAddr,resultAddr,code,Crypto.BlsFp12Conjugate.ARM64.move,execInstWithSvc,execAddSubShift,execLdr,evalAddSub,addWithCarry64_add,
    execLogicalShift,evalLogical,shiftVal,shift64,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,RegFile.read,RegFile.write,State.advancePC,State.spAligned,BitVec.add_assoc]

theorem mulArgs_trace (s t : State) (r : MulRead s) (q : MulRead t) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (code .mul) s = decodedEvents (code .mul) t := by
  obtain ⟨_,left,left2⟩ := r
  rw [sp] at left left2
  obtain ⟨aligned,one,two⟩ := q
  simp [State.spAligned] at aligned
  simp (config := {decide := true}) [pc,sp,aligned,one,left,left2,two,decodedEvents,instructionObservation,dataAccesses,
    code,Crypto.BlsFp12Conjugate.ARM64.move,execInstWithSvc,execAddSubShift,execLdr,evalAddSub,addWithCarry64_add,
    execLogicalShift,evalLogical,shiftVal,shift64,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,RegFile.read,RegFile.write,State.advancePC,State.spAligned,BitVec.add_assoc]

#print axioms mulArgs_effect
#print axioms mulArgs_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Scale
