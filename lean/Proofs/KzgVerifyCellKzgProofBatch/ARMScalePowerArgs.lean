import Proofs.KzgVerifyCellKzgProofBatch.ARMScaleLaunch
import Proofs.KzgVerifyCellKzgProofBatch.PowerBounds
import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightArgs

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 5200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Scale
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def args (s : State) := runDecoded (code .power) s
def shiftAddr (s : State) := s.mem.read64 (s.sp + 56#64) + (s.readReg64 .x27 <<< 5)

structure Read (s : State) : Prop where
  aligned : s.spAligned = true
  source : s.mem.canRead (s.sp + 56#64) 8 = true

theorem args_effect (s : State) (h : Read s) :
    let t := args s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.pc = s.pc + 16#64 ∧
    t.readReg64 .x0 = shiftAddr s ∧
    t.readReg64 .x1 = s.readReg64 .x28 + 32#64 ∧
    t.readReg64 .x2 = s.readReg64 .x28 ∧
    t.readReg64 .x27 = s.readReg64 .x27 ∧ t.readReg64 .x28 = s.readReg64 .x28 := by
  obtain ⟨aligned,one⟩ := h
  simp [State.spAligned] at aligned
  simp (config := {decide := true}) [*,args,Arrays.Keep,runDecoded,shiftAddr,code,Crypto.BlsFp12Conjugate.ARM64.move,execInstWithSvc,execAddSubShift,execLdr,execAddSubImm,evalAddSub,addWithCarry64_add,
    execLogicalShift,evalLogical,shiftVal,shift64,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,RegFile.read,RegFile.write,State.advancePC,State.spAligned,BitVec.add_assoc]

theorem args_trace (s t : State) (r : Read s) (q : Read t) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (code .power) s = decodedEvents (code .power) t := by
  obtain ⟨_,left⟩ := r
  rw [sp] at left
  obtain ⟨aligned,one⟩ := q
  simp [State.spAligned] at aligned
  simp (config := {decide := true}) [pc,sp,aligned,one,left,decodedEvents,instructionObservation,dataAccesses,
    code,Crypto.BlsFp12Conjugate.ARM64.move,execInstWithSvc,execAddSubShift,execLdr,execAddSubImm,evalAddSub,addWithCarry64_add,
    execLogicalShift,evalLogical,shiftVal,shift64,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,RegFile.read,RegFile.write,State.advancePC,State.spAligned,BitVec.add_assoc]

#print axioms args_effect
#print axioms args_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Scale
