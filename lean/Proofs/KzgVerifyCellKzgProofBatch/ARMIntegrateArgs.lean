import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegrateCursor
import Proofs.KzgVerifyCellKzgProofBatch.PowerBounds
import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightArgs

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 5200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def args (s : State) := runDecoded (code .args) s
def dest (s : State) := s.mem.read64 (s.sp + 32#64) + (s.readReg64 .x27 <<< 11)
def rightArg (s : State) := s.mem.read64 (s.sp + 56#64) + (s.readReg64 .x27 <<< 5)

structure Read (s : State) : Prop where
  aligned : s.spAligned = true
  cells : s.mem.canRead (s.sp + 32#64) 8 = true
  shifts : s.mem.canRead (s.sp + 56#64) 8 = true
  save : s.mem.canWrite (s.sp + 104#64) 8 = true

theorem args_effect (s : State) (h : Read s) :
    let t := args s
    Arrays.Keep s t ∧ t.mem = s.mem.write64 (s.sp + 104#64) (dest s) ∧
    t.pc = s.pc + 24#64 ∧ t.readReg64 .x0 = dest s ∧ t.readReg64 .x1 = rightArg s ∧
    t.readReg64 .x2 = s.readReg64 .x28 + 4096#64 ∧
    t.readReg64 .x27 = s.readReg64 .x27 ∧ t.readReg64 .x28 = s.readReg64 .x28 := by
  obtain ⟨aligned,one,two,save⟩ := h
  simp [State.spAligned] at aligned
  simp (config := {decide := true}) [*,args,Arrays.Keep,runDecoded,code,dest,rightArg,
    execInstWithSvc,execAddSubShift,execLdr,execAddSubImm,evalAddSub,addWithCarry64_add,
    execStr,Memory.writeSized,State.setMem,shiftVal,shift64,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,RegFile.read,RegFile.write,State.advancePC,State.spAligned,BitVec.add_assoc]

theorem args_log (s : State) (h : Read s) :
    decodedEvents (code .args) s = Search.Block.record s.pc s.sp (s.pc + 24#64)
      [[⟨false,s.sp + 56#64,8⟩],[],[⟨false,s.sp + 32#64,8⟩],[],[⟨true,s.sp + 104#64,8⟩],[]] := by
  obtain ⟨aligned,one,two,save⟩ := h
  simp [State.spAligned] at aligned
  simp (config := {decide := true}) [*,decodedEvents,instructionObservation,dataAccesses,
    Search.Block.record,code,execInstWithSvc,execAddSubShift,execLdr,execAddSubImm,evalAddSub,addWithCarry64_add,
    execStr,Memory.writeSized,State.setMem,shiftVal,shift64,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,RegFile.read,RegFile.write,State.advancePC,State.spAligned,BitVec.add_assoc]

theorem args_trace (s t : State) (r : Read s) (q : Read t) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (code .args) s = decodedEvents (code .args) t := by
  rw [args_log s r,args_log t q,pc,sp]

#print axioms args_log

#print axioms args_effect
#print axioms args_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
