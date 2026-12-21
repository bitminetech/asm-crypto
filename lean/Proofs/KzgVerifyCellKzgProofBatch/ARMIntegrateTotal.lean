import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegrateProduct
import Proofs.KzgVerifyCellKzgProofBatch.PowerBounds
import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightArgs

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 5200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def total (s : State) := runDecoded (code .total) s
def sumArg (s : State) := s.readReg64 .x28 + (s.mem.read64 (s.sp + 96#64) <<< 5)
def tempArg (s : State) := s.readReg64 .x28 - 64#64

structure TotalRead (s : State) : Prop where
  aligned : s.spAligned = true
  index : s.mem.canRead (s.sp + 96#64) 8 = true

theorem total_effect (s : State) (h : TotalRead s) :
    let t := total s
    Arrays.Keep s t ∧ t.mem = s.mem ∧
    t.pc = s.pc + 16#64 ∧ t.readReg64 .x0 = sumArg s ∧ t.readReg64 .x1 = tempArg s ∧
    t.readReg64 .x2 = s.sp + 112#64 ∧
    t.readReg64 .x27 = s.readReg64 .x27 ∧ t.readReg64 .x28 = s.readReg64 .x28 := by
  obtain ⟨aligned,one⟩ := h
  simp [State.spAligned] at aligned
  simp (config := {decide := true}) [*,total,Arrays.Keep,runDecoded,code,sumArg,tempArg,
    execInstWithSvc,execAddSubShift,execLdr,execAddSubImm,evalAddSub,addWithCarry64_add,
    shiftVal,shift64,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,RegFile.read,RegFile.write,State.advancePC,State.spAligned,BitVec.add_assoc]
  exact addWithCarry64_sub _ 64#64

theorem total_log (s : State) (h : TotalRead s) :
    decodedEvents (code .total) s = Search.Block.record s.pc s.sp (s.pc + 16#64)
      [[⟨false,s.sp + 96#64,8⟩],[],[],[]] := by
  obtain ⟨aligned,one⟩ := h
  simp [State.spAligned] at aligned
  simp (config := {decide := true}) [*,decodedEvents,instructionObservation,dataAccesses,
    Search.Block.record,code,execInstWithSvc,execAddSubShift,execLdr,execAddSubImm,evalAddSub,addWithCarry64_add,
    shiftVal,shift64,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,RegFile.read,RegFile.write,State.advancePC,State.spAligned,BitVec.add_assoc]

theorem total_trace (s t : State) (r : TotalRead s) (q : TotalRead t) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (code .total) s = decodedEvents (code .total) t := by
  rw [total_log s r,total_log t q,pc,sp]

#print axioms total_log

#print axioms total_effect
#print axioms total_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
