import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegrateComplete
import Proofs.KzgVerifyCellKzgProofBatch.PowerBounds
import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightArgs

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 5200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def product (s : State) := runDecoded (code .product) s
def coefficient (s : State) := s.mem.read64 (s.sp + 104#64) + (s.readReg64 .x13 <<< 5)
def powerArg (s : State) := s.mem.read64 (s.sp + 40#64) + (s.readReg64 .x27 <<< 5)

structure ProductRead (s : State) : Prop where
  aligned : s.spAligned = true
  cells : s.mem.canRead (s.sp + 104#64) 8 = true
  shifts : s.mem.canRead (s.sp + 40#64) 8 = true
  save : s.mem.canWrite (s.sp + 96#64) 8 = true

theorem product_effect (s : State) (h : ProductRead s) :
    let t := product s
    Arrays.Keep s t ∧ t.mem = s.mem.write64 (s.sp + 96#64) (s.readReg64 .x13) ∧
    t.pc = s.pc + 24#64 ∧ t.readReg64 .x0 = coefficient s ∧ t.readReg64 .x1 = powerArg s ∧
    t.readReg64 .x2 = s.readReg64 .x28 - 64#64 ∧
    t.readReg64 .x27 = s.readReg64 .x27 ∧ t.readReg64 .x28 = s.readReg64 .x28 := by
  obtain ⟨aligned,one,two,save⟩ := h
  simp [State.spAligned] at aligned
  simp (config := {decide := true}) [*,product,Arrays.Keep,runDecoded,code,coefficient,powerArg,
    execInstWithSvc,execAddSubShift,execLdr,execAddSubImm,evalAddSub,addWithCarry64_add,
    execStr,Memory.writeSized,State.setMem,shiftVal,shift64,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,RegFile.read,RegFile.write,State.advancePC,State.spAligned,BitVec.add_assoc]
  exact addWithCarry64_sub _ 64#64

theorem product_log (s : State) (h : ProductRead s) :
    decodedEvents (code .product) s = Search.Block.record s.pc s.sp (s.pc + 24#64)
      [[⟨false,s.sp + 104#64,8⟩],[],[⟨false,s.sp + 40#64,8⟩],[],[],[⟨true,s.sp + 96#64,8⟩]] := by
  obtain ⟨aligned,one,two,save⟩ := h
  simp [State.spAligned] at aligned
  simp (config := {decide := true}) [*,decodedEvents,instructionObservation,dataAccesses,
    Search.Block.record,code,execInstWithSvc,execAddSubShift,execLdr,execAddSubImm,evalAddSub,addWithCarry64_add,
    execStr,Memory.writeSized,State.setMem,shiftVal,shift64,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,RegFile.read,RegFile.write,State.advancePC,State.spAligned,BitVec.add_assoc]

theorem product_trace (s t : State) (r : ProductRead s) (q : ProductRead t) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (code .product) s = decodedEvents (code .product) t := by
  rw [product_log s r,product_log t q,pc,sp]

#print axioms product_log

#print axioms product_effect
#print axioms product_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
