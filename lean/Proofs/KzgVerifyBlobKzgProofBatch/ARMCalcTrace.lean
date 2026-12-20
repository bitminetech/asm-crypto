import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcOps
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcArgs

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)


open Crypto.HMACSHA256.ARM64 (decodedEvents)

theorem same_trace (eval : Bool) (s t : State) (ls : Granted eval s) (lt : Granted eval t)
    (pc : s.pc = t.pc) (stack : s.sp = t.sp) :
    decodedEvents (headOps eval) s = decodedEvents (headOps eval) t := by
  obtain ⟨align,first,second⟩ := ls
  obtain ⟨other,one,two⟩ := lt
  have aligned := beq_iff_eq.mp align
  have alt := beq_iff_eq.mp other
  cases eval <;> simp (config := {decide := true}) [headOps,indexed,move,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubShift,execAddSubImm,
    evalAddSub,execLogicalShift,evalLogical,execDataProc3,execMoveWide,execLdr,evalAddrMode,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,State.writeReg,
    State.writeReg64,State.advancePC,State.spAligned,BitVec.add_assoc,aligned,first,alt,one,pc] at second two ⊢
  all_goals try simp [first,one,second,two,aligned,alt]
  all_goals simp [stack]

def stored (s : State) :=
  (s.setMem (s.mem.write64 (s.readReg64 .x2) (s.readReg64 .x9))).setPC (s.pc + 4)

theorem store_effect (s : State) (grant : s.mem.canWrite (s.readReg64 .x2) 8 = true) :
    runDecoded [storeOp] s = stored s ∧ decodedEvents [storeOp] s =
      [⟨s.pc,s.pc+4#64,s.sp,s.sp,[⟨true,s.readReg64 .x2,8⟩]⟩] := by
  simp (config := {decide := true}) [storeOp,stored,runDecoded,decodedEvents,instructionObservation,
    dataAccesses,execInstWithSvc,execStr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,State.advancePC,State.setMem,State.setPC,grant]

#print axioms same_trace
#print axioms store_effect

end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate
