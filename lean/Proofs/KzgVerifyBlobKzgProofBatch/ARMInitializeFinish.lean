import Proofs.KzgVerifyBlobKzgProofBatch.ARMInitializeSlots

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.BatchImages.ARM64 (leave leave_effect frameBase)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine run_append)

open Crypto.ARM64.Linked (LinkedExecution)


open Dispatch (Placement)


open Records (Context Events)




theorem finish_effect (s : State)
    (align : s.spAligned = true) (write : s.mem.canWrite (s.sp + 64#64) 8 = true) :
    let t := runDecoded finish s
    Keep s t ∧ t.pc = s.pc + 20#64 ∧
    t.readReg64 .x26 = 0 ∧
    t.mem = s.mem.write64 (s.sp + 64#64)
      (s.readReg64 .x9 + 160#64 * s.readReg64 .x25 + 88#64) := by
  simp [State.spAligned] at align
  simp (config := {decide := true}) [Keep,finish,store,runDecoded,execInstWithSvc,execStr,execDataProc3,
    execMoveWide,execAddSubImm,evalAddSub,addWithCarry64_add,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,State.setMem,RegFile.read,RegFile.write,State.advancePC,
    State.spAligned,align,write,BitVec.add_assoc]

#print axioms finish_effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize
