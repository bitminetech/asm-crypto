import Proofs.KzgVerifyBlobKzgProofBatch.ARMSumJourney

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketCount
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.ARM64.Linked (LinkedExecution)


theorem saved (s : State) (write : s.mem.canWrite (s.readReg64 .x23 + 524928#64) 8 = true) :
    (cpu s).readReg64 .x19 = s.readReg64 .x19 ∧ (cpu s).readReg64 .x24 = s.readReg64 .x24 := by
  unfold cpu
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at write
  simp (config := {decide := true}) [runDecoded,ops,execInstWithSvc,execStr,
    execAddSubImm,execMoveWide,evalAddSub,addWithCarry64_add,
    evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,
    Memory.writeSized,State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setMem,
    RegFile.read,RegFile.write,State.advancePC,write,BitVec.add_assoc]

#print axioms saved
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketCount
