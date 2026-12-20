import Proofs.KzgVerifyBlobKzgProofBatch.ARMInitializeStep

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



def Readable (s : State) :=
  s.mem.canRead (s.readReg64 .x1 + 8#64) 8 = true ∧
  s.mem.canRead (s.readReg64 .x2 + 8#64) 8 = true ∧
  s.mem.canRead (s.readReg64 .x3 + 8#64) 8 = true

theorem payload_effect (s : State) (read : Readable s) :
    let t := runDecoded payload s
    t.sp = s.sp ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x1 + s.mem.read64 (s.readReg64 .x1 + 8#64) ∧
    t.readReg64 .x21 = s.readReg64 .x2 + s.mem.read64 (s.readReg64 .x2 + 8#64) ∧
    t.readReg64 .x22 = s.readReg64 .x3 + s.mem.read64 (s.readReg64 .x3 + 8#64) ∧
    t.readReg64 .x23 = s.readReg64 .x23 + 8#64 ∧
    t.readReg64 .x24 = s.readReg64 .x24 ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧
    t.pc = s.pc + 28#64 ∧ t.status = s.status ∧
    t.mem = s.mem := by
  obtain ⟨a,b,c⟩ := read
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at a b c
  simp (config := {decide := true}) [payload,pointer,runDecoded,execInstWithSvc,execLdr,execAddSubShift,
    execAddSubImm,evalAddSub,addWithCarry64_add,shiftVal,shift64,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,a,b,c,BitVec.add_assoc]

#print axioms payload_effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize
