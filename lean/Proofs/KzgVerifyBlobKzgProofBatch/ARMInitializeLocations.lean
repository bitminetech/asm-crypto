import Proofs.KzgVerifyBlobKzgProofBatch.ARMInitializeFrame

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


attribute [local irreducible] loadedArgs scaled stored cpu

variable {ctx : Context} {s t : State}


theorem Start.keyColumn (h : Start ctx s) :
    (cpu s).mem.read64 ((cpu s).sp + 0#64) =
      (scaled s).readReg64 .x9 := by
  rw [h.finish.2.2.2,h.slots.2.1,h.finish.1.1,h.slots.1.1]
  simp (disch := decide +kernel) only [slotMem,StackSlots.same,StackSlots.other]

theorem Start.proofColumn (h : Start ctx s) :
    (cpu s).mem.read64 ((cpu s).sp + 8#64) =
      (scaled s).readReg64 .x9 + (scaled s).readReg64 .x10 := by
  rw [h.finish.2.2.2,h.slots.2.1,h.finish.1.1,h.slots.1.1]
  simp (disch := decide +kernel) only [slotMem,StackSlots.same,StackSlots.other]

#print axioms Start.keyColumn
#print axioms Start.proofColumn
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize
