import Proofs.KzgVerifyBlobKzgProofBatch.ARMInitializeStages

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

theorem Start.keep (h : Start ctx s) : Keep (loadedArgs s) (cpu s) :=
  (h.strides.1.trans h.slots.1).trans h.finish.1

theorem Start.pcAtLoop (h : Start ctx s) :
    (cpu s).pc = ctx.base + 216#64 := by
  rw [h.finish.2.1,h.slots.2.2.1,h.strides.2.2.1,h.payload.2.2.2.2.2.2.2.2.1,h.pc]
  simp only [BitVec.add_assoc]
  rfl

theorem Start.stack (h : Start ctx s) : (cpu s).sp = s.sp :=
  h.keep.1.trans h.payload.1

theorem Start.count (h : Start ctx s) : (cpu s).readReg64 .x25 = s.readReg64 .x25 :=
  h.keep.2.2.2.2.2.2.2.1.trans h.payload.2.2.2.2.2.2.2.1

theorem Start.zero (h : Start ctx s) : (cpu s).readReg64 .x26 = 0 := h.finish.2.2.1

theorem Start.liveOut (h : Start ctx s) : (cpu s).status = .Running :=
  h.keep.2.2.2.2.2.2.2.2.trans (h.payload.2.2.2.2.2.2.2.2.2.1.trans h.live)

theorem Start.run (h : Start ctx s) :
    LinkedExecution (fun _ : Unit => Calls.program ctx.profile ctx.base) s (log s) (cpu s) :=
  h.toStep.run h.liveOut

#print axioms Start.keep
#print axioms Start.pcAtLoop
#print axioms Start.stack
#print axioms Start.count
#print axioms Start.zero
#print axioms Start.run
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize
