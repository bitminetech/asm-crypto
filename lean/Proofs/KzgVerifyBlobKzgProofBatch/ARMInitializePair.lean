import Proofs.KzgVerifyBlobKzgProofBatch.ARMInitializeRun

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


open Crypto.HMACSHA256.ARM64 (decodedEvents_append)

theorem log_eq (s : State) :
    log s = decodedEvents payload s ++ decodedEvents strides (loadedArgs s) ++
      decodedEvents slots (scaled s) ++ decodedEvents finish (stored s) := by
  simp only [log,ops,decodedEvents_append,run_append,stored,scaled,loadedArgs]

attribute [local irreducible] loadedArgs scaled stored cpu
variable {ctx : Context} {s t : State}

theorem Start.trace (h : Start ctx s) (g : Start ctx t)
    (sp : s.sp = t.sp) (b : s.readReg64 .x1 = t.readReg64 .x1)
    (k : s.readReg64 .x2 = t.readReg64 .x2) (p : s.readReg64 .x3 = t.readReg64 .x3) :
    log s = log t := by
  have pc := h.pc.trans g.pc.symm
  rw [log_eq,log_eq,payload_trace s h.read,payload_trace t g.read,
    strides_trace (loadedArgs s),strides_trace (loadedArgs t),
    slots_trace _ h.canStore,slots_trace _ g.canStore,
    finish_trace _ h.canFinish.1 h.canFinish.2,finish_trace _ g.canFinish.1 g.canFinish.2]
  simp only [h.slots.2.2.1,g.slots.2.2.1,h.slots.1.1,g.slots.1.1,
    h.strides.2.2.1,g.strides.2.2.1,h.strides.1.1,g.strides.1.1,
    h.payload.2.2.2.2.2.2.2.2.1,g.payload.2.2.2.2.2.2.2.2.1,h.payload.1,g.payload.1,
    pc,sp,b,k,p]

theorem Start.pair (h : Start ctx s) (g : Start ctx t)
    (same : Entrance.snapshot s = Entrance.snapshot t) :
    ∃ e : Events, e.length = 31 ∧
      LinkedExecution (fun _ : Unit => Calls.program ctx.profile ctx.base) s e (cpu s) ∧
      LinkedExecution (fun _ : Unit => Calls.program ctx.profile ctx.base) t e (cpu t) := by
  have tr := h.trace g (congrArg Entrance.Snapshot.stack same)
    (congrArg Entrance.Snapshot.blobs same) (congrArg Entrance.Snapshot.keys same)
    (congrArg Entrance.Snapshot.proofs same)
  refine ⟨_,length s,h.run,?_⟩
  rw [tr]
  exact g.run

#print axioms Start.trace
#print axioms Start.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize
