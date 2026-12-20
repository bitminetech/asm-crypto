import Proofs.KzgVerifyBlobKzgProofBatch.ARMInitializeFront
import Proofs.KzgVerifyBlobKzgProofBatch.StackSlots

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

open Crypto.Baseline (Address Region)
open StackSlots (Preserved)


theorem Start.localWrites (h : Start ctx s) :
    Preserved (s.sp) 80 s.mem (cpu s).mem := by
  rw [h.finish.2.2.2,h.slots.2.1]
  simp only [slotMem,h.slots.1.1,h.strides.1.1,h.payload.1,h.strides.2.1,h.payload.2.2.2.2.2.2.2.2.2.2]
  repeat' refine Preserved.write ?_ _ _ (by decide)
  exact fun _ _ => rfl

theorem Start.preserve (h : Start ctx s) {r : Region}
    (valid : (⟨s.sp,80⟩ : Region).Valid)
    (away : (⟨s.sp,80⟩ : Region).Disjoint r) :
    BlsMillerLoop.Unchanged s.mem (cpu s).mem r :=
  fun q hit => h.localWrites.outside valid q (fun loc => away q ⟨loc,hit⟩)

theorem Start.contents (h : Start ctx s) {l : Caller.Layout} {v : Input}
    (data : Caller.Contents l v s.mem) (valid : Caller.Valid l v)
    (room : (⟨s.sp,80⟩ : Region).Valid)
    (inputs : ∀ i, (⟨s.sp,80⟩ : Region).Disjoint (l.source i))
    (scratch : (⟨s.sp,80⟩ : Region).Disjoint (l.scratch v)) :
    Caller.Contents l v (cpu s).mem :=
  data.keep valid (fun i => h.preserve room (inputs i))
    ((h.preserve room scratch).sub valid.header_in)

#print axioms Start.localWrites
#print axioms Start.preserve
#print axioms Start.contents
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize
