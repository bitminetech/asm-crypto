import Proofs.KzgVerifyBlobKzgProofBatch.X86InitializeFront
import Proofs.KzgVerifyBlobKzgProofBatch.StackSlots

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initialize
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk leave leave_effect record)
open Crypto.BlsG1Neg.X86_64 (replay_observes CodeAuthority observations)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64.FieldReplay (Replay loaded)
open Crypto.BlsAggregate.X86_64 (parse_test parseTested)

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.CellChallenge.X86_64 (Ready eventsFor)


open Dispatch (Placement)


open Records (Context Events)


attribute [local irreducible] loadedArgs scaled stored cpu

variable {ctx : Context} {s t : Cpu}

open Crypto.Baseline (Address Region)
open StackSlots (Preserved)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

theorem Start.localWrites (h : Start ctx s) :
    Preserved (s.regs.get .rsp) 104 (byteView s.mem) (byteView (cpu s).mem) := by
  rw [h.finish.2.2,h.slots.2.1]
  simp only [slotMem,h.slots.1.1,h.strides.1.1,h.payload.1,h.strides.2.1,h.payload.2.2.2.2.2.2.2.2.2.2,byteView_write64]
  repeat' refine Preserved.write ?_ _ _ (by decide)
  exact fun _ _ => rfl

theorem Start.preserve (h : Start ctx s) {r : Region}
    (valid : (⟨s.regs.get .rsp,104⟩ : Region).Valid)
    (away : (⟨s.regs.get .rsp,104⟩ : Region).Disjoint r) :
    BlsMillerLoop.Unchanged (byteView s.mem) (byteView (cpu s).mem) r :=
  fun q hit => h.localWrites.outside valid q (fun loc => away q ⟨loc,hit⟩)

theorem Start.contents (h : Start ctx s) {l : Caller.Layout} {v : Input}
    (data : Caller.Contents l v (byteView s.mem)) (valid : Caller.Valid l v)
    (room : (⟨s.regs.get .rsp,104⟩ : Region).Valid)
    (inputs : ∀ i, (⟨s.regs.get .rsp,104⟩ : Region).Disjoint (l.source i))
    (scratch : (⟨s.regs.get .rsp,104⟩ : Region).Disjoint (l.scratch v)) :
    Caller.Contents l v (byteView (cpu s).mem) :=
  data.keep valid (fun i => h.preserve room (inputs i))
    ((h.preserve room scratch).sub valid.header_in)

#print axioms Start.localWrites
#print axioms Start.preserve
#print axioms Start.contents
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initialize
