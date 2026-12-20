import Proofs.KzgVerifyBlobKzgProofBatch.X86InitializeFrame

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
open Crypto.X86_64 (byteView byteView_write64)

theorem Start.keyColumn (h : Start ctx s) :
    (byteView (cpu s).mem).read64 ((cpu s).regs.get .rsp + 0#64) =
      (scaled s).regs.get .rax := by
  rw [h.finish.2.2,h.slots.2.1,h.finish.1.1,h.slots.1.1]
  simp (disch := decide +kernel) only [slotMem,byteView_write64,StackSlots.same,StackSlots.other]

theorem Start.proofColumn (h : Start ctx s) :
    (byteView (cpu s).mem).read64 ((cpu s).regs.get .rsp + 8#64) =
      (scaled s).regs.get .rax + (scaled s).regs.get .rcx := by
  rw [h.finish.2.2,h.slots.2.1,h.finish.1.1,h.slots.1.1]
  simp (disch := decide +kernel) only [slotMem,byteView_write64,StackSlots.same,StackSlots.other]

theorem Start.proofAddress (h : Start ctx s) :
    (byteView (cpu s).mem).read64 ((cpu s).regs.get .rsp + 72#64) =
      (loadedArgs s).regs.get .rax := by
  rw [h.finish.2.2,h.slots.2.1,h.finish.1.1,h.slots.1.1]
  rw [h.payload.2.2.2.2.1]
  simp (disch := decide +kernel) only [slotMem,h.strides.1.1,h.payload.1,h.strides.2.1,h.payload.2.2.2.2.2.2.2.2.2.2,
    byteView_write64,StackSlots.same,StackSlots.other]

#print axioms Start.keyColumn
#print axioms Start.proofColumn
#print axioms Start.proofAddress
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initialize
