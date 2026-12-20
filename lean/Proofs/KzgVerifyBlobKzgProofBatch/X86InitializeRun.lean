import Proofs.KzgVerifyBlobKzgProofBatch.X86InitializeStages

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

theorem Start.keep (h : Start ctx s) : Keep (loadedArgs s) (cpu s) :=
  (h.strides.1.trans h.slots.1).trans h.finish.1

theorem Start.pcAtLoop (h : Start ctx s) :
    (cpu s).rip = ctx.base + 206#64 := by
  rw [h.finish.2.1,h.slots.2.2.1,h.strides.2.2.1,h.payload.2.2.2.2.2.2.2.2.1,h.pc]
  simp only [BitVec.add_assoc]
  rfl

theorem Start.stack (h : Start ctx s) : (cpu s).regs.get .rsp = s.regs.get .rsp :=
  h.keep.1.trans h.payload.1

theorem Start.count (h : Start ctx s) : (cpu s).regs.get .r13 = s.regs.get .r13 :=
  h.keep.2.2.2.2.2.2.1.trans h.payload.2.2.2.2.2.2.2.1

theorem Start.zero (h : Start ctx s) : Loops.index (cpu s) = 0 := by
  unfold Loops.index Loops.addr
  rw [h.finish.2.2,h.finish.1.1]
  exact Crypto.X86_64.read64_write64 _ _ _

theorem Start.liveOut (h : Start ctx s) : (cpu s).ms = none :=
  h.keep.2.2.2.2.2.2.2.trans h.aliveA

theorem Start.run (h : Start ctx s) :
    LinkedReplay (Block.family (Calls.bytes ctx.adx ctx.profile) ctx.base) ctx.auth s (log s) (cpu s) :=
  h.toStep.run

#print axioms Start.keep
#print axioms Start.pcAtLoop
#print axioms Start.stack
#print axioms Start.count
#print axioms Start.zero
#print axioms Start.run
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initialize
