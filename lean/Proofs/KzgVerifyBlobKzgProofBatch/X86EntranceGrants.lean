import Proofs.KzgVerifyBlobKzgProofBatch.X86EntranceHeaders

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 2200000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Entrance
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


open Crypto.Kzg.BatchImages.X86_64 (startCode guardOps reportShort)
open Records (Context Events)


open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.Kzg.BatchImages.X86_64.Lengths (site)

variable {ctx : Context} {v : Input} {s t : Cpu} {proof : Bool} {k : Part}

def Grant (ctx : Context) (k : Part) (s : Cpu) := Ready ctx.auth s (block k)

theorem Headers.step (h : Headers ctx v s) (p : Preserved s t)
    (pos : t.rip = ctx.base + BitVec.ofNat 64 (offset k))
    (grants : Grant ctx k t) : Step ctx k t := by
  have code := h.installed
  unfold loaded at code
  rw [h.toSave.preserves.mem] at code
  refine ⟨pos,h.profile,?_,h.code,grants⟩
  unfold loaded
  rw [p.mem]
  exact code

theorem Headers.guard (h : Headers ctx v s) (p : Preserved s t)
    (pos : t.rip = ctx.base + BitVec.ofNat 64 (offset .capacity))
    (grants : Grant ctx .capacity t) : Capacity ctx v t := by
  refine ⟨h.step p pos grants,h.fits p,(congrArg BitVec.toNat p.count).trans h.blobs,?_,
    p.alive,?_⟩
  · rw [p.capacity]
    exact h.scratch
  · rw [pos,BitVec.add_assoc]
    exact h.small

theorem Headers.compare (h : Headers ctx v s) (p : Preserved s t) (proof : Bool)
    (pos : t.rip = ctx.base + BitVec.ofNat 64 (offset (part proof)))
    (grants : Grant ctx (part proof) t) : Length ctx v proof t := by
  refine ⟨h.step p pos grants,h.expected p proof,h.value p proof,p.alive,?_⟩
  rw [pos,BitVec.add_assoc]
  cases proof <;> exact h.mismatch

theorem Headers.exit (h : Headers ctx v s) (p : Preserved s t) (short : Bool)
    (pos : t.rip = ctx.base + BitVec.ofNat 64 (offset (exitPart short)))
    (grants : Grant ctx (exitPart short) t) : Early ctx short t := by
  refine ⟨h.step p pos grants,p.alive,?_⟩
  have sp : t.regs.get .rsp = s.regs.get .rsp - 48#64 - 104#64 := congrArg Snapshot.stack p.args
  rw [p.mem,sp,BitVec.sub_add_cancel,BitVec.sub_add_cancel]
  exact h.target

#print axioms Headers.step
#print axioms Headers.guard
#print axioms Headers.compare
#print axioms Headers.exit
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Entrance
