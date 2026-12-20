import Proofs.KzgVerifyBlobKzgProofBatch.X86EntranceTrace

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 2400000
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


open Crypto.Kzg.BatchImages (BlobCount)
open Crypto.Kzg.BatchImages.X86_64 (listCount capacity)
open Crypto.Kzg.BatchImages.X86_64.Lengths (value n site)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

structure Headers (ctx : Context) (v : Input) (s : Cpu) : Prop extends Save ctx s where
  extent : 24 + 131072 * v.blobs.size < 2^64
  blobs : (listCount s).toNat = v.blobs.size
  scratch : ((pushedMemory s 6).readSize .q (s.regs.get .r8)).toNat = v.capacity
  keys : ((pushedMemory s 6).readSize .q (s.regs.get .rdx + 16)).toNat = v.commitments.size
  proofs : ((pushedMemory s 6).readSize .q (s.regs.get .rcx + 16)).toNat = v.proofs.size
  installed : loaded (Calls.bytes ctx.adx ctx.profile) ctx.base (cpu .save s)
  small : canonical (ctx.base + 2288#64) = true
  mismatch : canonical (ctx.base + 2308#64) = true
  target : canonical ((pushedMemory s 6).readSize .q (s.regs.get .rsp)) = true

structure Preserved (s t : Cpu) : Prop where
  args : snapshot t = captured s
  mem : t.mem = pushedMemory s 6
  alive : t.ms = none

variable {ctx : Context} {v : Input} {s t : Cpu} {proof : Bool}

theorem Save.preserves (h : Save ctx s) : Preserved s (cpu .save s) :=
  ⟨h.result.2.2.2,h.result.2.1,h.result.2.2.1⟩

theorem Preserved.guard (p : Preserved s t) (h : Capacity ctx v t) :
    Preserved s (afterCapacity t) :=
  ⟨h.frame.trans p.args,h.segment.mem.trans p.mem,h.result.2.2⟩

theorem Preserved.compare (p : Preserved s t) (h : Length ctx v proof t) :
    Preserved s (cpu (part proof) t) :=
  ⟨h.frame.trans p.args,h.segment.mem.trans p.mem,h.result.2.2⟩

theorem Preserved.count (p : Preserved s t) : amount t = listCount s :=
  congrArg Snapshot.n p.args

theorem Preserved.capacity (p : Preserved s t) :
    capacity t true = (pushedMemory s 6).readSize .q (s.regs.get .r8) := by
  change t.mem.readSize .q (snapshot t).scratch = _
  rw [p.mem,p.args]
  rfl

theorem Headers.value (h : Headers ctx v s) (p : Preserved s t) (proof : Bool) :
    (value t (field proof)).toNat = observed v proof := by
  cases proof
  · change (t.mem.readSize .q ((snapshot t).keys + 16)).toNat = _
    rw [p.mem,p.args]
    exact h.keys
  · change (t.mem.readSize .q ((snapshot t).proofs + 16)).toNat = _
    rw [p.mem,p.args]
    exact h.proofs

theorem Headers.expected (h : Headers ctx v s) (p : Preserved s t) (proof : Bool) :
    (n t (field proof)).toNat = v.blobs.size := by
  cases proof <;> exact (congrArg BitVec.toNat p.count).trans h.blobs

theorem Headers.fits (h : Headers ctx v s) (p : Preserved s t) : BlobCount (amount t) := by
  unfold BlobCount
  rw [p.count,h.blobs]
  exact h.extent

#print axioms Save.preserves
#print axioms Preserved.guard
#print axioms Preserved.compare
#print axioms Preserved.capacity
#print axioms Headers.expected
#print axioms Headers.value
#print axioms Headers.fits
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Entrance
