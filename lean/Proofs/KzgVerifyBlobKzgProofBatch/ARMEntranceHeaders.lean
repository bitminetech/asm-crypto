import Proofs.KzgVerifyBlobKzgProofBatch.ARMEntranceTrace

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 2400000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.BatchImages.ARM64 (leave leave_effect frameBase)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine run_append)

open Crypto.ARM64.Linked (LinkedExecution)


open Dispatch (Placement)


open Crypto.Kzg.BatchImages.ARM64 (startCode guardOps reportShort)
open Records (Context Events)


open Crypto.Kzg.BatchImages (BlobCount)
open Crypto.Kzg.BatchImages.ARM64 (listCount capacity)
open Crypto.Kzg.BatchImages.ARM64.Lengths (value n site)
open Crypto.HMACSHA256.ARM64 (frameMem)

structure Headers (ctx : Context) (v : Input) (s : State) : Prop extends Save ctx s where
  extent : 24 + 131072 * v.blobs.size < 2^64
  blobs : (listCount s).toNat = v.blobs.size
  scratch : ((frameMem s 96).read64 (s.readReg64 .x4)).toNat = v.capacity
  keys : ((frameMem s 96).read64 (s.readReg64 .x2 + 16)).toNat = v.commitments.size
  proofs : ((frameMem s 96).read64 (s.readReg64 .x3 + 16)).toNat = v.proofs.size
  installed : (Calls.program ctx.profile ctx.base).CodeLoaded (frameMem s 96)
  capRead : (frameMem s 96).canRead (s.readReg64 .x4) 8 = true
  keyRead : (frameMem s 96).canRead (s.readReg64 .x2 + 16) 8 = true
  proofRead : (frameMem s 96).canRead (s.readReg64 .x3 + 16) 8 = true
  restore : ∀ i : Fin 12, (frameMem s 96).canRead
    (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

structure Preserved (s t : State) : Prop where
  args : snapshot t = captured s
  mem : t.mem = frameMem s 96
  alive : t.status = .Running

variable {ctx : Context} {v : Input} {s t : State} {proof : Bool}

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
    capacity t true = (frameMem s 96).read64 (s.readReg64 .x4) := by
  change t.mem.read64 (snapshot t).scratch = _
  rw [p.mem,p.args]
  rfl

theorem Headers.value (h : Headers ctx v s) (p : Preserved s t) (proof : Bool) :
    (value t (field proof)).toNat = observed v proof := by
  cases proof
  · change (t.mem.read64 ((snapshot t).keys + 16)).toNat = _
    rw [p.mem,p.args]
    exact h.keys
  · change (t.mem.read64 ((snapshot t).proofs + 16)).toNat = _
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
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance
