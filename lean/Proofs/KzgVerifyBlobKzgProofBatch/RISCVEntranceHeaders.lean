import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEntranceTrace

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 2400000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute CodeGrants frameSlotAddress execute_append)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Kzg.BatchImages.RISCV64 (leave leave_effect)
open Crypto.BlsXmd.RISCV64 (br ins lift li)
open Crypto.AES128CTR.RISCV64 (DataGrants observations)
open PointArgs (Path)

open Dispatch (Placement)

open Reject (lower)

open Crypto.Kzg.BatchImages.RISCV64 (startCode ops reportShort)
open Records (Context Events)


open Crypto.Kzg.BatchImages (BlobCount)
open Crypto.Kzg.BatchImages.RISCV64 (listCount capacity)
open Crypto.Kzg.BatchImages.RISCV64.Lengths (value n site)
open Crypto.Kzg.BatchImages.RISCV64 (stackMemory)

structure Headers (ctx : Context) (v : Input) (s : CPU) : Prop extends Save ctx s where
  extent : 24 + 131072 * v.blobs.size < 2^64
  blobs : (listCount s).toNat = v.blobs.size
  scratch : ((stackMemory s).read64 (s.reg 14)).toNat = v.capacity
  keys : ((stackMemory s).read64 (s.reg 12 + 16)).toNat = v.commitments.size
  proofs : ((stackMemory s).read64 (s.reg 13 + 16)).toNat = v.proofs.size

  installed : Placed.Installed ctx.profile ctx.base (cpu .save s)
  executable : CodeGrants (Calls.bytes ctx.profile) ctx.base (cpu .save s)

structure Preserved (s t : CPU) : Prop where
  args : snapshot t = captured s
  mem : t.mem = stackMemory s

variable {ctx : Context} {v : Input} {s t : CPU} {proof : Bool}

theorem Save.preserves (h : Save ctx s) : Preserved s (cpu .save s) :=
  ⟨h.result.2.2,h.result.2.1⟩

theorem Preserved.guard (p : Preserved s t) (h : Capacity ctx v t) :
    Preserved s (afterCapacity t) :=
  ⟨h.frame.trans p.args,h.segment.mem.trans p.mem⟩

theorem Preserved.compare (p : Preserved s t) (h : Length ctx v proof t) :
    Preserved s (cpu (part proof) t) :=
  ⟨h.frame.trans p.args,h.segment.mem.trans p.mem⟩

theorem Preserved.count (p : Preserved s t) : amount t = listCount s :=
  congrArg Snapshot.n p.args

theorem Preserved.capacity (p : Preserved s t) :
    capacity t true = (stackMemory s).read64 (s.reg 14) := by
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
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance
