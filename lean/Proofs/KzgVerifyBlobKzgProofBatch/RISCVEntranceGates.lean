import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEntranceStep

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 48000000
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


open Crypto.Kzg.BatchImages (BlobCount CountField)
open Crypto.Kzg.BatchResult (required)
open Crypto.Kzg.BatchImages.RISCV64 (guard_effect guard_same capacity)
open Crypto.Kzg.BatchImages.RISCV64.Lengths (site value n branch same_trace)

def amount (s : CPU) := Crypto.Kzg.BatchImages.RISCV64.count s true

structure Capacity (ctx : Context) (v : Input) (s : CPU) : Prop extends Step ctx .capacity s where
  fits : BlobCount (amount s)
  size : (amount s).toNat = v.blobs.size
  space : (capacity s true).toNat = v.capacity

def field (proof : Bool) : CountField := if proof then .blobProofs else .blobCommitments
def part (proof : Bool) : Part := if proof then .proofs else .keys
def observed (v : Input) (proof : Bool) := if proof then v.proofs.size else v.commitments.size

structure Length (ctx : Context) (v : Input) (proof : Bool) (s : CPU) : Prop
    extends Step ctx (part proof) s where
  expected : (n s (field proof)).toNat = v.blobs.size
  actual : (value s (field proof)).toNat = observed v proof

variable {ctx : Context} {v : Input} {s t : CPU} {proof : Bool}

theorem Capacity.result (h : Capacity ctx v s) :
    let u := cpu .capacity s
    u.pc = ctx.base + (if v.capacity < required v.blobs.size then 1276#64 else 56#64) ∧
    u.mem = s.mem := by
  obtain ⟨pos,ram⟩ := guard_effect s true h.fits
  refine ⟨?_,ram⟩
  have sz : (Crypto.Kzg.BatchImages.RISCV64.count s true).toNat = v.blobs.size := h.size
  unfold cpu block
  rw [pos,h.pc,h.space,sz,BitVec.add_assoc]
  split <;> rfl

theorem Capacity.trace (h : Capacity ctx v s) (g : Capacity ctx v t)
    (ptr : s.reg 21 = t.reg 21) : log .capacity s = log .capacity t := by
  exact guard_same s t true (h.pc.trans g.pc.symm) ptr

theorem Length.agrees (h : Length ctx v proof s) :
    value s (field proof) = n s (field proof) ↔ observed v proof = v.blobs.size := by
  rw [← h.actual,← h.expected]
  exact ⟨congrArg BitVec.toNat,BitVec.eq_of_toNat_eq⟩

theorem Length.result (h : Length ctx v proof s) :
    let u := cpu (part proof) s
    u.pc = ctx.base + (if observed v proof = v.blobs.size then
      (if proof then 72#64 else 64#64) else 1308#64) ∧
    u.mem = s.mem := by
  obtain ⟨pos,ram⟩ := Crypto.Kzg.BatchImages.RISCV64.Lengths.branch s (field proof)
  have eq : block (part proof) = Crypto.Kzg.BatchImages.RISCV64.Lengths.ops (field proof) := by cases proof <;> rfl
  unfold cpu
  rw [eq]
  refine ⟨?_,ram⟩
  rw [pos,h.pc,BitVec.add_assoc]
  simp only [h.agrees]
  by_cases ok : observed v proof = v.blobs.size
  · rw [if_pos ok,if_pos ok];cases proof <;> rfl
  · rw [if_neg ok,if_neg ok];cases proof <;> rfl

theorem Length.trace (h : Length ctx v proof s) (g : Length ctx v proof t)
    (ptr : s.reg (site (field proof)).ptr = t.reg (site (field proof)).ptr) :
    log (part proof) s = log (part proof) t := by
  have eq := same_trace s t (field proof) (h.pc.trans g.pc.symm) ptr
  cases proof <;> exact eq

#print axioms Capacity.result
#print axioms Capacity.trace
#print axioms Length.agrees
#print axioms Length.result
#print axioms Length.trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance
