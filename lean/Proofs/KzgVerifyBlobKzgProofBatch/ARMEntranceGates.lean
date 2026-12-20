import Proofs.KzgVerifyBlobKzgProofBatch.ARMEntranceStep

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 48000000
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


open Crypto.Kzg.BatchImages (BlobCount CountField)
open Crypto.Kzg.BatchResult (required)
open Crypto.Kzg.BatchImages.ARM64 (guard_effect guard_same capacity)
open Crypto.Kzg.BatchImages.ARM64.Lengths (site value n branch same_trace)

def amount (s : State) := Crypto.Kzg.BatchImages.ARM64.count s true

structure Capacity (ctx : Context) (v : Input) (s : State) : Prop extends Step ctx .capacity s where
  fits : BlobCount (amount s)
  size : (amount s).toNat = v.blobs.size
  space : (capacity s true).toNat = v.capacity
  live : s.status = .Running
  read : s.mem.canRead (s.readReg64 .x23) 8 = true

def field (proof : Bool) : CountField := if proof then .blobProofs else .blobCommitments
def part (proof : Bool) : Part := if proof then .proofs else .keys
def observed (v : Input) (proof : Bool) := if proof then v.proofs.size else v.commitments.size

structure Length (ctx : Context) (v : Input) (proof : Bool) (s : State) : Prop
    extends Step ctx (part proof) s where
  expected : (n s (field proof)).toNat = v.blobs.size
  actual : (value s (field proof)).toNat = observed v proof
  live : s.status = .Running
  read : s.mem.canRead (s.readReg64 (site (field proof)).ptr + 16) 8 = true

variable {ctx : Context} {v : Input} {s t : State} {proof : Bool}

theorem Capacity.result (h : Capacity ctx v s) :
    let u := cpu .capacity s
    u.pc = ctx.base + (if v.capacity < required v.blobs.size then 1464#64 else 68#64) ∧
    u.mem = s.mem ∧ u.status = .Running := by
  obtain ⟨pos,ram,alive⟩ := guard_effect s true h.fits h.read
  refine ⟨?_,ram,alive.trans h.live⟩
  have sz : (Crypto.Kzg.BatchImages.ARM64.count s true).toNat = v.blobs.size := h.size
  unfold cpu block
  rw [pos,h.pc,h.space,sz,BitVec.add_assoc]
  split <;> rfl

theorem Capacity.trace (h : Capacity ctx v s) (g : Capacity ctx v t) (stack : s.sp = t.sp)
    (ptr : s.readReg64 .x23 = t.readReg64 .x23) : log .capacity s = log .capacity t := by
  exact guard_same s t true h.read g.read (h.pc.trans g.pc.symm) stack ptr
    h.fits g.fits (BitVec.eq_of_toNat_eq (h.size.trans g.size.symm))
    (BitVec.eq_of_toNat_eq (h.space.trans g.space.symm))

theorem Length.agrees (h : Length ctx v proof s) :
    value s (field proof) = n s (field proof) ↔ observed v proof = v.blobs.size := by
  rw [← h.actual,← h.expected]
  exact ⟨congrArg BitVec.toNat,BitVec.eq_of_toNat_eq⟩

theorem Length.result (h : Length ctx v proof s) :
    let u := cpu (part proof) s
    u.pc = ctx.base + (if observed v proof = v.blobs.size then
      (if proof then 92#64 else 80#64) else 1500#64) ∧
    u.mem = s.mem ∧ u.status = .Running := by
  obtain ⟨pos,ram,alive⟩ := Crypto.Kzg.BatchImages.ARM64.Lengths.branch s (field proof) h.read
  have eq : block (part proof) = Crypto.Kzg.BatchImages.ARM64.Lengths.ops (field proof) := by cases proof <;> rfl
  unfold cpu
  rw [eq]
  refine ⟨?_,ram,alive.trans h.live⟩
  rw [pos,h.pc,BitVec.add_assoc]
  simp only [h.agrees]
  by_cases ok : observed v proof = v.blobs.size
  · rw [if_pos ok,if_pos ok];cases proof <;> rfl
  · rw [if_neg ok,if_neg ok];cases proof <;> rfl

theorem Length.trace (h : Length ctx v proof s) (g : Length ctx v proof t) (stack : s.sp = t.sp)
    (ptr : s.readReg64 (site (field proof)).ptr = t.readReg64 (site (field proof)).ptr) :
    log (part proof) s = log (part proof) t := by
  have eq := same_trace s t (field proof) h.read g.read (h.pc.trans g.pc.symm) stack ptr (h.agrees.trans g.agrees.symm)
  cases proof <;> exact eq

#print axioms Capacity.result
#print axioms Capacity.trace
#print axioms Length.agrees
#print axioms Length.result
#print axioms Length.trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance
