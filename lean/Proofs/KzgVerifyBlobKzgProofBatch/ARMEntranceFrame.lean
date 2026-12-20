import Proofs.KzgVerifyBlobKzgProofBatch.ARMEntrancePath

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


structure Snapshot where
  stack : BitVec 64
  cfg : BitVec 64
  blobs : BitVec 64
  keys : BitVec 64
  proofs : BitVec 64
  scratch : BitVec 64
  out : BitVec 64
  n : BitVec 64

def snapshot (s : State) : Snapshot :=
  ⟨s.sp,
    s.readReg64 .x19,
    s.readReg64 .x1,
    s.readReg64 .x2,
    s.readReg64 .x3,
    s.readReg64 .x23,
    s.readReg64 .x24,
    s.readReg64 .x25⟩

variable {ctx : Context} {v : Input} {proof : Bool} {s : State}

open Crypto.Kzg.BatchImages.ARM64 (capacity_effect scaled amount_effect load_size compareSize capacityBranch loadSize scale)
open Crypto.ChaCha20.ARM64 (execute)

theorem Capacity.frame (h : Capacity ctx v s) : snapshot (cpu .capacity s) = snapshot s := by
  change snapshot (execute (capacityBranch 1400) (execute compareSize
    (execute (loadSize true) (execute Crypto.Kzg.BatchImages.ARM64.amount (execute (scale true) s))))) = _
  rw [capacity_effect,amount_effect,scaled,load_size _ _ (by exact h.read)]
  rfl

theorem Length.frame (h : Length ctx v proof s) : snapshot (cpu (part proof) s) = snapshot s := by
  have eq : block (part proof) = Crypto.Kzg.BatchImages.ARM64.Lengths.ops (field proof) := by cases proof <;> rfl
  unfold cpu
  rw [eq,Crypto.Kzg.BatchImages.ARM64.Lengths.effect s (field proof) h.read]
  rfl

#print axioms Capacity.frame
#print axioms Length.frame
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance
