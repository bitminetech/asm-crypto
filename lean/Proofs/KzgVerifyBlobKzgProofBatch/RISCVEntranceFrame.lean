import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEntrancePath

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 1500000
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


structure Snapshot where
  stack : BitVec 64
  cfg : BitVec 64
  blobs : BitVec 64
  keys : BitVec 64
  proofs : BitVec 64
  scratch : BitVec 64
  out : BitVec 64
  n : BitVec 64

def snapshot (s : CPU) : Snapshot :=
  ⟨s.reg 2,
    s.reg 9,
    s.reg 11,
    s.reg 12,
    s.reg 13,
    s.reg 21,
    s.reg 22,
    s.reg 23⟩

variable {ctx : Context} {v : Input} {proof : Bool} {s : CPU}

open Crypto.AES128CTR.RISCV64 (run_keeps_register run_core runDecoded)

theorem stable (k : Part) (s : CPU)
    (hold : ∀ r ∈ ([2,9,11,12,13,21,22,23] : List Crypto.RISCV64.Reg),
      ∀ op ∈ ((block k).map lower), op.registerTarget ≠ some r) :
    snapshot (cpu k s) = snapshot s := by
  have keep (r : Crypto.RISCV64.Reg) (hr : r ∈ [2,9,11,12,13,21,22,23]) :
      (cpu k s).reg r = s.reg r := by
    have p := run_keeps_register _ s _ (hold r hr)
    rw [run_core] at p
    exact p
  unfold snapshot
  rw [Snapshot.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals apply keep; decide

theorem Capacity.frame (_h : Capacity ctx v s) : snapshot (cpu .capacity s) = snapshot s :=
  stable _ s (by decide +kernel)

theorem Length.frame (_h : Length ctx v proof s) : snapshot (cpu (part proof) s) = snapshot s := by
  cases proof <;> exact stable _ s (by decide +kernel)

#print axioms Capacity.frame
#print axioms Length.frame
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance
