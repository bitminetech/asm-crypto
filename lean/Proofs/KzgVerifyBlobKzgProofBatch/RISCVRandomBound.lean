import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRandomPair

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.HashStage
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open Transcript (work request digest Message)
open NativeHash (Log Run Resources stackArea)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open RandomArgs (Start)


variable {ctx : Context} {r : Region} {n : Nat} {a : Batch} {s t u z : CPU} {v : Input}
  {l k : Log}


def bound (_ctx : Context) (_sp : Address) (_r : Region) (n : Nat) :=
  Crypto.RISCV64.callSteps (32+160*n)

theorem Complete.bound {h : Site ctx r v.blobs.size a s} {headLog : Events}
    (done : Complete (v := v) h headLog l u) (msg : Message r v.blobs.size a) :
    l.length ≤ HashStage.bound ctx (s.reg 2) r v.blobs.size := by
  rw [done.hash.count,msg.bytes]
  exact Nat.le_refl _

#print axioms Complete.bound
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.HashStage
