import Proofs.KzgVerifyBlobKzgProofBatch.X86RandomPair

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.HashStage
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open Transcript (work request digest Message)
open NativeHash (Log Run Resources stackArea)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open RandomArgs (Start)
variable {ctx : Context} {r : Region} {n : Nat} {a : Batch} {s t u z : Cpu} {v : Input}
  {l k : Log}

open Crypto.Kzg.CellChallenge.X86_64 (hardwareSteps)
open private hardware_length from Proofs.KzgCellChallenge.X86Dispatch

def bound (ctx : Context) (_sp : Address) (_r : Region) (n : Nat) :=
  if fast ctx then hardwareSteps (32+160*n) else Crypto.X86_64.callSteps (32+160*n)

theorem Complete.bound {h : Site ctx r v.blobs.size a s} {headLog : Events}
    (done : Complete (v := v) h headLog l u) (msg : Message r v.blobs.size a) :
    l.length ≤ HashStage.bound ctx (PointArgs.sp s) r v.blobs.size := by
  cases done.hash with
  | scalar slow ran =>
    rw [ran.steps,msg.bytes,HashStage.bound,slow,if_neg (by decide)]
  | hardware quick ran =>
    have size := congrArg List.length ran.tape
    rw [List.length_map] at size
    rw [List.length_map,size,hardware_length,msg.bytes,HashStage.bound,quick,if_pos rfl]

#print axioms Complete.bound
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.HashStage
