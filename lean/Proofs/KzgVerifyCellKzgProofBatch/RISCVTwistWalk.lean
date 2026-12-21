import Proofs.KzgVerifyCellKzgProofBatch.RISCVFlow

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.Baseline (BorrowScope Address Authority)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Live)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log Allowed Grants)
open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open Crypto.BlsXmd.RISCV64 (Plain)
local notation "StagesRun" => Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled
open EthLib.Cryptography.Kzg (KZGProof CosetEvals)
open Table (Prefix)
open Validation (rows journal)
variable {ctx : Context} {s t u w : CPU} {e f d : Log} {ops body : Events}
    {child : Extension ctx} {v : Input} {l : Layout} {p : Prefix} {ys : List CosetEvals} {ps : List KZGProof}

open Entrance.Packing
open Crypto.Kzg.G1Fft.RISCV64.Session
open Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64
open Crypto.BlsG2Uncompress.RISCV64 (PolyImage neg_path_walk)
variable {addr : Address} {xs ys' : Events}
open Crypto.BlsG2Neg.RISCV64 (calleeBase)
open private wrapper_valid wrapper_certificate from Proofs.BlsG2Neg.RISCV64Schedule

private def packedFlip (c : Array UInt8) : Bool :=
  c.size == if ((c[1]!.toBitVec).append (c[0]!.toBitVec)).setWidth 2 = 3#2 then 4 else 2

theorem flipImage : PolyImage Crypto.BlsG2Neg.riscvInstructions := by
  have ok : Crypto.BlsG2Neg.riscvInstructions.all packedFlip = true := by decide +kernel
  exact ⟨⟨wrapper_valid,wrapper_certificate⟩, fun c hit => beq_iff_eq.mp (List.all_eq_true.mp ok c hit)⟩

theorem flipWalk (site : Crypto.BlsG2Neg.RISCV64.AmbientInvocation addr)
    (actual : Flip.FullPath addr site.cpu ops t) :
    Walk site.cpu ops t := by
  have wrapper : TextImage Crypto.BlsG2Neg.riscvInstructions addr site.cpu :=
    ⟨site.nativeImage .wrapper,site.nativeExecutable .wrapper⟩
  cases actual with
  | @mk i j _ a b d head pc inner last =>
    have front := Walk.poly wrapper flipImage head
    have middle := neg_path_walk inner (by
      intro img
      cases img with
      | caller =>
        change TextImage _ i.pc i
        rw [pc]
        exact TextImage.advance ⟨site.nativeImage .callee,site.nativeExecutable .callee⟩ front.stable
      | fpNeg =>
        change TextImage _ (i.pc + BitVec.ofInt 64 Crypto.BlsFp2NegStandard.riscvReferenceDelta) i
        rw [pc]
        exact TextImage.advance ⟨site.nativeImage .coefficient,site.nativeExecutable .coefficient⟩ front.stable)
    have prefixRun := front.append middle
    exact prefixRun.append (.poly (wrapper.advance prefixRun.stable) flipImage last)
#print axioms flipImage
#print axioms flipWalk
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
