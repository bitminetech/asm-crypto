import Proofs.BlsG1Neg.RISCV64ActualResult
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

open Crypto.BlsG1Neg.RISCV64Actual
open private serialCode serialCode_effect execute_keeps from Proofs.BlsG1Neg.RISCV64ActualResult

private def packed (c : Array UInt8) : Bool :=
  c.size == if ((c[1]!.toBitVec).append (c[0]!.toBitVec)).setWidth 2 = 3#2 then 4 else 2

theorem negImage : PolyImage image := by
  have ok : image.all packed = true := by decide +kernel
  exact ⟨⟨wrapper_valid,wrapper_certificate⟩, fun c hit => beq_iff_eq.mp (List.all_eq_true.mp ok c hit)⟩

theorem negField : PolyImage fpCode := by
  have ok : fpCode.all packed = true := by decide +kernel
  exact ⟨⟨callee_valid,callee_certificate⟩, fun c hit => beq_iff_eq.mp (List.all_eq_true.mp ok c hit)⟩

theorem negWalk {i : Invocation addr} (r : Neg.Serial i ops t) :
    Plain i.cpu t ∧ Walk i.cpu ops t := by
  obtain ⟨a,b,d,run,rfl,rfl⟩ := r.path
  constructor
  · rw [← serialCode_effect]
    exact ⟨execute_keeps _ _ _ (by decide +kernel),execute_keeps _ _ _ (by decide +kernel)⟩
  have wrapper : TextImage image addr i.cpu := ⟨i.wrapperLoaded,i.wrapperExecutable⟩
  have callee : TextImage fpCode (calleeBase addr) i.cpu := ⟨i.calleeLoaded,i.fpExecutable⟩
  have front := Walk.poly wrapper negImage run.path.setup
  have middle := Walk.poly (callee.advance front.stable) negField run.path.field
  have pre := front.append middle
  exact pre.append (.poly (wrapper.advance pre.stable) negImage run.path.finish)

#print axioms negImage
#print axioms negField
#print axioms negWalk
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
