import Proofs.BlsG2Neg.RISCV64Schedule
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDifferenceFlow

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage)

open Crypto.BlsClearCofactor.RISCV64 (Ambient Live)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log Allowed Grants)
local notation "StagesRun" => Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled

variable {ctx : Context} {s t u : CPU} {e f : Log} {ops : Events}

open Crypto.Baseline (Region)
variable {child : Extension ctx} {r : Region} {v : Input} {cfg out : Address}

inductive Flipping (ctx : Context) (env : Ambient ctx.parent) :
    Nat → Machine → CPU → Log → Machine → CPU → Prop where
  | neg {i m x e n y s t} (serial : Flip.FullPath (Flip.target ctx) s e t)
      (run : StagesRun env i m x (nativeEvents e) n y) : Flipping ctx env i m x (nativeEvents e) n y

open Crypto.BlsG2Uncompress.RISCV64 (PolyImage neg_path_walk)
open Crypto.BlsG2Neg.RISCV64 (calleeBase)
open private wrapper_valid wrapper_certificate from Proofs.BlsG2Neg.RISCV64Schedule

private def packedFlip (c : Array UInt8) : Bool :=
  c.size == if ((c[1]!.toBitVec).append (c[0]!.toBitVec)).setWidth 2 = 3#2 then 4 else 2

theorem flipImage : PolyImage Crypto.BlsG2Neg.riscvInstructions := by
  have ok : Crypto.BlsG2Neg.riscvInstructions.all packedFlip = true := by decide +kernel
  exact ⟨⟨wrapper_valid,wrapper_certificate⟩, fun c hit => beq_iff_eq.mp (List.all_eq_true.mp ok c hit)⟩

theorem flipWalk (site : Flip.Site ctx r cfg s) (actual : Flip.FullPath (Flip.target ctx) s ops t) :
    Walk s ops t := by
  have wrapper : TextImage Crypto.BlsG2Neg.riscvInstructions (Flip.target ctx) s :=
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

theorem flipRun (accept : Contains child (Flipping ctx)) (g : Rights ctx s)
    (run : Flip.Run ctx v r cfg s ops t) : Flow ctx child s (nativeEvents ops) t := by
  cases run with
  | mk site ready settings serial frame actual =>
    exact .walk g ⟨frame.result.fixed 3 (by decide),frame.result.fixed 4 (by decide)⟩
      (flipWalk site actual) (fun env {_ _ _ _ _} way => accept env (.neg actual way))

theorem flipEntry {tr : Flip.Trace} (accept : Contains child (Flipping ctx)) (g : Rights ctx s)
    (h : Flip.Enter ctx v r cfg out s tr t) :
    Flow ctx child s (nativeEvents tr.observations) t := by
  cases h with
  | mk site run =>
    have front := Flow.wrapper (child := child) g site.enter.1
    simpa only [Flip.Trace.observations,nativeEvents,List.map_append] using
      front.append (flipRun accept front.next run)

#print axioms flipRun
#print axioms flipEntry
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
