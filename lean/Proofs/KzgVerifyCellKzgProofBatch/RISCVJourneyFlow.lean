import Proofs.KzgVerifyCellKzgProofBatch.RISCVJourneyResult
import Proofs.KzgVerifyCellKzgProofBatch.RISCVSuccessFlow
import Proofs.KzgVerifyCellKzgProofBatch.RISCVValidationFlow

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

open Entrance
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom)
open Crypto.Kzg.CellChallenge.RISCV64 (Image)
open Validation
variable {img : Image} {rom : Rom} {start finish : Machine} {x y : CPU}

theorem journey (point : Contains child (PointWork ctx)) (check : Contains child (Checking ctx))
    (rdy : Arithmetic ctx child img)
    (firstCPU : Rights ctx s) (secondCPU : Rights ctx t) (env other : Ambient ctx.parent) (tick : Nat)
    (lx : Live ctx.parent start s x) (ly : Live ctx.parent finish t y)
    (cover : PointAccess ctx) (ia : IndexImage v s) (ib : IndexImage v t)
    (d : Plan img rom ctx.parent ctx.place l v s) (q : Plan img rom ctx.parent ctx.place l v t)
    (sp : s.reg 2 = t.reg 2) :
    ∃ xs m n, Journey img rom ctx.parent ctx.place l v s xs m ∧
      Journey img rom ctx.parent ctx.place l v t xs n ∧
      Together ctx child env other tick start s x finish t y xs m n := by
  have same : stack s = stack t := by rw [stack,stack,sp]
  obtain ⟨tr,route,b,c,n,h,g,both⟩ := validateResources rdy.decode cover d.resources q.resources
    firstCPU secondCPU ia ib env other tick lx ly sp
  by_cases fail : failure route
  · have r := h.rejected fail
    have z := g.rejected fail
    have left := r.path (d.restore h fail)
    have right := z.path (q.restore g fail)
    refine ⟨_,returned b,returned c,.reject n h fail left,?_,?_⟩
    · rw [r.trace z same]
      exact .reject n g fail right
    · rw [← r.trace z same] at right
      exact both.finish left right
  cases route with
  | returned => exact ⟨_,_,_,.early n h,.early n g,both⟩
  | commitmentError | cellError => exact absurd trivial fail
  | proofs p ys ps =>
    cases ps with
    | none => exact absurd trivial fail
    | some ps =>
      have left := d.next h
      have right := q.next g
      obtain ⟨es,a,data,ok⟩ := h.transcript
      obtain ⟨j,first⟩ := left.grants ⟨left.path,left.site,left.mapped,data⟩ ok
      obtain ⟨k,second⟩ := right.grants ⟨right.path,right.site,right.mapped,data⟩ ok
      obtain ⟨_,_,_,_,va,vb⟩ := both
      obtain ⟨_,_,_,L,R,path⟩ := succeeded point check rdy va.rights vb.rights env other _
        va.live vb.live first second ok same
      exact ⟨_,_,_,.success n h (.mk ok first L),.success n g (.mk ok second R),Together.append va vb path⟩

#print axioms journey
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
